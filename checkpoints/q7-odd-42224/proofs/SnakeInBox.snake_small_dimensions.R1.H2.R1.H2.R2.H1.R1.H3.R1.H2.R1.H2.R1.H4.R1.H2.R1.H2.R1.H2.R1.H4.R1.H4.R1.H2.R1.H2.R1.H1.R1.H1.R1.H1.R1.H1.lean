import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (lf 1335429) (lf 12819308695) (lf 1958123) (lf 1335429)) (node (lf 7822230218758660702340) (lf 1153027620231119024) (lf 141304224686305) (lf 7822230218758660702340)) (node (lf 123705863938193) (lf 14161600663) (lf 109961632350236) (lf 123705863938193)) (node (lf 1417261) (lf 8302034753247350751392) (lf 125359358771296) (lf 1417261))) (node (node (lf 92919001325701) (lf 1414164371881812010) (lf 2056403) (lf 92919001325701)) (node (lf 1269787) (lf 1026937276696404100) (lf 3522841) (lf 1269787)) (node (lf 29140078370853) (lf 14967070875) (lf 138549740404776) (lf 29140078370853)) (node (lf 12819226795) (lf 1099004218327990436) (lf 12819226795) (lf 12819226795))) (node (node (lf 11678236816) (lf 35738221977629) (lf 2056427) (lf 11678236816)) (node (lf 720662262378037388) (lf 14832738501) (lf 3391829) (lf 720662262378037388)) (node (lf 125905692565637) (lf 139103322218701) (lf 131953475846196) (lf 125905692565637)) (node (lf 132503030833321) (lf 15906726115) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 46731190542357) (lf 12953575583) (lf 17248936127) (lf 46731190542357)) (node (lf 1318945) (lf 14295916691) (lf 3539325) (lf 1318945)) (node (lf 101716168319113) (lf 15101321375) (lf 138551351017536) (lf 101716168319113)) (node (lf 1466531) (lf 132507057823917) (lf 1466531) (lf 1466531)))) (node (node (node (lf 13221568645) (lf 101167016493206) (lf 132507191877809) (lf 13221568645)) (node (lf 10671562903) (lf 1153027619828400288) (lf 3416479) (lf 10671562903)) (node (lf 123708011454609) (lf 122060287819926) (lf 131951865233436) (lf 123708011454609)) (node (lf 130303739125901) (lf 9445746396616225063072) (lf 138553766936676) (lf 130303739125901))) (node (node (lf 756688309946753156) (lf 1126004372998078618) (lf 1728691) (lf 756688309946753156)) (node (lf 120409073885339) (lf 119310502109321) (lf 3391797) (lf 120409073885339)) (node (lf 99517145063587) (lf 53332555767837) (lf 1409068) (lf 99517145063587)) (node (lf 35737416605713) (lf 15973761222) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 14026940557) (lf 68723839311901) (lf 16846119099) (lf 14026940557)) (node (lf 990879889489035404) (lf 8707854109071898083468) (lf 3277151) (lf 990879889489035404)) (node (lf 11342766243) (lf 121510330736797) (lf 109963645616186) (lf 11342766243)) (node (lf 106114751733905) (lf 16040943787) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 99516071190675) (lf 12819325103) (lf 140754267521246) (lf 99516071190675)) (node (lf 53330676293661) (lf 22817767509) (lf 105563317338136) (lf 53330676293661)) (node (lf 828755251310133384) (lf 1585320401457348640) (lf 1867876) (lf 828755251310133384)) (node (lf 1482805) (lf 139104127590605) (lf 1482805) (lf 1482805)))) (node (node (node (lf 7231862348606289805445) (lf 12416622761) (lf 9445818464107209818288) (lf 7231862348606289805445)) (node (lf 1253401) (lf 125908377215173) (lf 3178761) (lf 1253401)) (node (lf 8265006124671490523280) (lf 15101272265) (lf 102265856147496) (lf 8265006124671490523280)) (node (lf 1062946280693907596) (lf 1925347) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 86321394720901) (lf 35738222026797) (lf 16980549813) (lf 86321394720901)) (node (lf 85837127663781805736280084) (lf 972891882211803272) (lf 3359035) (lf 85837127663781805736280084)) (node (lf 125906229436579) (lf 139103322218715) (lf 125355869110316) (lf 125906229436579)) (node (lf 97318524526761) (lf 925797) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 14027071633) (lf 1564735) (lf 208915598639164) (lf 14027071633)) (node (lf 10805829783) (lf 132506252353741) (lf 3514795) (lf 10805829783)) (node (lf 1433767) (lf 8265136760400524181660) (lf 131953878499386) (lf 1433767)) (node (lf 7084346957107568115856) (lf 68727060930605) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 86321931657349) (lf 12819325087) (lf 140753462083774) (lf 86321931657349)) (node (lf 106113677910173) (lf 9003002018649834406084) (lf 125354526933016) (lf 106113677910173)) (node (lf 102816082665643) (lf 123710025212113) (lf 123158724870216) (lf 102816082665643)) (node (lf 134702591025301) (lf 9298240007368016167084) (lf 134702591025301) (lf 134702591025301)))) (node (node (node (lf 1188989886728896521) (lf 12416524441) (lf 2007267) (lf 1188989886728896521)) (node (lf 6789122479188201341064) (lf 125907840311429) (lf 3293463) (lf 6789122479188201341064)) (node (lf 11476983971) (lf 14967087323) (lf 116559507521576) (lf 11476983971)) (node (lf 11879702699) (lf 130307497681061) (lf 11879702699) (lf 11879702699))) (node (node (lf 112711552966797) (lf 33539064504349) (lf 2072827) (lf 112711552966797)) (node (lf 121506572230805) (lf 15705260236) (lf 3440961) (lf 121506572230805)) (node (lf 125906229469349) (lf 139103053766813) (lf 105565196386356) (lf 125906229469349)) (node (lf 132503030849705) (lf 925769) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 10403094675) (lf 12953575611) (lf 1153060609606910172) (lf 10403094675)) (node (lf 12819095703) (lf 123709085524113) (lf 3391869) (lf 12819095703)) (node (lf 3288670217) (lf 1826911) (lf 116561118134336) (lf 3288670217)) (node (lf 12550840499) (lf 130307900350637) (lf 12550840499) (lf 12550840499))) (node (node (lf 99516339626117) (lf 1441187619047702576) (lf 17249050817) (lf 99516339626117)) (node (lf 88521223381137) (lf 9003002017000365523092) (lf 98966515908636) (lf 88521223381137)) (node (lf 102816082649251) (lf 141302345474257) (lf 123159530176596) (lf 102816082649251)) (node (lf 9002839869819446395028) (lf 16175194347) (lf 9002839869819446395028) (lf 9002839869819446395028))))) (node (node (node (node (lf 10872832132) (lf 12819161239) (lf 1958063) (lf 10872832132)) (node (lf 1237015) (lf 1153027620231119008) (lf 1157563658807279808) (lf 1237015)) (node (lf 123708011454621) (lf 122060287918278) (lf 116558702215196) (lf 123708011454621)) (node (lf 90673421238059478307602444) (lf 9445746397716005191840) (lf 131956428636256) (lf 90673421238059478307602444))) (node (node (lf 110512261111941) (lf 105015911211163) (lf 2056371) (lf 110512261111941)) (node (lf 102815008792731) (lf 1026937276964839556) (lf 3391773) (lf 102815008792731)) (node (lf 55528894308389) (lf 9224371956933029675162) (lf 98967589650476) (lf 55528894308389)) (node (lf 16040452267) (lf 9003074083391570215076) (lf 16040452267) (lf 16040452267))) (node (node (lf 1187857) (lf 68723839311925) (lf 2056411) (lf 1187857)) (node (lf 990879889489084564) (lf 15906480325) (lf 3424597) (lf 990879889489084564)) (node (lf 125906229436549) (lf 123709890863261) (lf 138550545711156) (lf 125906229436549)) (node (lf 106114751766673) (lf 16846266603) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 46732801155093) (lf 1581247) (lf 16846282943) (lf 46732801155093)) (node (lf 35736342749209) (lf 1794259) (lf 3383707) (lf 35736342749209)) (node (lf 6789194545579406164104) (lf 1827035) (lf 1638472) (lf 6789194545579406164104)) (node (lf 1466515) (lf 139104396091597) (lf 1466515) (lf 1466515)))) (node (node (node (lf 11074117765) (lf 104465954029718) (lf 1153054011731837136) (lf 11074117765)) (node (lf 1253527) (lf 117111747322053) (lf 3449251) (lf 1253527)) (node (lf 7084274890716363292816) (lf 122059885166742) (lf 138548935098396) (lf 7084274890716363292816)) (node (lf 130303739076749) (lf 1876195) (lf 138554572243056) (lf 130303739076749))) (node (node (lf 900803498022609028) (lf 1126004372998013082) (lf 1126034062429536434) (lf 900803498022609028)) (node (lf 981871590655615122) (lf 972891882211819716) (lf 3424565) (lf 981871590655615122)) (node (lf 125905424130211) (lf 68725987057693) (lf 109962706092076) (lf 125905424130211)) (node (lf 62126769446957) (lf 15973761190) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 11879456905) (lf 68723570810925) (lf 2072701) (lf 11879456905)) (node (lf 2080595991) (lf 1712209) (lf 3408225) (lf 2080595991)) (node (lf 11745435815) (lf 139103053717661) (lf 116560715481146) (lf 11745435815)) (node (lf 132504104607913) (lf 9224444023324234498218) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 117108257235091) (lf 12819325087) (lf 140754267521214) (lf 117108257235091)) (node (lf 35736342700049) (lf 186923151433748) (lf 1245208) (lf 35736342700049)) (node (lf 828759099802173576) (lf 1585320401457250336) (lf 1966192) (lf 828759099802173576)) (node (lf 169328817643556) (lf 139104127590573) (lf 169328817643556) (lf 169328817643556)))) (node (node (node (lf 1122313) (lf 12416622745) (lf 1153054011731607728) (lf 1122313)) (node (lf 1261025489527685140) (lf 117111478853765) (lf 3162383) (lf 1261025489527685140)) (node (lf 11208532131) (lf 15101272217) (lf 105564391079976) (lf 11208532131)) (node (lf 1062946280693858444) (lf 1859747) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 16443547861) (lf 95118293082253)) (node (lf 88521223397525) (lf 1794253) (lf 3277119) (lf 88521223397525)) (node (lf 99517413531813) (lf 123709890977949) (lf 131952938975276) (lf 99517413531813)) (node (lf 106114751783085) (lf 827465) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 14027202705) (lf 35738356244527) (lf 1711436585126035516) (lf 14027202705)) (node (lf 12819112095) (lf 123709085556881) (lf 3285391) (lf 12819112095)) (node (lf 1384489) (lf 9298167940976811344028) (lf 138550948364346) (lf 1384489)) (node (lf 8855301943827497320616) (lf 139104396091627) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 99516339658901) (lf 1564847) (lf 137454927200446) (lf 99516339658901)) (node (lf 123705863954589) (lf 8117540287063797563540) (lf 131951596797976) (lf 123705863954589)) (node (lf 129204361732267) (lf 141302345490653) (lf 125357748158536) (lf 129204361732267)) (node (lf 828761849185206420) (lf 8855504637150434525356) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 84122371432581) (lf 101716973658265) (lf 2007251) (lf 84122371432581)) (node (lf 7969714099905612644488) (lf 125908377182341) (lf 3408153) (lf 7969714099905612644488)) (node (lf 15235113123) (lf 14832853203) (lf 123156577386536) (lf 15235113123)) (node (lf 11879702695) (lf 1099008066820260036) (lf 11879702695) (lf 11879702695))) (node (node (lf 148437157003280) (lf 68723570860085) (lf 16980599019) (lf 148437157003280)) (node (lf 121506572230797) (lf 14027432133) (lf 3506497) (lf 121506572230797)) (node (lf 125905424130181) (lf 123709890928845) (lf 1474612) (lf 125905424130181)) (node (lf 132504104607919) (lf 925737) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 14161191059) (lf 106115691405471) (lf 1139548161054703836) (lf 14161191059)) (node (lf 14966579351) (lf 132506252353681) (lf 3416479) (lf 14966579351)) (node (lf 101716705222823) (lf 23488880670) (lf 123158187999296) (lf 101716705222823)) (node (lf 12148170915) (lf 139104127639725) (lf 12148170915) (lf 12148170915))) (node (node (lf 117108525670533) (lf 1441187619047702560) (lf 17248952545) (lf 117108525670533)) (node (lf 106113677893785) (lf 9003002018649834291348) (lf 102265050841116) (lf 106113677893785)) (node (lf 129205167022243) (lf 141302345474209) (lf 125358553464916) (lf 129205167022243)) (node (lf 1098977826827436180) (lf 16175194347) (lf 1098977826827436180) (lf 1098977826827436180))))) (node (node (node (node (lf 10000343173) (lf 104465954128038) (lf 1974385) (lf 10000343173)) (node (lf 18656509975) (lf 1153027620231053472) (lf 3187075) (lf 18656509975)) (node (lf 106113677861009) (lf 122060287918230) (lf 123155772080156) (lf 106113677861009)) (node (lf 97318390292645) (lf 9445746397716005126304) (lf 138553498501216) (lf 97318390292645))) (node (node (lf 92919001391241) (lf 855786745484361882) (lf 1859795) (lf 92919001391241)) (node (lf 102814874558611) (lf 1646791) (lf 3440925) (lf 102814874558611)) (node (lf 55528894341157) (lf 1810525) (lf 102266124582956) (lf 55528894341157)) (node (lf 16040452263) (lf 1099008066820014244) (lf 16040452263) (lf 16040452263))) (node (node (lf 3288473609) (lf 35738221912093) (lf 2056379) (lf 3288473609)) (node (lf 990879889489084556) (lf 15906611405) (lf 3490133) (lf 990879889489084556)) (node (lf 8412526037914533249156) (lf 139103322218653) (lf 105565599039546) (lf 8412526037914533249156)) (node (lf 132504104607917) (lf 15906726059) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 46732801187861) (lf 12953575599) (lf 16846151871) (lf 46732801187861)) (node (lf 35736342732825) (lf 1728659) (lf 92369177608216) (lf 35736342732825)) (node (lf 828759099802173604) (lf 1826975) (lf 1736788) (lf 828759099802173604)) (node (lf 12550824099) (lf 139104396091565) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 11074183301) (lf 104465551376534) (lf 1153054011731837104) (lf 11074183301)) (node (lf 1237139) (lf 125907840344261) (lf 3514795) (lf 1237139)) (node (lf 8265006124671624773784) (lf 15101272277) (lf 94569274638376) (lf 8265006124671624773784)) (node (lf 792728653582860428) (lf 15772459235) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 900812294652502148) (lf 1126002723126591642) (lf 16980549861) (lf 900812294652502148)) (node (lf 981886983952621714) (lf 936859236700815496) (lf 3506485) (lf 981886983952621714)) (node (lf 99517413499043) (lf 68725718556701) (lf 116559775957036) (lf 99517413499043)) (node (lf 35737416572945) (lf 15168225446) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 14026940553) (lf 68723570810909) (lf 208915598770268) (lf 14026940553)) (node (lf 4228112407) (lf 132505178579145) (lf 3440993) (lf 4228112407)) (node (lf 1384615) (lf 139103053652125) (lf 123157785346106) (lf 1384615)) (node (lf 132503030800529) (lf 1941613) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 99516339626131) (lf 1564859) (lf 140754267390142) (lf 99516339626131)) (node (lf 53330676293657) (lf 22817710100) (lf 109961363914776) (lf 53330676293657)) (node (lf 828759099802157192) (lf 1585320401323032608) (lf 2064508) (lf 828759099802157192)) (node (lf 169328817643540) (lf 130307497500845) (lf 169328817643540) (lf 169328817643540)))) (node (node (node (lf 22541666230281) (lf 12953526441) (lf 1153054011597390000) (lf 22541666230281)) (node (lf 1261025489527685128) (lf 125907571875973) (lf 3260687) (lf 1261025489527685128)) (node (lf 11476967587) (lf 14564270233) (lf 1376296) (lf 11476967587)) (node (lf 1433647) (lf 15772442787) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 16443547829) (lf 112710479126669)) (node (lf 121506840682651) (lf 1925325) (lf 3309887) (lf 121506840682651)) (node (lf 95119098552453) (lf 139103053766869) (lf 138550008840236) (lf 95119098552453)) (node (lf 132503030849709) (lf 827433) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 35738356244511) (lf 1153060609606975724) (lf 7674638256168252833928)) (node (lf 10671579287) (lf 132505178579089) (lf 3449251) (lf 10671579287)) (node (lf 3288670245) (lf 9298154428528259072156) (lf 1572928) (lf 3288670245)) (node (lf 8855301943827363070096) (lf 132507057873069) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 99516071190661) (lf 1564831) (lf 17249050865) (lf 99516071190661)) (node (lf 106113677910169) (lf 9003002018649834406036) (lf 92369446043676) (lf 106113677910169)) (node (lf 102815948431523) (lf 123710025212065) (lf 131954818023496) (lf 102815948431523)) (node (lf 1098979476296319140) (lf 9298240007368015970476) (lf 1098979476296319140) (lf 1098979476296319140)))) (node (node (node (lf 92918464454789) (lf 106115288604825) (lf 2007219) (lf 92918464454789)) (node (lf 7969822190145161576596) (lf 1026937276964864197) (lf 3424537) (lf 7969822190145161576596)) (node (lf 8338730055520019054755) (lf 16846135515) (lf 125355600674856) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 1099008066820260004) (lf 12819243183) (lf 12819243183))) (node (node (lf 1302673) (lf 68723570860077) (lf 16980599003) (lf 1302673)) (node (lf 121506840682645) (lf 14832771277) (lf 3522881) (lf 121506840682645)) (node (lf 99517413499013) (lf 139103322218709) (lf 109963242962996) (lf 99517413499013)) (node (lf 106114751766697) (lf 598057) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1220629) (lf 12953575611) (lf 1153060609204256988) (lf 1220629)) (node (lf 14966841503) (lf 1745107) (lf 3441021) (lf 14966841503)) (node (lf 97318121824393) (lf 15101321435) (lf 125357211287616) (lf 97318121824393)) (node (lf 12148170899) (lf 139104396091621) (lf 12148170899) (lf 12148170899))) (node (node (lf 117110136348821) (lf 1441187618913386528) (lf 17248952513) (lf 117110136348821)) (node (lf 123705863938201) (lf 14564352199) (lf 105563585773596) (lf 123705863938201)) (node (lf 1053937981860438178) (lf 141302345441441) (lf 131955623329876) (lf 1053937981860438178)) (node (lf 1098979476296204436) (lf 1974511) (lf 1098979476296204436) (lf 1098979476296204436))))) (node (node (node (node (lf 11074084997) (lf 104465954128022) (lf 7583965233) (lf 11074084997)) (node (lf 10268893331) (lf 9445602264933327044768) (lf 3318163) (lf 10268893331)) (node (lf 123708011454617) (lf 118761350283414) (lf 125354795368476) (lf 123708011454617)) (node (lf 95119232770189) (lf 9445746397715736690848) (lf 131956697071716) (lf 95119232770189))) (node (node (lf 110512261177481) (lf 1126004372998078634) (lf 1859763) (lf 110512261177481)) (node (lf 120407060603027) (lf 1646665) (lf 3391789) (lf 120407060603027)) (node (lf 95119098552483) (lf 68725987057749) (lf 105564659515436) (lf 95119098552483)) (node (lf 35737416605737) (lf 16040648871) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 5436219409) (lf 68723839311917) (lf 16846250171) (lf 5436219409)) (node (lf 990878240020267148) (lf 14832738445) (lf 3539285) (lf 990878240020267148)) (node (lf 11342766243) (lf 139103053717709) (lf 1523770) (lf 11342766243)) (node (lf 132503030833297) (lf 16040943843) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 86321931657363) (lf 12953575583) (lf 16040845503) (lf 86321931657363)) (node (lf 53328528777241) (lf 1744981) (lf 102264782405656) (lf 53328528777241)) (node (lf 792726454291169416) (lf 1843297) (lf 1835104) (lf 792726454291169416)) (node (lf 12550824083) (lf 132507057627309) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 13221666949) (lf 12953526453) (lf 1085498367919390896) (lf 13221666949)) (node (lf 1302679) (lf 112713432342661) (lf 3547567) (lf 1302679)) (node (lf 8265006124671624741008) (lf 14564368585) (lf 98967321215016) (lf 8265006124671624741008)) (node (lf 1062946280693907620) (lf 15369789603) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 1155085) (lf 35738222026805) (lf 16980549845) (lf 1155085)) (node (lf 1286173) (lf 972888033719779464) (lf 3522869) (lf 1286173)) (node (lf 125905692565667) (lf 123709890978005) (lf 123156845821996) (lf 125905692565667)) (node (lf 62126769446953) (lf 15973531814) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 11879587985) (lf 68723570745373) (lf 208915598770236) (lf 11879587985)) (node (lf 6375858207) (lf 114912724066449) (lf 3490145) (lf 6375858207)) (node (lf 1368227) (lf 9298167940976811344076) (lf 125356808634426) (lf 1368227)) (node (lf 132504104607889) (lf 68727060930661) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 117110136283283) (lf 12819325103) (lf 1153058959534047422) (lf 117110136283283)) (node (lf 88521357631641) (lf 186923151433748) (lf 123155503644696) (lf 88521357631641)) (node (lf 1400875) (lf 123710025212121) (lf 116561655005256) (lf 1400875)) (node (lf 169328347742228) (lf 139104127393965) (lf 169328347742228) (lf 169328347742228)))) (node (node (node (lf 40134926082057) (lf 12953526425) (lf 2056437) (lf 40134926082057)) (node (lf 1261025489527668744) (lf 125908377247941) (lf 3277079) (lf 1261025489527668744)) (node (lf 15235063971) (lf 123709622493385) (lf 109962437656616) (lf 15235063971)) (node (lf 4228259887) (lf 1876069) (lf 4228259887) (lf 4228259887))) (node (node (lf 95118293049477) (lf 33539064504365) (lf 16443416757) (lf 95118293049477)) (node (lf 86322065875085) (lf 1925339) (lf 3408193) (lf 86322065875085)) (node (lf 99517145063557) (lf 121510733455517) (lf 102266661453876) (lf 99517145063557)) (node (lf 106114751783081) (lf 6778593321) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 10134659219) (lf 1432179320012783646) (lf 1153060609606975708) (lf 10134659219)) (node (lf 14966579355) (lf 132506252353737) (lf 3375485) (lf 14966579355)) (node (lf 2751766537) (lf 9298167940976408625308) (lf 109964048269376) (lf 2751766537)) (node (lf 1482931) (lf 139104127639781) (lf 1482931) (lf 1482931))) (node (node (lf 117108257235077) (lf 1581121) (lf 17249050849) (lf 117108257235077)) (node (lf 123708011454623) (lf 9002984002601856041108) (lf 94568469331996) (lf 123708011454623)) (node (lf 129205167038635) (lf 141302345474265) (lf 138551887888456) (lf 129205167038635)) (node (lf 1098979476296319124) (lf 9298240007367613317292) (lf 1098979476296319124) (lf 1098979476296319124)))) (node (node (node (lf 110510650499205) (lf 1531963) (lf 2056419) (lf 110510650499205)) (node (lf 7969822190145161576584) (lf 954875284611965060) (lf 3490073) (lf 7969822190145161576584)) (node (lf 1351717) (lf 14832853147) (lf 131952670539816) (lf 1351717)) (node (lf 11745452199) (lf 1062975421309026468) (lf 11745452199) (lf 11745452199))) (node (node (lf 1433745) (lf 35738221977645) (lf 16980598971) (lf 1433745)) (node (lf 121506840682637) (lf 15906513101) (lf 3547567) (lf 121506840682637)) (node (lf 125906229502117) (lf 123709890928797) (lf 125356405981236) (lf 125906229502117)) (node (lf 97318390276241) (lf 16040960235) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 29139004497941) (lf 12953575599) (lf 17249034463) (lf 29139004497941)) (node (lf 8191210140627843104918) (lf 14698586323) (lf 3506557) (lf 8191210140627843104918)) (node (lf 101716168335497) (lf 1843423) (lf 131954281152576) (lf 101716168335497)) (node (lf 1532083) (lf 132507057823949) (lf 1532083) (lf 1532083))) (node (node (lf 117110136283269) (lf 869299194036617376) (lf 17248821441) (lf 117110136283269)) (node (lf 106113677893777) (lf 14564253847) (lf 1277980) (lf 106113677893777)) (node (lf 1053944579064422562) (lf 9445746397716005191888) (lf 138552693194836) (lf 1053944579064422562)) (node (lf 12819308711) (lf 16175194287) (lf 12819308711) (lf 12819308711))))))
set_option maxRecDepth 524288 in
private def p2369359 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa1e2fb804103660a12132c2a5060508de22382b8843b00dc05d85f10459072e03182ea820f081c20e85c30cda00241d040fb81f6041c08241258b860822089c31b06320c0a07ac343057102762df84f4804b02740128113024a144c07a81b988f605761dd855e81eb02740128113024a144c125832502ba09b407a415d804a044c0928601013a144c1258325088a03d607a8544824b11fc083821704c60a0a089c09d004a1674125832509d2139423f826306be11b422284e701eb197c11b409d804a167404e80f509d2098c10a811308da108c102814b02120a0a089c37506c20a1c0e485d881eb0864189835f011605341828429041103be13982750081027623f837706f613a410c814d0139019e1fd82b8804b167419282e7089604141ab84c101ea04942748513004a07340dc80ef02b9009610c81cb04e609d432b804100e2019c01281130005072e10c866682bb08640e681b9008209d4044820b040e05742e180710131049622582e7064a0d5c092826503960d5c28a41cb88fa08740e5828884cb11f427281cb04c60a12092c47d020a03fc07880fb09ca072c020835304ca0ffc1ef834f0b2a0c6423740f589820c942ce824b09b603d409284f081eb11f419283570bb603d428e45db8496049226dc24b0aba049609285b489830c94260855f049619aa260c3250b3a092c260866b09e5130619283570496085c131866b0cce147a229c4c50bb6114a1d2c4db09820ba21cfc3a508320e7a336c5c300e2001c04c466b87a2122c2294669856e0d3a332c025008116d632f81ea86af092c32f85b486a701041ff840c820b0d5c159835281eb087413181050cca052c02080f50505199e0a686658116082a314c0230c51198e1c586548b3b092c03181ed064a018c2ce466183da197e255811108a119761e4817c8cb705dc15c465982ea047232bc27504e601040e680f9004a0264101816a8c3f106430f465587fa0ea2329c393085519462ce81ec8c9f0b7417c464d86561142325c05f0951192603184a88c8f07640fd4645812a10ec13e44a9812e12a40f64643845e07b2320c23b08a118fe128820c85f7018c04b42f385e6106c17d44d5864e0baa250c23b03d9096e12d80a30449127626a849c891f123c25043898842105c1c482bb05e118f60a682048c7704fc0fd4639811a08222dcc5b9098118de04583068c6b03b40494633811608641034631823e07ba0a3c147040918be11882788baf00e40c9449f89a2127a2d1c295074110ee2d1849c846f08dc2da413b8c4e04ec0b4839d07420b0c004829e813f04ec2eb409d8116082404e809f000a170a0fec38b0ba107ce0f9841d03f904360868455058210ea316c2c5078a0ae2082c10503920874143462b8076095c24a84d3096518a609d81688283013c020412f828204bc00145df8716177a14bc2970571189e219813b05360e82312c1090709188e0dc80408c3b188c30e85088c470ec41dd83b90a0e13d4280862187160a9430fc14d0759187630e861f0a0101de03b82f68c3f0ff415283a9075e0e2c0a68507076a13d230ec3bd076613d4283838b07fa05341d5461b883e11aa0e7c4390bc906ee0e781bb008118661f182b8887b022c2f1411189aa1372086c45908ae0f4c1f1843c807b043401e811081df03bc020461780c60bb2261c41d082e00cc30a445d89aa130a22cc459082e117230ac60f0c270104135c0a304d608a2307c1710c1d17fe0b885fe8c230a441cd45cb88f2172a307c269044d18361b0846c8c171614123852e8c1309f4303c4b70913122426082ec8c0b09bc13880408c0711dc300c35f08d9170e0f085c28bff028c02045fd824e058a0d0c0a90571034e114822d01a606820d8c1b1008117ee0fb81f500da164a21dc43b087b10f415c45cd8a0a142c27b84770b9917e611f822f0a4917de132826784ce0102089c16b022605b22fac49305d917ce11f82430a6917c60f381e5000506860d080408bdf173c13e45ed87160e6a2f5c13f07d60e72251c4db094517a621881f48bcf0ffc02045e587fa11aa2f1c2a5060d173621c85cc8bc310cc2efc29107411776131846a8bb7134426f419d833a034c02045d9836e01022ebc12b0005175609481f48ba7076c0fa449987ca1152243c4870931173621785cc8ba30a941d642ef86520bba253c4db094d01a60ee806903ed173e2cb84b680d701ac00145c187ae1702055c0d70155173622a845707b60cd22e5c43908a9133e26884ce89b30da426c84db099501be037800285c30b8400145c987160eaa2e3c1310286000a2e2c06f00fe000a2e1c1e3000517061f482b88b7f0d0c19982b88b7b123c25745bb85ba0c0a254c4a90b73136c24d448b89ba122c26182e8892712342564485874212141ce4491865a1142242c2c3053d006601d8493090a124400c45b78066064a2dac12103d516ce07f8040821303dc08480408b63166426e448d891a13122d7c32f0b5b0cec15c45ab81da09ec22884b70b53136c26c45a785b60e12096c13d025a000a2d2c48909820baa2d1c4d5097112f624784bc866b0cd42d0c3470571167e0f7859d895a123426282ea8b37136c2604599891612aa2cbc4db095116562208443057103ce08080f30081040e08182848b2704a409b80028b2305340b5458f869a0ae22c6c29105e1) (ReplayFast.packedGroup 6 0x9f2278c58708f61602277c4090a090ba619382e8873b0e2c1ce42ed80ba0bb2017c02f0a2913a61318600850b0c441c141bb85c610aa0c2c285030a06ea273c263041e0a0a272c35f0709135e1af85a701de11c2017c56d0aca00bc26b44e385a20e1226bc3bb09ad0fae1f283ea89b70b5c1c244d78872115c20c842d076a0ef42c3857307fa03ea269c53307ba14c2268c43108ad00be0178546897f075c10781f4895700540758096805f00bc27544a7819200e415c440980da062e03c8002805f102425584bf005e11e42aa418383ae083c0fb402f8872018402e80ed07760ed421884d3005e069c268402f886209f425b84a70c3a032422d84c5005e0f3408f81830315134e218823109a313140c5c43108b6062c23a8532831704fc0c580c90a0d13160eb81fa8957102425584bf877612c623b84750b0512ae21c843105da131c25e848f076a0eec24a80ed012e056413e823108b611d429983eb87d6161a204c409095612c423a83bb0a8112c62fa8642895f05641d144ab8776125623c84750abd10461f5842d08b51026031853a87b7016404043d5851a0e6a1d3c5cf03d50e8e321822f0bdd0e26267836880af015c00142ef80c20bba1bdc3e508b10dce30c853286e30fbc1b0c3db05710d5603181ec863b000c0eec1dd00da07da18cc0c9018a01b405642c7884a0c0a143c1a70c5d09fe13f84f7046213ea13fc233048a1492133c401075109862c083b50a35097e019818c836306fc0d840bd83ce02f415c425b88920c8a12cc4330b1908de16282c305f108ae0ef826d088a089a112c01d00a9088628e83cf0a3d08760f2822c838b105c21082f68387077c30a41b586760e220d9c1df0c1d02ee13680ba833b10cc2ef40b583461972032c0b5049a0cb403240b5816a13fa07dc2a5075100ee1bd803a8177111423940b58aaa07a41738025016a03ec0ce80bb0365067612f82610bee00cc06280c900b202040568001001a0adc0ce41b381f602d42aa8263050a09fc23e8215036a08ec0d980630ca20c9c28d81bd8776160a0d9c4ef036613ca0dac54d0aa206ce19381c481f702d42aa802505ce07a412c80fa833b05fc0c64163803a058a05ac0b50aa9063e1da83bb0b0d0626193859e830f013c0ce40fd883e0eaa07dc1df01be03ec0c78039030e0ae4054822481f7062407e80fa832312b426884c50c2d063e06480c5001a029404040fd807203f207dc0fb019203140c680a9014a0f1404082b9000a0afc02a4189831e175c0c9817502ee00dc00182b90be202942248228830b0d841c2840908e105ce0e381b50081044600185f1020b05d411340fd806e06242f8822b044e02a411b40fb818a17fc0c640f7888e089a044c2d9070100960128529064a02242aa80fd01f6112c17381050366070c08880f7008105be04782068223112c173810501f6070c14341078936024a081c31d063211b207dc32501f603f6260849500ca13ea07dc26308960b9c08281df06360d5416282c7032205c408480bb88fe0a1205ac21704c609fa044c0b5011202ec0d981c304ce0d0c23f80410b2a183205dc26308fe040a044c0b50b7e02241a180fb0176157a044c08901de071c0df855f0776144a05dc47b01750226044855f01f70ec42ae83b90776155c310851281bf077c05ec44702ee089a044c0bd016a16fc1ea8325043a02242a28111095502ee2ca83fb08d502262df83d5043a151411d84a103d6018c08f84e90326063c07e8033017605cc1e480410112037c1b98371082102f605a80fb0abe09442df80bd07b203fe1d8855c81f709442df83d5017b0c9410e85450476190426b84e109c612fc25884af044207ac0b7811f031d02d62aa80bd016a070c0d981bd064a01042fb80fb01e2071408380890416081c21184290b8600dc03880c101ae11cc1d3830a81f706cc0e1844b05ce01042fb81df0c2a096c18d841f082e18b40c2834f05820e8c05fc3b10ad102d605e855508960b9c19280b504c6071413f80fb017e03fc0788041020e052c10284230b8604d40c9818d0c5a068c18c8472838b085410b8107820e018c330823b0a8d041e1dd84e4817b155419280bd09b607140de81b30386154428f80410bee08ec07884d30cc216d410b808900ba048c04c85870716041a26dc555017a098c22582e7064a136c07d80ff01e20104269847d07fe11ac2ca82bd058a104226dc28504fe085c23e84d38aa213cc189c23b028b018c330412f80c6167a05ec44b05ce09640ef831b069e0b1c16282c1064a02d40e281bd0366070c28f80410c2a03c4051825b083e105c060818500ba0e8c2cf81230b0d02d622582e704b2077c18d834f058a0c940f485d7023e02f413f8215016a01742cf40b5817a0d3c16382c50322175c08a82bd016a04bc0a28193000e0c4a260c24d047613ea032c0650cc10a1e12e847f09820a1a10ec5bf02ee111c10e8190817b03fc05e80b4825f03040c980a5025d130623f84450c19125632084e1097e12bc30e8065094111be152830886f7134c24a4357879a064a1a9c3fd0c36195205ac10506a602d4078804102e208ae115842304490d4e082835306ae0dd6162834e822304443204357820a0d4c1a782c7018217fc0c84353863e0c6c06080370be10c6e18e831f04510c4e02a82c700660d52144c3fd0825)) (q (ReplayFast.packedGroup 6 0x10cc1c582dd04b201ec19283a703d7114427084bd0b7a17fc0aac15503d501ee16e80ed08660ef42bb862f00f610ac0dd8445088215241ec805d052e0be21ecc4af095101ee219850103c2078c001829b00f60be21d3c3bd0aed0966121822f0aa606be22281df0855069e1cb838b033a183408f825906260e9c0d781a707c109661c5860d048608bc2f9855307da0f6416e861704b10c4e1c5819d0c1a047c1e68312859b145416683e30cfb0ef41da85728cf70ef42ab43e3868e11d43084347877a0eec2ba42cd8cf60a9416e830f06060d8c1a3851d0762099c28f82b908ea0ff41f182cd081519ee18782dd054a178c2dd8363068e063c0e783fd075f080c1d74347854a0b7412c83470cf3099c15c428b85160ae22f3c0ef08da11ac1b285e6876f14842bb83b70b1119de2b0855900c60c9c328461783be09b418d44938af2124c30b85788be317c4041849b00ba024a33ac1bf038519ce0d585fe8bdf10142f7467188820ae22f8c5970b5217c22f7c5ef0a42051428c45ef81da17bc320c1450ac917be2c5857f035e17ba14cc3ed05310a3e011828f0cbd0d8619c836083cb11140f28652815b0304064831f01590b3e2f985610496149a00fc01f051e0b3c158429985320e7a31ac6410a16090c27e431b86360ae230fc0df05710d560c883548013018c31a4005826a059c004800505e504ee152861e813f0bc400782f480570e2c04f813b005517be2f7835484b30c3c12c425b86660b8c12d449389260d52246c12300c60edc0f785770ae212b424684d48a6b161c1db857487c3134c29a83e10b150e9e1d3827c866f15fc19b850a8c7710d431d466f81c200ba325c0e70c9519b60eb821303ed17de09a85f68cd7063c28f417582ea08aa334c519076a15ea1f8c3b50b1105260a483f08ccf0ec428f46598776162a324c33f07010a4e149807b05ed188e22a82c508ad16c615a866888270d14311440d88260afc206415f81520ae422385b082570e3c095815f023908760bd821c8c530f4c22c45f7806e064a2d8c4e7044e05ec001421d888e08721e2c449015208a207bc3c501ed125e22a8615067216c21fbc03b092e02121d4c3a9083e177210bc217040d0fc60f28393024e196212dc0a904b50a1e2128286839301840e440578832015a0eac3f1056a0fda0e9c1d3007e0752013c215004d015e212805680df10dc037417f800205fa09dc629027510f618a843c82c706fc0b143d587160f521b9c37106e5134e1f584d284cf0e4413345d18192030c01b83dd814a000a0e4c32d07b906de09b81f882d305dc1164029809a00a20a2c327048605120b1c13502c5009e0a682a5004e0eb40e481b702d1009e0a685d1084e05340134169884e17dc0b7804080571924015816884d3077c0a582690409015e17882f5001e015a330c39302920eaa063c0a5018d036610480d904090d261998322866f0d2419b82b882d70594003816a828f07840a345d5829a0822013c20502d6009c2fb41db83b61752229c0b508e50bae030832d08a60baa21fc43f0c7d197e15282ae80df01bc17a465d86ba110c2364657864e1142272c22f09c919260b2804b02d1190e19584d88c83093412085608c73078c31c463f83b208a231bc2a5075d06ee22181ba8ba710d409885d28c5f0cac126805f0cc118b625b859703d9122e152848a8c4710e422b461b84f6020c31f41cf88ea073a30ac34d07c6116a1fcc3f9072203ea2d9c3f907220eaa078c0f10b651846216810c8c1f0d7c23d84688c1b10cc30845ff81da09f22f8c1ed0be211422fac0ed064e0da22f8c05d064a0bd226cc4d908a117a613d843b01290636002800d02d105fe09a8037032606341e2817e8bbf109431b45d983c2053c10645cf826617a22dcc2dd05e116d619c82b88b630f4c15c43dd81ca0bac2dc8092821b0f7422a810d083e0e6a2d5c38b07591636076864889cb09ec2e78354833f067c272411189ce0442082c1e50209139e0f380a50451139608c817c89b70734311448b86be16ea1e7c49d09990c761e781230627113c2d881ea86130c7427b42e9811a0b942f1423d88fe13920e8c3270b5506162a3802f03a2159427583bb0ad60ef41da823d05d215a4298826308fa0612174c53b05b70c9c189423d877a0ed416d85690b1a08f216dc5390bb50a1e20d839a847b16d429841d18aca074427383bb08fa15aa0e8c02f05d20c240e883b5077608f424541d1877a0eec2b58327050e0f342ec853107160ff41d5840b081a0b6c0cd81d0850f0ed41de83bb047a113c27084bd0bb20a1c2ab84db0ab50a1e1de85df050e09442f844db86be136a2f8c38b07fa1954238835f054a15c22efc5b50a5d17662da8260861300bc1da83bb047a122c01783b507760ef42ec83088bb70c9c245c48b08a1176619384f10b1b11ec298c57109af0a9433143098896120c2c385750bae05441af8311054a0e0418482d90b190ba61da83bb047a0ba422783cd05da176c2b442ed8b0e10d42ec42e9876a0eec26e845d05da161c1fe82e904c211ec26b42ed85da14c211ec235047a15742af85270bb710d41f085d9827e0e722ebc1fd0ae916fe1fd844108d116d61fe84d6850b0d7c142459f8726053c1d5459d886a04fc0fa458d811e010229cc235047614e2298c435027e1312283c1ad01d6) (q (ReplayFast.packedGroup 6 0x77c22d822901be0fbc0d0402980520b7400b8157032306440da41bd84da077c10641b58b0e0ecc2ba419187720ec42b94157871610cc12c8627087204862e1842a805303b412082dd061e0a94014830304ce01741b1810905160bca084c2e7066a0cda014c2dd061e0a942f1830304ce020c1ac836301261274266836b05960a2c155402583da12b42cc849f0972186c0494023886600aa004c063002e020c04680090006126c01185970c62059a00cc2e50855005e28a8019002e00a40c8810904c609dc012847f0cba0d7c3008471088a11042d6857b0a960ff411d831d0af9042600c82630122006400b810908fe0d7c2388601088a055a084c47f0cba0d7c300847108820ae423f8121080604220c8c01904c60b3422184410052005c00c8277032200942d6847f06be11c41fe82d88323006400b82cd0886110420b819082af100c0ab419188fe0d7c23882b9080603c4312415f861a0a5c2dc415782120612040c035019100a600b8019005211fc040826306be180421081a7076d048618681b4810311fc21c84e8805311fc04080630052105c21c84450882110c2a982b904c60d7c2388403021203c411e83250686194411c850a81e30afc15d85ec810300a420b842108721104221857f05720a5c186833b05e100a623f84e8802f005c0318029010203c4282832d049a1942078c62f0c390206040867d0532020600c80810b0a098c23c843905ad0206014801700c6187407382ef098e16f424782fb02ae07ba014c017003200a42258081024212341538581088a03c2090c2990103006400b802900c60204153844501e215340c884a081e30b6c1de85488103006400b8029010203c4222841700c6062416d81210b2a14941f683d48103006404080f1821a06f2040c019002e00a413b802500c60b9c04881e903120c9c26a82db023e131c22e848f09ba11341e6854702ae0e7c12e84e705f60a5414680e10102030c12e839d083a057a014c0290cfa0a64014c01705ce006404880f1082e10e4222844108860ae401483a681e300641328479085a172c22b862307ae16d200bc01901220b3420b8439088a110422180170af215fc15c862f0a060ef4334856f005307f41ea815106ea03c40c240178052005c189861d0c5e0982189c2cd08720fc400bc2cd0882110c14b8029088a10e400b844509820c4c18b40178b0a154c28582390c96004c00b8577061e197a014c029053219f2014c2cd012200a418bc44108860a5c20b841f068e0e6c1ef82b885b30eec2be4007854a0e2c17182e500060ae414a83d5057e0e8400382ac85af10b42ee820388da188c10142cd877600640aa856a854f05541a34299803204340c7426582aa1962101c40106c60ae20aac47d07fa1772086c47d054a0ff41d44019821a144c0aa8519040600620dcc3fd0c1d006608681550a32018c00c85130122148421c84770c0209441368511045e194427283250cdd055600c810d06be0c340dc851f08f605520dcc10d00320d7c18685bb054a05761dc8516803f0ae4020801f0005043600c810d0cf609942ac815d0ac200941af82a506220c0c21081b906fe11b416c80ee82bb0d7c21c847708d20ff40ae426586be0c342dd82a50cf505561fe860f08e2110422180ef05720b4c19d837e825f11dc097410d82aa0434101c24306a9069e1888264821b00641dd8123021a0d7c0d383b70a6a10e40f5c3fd08d1069e09183470c220e9a086c0190776048c1af8311021a069c2c582a508de0ff41d78352834f00641af843908d20ff40c7410d8246043426b858a821b0c441af8439085a180408682a70bae080c237415580320eec0d38155053219f4254835f08f607aa14cc3bd0ae90556121829908f60b5c1af831106fe0e1c19280e108a2138425e85bd02aa09f214cc2990af9069e1dd801902460b340d383a6859b048c0d3857f05330c5c24541a788720d7c23481a7025f10bc09741eb85ba0c341c583fd060a11c410183aa834f0ff42be412f88720cf422b412388ee11ec2c54019803201ee28d83b50b020ef41dd85310b05006603d80190ab2144c031812f0ac219dc0c486350476092c08f81230a8a149c2ae844502ea077c13684e70452037c00180a905320ae2097c2cd07761254308855e803301ec076812f0a32018c0a28521034e14740f58511045e13941d182550b1a065c02283b3003107ae13681cf0ccd069e0a2852106aa10e4120823f045e13d428683d90a2104be03d812f034e19041f841a7825e01ec0f585ef034d07ae12181eb054a198c32c412f80f604bc25784110cd112be11783b50a9e09b40e7818e825f04bc1dd81a78822069c254c3bd0add104607680630b1a18b40e5c15904f9069e26b857c825f10e40768241047e08bc0d38411064a12a409781cb098e123c0ab82fa8953140c29682f90a95104620883bd0a550f6620882f984da0d3419c861e834f10b41cb8439034e0c9417c812f023e0eec269839c85f3140c152834d067219e20d3c42d072e116c1dd84d280f7145403d81a7059b0ed42ae41a780f60b3413081a705270ef42b141eb84860e9a0d3c1a703d6106415282918caa063a0f5c0ed07e207ac19282dd061e178c2f882f4834f090c1f8407b859a159c03d855480530b742198291061e0a9415782ab052600a203dc0ed034e) (ReplayFast.packedGroup 6 0x920b4c1df04d500c6057803080bf10e402f416784921932056c42d0159058e07280610125030611180c082bf03ec2bb415783b205460ba815082ab05d42e841518812191c09e8003014a053c06380c3007200cc0698099889202620a7c333068602620a4c343019105162d4814480d710641c9806a828b0924248413b801a000a097c0df013904b62c9812d0a19049e1088520824b0f1415c40ad869a02b208fc40909fd04660ba840881ff075c07f410d83ae08440fb40ff842217ea07ec199081d03e60eb82110b9d02b61f4845a815303a4122827a813703a4124827a81330ae422381e7014a05a415c408f827a07ea03bc431071617aa013c03701920304008831f004d01c62c981f4806308cc018406b8b26000c03a81f880cb05cc0c94057841a0464113403180a614da010c24109ed007e07482490c85006e121856c802f08bc29d400787260082002c08f011601dc28a800704c6001404582170846001400b8006800b001c00283bd077613b408684f2802f098c0458155042e10a421e8346800f001c04783150525003e1a6861e800f001c047835f01160c14237842103720d1a003c007011e19f415285df0521001e0478007003e19ea003c007011e003c00f801b05ce0ef400b401f81160a9421e82e903fa11bc13382e302a2053c1b2801e80370f8c21e82e903fa0b8c0a785c100060a54143400f811e022c0188057001e18d4167826d0222070c038801b01f2026a02bc22f047e09041218397085a0eec1f0845508b611d4284853305f21542003c08f00ae001c20d843d0951001e25482a5087a07f4133814f000d015e04782dd00ca10cc1c5808b060a170c215844108be119402b85d900d501962198064811f00142754077843200260a680090249019614d807680c70a9414682ae80af10cc17b82f502060a5a014c44509cd009e160834e804b13d41b0850c8047136c2c84021829e0eb200bc5710ade176c2bb4009804208640a6820b041205ac0c681870131001601180050052005c0a6800906be009402b83fd004d015e004835f004a172403281908053015c2198017036a00a41fe819080af005c004835f061a06d416e830500ae10041fe819105ba018c09040578012005c0a6830d0756167c1c885af00ad019607e860e80c7110c2d6815e804f0d542be83b90add009618882a5058e0eb2002c009002e009c018800f04da0012007c1e9001e14e41218544801f018c2b040058c6a0b3c002800f06be07a42398401080603cc01285390486019433a8544804b0b3c31a8561045e154c0ef8111038608a401b801d037e02a40128054800b0d7c18682dd029a0c14046808f000a11cc13980ef040203cc0df81630c92000c02685fc800b0cfc201804101e606fc3248005009a000c0938166804f002400b809103d200c423b835f025e1804234826d08020ff4029827304da11dc01380ee80a702b4120822f09f5009e1a2841301e61164216838505a6014c02483f3019203140bf83da804b0b4c15c40238046005a004c0170012008e048814d04c60854102841d0846078c0aa802700560642004c023002e0024249855b00620904121823f045e14142c2852f0a9a09b4012400980120d54011856480130024018c1e9083e105c2108439088a096408f40098046005c0f48009029a003c018826d01fe047e2b085390a8903fe0a28063845e154a018c023001e018c31a801703d200c42b08189064e135429c824b023e11742a2852709ba070c22681bf00660d5a018c145045e17cc2a981c3022206fc09a801d02cd003e2ac82430afd0026011800f04da03fc00b814d0012055c018400981de005c0a6813b054a07f431b8267075a0ff42308467084a0e4c311845506160fcc0df800881ff1564117854a801f073c00b8023029200c400b814d054a0eb4213820d011e0e4c31b840304ce07f40078041001206fc0be822b0bf202b62a2823909f900c6018855f0772155a018c22f0322005c0a6838b085a16ac2a381bd060206ba007c017029a07f4152863704ce0eb4201842707260834046808f0006010400e8031001206fc027805302fa0ab4115800f0159002600480ff0abd05262ac8241047e08bc281852d0a9600960ef822b0292139c11480030152070c09a865b037e0fbc2db4023804600920d0c4e70005008e00b8091029a098c0da82150c720814011842302aa06420b5c14d02d6170a012c555004a0ff4014c017029a06d41d5838b0ad20ecc2b14025802e06d401284330321009600b81b5005200940d08582804b005c0da824301da064400b814d05ba0e2c2d581210756108c220844308c6009414b820d00ba0bfc0e241b5829a0b7418782e9054a0c0c1d6826706c60e4c001828f0571055e1fe85b302ad00a6014855482430e2c3138120805300a400b83fd029a16cc31b83ab083e0e2c0ab8589076615da0abc4750bce11a40e68363081a0ae202fc47508ad00a6014801700be16142c1814d02ae06861dc857082af0b7418782a50bc60c0c1d6826706c60e4c2d0805680bf03b40ab805f0321042601d84c906b5017e00b814d05ba0c3c15285e3075a099c213839300ae009402f810882af005c0a6838b0866189c1d585c3080200940dd805d00be0a5c084864e8053090411f822f005216142e6852f0a9a10e4217834b04da)))) (q (q (ReplayFast.packedGroup 6 0x10c402c803d08ea142428f8245012d00a600a8123005208c40eb8251086201640508077877601da050c43908620164075851f012f14cc1da83eb05d900a62a3812304a210e40eb843100b200a404b802f88620eec1d8802f0a3a171c1ce409784a210e40eb8431012b01641e280eb027901ee1d9815e807b080c235403b8862104a00ac123012a14ec12884390c06005401d80ed0acd00ee12881d70872180c1dd80a1029200ec03d84f500c20ca41b684070c1100ee1dd803b069a0ce41dc82b9007a145a03bc50d076201dc28e403d854a099a01dc3bb086210e422d802f8762147405683d7071606ec15c40158862094421c801501da02aa00ac25104a6095405084390c06087c00a82e704ee024408b803d007600ba03dc4cb0b3601ea01dc325014210c421c82e70156040c23a85090a3e01840978097007602c426480cb06b6058c1e783688207180c311810306a1045e0eb843101d6049c09e82b706720d8c17181bb005e116c19180b3014e07ec1cc811707e6009c001413d824e041615c851f0cd60d1c1c6840101f503ae23a861500be11ac08180668157180c25881050b0502860eb843100b101ee30e81d705de01ea04ac0950126151c04a80eb03b209440a2843100b20284076814881430054055814504a210c40ec8059087e02840a4815500c204f20aac3bb03b213d41e283b90762145c28e82a5015a19e20a4c3bb0a35051600a825103b20eec0bf8520827b04f4252845d05dd048e00a856c81d7005412880ab0c0211dc2b6409584a2005407580ab0246162c2a085510862076402c851f087e02842c180ed012a14240308097027902560ec82270052049c09281d902f6000c04a866a827b0ca40584097894a128c24e84b70396025a093c0ad0cd5048e2a38251002a048c0e785428247077c00a80ab04a2048c12881df002a04f4290812704d205cc0a3816f0082023400184db0b2600740b6413d877a0ed42bb84d70b11048e23a843108d6115c31183fb06350416236846b0c460d8c03340eb8156048c30040ab887211142a9409f85aa071c04f4015800a005429d409387760ec41dc850f0a7e188429e4015802a0944049401581d60944055801481d715ac128847b06be0ff423840e385a20d0c238838507fe03ca05dc0f30686169a055c23503ae176c03d4043808615ac049c3bb0a2a075c0bf4015802a151a047c5a9089d020619080aa809705e40bd82b901e601041a18080802b111400a402780f2023a00ac015049218740138251009602160ec822702ee041411480a309ce0f141938367089609dc0c5863b022204f415c81f300ca120c23683590bea132c2d4818f089a0844110406587ce0192025c0c70029001e0f881af0602001a013c44504a2005412484ff03b2091c12484e7004e14bc08284ef000618ec09e81f304220982013c4e703b2089c123844b0122009c082817702e2070c01981d901e60f14080402783b20f14113822904ee009c042835f034602ea013c60b06be11cc0d180f2802b094400a809301d6038c10f862b032a038407280ed05ce09dc04884ff03b21114113822908960f142738085020a070c019814509de000c064813d06ea009c02585b6828b11140ec83c509ce04141138177038600cc08040f581ea0322080c003057201e40a44085814607642978085080a0d7c2398041008a0f2405a820505720004108834305a600d40e980cd87020154188802c812711140494095886a01e40a181fa8127005407680e501c213fc12880930acd01ee0bf807a8127076411480a3078a089c0c082e706be1804239847b03460f2405a8001022a046c15c804106860b4c1c0831100bb064421a8484808b0f240cf4015802a094402e819704fa12dc2d4844f0cae0f44022405d802a017413e84b70b52113c32b83d104a2011202ec015043e09440d581a900ba137c267862b019e17d4022c44500890176228844504a20c9c022c567008615aa00ac21f002a01140cb827d028a12da022c1c9019a0cb4022827d074a12da022c32d00c2095c25983a50936025c022803a802b094400a819704fa12dc2d4865708a20c94049805d0c11024e0c48154802b005408080cd012a024a097c4ab0876141a080c015043e095c259803b0c12011404b80958912126a00ac05d04a2005406680cf0312025413e84b70b52195c228832502a9025602e8189031a114426c84e1091e02540ac850d0a3604bc080418d80ba0c94193815582020eec1da8154831307640bf415583b2021431d84f10b021114300410183b213d40c6851b02020552042c52f0a661114021c47b0c01005610f862b043e010c0c4818d002a06b43228257010a121c25a418d89ea143422281c283130764128817e82ab13d428683c501be129a069c2350a8d031e123852880730764036803880cb00dc09e8064813305d405180a5000606c42fb403982aa031c08080d3007202620c3c62908b20f941b983c509ed01be212839300dd030601980c104bd06161ef839a813f0f9c20a406f813e01ba03ac075028607e2065c0cb07ed05fe108863c827708442ea4059842205cc0fa81f703b6023409d400d83b210fc218821103ea07dc0ed800d00b2000a0b9c211040d014e02984f880d7086c035412188660482018c2770061015e0f0805682d7054c0c24025858a) (q (ReplayFast.packedGroup 6 0xcac0768167003e137c06784cf06da011c084400f896e16a40b3400d83ae08440db400b83ae083c1024007852e0612000c01304ee002c00380010062014a000c0130016001c13f8001087210c400a80130052004c13f81810aa20eec00740078016004c00380170a8d001e00080130862002c00383bb001a004407c8514802302bc2868211021a076c03c8308801f149407c8510801b08c42a34007800210c421c80068017003400084390026002c00c800f00360014049400f8366077c136822908ea11b419080d70102010404f80bc8017003413681df000210e400583bb001e0014008850e801f004c006800b001e0014291400f847e024a005c01303be09b41e2800d000210e41148021003a003c216800b01be163c04c818f012d002e1e280af001611d40c3846b069a019a007c1df04da0f14075845b001e002a010c181039e002a006c013000210e4136800d004201dc00980010872077c136803d004309b40ef843109ce0164017843103be09b404a401b8a8209042844019803200842914019848a08fc27c4007800e15aa005c541047e14ca003c05f08ea125a000c56d000211140034001800215b4009824909fd0006000856d000f034c00940018026006c29d8007083a10d4000826d02d2002c06f8019004a1484088812500ca1962012c43500160064130826d0109002e00c800b07e2148200cc26d09ce08442c98147031607ca005c0c700250006003841d000205d401c81b304da037c1e280f309860402000c019000e10d413b809104da0d7c20e803b01e6089c1e28229001611b40bd80a3000211ec15c804103a607541a1803505a60e0402a82c9055200b200cc01902660464012826f04e2010407981bf0181009600380190232107431f8227078a028c0b88177008203cc01980f48033001c108826d028e0d7c005c41d08a6089a003c53b00320764003802702ea09b40d0400783b20b9c13b8091000e1314136822b02d2139c1e28115000602d4005846b0906009406485b1069e0dd40be82bd01f9009605a810f007e0144027817d01ee103a003c26d00da01e400181d9044e045408d81f5000e015a00cc1d900320544021803706860ccc012404383b209b41158169078a012c05a835f08e500de03c81d900da000c13b809104da0d7c01d80f304b61804113822908f605ec05180b703a60ae402082d30199009603c806d0172000c10e82b880330764173802508f6055c00c834306660ddc1bc82b9006e07ec0fb8139026e058415182b1032100de03c806d017208740014019804a0b9c0ec835f006e00ec07980190c2500ee1378227034611ca01bc35f04b611ec0ec803b04de118430280f3006e0ae402181fb018604dc09483dc808701e4036829f000604a40bd839507960e840ea403783b20b4c01a80c9018a01e40368223000604a40ed8037071e04ac08e815b00a900ee1af825b044e08a423981a3008a028c1e480b501e6010415c800105a600d40f2838105fa16ac01bc1d505420b22012c025066607641a182b906be11a41e383c9085608b417280b90b2607ea012c0250c0209bc1af846904b60b9c0798605070a0a141698049057203241e3807900da164c02e402586be010a00ec37106e60f4c299401588ea1262008c17509ce089c1e28229000605c40bb82b9014600dc02081bf0bee0afc16182250166007409a8010802701340098431086a00542c480250762162a012c0130862005421a858908320ff403d40158162004c012843506be00540c840258162004c20b81b8802b106c0d340138026018407280150c0e09ea00cc3110111004e002853b0c3a00ec009843903ae009403183bb076203fc28e802f07160062031c47503ae03c40a9818f027a0e2c0dd402583ae004c21c84d108aa188c19c82b9078210ac172806307760094108807080c7134419c84550c460ae41e980f102a604f2012c3250872146c15c802501da0efc339846909760d641c4403b802611dc01d84fe8027004c026c0050a7500e6052814f0071010e222846908da0ffc30280f30085004e009856c8087028419985a6802702b42b384ff05ce0244026847b011e0eec00980a70085004e00a835f08f60b9c0488421088a038c2ca816b01c20df418280830bd2004c1a38063031d023e0eb801501e2023c28a821103ba04b40fa404d802a0b9c04880bb013a01341dd80a782a609b4139827501de03cc0b5810306660412026c26d04e609d4078808f01de03cc02681030b2901361af846904da09cc13a81d701de03cc081811705720b8c19980cb0376194c1428385014e0e2c0018049009a04b414e80790021045e0eb83c9078e10ac172812d03ea07ec0ff811d0315040e159810281e303fc28f409d86be0b9c048860108e2111404e80e302d6100c07940e38686165204ec60108820d7c238865d03ae038c079817f0572027428f8385076203c428e40e383ae069410282110a2902ee071827306be03bc07980bb0b4e0ccc33880a081c719741af847101c6019a081c343006a0c62065c2e3069102c62b380ad802a0742047c1ab07a209e404784b6815706ac2b540a188d20fec15c834309c5026623a837a802b001400a40978a66147c1b88098802b14ec0eb8014805308cc27f401584a20054091843100b200a401e807789fe091403b403d8872) (ReplayFast.packedGroup 5 0x41c58433000e165400a4001817e15ac026800108fa002a000c5550ad20ec4004801f000215a42b5800d00260ecc2bb800f09d9004e039856b08ea10e400f800101d200bc1fe85e508d209441ac80dd0042136c25d8289099e0b2c1b5400d809a01cc10d81d7004618cc01982750cc900262b483b1009a01cc2b5800d00e60134004856a801b00f42b283fd0cc21714018400987fa004a000c0730ad202fc2b5855500120134000801700da0ff40184001800201b4006801d0252000c046805480030ecc0004031886e0b7418780fb00620bda017c0730ad2012c0264027807619b200fc027003e002c0264027807e15a401c802701220ec42b58029005d009e01c8027009a10dc036805c807f13ac0388039801200de00b8554801300240394033829601ba017c03300b20b7401b802f00820ae4221803900ae00fc021805280e714541da856880e3022c02c400b84c6002a037c273040901960eb804c804309140548279004202aa02fc03308d1012621a838b0091015e06d805680b30b7401b80330609014e057810a807701cc27f402b801200aa011c211004500b621b802c806b0e2c02f400d80fe003200cc435003100b62e28236802f00f42b2400b841e075c0058017040d001e21982b5000d004e009806501f500961c781310bc1008601a802d0066009421c802100a500d601280590872008415c80350076014e0218052804b016403780350c3201bc012802108b101be21c802103d501b603e84fe80b70b740904027804e13fa028c38b087201440c1804900b6171a000c4ed000215ba025c3b10ad6012c294406b8b3a14a2033c18107e90196213806a809f0f7c0274063827e14a202fc1430b45011e12782ea8057011c0a6802a80bb0b7401b82f480b300a4020401b8872006a00bc0170501006e216801a80af035419140098432022c004405583ae04ea00ec4370039003621b800c80a703bc236402383ae053406c802280a310c425f404f87360aec205404b826608440a681c102c901260eb842a808f053431c403d800213aa018c30f083201bc15283f902260a2a017c031005e00f2022c38b0c19010e01f80510079010601985be800f0acc0034013862a004a01fc3830acd00f61bf856680770cc42b34039865e159a01bc30d0acd00d61ae856680670d7c2b3403185a2159a017c33b0acd00b61a08566805311ec2b34027867e159a012c36f0acd00862408566803f11fc2b3401d83ae08440fc401b871610aa009c2a50025006610981d700e9005e141819b01a2050200ac2dd0855004619685a4801f0044007809a80270b9404383068023092400785ff032e))) (q (ReplayFast.packedGroup 3 0x1652003c3fd0052017a001c0150005001601b8001800a001c000800f0026006a000c007087200ec01780010059001e026800903ae001c00f80250055006e15c82df00ca006a000c43905ba0002016c50f077a14f2015c56b068e0572012c2110055007e004802f003e0094018803505c2000401683c300cd00060248000804b0094000403b80b6000201cc051000100d60318000806701ac000402b80560002018c0350001006e00d8000805f01140004023809e000200cc019000100861c58000803f0674000401d8b8e000200ac5d30001004e1eb8000801f0fa4000400d886a0002005c42d000100262198000800f) (q (ReplayFast.packedGroup 2 0xda001c04d000a0064109800304260034034400780d200740fa40058ada0134004800503ae00041078033001e001c2b5856507a2011c275400f83ae083c1318207010600042b284eb00c2039c0088106801301340068027009a000400b855503ae00341078015023e07da003c007082e00841fe80290046) (ReplayFast.packedGroup 0 0x6002c02681d70002084c0034001809a000c000800b0072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2369359 : (runProg 5 (evenMask 217) (s2369359,get4 s2369359 0) p2369359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h33 h44 h58 h64 h94 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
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
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u91 := (R u33 (R Z4036 u27 27) 33)
  have u107 := (R (R u33 Z4087 33) u43 43)
  have u115 := (R (R u33 Z4093 33) u51 51)
  have u127 := (R (R u33 Z4101 33) u63 63)
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u91 Z1373 91),(R u127 (R u115 Z2843 115) 127),(R u65 Z22 65)⟩,⟨Z490,(R Z1654 u94 94),Z3304,Z490⟩,⟨Z799,(R u107 Z2211 107),Z3968,Z799⟩,⟨Z1076,Z2483,Z4147,Z1076⟩⟩,⟨⟨Z181,(R (R Z1469 u25 25) u61 61),(R u121 Z2940 121),Z181⟩,⟨Z599,(R Z1762 u97 97),Z3439,Z599⟩,⟨Z875,(R u101 Z2317 101),Z3997,Z875⟩,⟨(R u71 Z1169 71),(R Z2591 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1512,(R u127 (R u121 Z3142 121) 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z699 u94 94),(R u101 Z1936 101),Z3708,(R Z699 u94 94)⟩,⟨Z909,Z2369,Z4030,Z909⟩,⟨Z1221,(R u101 Z2732 101),Z1221,Z1221⟩⟩,⟨⟨Z453,(R u91 Z1585 91),(R u127 Z3246 127),Z453⟩,⟨Z758,(R u121 Z2100 121),Z3879,Z758⟩,⟨Z1010,(R u127 Z2418 127),Z4077,Z1010⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2792,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u91 Z1391 91) u123 123),Z2895,(R u65 Z65 65)⟩,⟨(R u91 Z525 91),(R Z1658 u94 94),Z3331,(R u91 Z525 91)⟩,⟨Z804,(R (R u107 Z2221 107) u123 123),Z3976,Z804⟩,⟨Z1112,Z2487,Z4156,Z1112⟩⟩,⟨⟨(R Z188 u67 67),(R Z1496 u94 94),(R u121 Z2944 121),(R Z188 u67 67)⟩,⟨Z635,Z1859,Z3564,Z635⟩,⟨Z892,Z2342,(R u33 Z4003 33),Z892⟩,⟨Z1196,(R (R (R u115 Z2641 115) u116 116) u123 123),Z1196,Z1196⟩⟩,⟨⟨(R u71 Z364 71),Z1516,(R u121 Z3150 121),(R u71 Z364 71)⟩,⟨(R Z704 u94 94),Z1957,Z3754,(R Z704 u94 94)⟩,⟨(R u115 Z947 115),Z2373,Z4053,(R u115 Z947 115)⟩,⟨Z1225,(R u101 Z2742 101),Z1225,Z1225⟩⟩,⟨⟨Z469,(R u91 Z1590 91),(R u127 (R Z3258 u123 123) 127),Z469⟩,⟨Z774,(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z3945,Z774⟩,⟨(R Z1020 u116 116),(R (R Z2458 u44 44) u64 64),(R u33 Z4091 33),(R Z1020 u116 116)⟩,⟨Z1288,Z2796,Z1288,Z1288⟩⟩⟩,⟨⟨⟨Z87,(R u91 Z1422 91),Z2909,Z87⟩,⟨Z546,Z1752,Z3351,Z546⟩,⟨Z810,(R u107 Z2254 107),Z3983,Z810⟩,⟨(R Z1126 u94 94),(R u121 (R u115 Z2525 115) 121),(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨Z284,Z1502,(R u121 Z2979 121),Z284⟩,⟨Z675,(R Z1870 u116 116),Z3589,Z675⟩,⟨Z899,Z2358,Z4011,Z899⟩,⟨Z1209,(R u60 (R u52 Z2658 52) 60),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z369 71),Z1553,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z369 71)⟩,⟨(R u71 Z736 71),Z2051,Z3763,(R u71 Z736 71)⟩,⟨(R u115 (R u91 Z961 91) 115),Z2377,Z4061,(R u115 (R u91 Z961 91) 115)⟩,⟨Z1229,Z2768,Z1229,Z1229⟩⟩,⟨⟨Z477,(R u127 Z1595 127),(R u127 (R Z3262 u123 123) 127),Z477⟩,⟨Z787,Z2164,Z3954,Z787⟩,⟨Z1051,Z2463,Z4107,Z1051⟩,⟨Z1330,Z2801,Z1330,Z1330⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u91 Z1428 91),(R u121 Z2932 121),(R (R Z164 u2 2) u3 3)⟩,⟨Z593,Z1757,Z3428,Z593⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3990,(R u65 Z849 65)⟩,⟨(R u71 Z1158 71),Z2574,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z293,Z1506,(R u127 (R u121 Z3132 121) 127),Z293⟩,⟨Z685,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3616,Z685⟩,⟨Z905,Z2365,Z4019,Z905⟩,⟨Z1215,(R u60 (R u52 Z2664 52) 60),Z1215,Z1215⟩⟩,⟨⟨(R u65 Z418 65),(R u91 Z1580 91),(R Z3208 u94 94),(R u65 Z418 65)⟩,⟨(R u71 Z748 71),Z2055,Z3874,(R u71 Z748 71)⟩,⟨(R u52 Z989 52),Z2382,Z4070,(R u52 Z989 52)⟩,⟨(R u121 Z1268 121),Z2786,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z483,(R (R Z1628 u28 28) u64 64),(R u127 Z3294 127),Z483⟩,⟨Z795,Z2168,Z3962,Z795⟩,⟨Z1060,Z2475,Z4133,Z1060⟩,⟨Z1338,(R u115 Z2833 115),Z1338,Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u91 Z1384 91),(R u127 (R u115 Z2850 115) 127),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z493,(R Z1655 u94 94),(R Z3316 u124 124),Z493⟩,⟨Z800,(R (R u107 Z2217 107) u123 123),Z3971,Z800⟩,⟨Z1102,Z2484,Z4149,Z1102⟩⟩,⟨⟨Z183,Z1487,(R u121 Z2941 121),Z183⟩,⟨Z628,(R Z1763 u97 97),Z3452,Z628⟩,⟨Z879,Z2325,Z3999,Z879⟩,⟨(R u71 Z1171 71),Z2592,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z334,Z1513,(R u127 (R u121 Z3143 121) 127),Z334⟩,⟨(R Z701 u94 94),(R u101 Z1937 101),Z3710,(R Z701 u94 94)⟩,⟨Z910,Z2370,Z4032,Z910⟩,⟨Z1222,(R u101 Z2734 101),Z1222,Z1222⟩⟩,⟨⟨Z456,(R u127 (R u91 Z1586 91) 127),(R u127 Z3252 127),Z456⟩,⟨Z764,(R u121 (R u107 Z2102 107) 121),Z3881,Z764⟩,⟨Z1017,(R u127 (R u107 Z2420 107) 127),(R u33 Z4079 33),Z1017⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2793,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u91 Z1392 91) u123 123),(R Z2906 u116 116),(R u65 Z67 65)⟩,⟨(R u107 (R u91 Z529 91) 107),Z1749,Z3333,(R u107 (R u91 Z529 91) 107)⟩,⟨Z805,(R (R u107 Z2222 107) u123 123),Z3978,Z805⟩,⟨Z1121,(R u121 (R u115 Z2516 115) 121),Z4163,Z1121⟩⟩,⟨⟨(R Z189 u67 67),(R Z1497 u94 94),(R (R u121 Z2945 121) u123 123),(R Z189 u67 67)⟩,⟨(R Z647 u69 69),(R Z1865 u116 116),Z3566,(R Z647 u69 69)⟩,⟨Z894,Z2345,Z4005,Z894⟩,⟨Z1197,(R (R (R u115 Z2642 115) u116 116) u123 123),Z1197,Z1197⟩⟩,⟨⟨(R u71 Z366 71),Z1518,Z3158,(R u71 Z366 71)⟩,⟨(R u7 Z716 7),Z2011,Z3759,(R u7 Z716 7)⟩,⟨(R u91 Z948 91),Z2374,Z4056,(R u91 Z948 91)⟩,⟨Z1226,Z2748,Z1226,Z1226⟩⟩,⟨⟨Z470,(R u91 Z1591 91),(R u127 (R Z3259 u123 123) 127),Z470⟩,⟨Z775,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u33 Z3946 33),Z775⟩,⟨(R Z1021 u116 116),(R (R Z2460 u44 44) u64 64),(R u33 Z4095 33),(R Z1021 u116 116)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2797,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1423 91),(R Z2910 u116 116),Z141⟩,⟨(R (R Z569 u28 28) u44 44),Z1753,Z3382,(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z840 65),(R u107 Z2256 107),Z3984,(R u65 Z840 65)⟩,⟨(R Z1128 u94 94),(R u121 (R u115 Z2529 115) 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨Z287,Z1503,(R u121 Z2980 121),Z287⟩,⟨Z679,(R u101 Z1891 101),Z3610,Z679⟩,⟨Z901,Z2359,Z4013,Z901⟩,⟨Z1210,(R u60 (R u52 Z2661 52) 60),Z1210,Z1210⟩⟩,⟨⟨(R u71 Z370 71),Z1555,(R (R Z3184 u58 58) u64 64),(R u71 Z370 71)⟩,⟨(R u71 Z739 71),Z2052,Z3823,(R u71 Z739 71)⟩,⟨Z970,Z2378,Z4063,Z970⟩,⟨Z1230,Z2781,Z1230,Z1230⟩⟩,⟨⟨Z478,(R u127 (R u91 Z1597 91) 127),(R u127 (R Z3263 u123 123) 127),Z478⟩,⟨Z788,Z2165,Z3956,Z788⟩,⟨Z1053,Z2464,Z4108,Z1053⟩,⟨(R Z1335 u94 94),Z2802,(R Z1335 u94 94),(R Z1335 u94 94)⟩⟩⟩,⟨⟨⟨Z178,Z1434,(R u121 Z2933 121),Z178⟩,⟨Z594,Z1758,Z3433,Z594⟩,⟨(R u65 Z856 65),(R u101 Z2307 101),Z3992,(R u65 Z856 65)⟩,⟨(R u71 Z1161 71),(R Z2588 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1507,(R u121 Z3136 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z687,(R u101 Z1932 101),Z3618,Z687⟩,⟨Z906,Z2366,(R u33 Z4020 33),Z906⟩,⟨Z1217,(R u60 (R u52 Z2665 52) 60),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z422 65),Z1582,(R Z3209 u94 94),(R u65 Z422 65)⟩,⟨(R u71 Z749 71),Z2057,Z3875,(R u71 Z749 71)⟩,⟨Z1001,(R (R (R (R Z2408 u39 39) u43 43) u45 45) u63 63),Z4072,Z1001⟩,⟨(R u121 Z1270 121),Z2788,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z484,(R (R Z1629 u28 28) u64 64),(R u127 Z3298 127),Z484⟩,⟨Z796,Z2169,Z3964,Z796⟩,⟨Z1067,Z2477,Z4134,Z1067⟩,⟨(R Z1339 u94 94),(R u127 Z2834 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R u91 Z1389 91) u123 123),Z2859,(R u65 Z63 65)⟩,⟨(R (R (R (R Z519 u3 3) u9 9) u27 27) u43 43),(R Z1656 u94 94),Z3318,(R (R (R (R Z519 u3 3) u9 9) u27 27) u43 43)⟩,⟨Z801,(R (R u107 Z2219 107) u123 123),Z3973,Z801⟩,⟨Z1103,Z2485,Z4151,Z1103⟩⟩,⟨⟨Z184,(R Z1494 u94 94),(R u121 Z2942 121),Z184⟩,⟨Z631,(R u115 (R u107 Z1799 107) 115),Z3454,Z631⟩,⟨Z882,Z2329,Z4001,Z882⟩,⟨(R u71 Z1174 71),(R Z2593 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1514,(R u127 (R u121 Z3144 121) 127),(R u7 Z340 7)⟩,⟨(R Z702 u94 94),(R u101 Z1939 101),Z3713,(R Z702 u94 94)⟩,⟨Z914,Z2371,Z4050,Z914⟩,⟨Z1223,(R u101 Z2736 101),Z1223,Z1223⟩⟩,⟨⟨Z459,(R u127 Z1588 127),(R u127 Z3253 127),Z459⟩,⟨Z770,(R u121 (R u107 Z2106 107) 121),Z3940,Z770⟩,⟨(R Z1018 u116 116),(R u127 (R u107 Z2427 107) 127),(R u33 Z4085 33),(R Z1018 u116 116)⟩,⟨(R u121 Z1279 121),Z2794,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u91 Z1393 91) u123 123),(R Z2907 u116 116),(R u65 Z69 65)⟩,⟨(R u107 (R u91 Z535 91) 107),Z1750,Z3337,(R u107 (R u91 Z535 91) 107)⟩,⟨Z807,(R u107 Z2250 107),Z3980,Z807⟩,⟨(R Z1123 u94 94),(R u121 Z2519 121),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨(R Z191 u67 67),(R Z1498 u94 94),(R u121 Z2977 121),(R Z191 u67 67)⟩,⟨(R Z651 u69 69),(R Z1867 u116 116),Z3569,(R Z651 u69 69)⟩,⟨Z895,Z2348,Z4008,Z895⟩,⟨Z1199,(R (R (R u115 Z2644 115) u116 116) u123 123),Z1199,Z1199⟩⟩,⟨⟨(R u71 Z367 71),Z1519,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z367 71)⟩,⟨(R u7 Z722 7),Z2049,Z3760,(R u7 Z722 7)⟩,⟨(R u115 (R u91 Z952 91) 115),Z2375,Z4058,(R u115 (R u91 Z952 91) 115)⟩,⟨Z1227,Z2753,Z1227,Z1227⟩⟩,⟨⟨Z472,(R u127 (R u91 Z1592 91) 127),(R u127 (R Z3260 u123 123) 127),Z472⟩,⟨Z777,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z3948,Z777⟩,⟨(R Z1022 u116 116),(R (R Z2461 u44 44) u64 64),(R u33 Z4099 33),(R Z1022 u116 116)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2798,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z158,(R u91 Z1425 91),(R Z2911 u116 116),Z158⟩,⟨(R (R Z571 u28 28) u44 44),Z1754,Z3386,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z843 65),(R u107 Z2258 107),(R u33 Z3985 33),(R u65 Z843 65)⟩,⟨Z1129,(R u121 Z2532 121),Z1129,Z1129⟩⟩,⟨⟨Z288,Z1504,(R u121 Z2981 121),Z288⟩,⟨Z682,(R u101 Z1892 101),Z3611,Z682⟩,⟨Z902,Z2361,Z4015,Z902⟩,⟨Z1212,(R u60 (R u52 Z2662 52) 60),Z1212,Z1212⟩⟩,⟨⟨Z386,Z1556,(R Z3206 u94 94),Z386⟩,⟨(R u71 Z742 71),Z2053,Z3861,(R u71 Z742 71)⟩,⟨(R u52 Z983 52),Z2380,(R u33 Z4065 33),(R u52 Z983 52)⟩,⟨Z1234,Z2783,Z1234,Z1234⟩⟩,⟨⟨Z480,(R u127 (R u91 Z1598 91) 127),(R u127 Z3292 127),Z480⟩,⟨Z790,Z2166,Z3960,Z790⟩,⟨Z1054,Z2465,Z4110,Z1054⟩,⟨(R Z1336 u94 94),Z2803,(R Z1336 u94 94),(R Z1336 u94 94)⟩⟩⟩,⟨⟨⟨Z179,Z1437,(R u121 Z2934 121),Z179⟩,⟨Z595,(R Z1759 u97 97),Z3434,Z595⟩,⟨Z859,(R u101 Z2310 101),Z3993,Z859⟩,⟨(R u71 Z1163 71),(R Z2589 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1509,(R u121 Z3137 121),(R u71 Z320 71)⟩,⟨Z691,(R u101 Z1933 101),Z3619,Z691⟩,⟨Z907,Z2367,Z4022,Z907⟩,⟨Z1219,(R u60 (R u52 Z2667 52) 60),Z1219,Z1219⟩⟩,⟨⟨Z440,(R u127 Z1583 127),(R Z3210 u94 94),Z440⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2093 107) 121),Z3876,(R u71 Z751 71)⟩,⟨Z1002,(R u127 Z2411 127),Z4073,Z1002⟩,⟨(R u121 Z1271 121),Z2790,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z485,(R (R Z1632 u28 28) u64 64),(R u127 Z3299 127),Z485⟩,⟨Z797,(R u107 Z2198 107),Z3965,Z797⟩,⟨(R Z1072 u69 69),Z2480,Z4136,(R Z1072 u69 69)⟩,⟨(R Z1340 u94 94),(R u127 (R u115 Z2837 115) 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R u91 Z1390 91) u123 123),(R u52 Z2878 52),(R u65 Z64 65)⟩,⟨(R u107 Z523 107),Z1657,Z3326,(R u107 Z523 107)⟩,⟨Z803,(R (R u107 Z2220 107) u123 123),Z3974,Z803⟩,⟨Z1108,Z2486,Z4154,Z1108⟩⟩,⟨⟨Z186,(R Z1495 u94 94),(R u121 Z2943 121),Z186⟩,⟨Z632,Z1818,Z3528,Z632⟩,⟨Z891,Z2341,Z4002,Z891⟩,⟨Z1193,(R u115 Z2639 115),Z1193,Z1193⟩⟩,⟨⟨(R u7 Z344 7),Z1515,(R u121 Z3149 121),(R u7 Z344 7)⟩,⟨(R Z703 u94 94),(R u101 Z1940 101),Z3715,(R Z703 u94 94)⟩,⟨(R u91 Z945 91),Z2372,(R u33 Z4051 33),(R u91 Z945 91)⟩,⟨Z1224,(R u101 Z2738 101),Z1224,Z1224⟩⟩,⟨⟨Z467,(R u127 Z1589 127),(R u127 Z3257 127),Z467⟩,⟨Z771,Z2117,Z3944,Z771⟩,⟨(R Z1019 u116 116),Z2435,(R u33 Z4089 33),(R Z1019 u116 116)⟩,⟨(R u121 Z1280 121),Z2795,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1421 91),(R Z2908 u116 116),(R u65 Z70 65)⟩,⟨(R u107 (R u91 Z538 91) 107),Z1751,Z3339,(R u107 (R u91 Z538 91) 107)⟩,⟨Z809,(R u107 Z2251 107),Z3981,Z809⟩,⟨(R Z1124 u94 94),(R u121 Z2523 121),(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨Z247,Z1501,(R u121 Z2978 121),Z247⟩,⟨Z652,(R Z1868 u116 116),Z3570,Z652⟩,⟨Z897,Z2356,Z4010,Z897⟩,⟨Z1200,(R (R (R u115 Z2645 115) u116 116) u123 123),Z1200,Z1200⟩⟩,⟨⟨(R u71 Z368 71),Z1520,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z368 71)⟩,⟨(R u7 Z725 7),Z2050,Z3762,(R u7 Z725 7)⟩,⟨(R u115 (R u91 Z958 91) 115),Z2376,Z4059,(R u115 (R u91 Z958 91) 115)⟩,⟨Z1228,Z2764,Z1228,Z1228⟩⟩,⟨⟨Z476,(R u127 Z1594 127),(R u127 Z3261 127),Z476⟩,⟨Z785,(R (R (R Z2143 u34 34) u44 44) u58 58),Z3953,Z785⟩,⟨Z1023,Z2462,Z4105,Z1023⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2799,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z161,(R u91 Z1426 91),(R u121 Z2931 121),Z161⟩,⟨(R (R Z572 u28 28) u44 44),Z1755,Z3427,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z847 65),Z2260,Z3987,(R u65 Z847 65)⟩,⟨(R u7 Z1137 7),Z2541,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z290,Z1505,(R u121 Z2982 121),Z290⟩,⟨Z683,(R u101 Z1901 101),Z3615,Z683⟩,⟨Z904,Z2362,Z4018,Z904⟩,⟨Z1213,(R u52 Z2663 52),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1579 u27 27) u63 63),(R Z3207 u94 94),(R u65 Z415 65)⟩,⟨(R u71 Z746 71),Z2054,Z3873,(R u71 Z746 71)⟩,⟨(R u52 Z986 52),Z2381,Z4067,(R u52 Z986 52)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2784,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z481,Z1606,(R u127 Z3293 127),Z481⟩,⟨Z794,Z2167,Z3961,Z794⟩,⟨Z1058,Z2473,Z4112,Z1058⟩,⟨(R Z1337 u94 94),Z2805,(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨Z180,Z1447,(R u121 Z2939 121),Z180⟩,⟨Z597,(R Z1760 u97 97),Z3437,Z597⟩,⟨Z864,(R u101 Z2311 101),Z3995,Z864⟩,⟨(R u71 Z1167 71),(R Z2590 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1511,(R u121 Z3138 121),(R u71 Z321 71)⟩,⟨Z693,(R u101 Z1934 101),Z3620,Z693⟩,⟨Z908,Z2368,Z4028,Z908⟩,⟨Z1220,(R u101 Z2729 101),Z1220,Z1220⟩⟩,⟨⟨Z452,(R u91 Z1584 91),(R u127 Z3240 127),Z452⟩,⟨Z754,(R u121 Z2096 121),Z3878,Z754⟩,⟨Z1004,(R u127 (R u107 Z2414 107) 127),Z4075,Z1004⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2791,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z486,(R Z1653 u94 94),(R u127 Z3300 127),Z486⟩,⟨Z798,(R u107 Z2205 107),(R u33 Z3966 33),Z798⟩,⟨(R Z1075 u69 69),Z2482,Z4138,(R Z1075 u69 69)⟩,⟨(R u91 Z1372 91),(R u127 Z2841 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2369359 ok2369359)
