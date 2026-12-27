import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457980 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 1144037465621479630) (lf 3195179)) (node (lf 14026940553) (lf 103916399599773) (lf 130857723322538) (lf 3211631)) (node (lf 53328528793625) (lf 1035941177416278210) (lf 974931) (lf 139648446742556)) (node (lf 8560118009301034123428) (lf 132505178546321) (lf 141304359002337) (lf 1867843))) (node (node (lf 11074183301) (lf 132503030833297) (lf 1062977070777794724) (lf 3309887)) (node (lf 46732801155093) (lf 11732417495893935505438) (lf 132507057823917) (lf 3441021)) (node (lf 11476967587) (lf 876623) (lf 1876181) (lf 98967589650476)) (node (lf 1417261) (lf 14899937478) (lf 9482761497348356702400) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 12416622757) (lf 66527500755017) (lf 3260747)) (node (lf 10404224882845128286226) (lf 1441187619047604256) (lf 132507192090855) (lf 16643981319)) (node (lf 125905692598437) (lf 7315497029) (lf 16712016057) (lf 13893009460)) (node (lf 8707709974640019669132) (lf 14967070875) (lf 3195149) (lf 131955623329876))) (node (node (lf 385041) (lf 1531963) (lf 128108608430249) (lf 3277151)) (node (lf 121506572230797) (lf 680003) (lf 62129722695729) (lf 16643981336)) (node (lf 11745435815) (lf 1695943) (lf 1153060608667254972) (lf 13087801408)) (node (lf 12819226791) (lf 139103322218709) (lf 3195163) (lf 136354877866086)))) (node (node (node (lf 13020446852) (lf 91882494582086001678942224) (lf 1585320401457250336) (lf 3178801)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 68727060930637) (lf 3441009)) (node (lf 35736342700049) (lf 57729259970569) (lf 1007667) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 6107603027) (lf 141304358969537) (lf 16107724912))) (node (node (lf 73735) (lf 132504104607889) (lf 108203214782563297027211302) (lf 3408193)) (node (lf 99516339626117) (lf 106115691405487) (lf 139104127590605) (lf 3359103)) (node (lf 29139809902627) (lf 1794253) (lf 8523817079) (lf 11543371820)) (node (lf 11068532859376786292772) (lf 16711950553) (lf 3252619) (lf 1867855))) (node (node (lf 109962438246537) (lf 1515687) (lf 66528037642281) (lf 3211601)) (node (lf 12483526811) (lf 106115691421873) (lf 140203907735727) (lf 11543085080)) (node (lf 99517413499013) (lf 14832771277) (lf 8389615707) (lf 126455917625396)) (node (lf 4228259887) (lf 68725718605909) (lf 3211535) (lf 15302656096))) (node (node (lf 647199) (lf 855787295844155546) (lf 128108474212521) (lf 3375457)) (node (lf 8117414157133615939724) (lf 1613893) (lf 13577312604388730732592) (lf 98966515908636)) (node (lf 1035923583082487970) (lf 62127843418129) (lf 14093884496544902529118) (lf 123158187999296)) (node (lf 1450033) (lf 9298167940976811344076) (lf 3440925) (lf 138554572243056)))) (node (node (node (lf 4630585349) (lf 106114751783081) (lf 9445746397716005191888) (lf 3473717)) (node (lf 29138736029715) (lf 1564735) (lf 132507057873125) (lf 3228023)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 13651140118577370775602) (lf 116559507521576)) (node (lf 10994520702001000833058) (lf 1531274456545771540) (lf 141304224751809) (lf 17046683715))) (node (node (lf 22541666164741) (lf 3557187619) (lf 130857454854310) (lf 3547567)) (node (lf 1261025489527668744) (lf 140200686117039) (lf 9298226494919463764140) (lf 10469212167)) (node (lf 29140078338053) (lf 1925339) (lf 2039929) (lf 126455380754476)) (node (lf 130304007577771) (lf 1117015867454554312) (lf 3391749) (lf 16107823216))) (node (node (lf 95117487743109) (lf 12416622761) (lf 132506789404901) (lf 3490133)) (node (lf 10477894764999764770828) (lf 7121298999747529801888) (lf 9372026984762366017742) (lf 1597464)) (node (lf 8412526040113757855876) (lf 15906611405) (lf 1711436586065690716) (lf 139650057355316)) (node (lf 7449600047) (lf 68725987057741) (lf 3326223) (lf 138553498501216))) (node (node (lf 13825851536) (lf 103366643761306) (lf 136904835670185) (lf 3539297)) (node (lf 6375612447) (lf 125907571875973) (lf 132507057660081) (lf 10469629980)) (node (lf 57727649128485) (lf 101553901283135817486237712) (lf 140203773386943) (lf 136352327729216)) (node (lf 62125695688745) (lf 1826911) (lf 3424547) (lf 139654889193596)))) (node (node (node (lf 78582687194285503361908741) (lf 97318390276241) (lf 9445746397715736690848) (lf 3522875)) (node (lf 29139004497941) (lf 69823350956079) (lf 130307900350637) (lf 3219847)) (node (lf 1335331) (lf 8560262142083443753096) (lf 2039989) (lf 131952670539816)) (node (lf 102816082649251) (lf 14967054535) (lf 141303956250817) (lf 15302459464))) (node (node (lf 79791760605864921497911300) (lf 169328347856916) (lf 1908841) (lf 3408201)) (node (lf 1261025489527668744) (lf 17114325167) (lf 69826572574823) (lf 1597447)) (node (lf 99517413499043) (lf 6241787981) (lf 8121139304) (lf 105565196386356)) (node (lf 6936768500368374268044) (lf 6376087579) (lf 3547567) (lf 17046683727))) (node (node (lf 95118293049477) (lf 16711622825) (lf 132506789404873) (lf 3244381)) (node (lf 88521223397517) (lf 9445602264933327044768) (lf 9372022478413690945710) (lf 15033171992)) (node (lf 10847144907794660253702) (lf 647239) (lf 1711436586065690716) (lf 15302344762)) (node (lf 16040468655) (lf 105181121531399715726917660) (lf 3408153) (lf 16644866168))) (node (node (lf 9731940489) (lf 106115557187741) (lf 109412288176133265261609002) (lf 3309929)) (node (lf 1318945) (lf 8412670172895966150788) (lf 9445818464106941382832) (lf 126454307012636)) (node (lf 10920940892388331929608) (lf 123709085556881) (lf 1153061708313116862) (lf 14227767363)) (node (lf 62125695672361) (lf 15101321435) (lf 3326247) (lf 62125695672361))))) (node (node (node (node (lf 1335429) (lf 62126769446953) (lf 1843297) (lf 3391789)) (node (lf 11879587985) (lf 106115557138605) (lf 1941613) (lf 3285391)) (node (lf 35736342732825) (lf 1646665) (lf 974899) (lf 94569274638376)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 141304359002305) (lf 1867971))) (node (node (lf 13221666949) (lf 106114751733905) (lf 1892455) (lf 3326271)) (node (lf 29139004465157) (lf 11732696719620923834398) (lf 139104396091597) (lf 3473789)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 1876149) (lf 11543273516)) (node (lf 59926672416811) (lf 15101272277) (lf 3187075) (lf 139651399532616))) (node (node (lf 92368641532036) (lf 846777897163456660) (lf 66527500754985) (lf 3293515)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 140203907735787) (lf 17046683655)) (node (lf 99517145063557) (lf 5167947789) (lf 1153058409375531192) (lf 116560312827956)) (node (lf 8707709976289488437388) (lf 122060556427418) (lf 3244301) (lf 136353669906516))) (node (node (lf 647185) (lf 11585104751532957909034) (lf 136905372803301) (lf 3293535)) (node (lf 121508719730843) (lf 811075) (lf 13577312605488510992432) (lf 17046683672)) (node (lf 15503532199) (lf 1827023) (lf 2089087) (lf 109964048269376)) (node (lf 16040452263) (lf 123709890928797) (lf 3244315) (lf 138553901154406)))) (node (node (node (lf 1089541) (lf 97318524526761) (lf 1585320401323032608) (lf 3375413)) (node (lf 3422773267) (lf 139101174472861) (lf 68727060930605) (lf 3457393)) (node (lf 53330676293657) (lf 12101532530700077006856) (lf 811091) (lf 13087604776)) (node (lf 1400875) (lf 5704933395) (lf 141304358904033) (lf 16643981379))) (node (node (lf 319495) (lf 8855301943827497320616) (lf 131407277777095) (lf 3440961)) (node (lf 116558702747780) (lf 140200686117051) (lf 130307497500845) (lf 3383707)) (node (lf 29140078338083) (lf 1925325) (lf 8121147495) (lf 13892943916)) (node (lf 11068532859376786292748) (lf 16711885001) (lf 3285391) (lf 1867983))) (node (node (lf 1155085) (lf 1564839) (lf 62129453998121) (lf 3342673)) (node (lf 14631010459) (lf 141300197744829) (lf 140203773485287) (lf 12080021528)) (node (lf 125905692565637) (lf 15906513101) (lf 8389615675) (lf 131953475846196)) (node (lf 7449485359) (lf 51133398294557) (lf 3244303) (lf 126458870415456))) (node (node (lf 647215) (lf 104466222637226) (lf 136905372803273) (lf 3408225)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 132507192107241) (lf 102265050841116)) (node (lf 1384489) (lf 62128917192777) (lf 14093884496544902529086) (lf 15302393920)) (node (lf 26941189365801) (lf 9298167940976811344028) (lf 3490077) (lf 139654083887216)))) (node (node (node (lf 2483134469) (lf 132503030849705) (lf 8302034753247350751392) (lf 3506485)) (node (lf 46730922074131) (lf 35738356244527) (lf 139104396091627) (lf 3252619)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 2072825) (lf 123156577386536)) (node (lf 102816082665643) (lf 1531270608053633044) (lf 141304224686305) (lf 17047249022))) (node (node (lf 22541666230281) (lf 3557187603) (lf 127558852591782) (lf 3178821)) (node (lf 153933775577108) (lf 12819325103) (lf 1957999) (lf 11543085063)) (node (lf 10773132748219717271556) (lf 1053962173398220994) (lf 8121139304) (lf 131952938975276)) (node (lf 95119232770189) (lf 1794139) (lf 3449251) (lf 16643981391))) (node (node (lf 95118293082253) (lf 16711622837) (lf 128108608659657) (lf 3539285)) (node (lf 10478164982626875818004) (lf 9445602264933595545776) (lf 8855513644349823500462) (lf 13422362648)) (node (lf 1368103) (lf 14832738445) (lf 208915598884972) (lf 105565599039546)) (node (lf 11879702699) (lf 68725987057693) (lf 3358995) (lf 139653010145376))) (node (node (lf 1187857) (lf 104466155389082) (lf 9150666052579047833768) (lf 3359079)) (node (lf 4228112411) (lf 125907840311429) (lf 9445818464107210014928) (lf 116558702215196)) (node (lf 57727649128457) (lf 123709085556937) (lf 140754603065566) (lf 138551351017536)) (node (lf 62126769446959) (lf 12913153249393756454942) (lf 3227941) (lf 62126769446959)))) (node (node (node (lf 10000343173) (lf 132503030833321) (lf 9445746396616225063072) (lf 3211583)) (node (lf 46731190542357) (lf 69823350956063) (lf 139104127639725) (lf 3375485)) (node (lf 3422855203) (lf 647245) (lf 2072805) (lf 136350717116456)) (node (lf 129205167022243) (lf 1827033) (lf 141303956119745) (lf 126457259802696))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 66528037642343) (lf 3162443)) (node (lf 1269787) (lf 1144019871287689390) (lf 69826438324327) (lf 14227767303)) (node (lf 125905692565667) (lf 7315529805) (lf 991336) (lf 13087703092)) (node (lf 8707709976289488486564) (lf 104576584825608357357961242) (lf 3227913) (lf 17047347326))) (node (node (lf 112711552966797) (lf 106115288703145) (lf 132506789404841) (lf 3162463)) (node (lf 103914654638235) (lf 9445602263833815416992) (lf 1974385) (lf 1867800)) (node (lf 96218610196643) (lf 778319) (lf 208915598770268) (lf 131953878499386)) (node (lf 11745452199) (lf 123709890978005) (lf 3424537) (lf 16913301628))) (node (node (lf 10805715085) (lf 139101174472891) (lf 16040960235) (lf 3359083)) (node (lf 18144022470681) (lf 1630279) (lf 9445818463007429755056) (lf 131951865233436)) (node (lf 10920940892388331913224) (lf 132505178579089) (lf 1153061708313116862) (lf 14228676692)) (node (lf 35737416605713) (lf 140202833862875) (lf 3408169) (lf 35737416605713))))) (node (node (node (node (lf 1597573) (lf 62125695639569) (lf 1585320401457348688) (lf 3440941)) (node (lf 14027071633) (lf 106115557138589) (lf 68727060930667) (lf 3375473)) (node (lf 53328528777241) (lf 40136939708425) (lf 1007715) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 8855446076609906966728) (lf 141304358969585) (lf 15436636262))) (node (node (lf 13221798021) (lf 132504104607913) (lf 108203214782563847118798918) (lf 3350935)) (node (lf 46732801187861) (lf 11732696719070832476190) (lf 139104396091565) (lf 3506557)) (node (lf 93469629776035) (lf 1695949) (lf 1745077) (lf 13087637548)) (node (lf 59926672416805) (lf 16711885013) (lf 3195139) (lf 14227767375))) (node (node (lf 109960827576452) (lf 12819308711) (lf 57731273269289) (lf 3342667)) (node (lf 10404369013426501148690) (lf 175926223028256) (lf 140203907735783) (lf 10469212184)) (node (lf 125906229469349) (lf 7315628109) (lf 8523849851) (lf 123157382692916)) (node (lf 1433647) (lf 1810525) (lf 3326221) (lf 138552693194836))) (node (node (lf 253959) (lf 11585104751532957909018) (lf 132506789388489) (lf 3318163)) (node (lf 6936696433977169445004) (lf 1614019) (lf 13577312605488510795824) (lf 92369446043676)) (node (lf 15503515811) (lf 1958095) (lf 69826975096895) (lf 13893107776)) (node (lf 16040583343) (lf 139103322218701) (lf 3326235) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 106114751783085) (lf 141302345490641) (lf 3391797)) (node (lf 10109185075051814354963) (lf 9298010295745849426076) (lf 68726792233005) (lf 3482023)) (node (lf 53330676293649) (lf 128107132035271) (lf 811059) (lf 109962437656616)) (node (lf 58827831877675) (lf 1744981) (lf 141304358904001) (lf 16644595832))) (node (node (lf 581639) (lf 8855301943827363070096) (lf 131407277777063) (lf 3506497)) (node (lf 116560313417877) (lf 12953575599) (lf 139104127393965) (lf 3408255)) (node (lf 29140078370853) (lf 1794255) (lf 8523800679) (lf 123156845821996)) (node (lf 11068532857727317475340) (lf 123709622493385) (lf 3326211) (lf 15436734566))) (node (node (lf 24740957921293) (lf 12752191654) (lf 66527500509225) (lf 3391829)) (node (lf 14631256219) (lf 141300197744817) (lf 140203773485231) (lf 12482723864)) (node (lf 8412526040113757855906) (lf 14832738501) (lf 8523833403) (lf 136351522422836)) (node (lf 4228243499) (lf 68725987057749) (lf 3260687) (lf 131956428636256))) (node (node (lf 9961593105864873607174) (lf 104466222637210) (lf 136905372803241) (lf 3490145)) (node (lf 2214846491) (lf 11953832472922519257092) (lf 141303419363565) (lf 105563585773596)) (node (lf 26940786663433) (lf 62127843385361) (lf 14093884496544902398014) (lf 126456722931776)) (node (lf 35737416622125) (lf 9298154428528259072156) (lf 3522845) (lf 138555109113976)))) (node (node (node (lf 4630618117) (lf 132504104607919) (lf 9445746397716005191840) (lf 3522869)) (node (lf 29139004465171) (lf 35738356244511) (lf 132507057873069) (lf 3449251)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 2040037) (lf 15302197288)) (node (lf 102815948431523) (lf 12544200348022960848916) (lf 141304224686273) (lf 116561655005256))) (node (node (lf 40133852274697) (lf 1482805) (lf 1071984270166769830) (lf 3227973)) (node (lf 153933305774088) (lf 17114325179) (lf 62129856929895) (lf 12080021511)) (node (lf 95119098552483) (lf 1679437) (lf 8121139304) (lf 136350985551916)) (node (lf 130303739125925) (lf 6376104027) (lf 3482023) (lf 16644694136))) (node (node (lf 112710479126669) (lf 12953526441) (lf 128108608659625) (lf 3359067)) (node (lf 10478164982626875768844) (lf 9445602264933595545760) (lf 9372026984762365821102) (lf 1695768)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 208915598884956) (lf 13087752250)) (node (lf 11879702695) (lf 68725718556749) (lf 3391763) (lf 15436906598))) (node (node (lf 3288473613) (lf 106115557187765) (lf 7449976939) (lf 3408231)) (node (lf 6375596059) (lf 8412670172896167502018) (lf 9445818464107210014896) (lf 123155772080156)) (node (lf 10920688686960707141640) (lf 114912724066449) (lf 140754603065534) (lf 139650862661696)) (node (lf 35737416605737) (lf 12913288357932668928030) (lf 3227943) (lf 35737416605737)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 7181492323) (lf 3244351)) (node (lf 29138736029701) (lf 69823216705583) (lf 139104396091621) (lf 3391869)) (node (lf 87650737709102135901454371) (lf 745549) (lf 2072789) (lf 138549740404776)) (node (lf 1053937981860438178) (lf 1777863) (lf 141303419248833) (lf 131954818023496))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 62129454243913) (lf 3195211)) (node (lf 32437673631771) (lf 1581121) (lf 110621361578709332567638062) (lf 15033171975)) (node (lf 99517413531813) (lf 5436448781) (lf 17249018073) (lf 109963242962996)) (node (lf 8707655931444491223180) (lf 14967087323) (lf 3326217) (lf 15302557780))) (node (node (lf 918828892453732493) (lf 136902151184553) (lf 136904835915977) (lf 3211615)) (node (lf 86322065875085) (lf 565315) (lf 62129856946281) (lf 15435874328)) (node (lf 11342766243) (lf 909391) (lf 17249050861) (lf 136351925076026)) (node (lf 12819226795) (lf 139103322218715) (lf 3490073) (lf 17047519358))) (node (node (lf 10805715081) (lf 103916399665325) (lf 15906726059) (lf 3457387)) (node (lf 35736342749213) (lf 12027628456416746422278) (lf 1007735) (lf 136349911810076)) (node (lf 128104447402149) (lf 132506252353737) (lf 140203706269886) (lf 15033172035)) (node (lf 62126769446957) (lf 17114603743) (lf 3424553) (lf 62126769446957))))) (node (node (node (node (lf 1597603) (lf 62126769446929) (lf 1585320401457348640) (lf 3522861)) (node (lf 14027202705) (lf 106115557073053) (lf 68726792478765) (lf 3408241)) (node (lf 35736342732817) (lf 57729796874309) (lf 1007699) (lf 102265856147496)) (node (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 141304358969569) (lf 16107044931))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 108203214782563847118798886) (lf 3375425)) (node (lf 46732801122309) (lf 12953575611) (lf 132507057627309) (lf 3539325)) (node (lf 1351717) (lf 1679555) (lf 1135043460841767092) (lf 109962706092076)) (node (lf 59926672416781) (lf 15101272265) (lf 3227907) (lf 15033172047))) (node (node (lf 109962438189188) (lf 1564857) (lf 66528037642313) (lf 3178833)) (node (lf 120409073885339) (lf 175926222913568) (lf 132507192058031) (lf 11274616856)) (node (lf 125905424130181) (lf 7315496973) (lf 8389615723) (lf 15302295604)) (node (lf 3288719403) (lf 68725987057755) (lf 3162383) (lf 139652204838996))) (node (node (lf 385031) (lf 105015911211163) (lf 132506789388457) (lf 3342687)) (node (lf 8117414157133615939732) (lf 1630403) (lf 13577312605488242360368) (lf 94568469331996)) (node (lf 15503581351) (lf 1712209) (lf 69826438225983) (lf 116561118134336)) (node (lf 8781505959783715651750) (lf 123709890863261) (lf 3391773) (lf 136355548954736)))) (node (node (node (lf 2483101701) (lf 132503030849709) (lf 123709890896033) (lf 3424565)) (node (lf 1220629) (lf 9298023808193998979228) (lf 13429734148749316948012) (lf 3359091)) (node (lf 106113677893777) (lf 114912455614601) (lf 679987) (lf 13892911144)) (node (lf 58827831894059) (lf 1531274456545771588) (lf 141304358772929) (lf 16913031292))) (node (node (lf 1122313) (lf 3959857203) (lf 130857454854342) (lf 3522881)) (node (lf 116560313360516) (lf 17114341567) (lf 9298240007368015970476) (lf 3539327)) (node (lf 29139809902597) (lf 1794243) (lf 1684415537923154022) (lf 15302230060)) (node (lf 97318390292621) (lf 136904298930377) (lf 3350935) (lf 16107044943))) (node (node (lf 9887797112474236461060) (lf 12953526453) (lf 13282160193960348811304) (lf 3424597)) (node (lf 1286173) (lf 141300197744801) (lf 140203773452463) (lf 12885426200)) (node (lf 8412526037914533249156) (lf 15906480325) (lf 2072701) (lf 138550545711156)) (node (lf 4228243495) (lf 53332555767837) (lf 3293455) (lf 136354475212896))) (node (node (lf 1433745) (lf 855787295844155546) (lf 132506789159081) (lf 3514795)) (node (lf 4228128799) (lf 112713432342661) (lf 141303419363505) (lf 109961632350236)) (node (lf 26940786647049) (lf 101553310987325458780586000) (lf 141304358887615) (lf 131954281152576)) (node (lf 35737416622121) (lf 9298167940976408625308) (lf 3359011) (lf 139654620758136)))) (node (node (node (lf 4630814725) (lf 106114751766697) (lf 9445746397716005126304) (lf 3359035)) (node (lf 46732801122323) (lf 69823350956091) (lf 139104127639781) (lf 3187075)) (node (lf 105563922071696) (lf 8560262142083443769480) (lf 2040021) (lf 126455112319016)) (node (lf 129205167038635) (lf 1531274456545656852) (lf 141303956250849) (lf 123158724870216))) (node (node (lf 40134926082057) (lf 169328347856932) (lf 130857387475110) (lf 3227975)) (node (lf 153933775577096) (lf 140200551866543) (lf 69826572574827) (lf 548871)) (node (lf 125905424130211) (lf 5436448837) (lf 991350) (lf 139649520484396)) (node (lf 130303739125901) (lf 6241869851) (lf 3514795) (lf 16913129596))) (node (node (lf 112711552868493) (lf 16711688377) (lf 136905372803303) (lf 3490139)) (node (lf 88521223397525) (lf 9445602264933595480224) (lf 9372026984762097385646) (lf 14227767320)) (node (lf 10846892702916925472774) (lf 663631) (lf 1711436586065690716) (lf 13893058618)) (node (lf 12819243183) (lf 68725718556701) (lf 3375385) (lf 16107995248))) (node (node (lf 5436219409) (lf 106115557187757) (lf 7315742763) (lf 3424615)) (node (lf 6375858207) (lf 8412670170696942895236) (lf 9445818464107209818288) (lf 15302098972)) (node (lf 10920940892388331929636) (lf 132506252353741) (lf 140754602934462) (lf 1597519)) (node (lf 26941055115281) (lf 12913288357382577569822) (lf 3309863) (lf 26941055115281)))) (node (node (node (lf 13221568645) (lf 132504104607917) (lf 7181459491) (lf 3277119)) (node (lf 46730922074117) (lf 69823216705567) (lf 132507057823949) (lf 3416479)) (node (lf 11208532131) (lf 745551) (lf 2072757) (lf 139649252048936)) (node (lf 1053944579064422562) (lf 1827015) (lf 9482770506746634698944) (lf 136352864600136))) (node (node (lf 110512261111941) (lf 169328347742228) (lf 62129454243881) (lf 3244363)) (node (lf 50031738724379) (lf 35738356162593) (lf 110621361578709332299202606) (lf 1867783)) (node (lf 95119098552453) (lf 6241755205) (lf 17249018041) (lf 12080242740)) (node (lf 8707709976289488486540) (lf 14832853147) (lf 3178765) (lf 126458065109076))) (node (node (lf 253969) (lf 1116998273120764072) (lf 136904835915945) (lf 3244383)) (node (lf 121506572230805) (lf 581699) (lf 62129856913457) (lf 16107044888)) (node (lf 127004935774371) (lf 1712335) (lf 16980484317) (lf 139650460008506)) (node (lf 16040452267) (lf 123709890977949) (lf 3522841) (lf 131956831289446))) (node (node (lf 11879456905) (lf 103916399665309) (lf 16040943787) (lf 3309933)) (node (lf 35736342749209) (lf 15503794375) (lf 974947) (lf 138548935098396)) (node (lf 128104447402121) (lf 123709085524113) (lf 141304359002353) (lf 15033983072)) (node (lf 62125695672337) (lf 17114587355) (lf 3457321) (lf 62125695672337))))))
set_option maxRecDepth 524288 in
private def p2457980 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3940e181b9077e22aa4a0c0a1127f14dc281850111d608ea41fc52b107d24f61e2893711f924ee1058939843201c2107c221041e01c249bc0a10d9d193e42986a10d2a193c29b88fb0a7614040938439071e1dac174893589421082499c0cb04d9248e1c1892281c320b40cb81bf05020382482c0a512091a0e42986a70c62185437780a510290cb62a28554864b0c9419683ec8b9b1a0c2e64931889214ea497c35107d124b61df826c92570c9419683e8924b129c27b4847908e249217cc2e505f1033e06783ec9247130c24a84f681c3038413848ff828210821c3c8ff070e248a21ac36506c210d2491c9230a6d24a60ef8272924f058412648858a8a2212492c4f909f60d4423d8332924714a437147e58a521f9244ec461113924861a683490621247e1568070923b04b438a491b87fa0e8248cc70b105a1b92422c845089a110438b484785ca0b9c18848458e1a110c3cd4387870e23fc36788218b1e0abc43548038446211a2bcc2b900e112be1958802870f23fc25788450d9e153c1c683c510420e1c2bc491786ca0d7c27c45798b1a1b1c11282af04aa0b621c3c58d07d6043c36386d5044a01c41c382b10992127c1f483bd0af1211647f86da895f153c1c681a1095e243c1e2882111fe1b7c363848b0ab61a8434a864f0db6211421c84550a6614ac36e4845922e0e3c17488450841245e28085330876111c36e89090da5245613c826c92271554283838e9223122c3eb490f864e0cbc1f444af86a212bc486c33107d123ee47d890d046d208647d8821121b183c34a86a1121714dc27e855487df112429a438780e2132427a84f708ca0d241c343eb87de0ca41f5490982c622ca483c5030a0223b2482c8850471240e18480b491ff028447f890191f608e247fc3c50142184c33786510722140429b48fd91f614dc11c84fd110b183c442855491f7140c29b48f988fe067247bc135032a06e20afc13502be065409248f5845e08f2479c5450ad918d6349863491e3058c218856f049916ee34985ba91df131421748ed847223ae412839091d3150c289859e91cf152c1e985548c8b191419148e581422382471c0b70b520b1a470c0b90c1a08e246fc2a7049923761e6839091b711ac1d7854291b3141c1c848d7879a1f4a46ac50f0721212645685ff909217fa469c55910f321e41c848d1843a083403846098c1201b2467c1050815176e34a85da8bbf02e42dcc5b90bbd17262e4806c919b183405c48cb874e106a2dac5b50bfd23260a9824c918f0dc403686470d2e171a462c2511187058c12645fd8d2a17f2413c36b081518fe31f83228c9b209c32648c1814222fe08580b2917b041445dc03701711f9629587e4917302841c94539888214e2320c15d049916ae19185ab0c8122de02d81c28bbb19bc2ee45a98b52176a45ac22f104121160a3884491670bfc229843290c7218c2a948b188aa0602457c10b1076154a456c0a1047d0546153826c829b0534001815091570d4423e833291530efc06548a780da0a942e686830c3d229604180709147052c09d8008914314ac29b489f8a5214da44bc3f907411aa635486ab0c15084e10980708ddf1bbc44b86fa8ddf14ec21c84490876111c37286f90dde227617f8830912f14ec44b86ef0a6e10e4294852b0e021be444dc4c511330bfc21748978a7610e422684410dca1be429b85290e02131444ac1630861224e262884e912308a410a8070911f0bfc1d0488d8a5214d231dc08303b201c22d1c5a30c760c8a445c22f046d22262a28552910f08bc11e88190aa5221634a86a0910711ec26a81e503be09aa440c0a10472143c1c9487f8a9a098a43ec05310e521ee226853a90f31a8443bc6950c9d21d6284855490e701c42f5c1930bd521c60c9807090df0e241e483948c7b18f4191486d84fa09b22f5c2b304d516de2db85ea90d70ff42bb486985fe1d22433c19504e12196154807090c715b4430c8350d35217e158807090bb0f34205485b90820b1a42cc52b05fe1c5a2f3c69f0bcd215e1638855908208fa429c54b0aa92146283855482b704d4105815b0305213e1578574862b002417282e7062921360eb8070909708440b08186909316d430845ed8b7217b2423c21100e1211609b800890870bfc21945e18d321782301c69f0c0521063fe86288c031a64300477b8ef6002241fc43b0a69164639c874f0b221d322d9c62b0b66176c059483d80da0c8c2e486990c7920ee40682c68cdb19bc3364839880e1a7634e869f0cd520de40586868d0b20d4342482f8ad620bc35446778d2a19da41ac6ab0d5120ce22a84309063058c219482f8d56189a416c3e707be0cca415c5b90c2920a605a860d8c1a209e34f85d8904b205c309468f87ae1552288c68f0a21174602981c28b5f01b42d785d090470f4c2034821825a08da40fc10f00e1207608a8070903708bc2ac82391033200435048178b6e194240ac22f0471204e0e181bf0242067a407c10b101d204640682c4901f0b142aa880d8c52202e34f869c90130e0c20b46738d5619ca2d4c6950c55169e00085a90b4d18be2dc862e900f1a7c326480580020c8c2d386930c7d200e19883ec900316cc30747ff8706089c27c47fd8d3e1832304c5c70d2e18223fdc11100e11fe6143811305ad1fde3ea87f588761f5a3f9c1fd0585) (q (ReplayFast.packedGroup 6 0x1aac1dd411d8d560472046c6ab011914be348852e88f319ec23c45d38cfa11e21ddc6550775173e32b83ba8647190c191411d8bde04722e5c5f1023902362e9808c8b8f1754046406d8b9e01b22d8c5c700d916b62e5806c803316c400c40018b5a0002276c56f08f613b426a463b922e211a30cc4470a75185e140887c8c1f0d9444145cd854e24522d2c70f123112fe22a88fe897b0954425415786ba12fa015c02b02ad0566015815887ef0d7425e437186ae0dc2176c2dd05d90fce1ad83f685fb0d6c1f94039805200e2016c02d05f90dbe1ab836e87eb0d6c1fa44d9856a15f226bc59711b50e161b2863a86bf0d7c1c244d386ca134a200c36308010bd617282f485ef0b9417b44d186ca134226ac36509a911f61b284d687db0d9426c430185ce0c021a5c1df11f1037e06f88a884d30abc2c682d884cf23642aa401b80360f5c366401b80361bba011c5cd00d900861eb89048037008c00d836506c6227c3dd82af0af9006e0118287046a0e34070801b00420b4412a826705ae163c13485370a521c7c0d9c9310fd503a61198231025e169a066c0a11029008614382ad123e014c07480eb015e03340018021066206ca134c2870b3a0b5c48f8053101203a41e080cc84cf008c14385370a52099c15782d705a2163412a82690142241c29d83cd0e2611243e642698db21b7c1e6894884cf235c4a1401b80460a1c070838d046a0a9c00d8005015e21f4075420b8b4a00020d9c19f037106c622487d6835f18c430c40838d56185a011c02304ce1d942988235035e020c10541af81062132011c34b00461d4c2a5822f0ec21b3c050853b047214dc21c860f0c26140434a866f0d4219442a981b30725008e3b08269127a1d94070828104ce06bc07480c7066603ac298838d046a02bc011820b010e0d540d8826a841701c410581d504be09321a5c6ed08fa1b3a134c26904ce1d941a58579041e08643b789310e110d2e0eb82ba84d3099c0eb8765056a1dd410780710a521dbc10c83ef0e11099e13386cf0eca11f4376826906961d4c1f685370ed214a429587fb0eea1db41fe84cf0af90d2e367847d0dda099c3b2828106960f343b4811110e50d2e367847d0dda09a449e828104ce1d943b08941024e1b541a581b9032a09b406380d7066600241a7802700fa21ca134c6cf08fa1bb4133876504d21d4c1f685370ed214a408885790ee909a615a889f0ee9099e36780a10eca1d84070838d046a11f4376826700361d4c2a588150a7614dc30786130872140434a866f0d4219442a988b90367120c174876b1146108200dc281127a006c375805b03660ccc063826880371b541a5801a88fb02841eb88fc84cf0a4436780a10eca1d84070838d046a099c3a9822f0a960fb440a853b0a6e1da4305860f0a521aac34a87750c2e1a8423e857904c6154c3b780530316120c22481bd0ed60504384426785660a04038805304ce1bae075864f804202ba2b8c3fb0aed11f62bc806f07060aec491858b10120fec2b8892506650fb61e6864f12110e1e1fe837d074e10421a5c28107d9006e140838701d603a40dc80c708fa02bc199801b0696022236ac2810376070c0ca8059001114463558510835f0a040d7826a8d93065413543ed836e09aa1c3c28110e206e2192c37f0825099e14080e904ce06e2070c38701c20f1448786c881c30e342a780e1064a1b5446883ec8d07235411c435386a20d4c0df43ed878a1a0c37585450ebe153c1c683c504ee24b41f6835106a6070c09389410d8a0294416c5550ff3206411f46eb878a1fe4341c6830d9a1baa3fcc75f0a9e0e3419283eb078a09dc49683ed06a20d4c0df8193103a0b5c2c786cd0e011d7e15382af078a227c341875e8eb70ff42be4757899213da383c58b10d51b5607083c50dda1b3605288fc8c2b21e42aa40e191f6038430a821f042e083410e86cd00e20d941b187070b1e15ea366c2af123e227c3dd4615850e044c1e286d50ff20b442c7859d04aa1c1c36688530d4e18c430a881501421b7c37187550d8d1c1e3d887bb0eaa1c3a366c3df078a1d5c36680a1127e049c3ad887d0ebe1d54383475b838606e445587930e161d56224888c8d9b1b3436887548eaf1e243ad8755926e20b236ac291050e044c1e28755045e152c429869b0d4e1aac31886170c2a099440a80bb011e028407280530daa247a3aac2a7050e0f7c1e287570eaa247c02986cd014224fc09381c3115606e2070c8fb0eca1d84416892b01c2075c4a28221121324243b749458eca01c2070c8fb0eca1d8441680e1125724ac3a9893d850224da495c3c51255242629d883f0ed6111c224876d0ec624243844937832e09aa070c8fb078a038414087531257214c35386310c2a24dc40a40e185221d943b0882d01c212643b540e18eca1d841e280e10ea608bc2a588530d361a9c35586310c2e185413182370316049c0dd49238b16248c2bc48fb927a23ec10e820d0a9e0e34495807091f7251449e82870a9e0e3449583c511f62524168810f00e2249c4a3494984aa251e48789310d8d251649e854f071a24ac468893d050e23ec44f854f071a24ac1e28947021e250c03889450b1a13242ba494785ae250c2c68945921e1b7a4a1c6e3121f028447e48fb850e153c1c6892b121e0f1448f810f00a623f447d808f024e) (ReplayFast.packedGroup 6 0x784092455191b215424d2c58d055e0b4a4d1c3d3013223f2480c6290ffa24024d0c1c90816101c03b80f70b59025604a8238933f13144cc499d843622da1c2c2af05aa0e14169499b88a223ba4ccc3fd0b1615ca4cbc52b088614d24cac547090e154a1f9c66107e521464058807079a214446e4693840e1224349499384ba166c2a14991821617961e6840680870ebc2cb837d06220c5c00f804300fa01fc2f28419077a18ea4c7c3c910791a1636a84b90d0926362aa8553068a0f1c31f442d855e213c216824c931702644c4c103119b233411f409d847e08dc04e868c841717242d6820b0d1a024411c498788be20c2475c0a111d61a9c350882b10ee1a0a475c0a110ea155434f850711d52616157839b873615da4c1c24710d5260614c829b10792126242884892ff07cc349883d1093151c2a94839907215522b7c10510450aee2b781e505751cee39d86a481d308e4074823e906f22242aa82e1090a0f244ab469d909220da202c5510d3a10124bec5150eb125ee25c897089e713cc1c284fa8c1b028430648bd813222f24bcc037016d25de0fc86ce8bff17fc36748d78206235c1c845118a22182a41bc2030d9d155e2ab883709c909ce139826b04f2032a472c10b11c9089e04e8857058e003c2d4419d83b6048c0ce4213844e084a48dc3a9123525d63fe88071101235e46b865292e7026411c481d89920ff440e8418907720ec2ad4971911225be41b84e292db033440c88528c9b193405a45e58b2e0df41d7841a8187098c132847701861794322495f92be1a7442e40fb817a03ec069485d86d6041442e442f879a25b2200c2ff085e10cc20081e306621352407c3cd101d25b62a5810b040620ec2aa496b874e25a617f891a9097167442549678a521f943d1837d074e22cc17f8165062e0c4400f82e49283148c3d5894092cb12cc2b449638f2e226c3e5492d8b1624b22e8c21d0ba125861c5839292af251c4ab40ed852a03b4162495f8a961a3a076c0ed04c92326261857282ef23240bb495d815218f220ac3fd0829256e10f801a92b3042c163495792aa20f407f829b058925560f782990585254e01b82ec8cff148c3ac448f864619fc24749518a461cba4a7c5230fb9253629187d69297148c3e449498a461daa4a3c201128b042416349438fae1f242c587dc92571bd4054868a85c30f54244855085bb0b8416e838e8ebf148c3de47298ebe22ac41e47238e521acc391883c922b24544954415874e1052495c71d0a361c5248ac883122a24ac21c844d088611243d087e3113e1fa444d87f09283093c44882da927f04242d6492d87fa20242bc857a925714ec441492580b60d523dbc5230fb519f63db8007000a19f2491c10b0589246610182c2922b220c44f8914894712a425141f783ee05ea48bc377082d129625284ad122d12a624e84a9122f1ec400380050011128e3eb87ab0946001c0028656922b24c428d853b0872113422187d70fba1e6444d87d4921f147c484c51b0e8d2416346863e91ff08c4119812f0b4e1c2a47dc03311f3042405c48db8a361b6a014c029016d235e2dc80b291ab18d417648cb86ae0d6c20448bb8062005c0bd433f87220cfc1c943b5876a0bf2455c2e105ba0e4a454c51b0ed5228e28d87dc8ec7008c34443b587120ed41c840f181de03c42b642e385c20b8c288439790f61d8a025c0d5072e012c17480268ca31c3c328488781421d02328c005000e1942441c84d10fb21c43f6487388d60eac2a148718a2a1f6a426c5130da1212e1be88ca908f0fc4420c4b90a5a15a23c9c14b027619ba3c7c0af01d51e3617483548f130e9c1d046858d0a138a3c2c841046d1e0e01b80b48ecb095c46882da8ccb1d94332477f845e00dc3bbc8290d3d1836456860d11751d0640a82970e811d86096872e8ebf00a405a475390b620523a0c84105891cee2ee80b28e4b04b442b470b85320a6c2d645df86d6102c2ef86708d731d0435c440188020e82384c54d0da91bae217843303c6135236ac52d097215aa368c51b0fb10a2614484a50ac117f600285fc8d9f00dc225817a8c87001432146cd87160e4235cc007000a198a332c007000a1992355c0a90cdd1a7e05082388d3302a40754643800e190a34bc1f505851a2633082fc8bfb001c33744e989d217f434445a98b5202e234ac28100a606e2349c1f3090a20f2348c2810ba106de15a8272836b06dc0da80268b9b031c2e6468d846208cc2d344ed856a09aa0a7c1bf037212542508007000a053a1acc28110e50cce2a588868603079427642df86c20c02016c35905be00b2003c00706650016002833280131e24004468b8efe002233ec78f001119ee36880088cdf1e3400446658ec20022331c73b0011196e3c280088caf1e0c00446558f260022328c70b0011190e39280088c7b1ddc00446258d720022197c32f00110b9e1738008864f0c9c00442e585ca0022000c6250001188e31286228bf318942fc45e58c4a17922e2c6250b8916f631285bc86471994191406d8cca01b231bc6650cc514be349852e8beb1a4c2fa45f38d2617ca318c6930c6d181e34c863c84171a6410545c18d3217022d8c6970b6117c634b865a8bdf18c430345cb8d2a172a2e3c69f0b8d006634f80188b9f19bc2e745d38d1a174a2eac68d0d1511e635584788777))) (q (q (ReplayFast.packedGroup 6 0x1ec2253c12d047d129617e8568892b04fc4e24481887214ea23ec24b086d0ace28a87aa83cf07ec41e41d78f6a1eac1b0889f0f76266c45087ac837314ac29a414f856601c203cc90d00f21e3a09ac3cd10750496092813482731c640d887e6826b0a040ca8617029e04e4252813482bf1ef405086da82771f043a586df136a1f3209cc20f094e06fa09ac2810c2e065447b84ed029e0cac09a88670276134409c87150ed6057c3eb4139854e0654140861711a206e409c811f029e0d4c342800303ce207c3c7414f8502219c0ca8617000e1b240a781bf0902083c0eb812508f9053e0a7828110ce065430b813b12721daa0afc9d50fa9053e09282bd10ce001c24a84830502185c0ca88f70d9204d42a7813b095904960af828110ce065430b813b0e2a04941408195029e083c43386170276059427687d70fba1d5424d87d8824b0a040ca8165024a04e4433861702761d1c1408195029e083c0b281250d0a219c30b813b024e24e40af87150fae1ef43b587990d3a1b6a0f0c545105e24620a7c19505021a1443386170276078407c814f0f7a057c0ca8165024a049c49d87150db618343cc414f8502219c0ca8165024a04e40af8617029e06fc27682ff0c1e10da0f0c28110ce065430b813b03c224ee0ca8165024a04e43a341e182be0a0443381950c2e04ec0df893b02ca049409c814f0d920a441e284830e2a1f5c0ca8165024a049c1408939026a219c30b813b0ed6080c0f0493b8502000c0ca8165024a04e430b86850f1d24e614082a70d91210e12b88de894b0a44364447d89da11f224dc45d108504d609a82810c2e065449d41dd83b2135209ac1350502065430b88670276144c3ec41c181421b8209ac1350502219c0ca861702761f6c3eb84a503ba04e40e0413585020654276828110ce065430b813b026a11244eb41358502219c0ca86170276126c09a871489370a0443381950c2e04ec0e0849b0fb51a161408867032a185c09d868502be24e429289d9029e145c3ec81b1111a185c140819510ce04ec27687dc93b30654342815f0c2e24e428b828110ce04ec10787d9036214ea4ebc88d0fb9274e415823e9277219c09d87da92730a04433819502761c52342c2810d0a1b2247bc93b11ed1a1630b82810d0a24e447b46858a2e0a0443381950c2e04ec3ec8715132e1f52256c291056a274c38a87db0fae1f5425689d50ee912b62a2868504061daa09dc13b095a07024eac9190c4e20d43ee85450da91a563a582030e09078616181e10c5107760ca828104d6185c433820f03ba053a256c49913a907760ca81350d2a0774038449b895a126c003414f837e129c0a749d58956001a4e9c7150faa10fc3eb49d18fae112c3cc49cf8e6a161c39b49cd8d86161c35e49cb8fde1f3c2c587e6921b0cac48649c98ffa202c43a82388147028c34648678502031c433439181420e42366c0930d99271e098868c938b01640e149c3818e09b24d3c12f0252169a33ec49f092219f24d0c0c7078512be03784ae91af026c46b481d86ca2072116c45f112908ae115806f045925fe103897e881b0e9c206491584aa24524cec8cb134120762ce881c92e711544d3404584aa0112395c4a71339010e23580428ba308bc4b942cd84b20b32254c2870ba1129624d84a4892f125c25442898b2a0a22321c72b0c8517f63da85fc8ebb25f43ae49b98f7600144dc49c191461fc2091c12302d1235e1eb88d6937f064c13549bd85d600024ddc46d0b2e150a4dcc7bb000e19524dbc3cd12d926d61e688ea895f134c16f837f0832104408884ae897b058c25e49158f6a11a40388223008111862308842897b115421942118a9e2452022c4bd02c20844022801d030101160378045097926ce09b865a85670584159824c880311741d58400837b088c01d8188833f070c0de8277033d2186430870893630e744c349af88da26142a149ad8dee02a432b49ab837a0a324c4c42b0ae5257e47784c507330e642b9491389fa154a36bc5170dad23d6403880b12250ae60b082b90499239e0c0801d030d21e61d785870a8520c610c86908ddb1bb430a46d9845e1b623b4c48b11111b6605083cd0db10aee0b184310576093237fc09b07ae1852379c279103e0b42376c50f0db11bae18088f48db30c0411e46c5854e0b4a2c8c48309f501060208188831f18fc0c785ac85f30f342aa401f803e0be2206c2ff11320e8421986eb06ca078c206832b00e20c5c188803d05f110d611e850f10f221d2180c6131002205c3508266859b117c0b18435086209340f28071030a049c1664185830201fc0c242cd88be058c28c85151062093421881e5086a01c41ce854311e20a4428b8513059a25f415383010432057c0c08187003a0b9a180c28f060213542cb84ef030e00bc2c886c50dea1bcc37687010dfe151440745918e8e26a42c886db020a23322c8c6d913121da2180c33108fe09c60658270859b09840b1824d08be10c40f2843500e2145428c85170a2614c4478830105760af42cd859905960b3426a818708fe010403c81bf13561f242c8822f11cd16463a185910d961cf44af874a91cf26a411e88010d42239c3ed49ab8d8a1bcc37486fb0dce1bfc050848b066526a605280990dad24e60eb8938934f051c09b82e7086507863fe880b046e14242ac41dd83ba) (ReplayFast.packedGroup 6 0x1e4c48d85150ed6145c28a85130ec21a12122c46b07560914238853f04b2150a29fc51500f214f44da86f28a7b145c108446b8f26091423885170a261dcc3e2825910f2185c3e84245829e1e4c12282df123614f2122c3ab048a11ac3c985850a86260c29ec7b10a2e14543b287c8885b0dd41ccc575099201c2122c7ad0f4a0ea43d68793029e145c28987a50b0e167c48d414f829e117c122853d0ba50916122814f08be150c4788792848b09640a7c2450f2616244c282450f2616240a7842d0a8509160a78793048a14fc22b84c511de0e642a1453f829e09143d6853f0a860ea43d2453f848a1eb43c987a512360ff44c442458f2616142c387a50f59053e12b85410a7e145c28a851300f21f741228983098a1eb40a786848f63145428987da8f4b145c28a8513029e1f22122c431048a15d23c9c5150e511e3e3b987790ecd1e1603c87f10f8e1de6050878e870b0e1442747618ec21d964da87bc8ec3185c3e247558c2e1e52394c0790fb91bce3ee85870f911bae0fe89588d77131421846178a061a7c30985dd1181167e1fe886b0ae612bc1ba45798142140445c88ab0e5222ec2d181cf0c66254c0bc44ad89b6100c0a74371923a1d84381414f829e1c744da8710829f08d427e85030216053c09d89b504061e9435d8779115e25641b884850c521ff440584ad0471053e3f487c50406053a0ebc8490e5104960eb812489df075c37944d583ae2292200c1d7103d0e960eb87648427075c109439f83ae24b2002c1d70009001e0eb80068723075c48f437583ae15e21acc1d710bd083e0eb820e8633075c44842f383ae0d62177c1d710c901c60eb8070859f075c3fd423b895608ea15dc03d05de0dd418c423b82960bcc21041ef92e622c203cc0790a5207bc38d852d0fc2058c11a85010a0608ec3f682bb071a1a7c29386131002115440b86a1117222241748483059b25cc21042bb8a5201e4124c70f0f8508ee29480790da1061e0eb880280f301e42968187074a0ea43df87cb0142092428084fd059d061e03c83a900f226c41c8414f90b61a7a03cc52d0d3a075c28b8079030e08ec12c898708be058c16689931376150c28982bb0f821fa40a7839f0222020447583c5082508ee0f7822d8a2a1c520c3c1d700f2145c29485630a2614541c88259045a117c0b18543049a07940388185024e061c3e087e90f9a167c05083cd10861bac3ae4187824e09640b1845f045a140c2778187005e1ef4050823a872307bc28b85130a0213f438887130e3a0284167c3cd0c2901e60eb81ef0a2e01e428985150e2a09644c3822d08be058c16689930ba6093415d81e5073e053c3fd8185024e020420983c5059e185c3e242cf8a0602843aa80878a020e42040c081010e061a03cc1d709b608d428b85630a2614543c28259045a117c0b182cd0802150c474824d1006011416582cf123e061c473807909a91e160f787148c1f206444441ef8a52183c3ec851703dd185e2818885046d183e29081ef8a5a185c0f7869c8493144c3f142118a2a1ef20f7c1ef0f7a145430b41ef8c2e145430b816b0ac608440f782490f9107be0eb80a103de185c27e85030f921e642cd80370a261e143ed876100421bdc08982870ec908463c984db0c2e05ac2b1840308021e6430782110fb507be30b81ef0f591e4e30b81ef0f261eb628a876a8f27185c296869d0c2e144c3c987ab8a2a1f5a307c3cd0c1d1e4e30b82570b32115c28a854307521f6c3de815f0f921e3e1e689068f0b140c11dc82904751d56412823a8c2f14a43e186170811191e0eb88d08c2f14a43ec852903de1dc428080a10a061a7c309881711ba1f3c27e80210dfa044c40086a1065a0f1444484830a5a1f8430b879f0672212c22981650fce19bc24582f10e6a052c21046178a061a7c050840d8c2617743c141ef8a52140c30b81ef0f661e2c36087550f861a7c206861310021f9c40b862b0d4222241968483068a0f244ab84870c8e1cd23bbc7830f3d191e29487d90f2614b429487e10fb21144280864708411d5629481ef0e1f14843ec41ef8a2e14540f780370a06057c3bb87bc83df14b40f7869d8a2a1f520f7c1ef0d0a05ac2b18249093714543cc440d8c2e13f4281869f100218ac35088368493193422e83a9093610341248542881b117428b851508191a1628a87c88c9b0bfc02146178a5221f428986168c8f0ba445c46178a521b42307c0370a02028432683908b63145c3de41ef8216140c0f785b1058e18a43fe8617047116c6294860e83df07bc294816f0b62185c307c60f0fb1185e28a851702bd16c6085850311c110263ec84078a361fb20f7c10b03de0dc62818785058d0ce63f0879f11661f620f7c1ef0216140c11b8613100219b431589230aca101c19c840883df080410181ef0216140c11b861310021774336862b0052232c491829b0aca16c4204864712f20dc2307c51b0a421fb4306c9b50f85174e12c89b10a8510de25b85d2821b04341b2c207058d085e12a824c8037085c00d436184a2090a159c4e10585075e159870f06c20d940eb87ad02c610da0ebc7ab0a2a075c41f87b488fb10ec44643638912156a159c2b30f6a075c1f7836106c60d94294852b0f761eb423e857c89db122c2a940a3814608fa268c9a70c7d12b64c68091134d075e3d5851503ae)) (q (ReplayFast.packedGroup 6 0x9160a7851b0fda02f43b886c10f161ecc0b8807902ea0ff420180310a02140c26c875d0a421f0c050869f0c16184c4008083102e18ac3508087067e0f2407687e71396119c12240ed89fa140c076891310921a4c3a982c302120a4c41e42458af61ffc1ba418f81fe082a05ec0bd031e0914166803102c611841c284c5072e12b4280850307561f043ce80a10d3e14ec30985dd102e240c45c43ab8c3200c428085030f2a1a7c3098801102e1a8445c891305d2120c24584bf0e4d0e5e3d086190fd10e16018817108c220cc29d899903dd0b362908245031e00c444e82cd098a12b2166c03102c609142408430848b063c05e803102c6108c0a78079046a13f428187b30f161fb42cf87c30d3e2004350852708aa10c426287e705c2155442483c90a5e18fa0c7c0bd0062058c0a780790a02140c3f787f1048a1f1c34f853b0c26200421c88170d4222e448982e909060b343ee40bd88d602f4018817102c60ff423085810ae6131428d84ac817b05c423585810a9e108c201814f00f2140427e85030f661e2c360851d10d614bc3e18291056a0dd432c80a10d3e1d74039860b0c26241c041881704c6099419f83b7031e02f41ec41758fca1fba0b8c031075605d40b8852b072e15043df87cb0142095448383cd079e1f8c37c828b070915062a0839782e214ac1d580310c2e1f2c0b183970f9a14ec22387c911661e5a30bc1710a5605d431987bf0c2e1db2319c17102ea0eac01881630c661e3c30b87bd08aa10c4262865a8c6718cc30b88a88c670eac018816302e205d43b3853b08721aec31987c08cb71f0429d8633888e1ef445987548b0703dc45343858b060e122a0c3ab0062058c15782168a7f14843b541758b3e14ac0ba83ab0a7e1314018845b112914fe2cf8031113a1484256c1ef0a750e5e22d86ba83df1f5c0d9c4470f3103860f787dc806301e401880e10e3e0abc0d980e1072e1e94388439781c21c4c3bc80e10e2a1d94070c03101c20abc1cb80e1036600c2070c72900620e5c41080e08367163c43540e180f2053c3f784ad072e00c415e8503036614843e380a101c215e438081130d3e184c2ee80790a421f1c050853f074e1e0c3d1453f80f2053c3f787e5083614fc2a087a28af31404281839e8a8301e40a7887b0fdd14fe459837f02ce01c20d9c079029e1fbc2ce81b2895b0e5c018882100620e5c394882100f2146c3f8444d829e01e441087ee873f0f5c4764397806205c41cf844d0a7e12b4295887b0a761e6c1cb85408a7f05c41cf844d095a14ac29f87cb0de624c43e6453f873e1de422644ad8a9e0e3403c87850fa511360b884ad0ff61e4c256844d0ec205c2256c171095a14ac28d87e2895b11340b880310a360e5c49887e8889b01e44e04415889a1e621cfc39f02e21054018852b0f7e0e5c49887c0882b14840b8852b0faa14841cf841500620e5c3eb4415926205c2203c007000a196a1cfc079048a1f1a0b8c14f0f9e05c40a78406872f16344494171829e0922018c53f095a00c429581710e2e0ff429d839f0e1a111c1cb439f90b21e221cbc99f0e3105d629087d482e300c4256853f02e20e5c1fe852b070e1db20b8c0310a5612b429f8171014224c40ba88fd120214ec1e2863301f210542a08845098a0e7a20ac579082918ce28187c511c115e62c5896b0fbd0e1e1d3888e82eb12b401889310a5614fc1c383fd02ea1f5c2b984c50fa905d6295877682e300c4256853f02ea15e40b887d10c661ef41fe83a30742267c16f46338a5618cc4cf87be8c670ff42c583a3074218cc16f47d18f821ed629087d682e314ac27e85030f6a162c1be83fd074e104420c83c501f21554353862f105605c416347b58f821ed43ef457982ea00c429584ad0a7e0e1c2bc87e3133e1fa23dac3ad12d115e629583fd0ae614742bc4777870e0ff428d87e30fd218ce22884c50af6092c21845798f7e13143e043878b02162c3f44175926200c60a787d9029e1dc43da87ed0e361b043c587b3095a100c29f80790a061f44050869f120e184c1e285dd00621f9c4e583870eed00c628085030d3e184c40b88b905d202842ee88fb10021a8431586110b6a241c1e483d50406246442482c7122603bc30385a30af2120c2e486330872112c21081cf05da049c01881748fa3053c3ddc5210f851ed60a786d0895b14fc3da852b095a1c4c29d84390ee7113422489630f9912b63b984ad11521e3a256c773095a1c4438a89b50ecb146c38e44ad8ee6200c25687650fb512b640187b50a561dcc29f8503095a1f443df87bb10f61e52401c7b50ee6140c28d87d10f791fee29587d48fa3042c05088e50a7624043e2c173058d1eee3e082ff13351ed63b9814f0f9e1f0c203c7d9029e26d420347738ee61e9629087148ee714842cf87730f2721ec3cc47738a561f5429f876185fe14ec21c88ef03611bce22c889a82e308dc0b8853a8b3f053c3874541889a11243ce453f829e01e43f7871f075614fc43d87a28a7f01e40a787ef060614ec21c84490fba259c3f5446b80f2228a1d5c0790fa609143e389b51381091603c85210fb9053e3c9814f048a0b7c48d846a848b0eac12287930b12053c28b851308d621ac1fe8359074215cc1bf881d095d11ae28a87c90f62145c28a85010a061ef405083cd11d909160a7824505be) (ReplayFast.packedGroup 6 0x614357812713a508b600781298a8a04a436a81918d520332094c0a10a8a12e436a86af0d5a18bc40589c90586064416240c18d1a082c2688364805717d4015408b90520332021c51310e208b434b86d30912030428a86db00861ea43c082ff09b6022a060c6970912021c24d84bb018214543c040c191d60f1417c80a10da6165c1d485150d7e1bdc060810708ea1cbc066897d05e60e0c088841a81831afc01b80a1053203042f0850f071604bc09485a911c1030617c86f70d7e23ac1e28291052e03044be86530d4e22e444482e9090617841b88281127a270c0a783771249178601b80a10b9320a4456408b81421f5435f808a8b53169c2684569890622222b3c5d90169155e081809b0e761a3a268c0ff127d122643884890f55030631780c0891308b424484bb8a2a1ea2244c0870a8a1a5c050848903c2246425b86290ffa202c4e4869f115a0b841e482330a2a1e0435f84d0891314543c086bf0b3d0da628c8746846f1ff44058237109224120bcc03702f10c760848947006616a20c8c2e1079207cc07f8190801f151414c829b001e081c38585af0cce063c34988890d3620d417e884083231a4c10385c90c0207f44bf86070d361a9c20e847910560644118869e831f02841e4818f1059003e14d8299014212e42a2800f063a0f5424489c90aae1ab41b487631081003e14d82990af2028425d8109058e18a431587670bb6003c05844bb85360a642bc84b90a8a1c2c2d7864b031e2604242884912e21a8c21e85d5094b0dbc272418f81420f242aa86a70d4220ac43b869f10de005c346408b811611d4083869f115a08c40978609058a25544a3818e81171514369840305320a6c1dd83d50792022c100870b130216bc25d841d0cce178405085450949022e1dd83c907aa0a6c14c85450116159c084870b130216bc20e86670ad217860978129134e1a34105838b0a2115a605085450da6100c252c23f0c1620d4252456787760f2414d80a10a8a1b4c20182c710ae189c314812f106a1ff42b4869f0d1a197c17e408b87760f5425d856701150eee05085450aaa27243538629018320ac4a3869f11fe22b2045c29b05320a5c05080a30a8a160408489810b920f241c485e10aaa1a6c35383bb10560304045869e8b030b1c42b8629025e16022cfc20305320a6c2cf476d91d60f54050897505d61d9e40588490b01118608184608ecb20343474761800a1d561f380ea8147151405186a70d1d01062378213008205840c0404188de084c020807080eb01d410447298c8219ba393c3c90aa9169649b85a48e4b067419889328e3f122c4bd41cb8396082238bc94b0e891c3628c87ce8de724243a746d3871a149c36986f3113e1d32379c38d0a4e1b4c32d46ab8d561bf236ec2510e291b4e28c86d28cb31cd432c86fc8da7148c35dc89f0fb11a5e28c865a8d071bdc39781250cad196e28a87468cb30494355463388ce1f6230cc5230e29159629187d8869b06ec348834c839f073c21341e7932a079a293c5650422149a30bc80b132a1602304c5450c4e18a441a880b139215ac44483c907aa12ec247446187ae1182110c2f304421a4223ac5450c16200441a862b0d4215ac1628955128e222419680ff0b920d1423a83c90c0d159629385650d09167e2bc8129025e167c44486a70c5e20ac4a3820a8b3f028424484850b0218a44a3820b107a20041e486a1065916063fe89c904720f2448245798a8a0284456885710020424350832d05c221244c745658aca149c0438515136a1f6a2b8c45f0ba5159628985268a831a7c4e388ac8413182410445278a4e227c3e14527897e149c29b87ce8a4f149c4da852f8a6e1fb2293c5370dc112fe29b86d08003000433344ad8d1a08da24cc13d0485120603b840a88d7025c4b04183827e060a230c8110659113642287e1088a1e7a210c1250cdd0aee02c80eb01ca009c1df82ba814718bc41580a2820f04b442a8696814703f404ac0a30466025207ec95501fa0b1408382c687b30f4c4e442f987ae0be21dbc4a1041e070a1d5c7fd100e1a0a091c1db0245041e100870a81fb03f408385ac8147269c0518236867f07d439242f9814a1514010850f0c2902f608584fd079a203c2b28838806300c405e852b0dba0cfc0b180310db602f401882f9116620cc36984c50c321b7a19fc33f00621b1a1cbc1cf02f10e16135834d832601c219fc0310db600c405e82f9067e1b7c2628451113221ec369433f926202f217cc0bd0a5200c437142cd84f21d7215dc34d07d1091624f84910bf904de0a381370cdd05d625584990bf905c62c285870f99053e00280070cad03b627e82f881c325bc2a940bd80621b8401880878a2a1b6a03cc2bb0bf900c60438171104202f4043803100f209543f28163030e038205ec087089a05c2043c0bd010e14ac3ea80bd010e14ac01885010a06146c3f185210f7e1a7c29d8613100210e440b86a11172244c17484830842051c4d94087829e1f640a780bd02e201e40ba83fd0806140c28d87ed048a14843e180a10d3e184c40b80ed0fce272c26184c9010e15e41e286fd059e202420b837506ee15c42fe40ed8a06053c3b8851b0fda14843e1869f10021a84315860b01060284360878b0f6600c427e82e10042244c2aa86fd0906122c1e4873501da05043ae883105e5)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac083c13d118a1cc2068c5490e4d02460928090818b148c35f40bd8dca1c0c4e1893d01d6016c32840a38dca0bcc3814091892a198a03ac22f0a222052026c6b70c0d010e1f3814e806b227c007c3b90a36003a011c09b0b660b12007c3b90a4200d43f683b90f86003c01a80c50f661b043c580d100861d74291874d0062028401188870122205411780ff02120b0c30584750179010e01a800f01a2118437e80c50fce148c3a680430e36008c39a81410441008e06880a1006a1ecc360878b004618a43fe880b139215044ca83c907aa18fa011c0d1006a1e2c36087b30a8a00c416282c3004603fc08481ed031e16b2021c0d1014200c401a84610dfa03143f387b30d821e2c083400f806a03143f382970eba148c3a6800f0e36013437e80750e6a050410d84a100860a0445b407581a2028401a87b30d821e2c03a810903f60b1c42b8629026227241ea861680eb034414c829b0a8a00d43d986c10f161c2c2d7818f0a8208fc307404d81a2028414c829b052e03142a280350f661b043c581030d1e0f5c353862f105617b416380d5009a01d2007c035001e03143f382970eba148c3a684650f661b043c580a30dfa04bc39a8043024a08ec193412f806a1e2c3d986c101a20eec1ea83c901420cfc08483b6817b082404181c710fd010e01a8291052e08dc3ae40358a2600d428c851701a204bc0218031017900d628b8519006a00c40218210817b1d0c3a2874f017a010a01ac035001d08b60e586e905021c820e5c27f04fa1b9a01ac743018a010c3a5852d0e9208b4326400f806a1b44007412f8e8600c4293874281fb026446640358a26003a011c545101e0b1416180ff021207b401185af0cc208fc17e8862801f04bc3f683b90f661b0406880fd006a0dc43a682e30e6a1eec0a0803102d61514062800f08ce24d417489750c521ab416282c30ad603fc08481ca85c704bc1dc879f0fda00d41b8874d0f76034401887b30d821e2c21888eb07920f5417586290d5a0b1416188f301fe04240f68762806b03f41dc812f0fda1e7c3dd8291052e1d743d986c10f16034406287e708be1bf4291874d05c623ac1ea83c901420bac2ec83b7006a23e21dbc29905360edc385445f8a8a155c06842e38e6a050414082e2876f20f42a0881913290bae050897505d6185a07ec3b90a4204bc3f680fd0eba0a5c068871b07721ecc360878b0f86148c3a6803108ea033207ec3b90a4203f211fc48d090e191207ec0fd01a204bc38d83b90fda1ecc360878b0f86031423087e70dfa148c3a680310142041e23a8107047e1cd409382218942088207ec3b90a4204bc3e180c50fce1e7c06882910e3600dc1dc87b30d821e2c1b8874d01fa1bf42f08127025a1cd4140823700b60eda1b8c12f077208d41b8444d87920e2430a44318a8a203c06843b9825e1f62171c72b046f0a0449e89c30bf9030e39a86fd0cb208da048c0c3045e00c42a2862705c60242061c10301321d02048c22f052e00c42a286270c52020c41a87fd1016099447988151112214c07a83b90122030a1f7c0310a4d0da61e68838825f14541b440fd820602644c588e1017204bc2ed868d0c5603f21b4c51706d200c402187bc81a303443704345845e1d72068c0d10d9600c402186d681870d1406143cb88821e62078c3df0bf9034628c86e0818b227c078404d8536025c04d81030a82178c385804d01a203541e580c481e303c428986d101e10b863a6871b067e1cd2078c4db01e200c4170852906c3196c3a6434d8a321592170c51909b603c4294803106e2136c07885290fb108e61c485ce83cf07b40f3423785021262119c0310a6d082e01883ee83c305ac22641dd893a19f204bc097046608e2094c0bb04d903c6021852f001f003c0218236801f151400780f10a6a0b840f0888881e3010c36087b3001e117c3c5843102521f842a280f102c61f6441984b30ad61ab43b68338801f14dc14d8299052e0a4422f854501e2158c02186d308061e2c36087b30eba1b8400787e102c6082c39a80c111121a3c24187d90dfa20cc0a08281127a07741a640c18f661b043c586a70d4218bc41588770d3e22b406080171101030611880c084170a6c14c81fd0ed215e43538131025618bc4158945041504f609e8360893304944e1826b0326065c33782cf093217f222fc53708bd126602c875488bf010c2b2874c85671bf413f87350cb212620f0c1e105650b8634d86a7106a18bc2b584df058503c602180f10e3a1fb41f787e881e3010c22f80f1046f14dc3f340f180861604078859e83c3189c41a856b09ba14d2078c54500861b4c201891903c2189c314835d096e20d440588f3065a0b841f783c90f161b0430382370cba03c417e4581808616042cfc5370e351606021858107de1e2c36087b30b3d16061f78430846f080c2a282c70c52202c424832d05c216041e480a7012e18fc4d3823688bf117c2cbc94d0e95117e22f86190e09122604f8039016d117e22f83ef00860dc222fc3ef00861f621b2c3650db510c602186e086e3148c3a643658a461b2a021c5150a26010a116c51906ca1d22021c04304590d9623685970ba5010e369804304b20ea44dd422d8fae146402186d308061f6c35f87810f521d1c2a286db014208b43ea845f04b2058c12684310522079403884b30ad6) (ReplayFast.packedGroup 6 0x9ac35986b10d7a1b240cb82f31386189402980a90ec10056008800d0206005413f86ee802b00d44a78011001a042c08180f90dde0a4400a894a802f14dc29d852b08721f2c46287730e2500564e1826b03420ff4435857d0b16077c23f834b000e01c41f3837908260e9c29d852303dd0046006810b02060a4400880c280271f4c39b87010d92065c4e189b90caa0f9c02d86988023003415f810b021203fc081803500220a4413081b5114e07340e881a10522019c047826b0e1a02e400a848b002e03444ca813d0c0e191432485c50026180c34384e3089600e200ac01504a60934026803a802f1a8c2ea86a70bde06ac00b84e309ca112c19e836f002617143254011801a0afc085810901fe040c01a8291034200bc2458261046a06d4033808f114e09b413581cd017602e403280d1132a04f42a986070b46141c32485bf0026181430188770d0e00441c98093013e201408c834b0a320232009c1ab0352004c0274065839a0744245869b0d4e1a8c35285ef0baa06ac0d484e500260cf402785c30b7e17cc2f883f502de168c0998547083e11e2030c34b0ae9013623f819c807703cc046403980c20744252401180c2074427284e3060e0dba006c0a30076003400882c70c52202c068899500ca00e42458135006a0132047c78b0efa03143c8404d858e18a4301829100ce09ac0c581ab0352004c130821b0c8a1714311804d009d02363ad87ce80cf09fc38086f5018a1bf2032c3d5091a20ea026c06100be0a9201cc011058e18a440580d10c5a19b40068291006a00bc1e685e503da03dc1f9402f8172005e3868067002b272c4354011807607d40e481fb03fa07a400681a104c200d400a8017003203444ca80ed0aaa156c0088505091a069403280f7132205cc33486710cd6024c04f86730b72201c47a80b705ba08fc30385bd0bf21a0401c83f706120c1421281a302b2088200cc6a70d4a16e433680290b06179200bc11105220e3405c870d04da09ac026808f01be005c0018199033602ac03880c701ba035c0038379011200bc05885d9100e202c2aa855b0a0e120c3c68394802f0d2c07986aa802b04440d08291078a0f341e483d5036a02e411c804d023a1c344ca826d011e09ac0c580bb03d206841c680b30bae17643018807002a120c0d281a704fa0d2c0ef847f0006046403880ab1386037406b800706f20d5404482e9005e0e4c00c838b100900564ca808f0aa61424283808d0726048400a80170359048640281190a321aaa08ec1a101720134047873a809b0444135804d0242090c28c82510e350136088826b06960132008c0d1002212342ad411184fe146437e40f382e215d205cc5190fdd019e0b8886a809b14644e585748023086c10481e6801b00ec1488035001a019c0e482c70a6e14ec314862b09fa1404403880b0bb6154c2aa80ed091612344ca80d1052e08e405c83930c7e004418488d4801b00ec01a800d058e14dc314862b09fa202c2ed85530aaa122c0148291052e02ca006c03b04c20a4401a81fd03f607d4026869b0d4e1a8435285b90bde21dc33680290dde14dc453827f0a0613f427f85010a5603cc07b816f016e02cc4c8800d011e024c11c811d07aa12341c7834302210476135818b023a121c0d2823f100a172c2fc8158823b09ac0c5823708f2055c34085c104310136485899501a2098414883d5009a019407983d5079a26540688201047209ac1918645031617dc33c8297016614ec2eb85d9100e14dc28184ff0a0214ac48985c7072605640d2811d137a113a14bc3d5079a0344049809f132a0684100826b047218fc2d38119069609042a9894f04fb09f44cc894a84fb148c488424189fa14da11cc77d0f221c1c3c342378b4616fc10cc04f0221080613f87010df61c1c37a411184d6062c0d681270486148c36e404d854a229c026861a8077028c01d41078e5a273c43540bd91b21a3a051c5570a0e235a01dc291007607241a682c70c52202c01a85370dde13f40768555078a028c05485230d05028e083811080770a4405180bd007603dc061817390a219ac2f2416f8a920f2411c403b806a0a4405e803b02e6028c130831d043100ee01d85190cb102f60518291006a02cc29d85d90bb6202c428862b058e14dc48984e10179028e0e58291011e024c04f80a3007605cc100806501ee030c2f286710c5e0b1c2f2866b10160f342ad88070ce216e433488390a0a151c47a826b016e0b740c5816f02da0d04110c0d110ea047440240c38a32030c3e74201806a028c13082010431086e28c878a8433229c104c5190d8106d636086c30d7a273443540c58b0e21aa01dc1cb0a32031415987350dfa08641208125138609ac3378691032e00ec0da834f0bf9080614880a300e603120f6c80b01a2201c2aa855b11ea0b742a383410b5505ce28c871a818b072c28c83850e69028e0478291006a031407b853709fa041c05182c70c52202c07681ed0aa9028e0478537020e13f40e582010aaa20e435385b9016e14ec0b987030e2616940514201811e00d41e283cd0221041e29581cb020d07b61e28111814624c405ec5230fba250c43587c88147072c37280a30e26044405e412f8e6e1cb43838732818b098401a812f018a229a09ec3d506c504be039812f014600cc10088e2825f023c0e582910a6e)) (q (ReplayFast.packedGroup 6 0x41a015c6c10f161ecc00682c505861fcc07f81f30e6a00ac2688801013a025c34f80cd0236169c3ae800b0841018e1ef8808809b0034026405587ce245a026c241101d00360068513001a013401884be801b0034438800d0fda08cc026404f88fe077c269404d921e00343a7800d0f6d004e01787ee801b00d4009800d00871d4411980150fdd00be01a80158a2a1f72009c00d00260054119805f136a1a12016c39b0a85005600680130e8a0f3408586b5071a0054016813b005e152c21785550d4e1a9431785b90cda2564086899d104e16ec24488be805f0054298875d001a004c1c68015005a04ec3a283cd02161cfc1488035005e0fc407b857d00c60b1c314880b03da03441f9402f879a042c4c881730ce219ac04d862f10161ba44ac86eb0ab607a434a8721045a120c048402d801a0a442c285770aea10b41ff84c30d720dec00682910b0a15d42628749096615dc1f880130e8a2644335880b0ce216e431786690ce60f34085800d12b220e4076855b03d21414241804309f61c1421c80b702da109a00ac00d00260e343a6801500d204ea00ac00d00261d141e6810b052200542a58537107214ac1f88749098a15f200ac00d00261d1435a873f0029004e0328233002500ae35080d10d821ecc01740138522031401a82910806023c03380650d821ecc04680130e36080c01584cb099e01343b6844b006e00b42fd8396809b108c3ec879f06720e9c22982ff02ca01c444b80790cdd00b6101804f01fe00b2015c2bd001a097c38d83fd0f661b04033806501420a44035879f074e00ac19884cd08fe01d4016829501de1d7417081b7127a032a016c0a1006a00b418e88a68057136c14884d303c60932009c2910806023425983fd0f661b0401a808f00ce05ac009879f074e22743f0804d0662133423f807500560a543ae826b036e0154065407580ca028414881c905261d7413581b700aa1bf408183d7058e2724314405581b6038c192807080570194015802d819a200435080d1005d00ae0328403006a1d7445382a5036e0424103861d0c4202ec16386310c6e18b401683f502de00aa026c3fd00ce004c3cf83a7113a01343f0816b09661ecc36084db00ca00342a78291057a17f426983b3112e071403781e303be076417d802b052a1d7413581b7018e0efc08b828f08260c34187815b03060c52015c031006a00bc40086770d3e03342868231054a10a4015861c805f18ac350802e809b019c26d829106520cac1b984d3038a01bc0ef804d052a1d7413581b70196038c06d8412809b0cd419487b30d82019c03280a100aa1bf40658103036e01343ae82070ea5015619a87b30d82028401a83e7082603e40268207058e1d4c314875d054a1ff4179861d0a821cd2026c0a1006a16b4453854b019a1d4c0c788010d4225fa009c3fd0f661b0403280a10eda23ac02a86290bb20f141eb86fd00ee013403584cb0bfa26843ae854b05260304009406b91d60f5c37e86c10f661db434384b309b60a443f0843d00d607140e4829309a6138c3ae893d09161cd2035c0a10eda176403b88eb07aa0f2402a8031006a01ac45380751079013603288eb07ae1bf41e283fd009a133c167807106f2104c1ce84bd0fb1013619580a100ee23ac1e487b309b600d426987e1038a01ac026407781de02ca026c32b06521ecc3608031009a229c03ac547083a01d2035c8eb07aa0f24050850f0d3e184c40080b3102e1a8407f81d680cf0a4403380c50fcd019600680670e960194034c53b107e112422387490e0a1d1c39e88690979019e148870680cb00343a682910189018e006829101461d2c0fe86950e4208b412c88c30bd624dc269405f8e9a26d43e7404f91d60f54050804e80ab23ac1ea80a10212081c027c227058e1d9c314401390920284475844d07aa004a026c78b0d821ecc2fe83351079010e109846d09f500ee10784f6805305d439a4019859e0f9c404400d801a005e01a894e801b0d34298854f05220af4006854b05260a5400c80290b4215dc1f8801702160da2014c4db0a9614dc29d80170a0203b408583cd00861a9c35086a5107216e443b866d06b600a41c7840b066e0c1c03b88c680331c1c29b853b0a5600644988619118a148c3fb40198a621f7c46285230271005608580350086072401d805f00320052021c9590a6e18a440580ec80770f340858035114e0a9430f81ed0c5219ac2408958801b003433f40398b160e62017c849027a004e41e897f1289003600680130a321eca009c00d0522004c3d3810b119619ac405801581da14da009c0350f720c8418f831b00d601a4031835d06ae0ff4435857d0b161ebc0098723002a21b437880bb0206026c1eb80d30bd216dc43b86a50179005613f89c304d6077c23f8071059e1b24029895d0ec218f2009c1fd09161394343880b122614da008c3c1019500361488035001a03e4081810b002a072c1358013052200d400680f90206042c00a8011021203fc130802f114e071407c8103021600d41c682bd0dde072c135854f138600e436482f300a600ec495868b01d6052449782bb00fe1a4201dc1cb13861b24135819705e6014c01d8523008603aa01dc523135900e6396812f09b60ff42be8071009a11fc1a5824d0c86000c12883e706f20154115841301120e9c023402f8396) (ReplayFast.packedGroup 6 0x1c2439a86ad0fb2202c0f381410aa61bf424184a88027004c233849d010213ea0abc2af0fde1514153875d05220b2c0b887e704621abc35681af1016098c2a9818b0906055c3ec40c182e2030211bc8610185030623381a709f213ec23d80c084630a4415787090fdd061e38d8187026f1dc400b86e082431b8409080170ee1048638d87d904aa03f409080f5072204dc0c2419b833606ec0e5422d8a8a1bb2115c1710fcd079e1eb8072836706cc0f3422982c6089e0ce81c684430954112822102e20b4a110c171022907d60fa86888437095407e88de843305a405c4213843a01440e1420f8722249c038402b8ebe00aa104c47102b2150a103c18705b104561c88115014508160d681c8833f0454038405789f213ec23d80dc804b1664439400380ae0d5417b80250006067a101c54b1035078623781e083d3065c2bb40b984ee02e4169811505dd06960ce8102803f067407881ad020e040c0f481c7062e248400f410382e2040a03bc099034901d603b8074840301dc40241fd80ee20f20fdc077091d07d603b85aa83e701dc32241f180ee16ba036c07700d9070603b863e823f07043e140ef823e03ba0dcc115072104d63328007000a04d20d2c1f9025a17fc2534143834a0c4a046c64705b500261578008809b163411282d2801306e421c843b0072057412d82b900e2088c004826900fa01340c481430cad00263eb808d001107b60d28115028d01de03b87a883d3041c0d6831083cf065c1d0407780ee148c39f41e5834e0d620f1c197119107860ce84fa83bf250408a831907220b4a081c11500e20c6408184f883b30af44ad40658a9a019200dc2bd003500d615a80348147095405141338b1a04ca009c5950025075e20183b083ab100c1f441d388060d7a0e6c40307d5051e20c81468397105c0a341c98822051a0e3c41b028d045608a8146838b0fe40a341bd87be051a0ddc3dd028d06d61ed814683670e8c0a341ad874e051a0d5c40f028d069e1c18146834b0dfc0a3419d86fa051a0cdc3fb028d065e1fe8146831f0ddc0a3418387ce051a0bcc3e5028d05d62c5814682e70f8c0a341718b3a051a0b7c3e1028d05b62c9814682d3166c0a341678b1e051a089c113028d05962c3814682c70eb40a3415b863213e2009c57f0b26004a071c10701c505661d7814681d30ea40a34077846612ec3d940638a2e018a009c233002614fc03b40a781d2269c05384ac82af05040dd4147828e1c5a027c04f0af9052639280bc828f1f2411985150f9d0516052839e81ff09540a240fb81f61654112849301fe13d20a2c27b054e09ac05186c503a6135209dc39105b104e616a81d509a904960ca812504e104d633d800b0ef6148432b413389920ac42bd412f87ae0294097823d0c26200440b86a10aa104be284850f11a5030621180c0809f108c027400d918a0032091c42303c10486461800c823b108c091411b8ae2003208cc89d0019045e4b9800c8223257c006410d88462112085c167001904260b2800c820f0bfc0064103898e003207fc4c1001903f60b1800c81f7116c00640f588aa0032079c45d001903c622c800c81df108c0b440ed8846134a071c4330019037e262800c81bb108c1f640db88460b7a06bc4510019035622b800c818b108c23940c38a9613b2060c1e507d9003600687490d3a08cc3f040bf87ae0eaa05ec2a704d502ee0c382d081730b6c16a821d05dd02ce2a4844c813b0a9c04e40ab84f202cc087840105de02aa059c2d505b608a417740b1806e03f200ec01d011102ae10a82d281530f3c46740a3830e0b6a006c2350019027e0de8070813b095432040938922127c00240918466252439c408f8a9a063421b408d828e06f203fc44502f101e620688ac80ef0fbc3ba4075840a07c441e4073900e202c133406b870213e2034c2a9137d019614f826501ea15b2031c00f0f8e002c37140618ff2222202fc0310a6901561948331096101360a28467031100e6127824c806b01840db402b84661d0a011c49f09f5006642988191029005e00b8517002e145400587bc802f1f643dd800b801600d400c801704661d4200bc00b002d00660058013806a004a006c7d50a461d22005c00d0466002c02686f2801b002c3d88409001701340058531001a08cc015400d809a002c02a806480170134005801900bd002e006854f071a0ff400580c51236161c1d4857303ca01c4257842b048e150a005c00d009a1d34011800a801b0134006805f009a006628a87c9136a1d1a006c04d0b160ff44cf899910d61324006891b05be091c26b400d801a1d3436087b30f16028400c810307ae01c403982b50eba152c066822f0c16184c40080830b6e18ac350826504c6035407d82c10ab202fc0e38477068e20f200cc58b11921bf400c8038809b147c29187db0a461464031804d0fb1018e031852307fa0d343eb883f0a761f541c381b280c7148c031834d009b01343e44063869a0156034858b133213241fe899f00e214dc29586f9059e018c02a4019859e006407888088047040c006802280730dd401c40698206003429b84fd0eca0b12033c4970946124c3eb4065809a08cc3a2405580aa2324203402b8e9a01a43a5400b8dfa1f9c360878b0f6602842018035005618a43fe880b115a033409e875d0ece0ad400581310842))) (q (q (ReplayFast.packedGroup 6 0x44c2b08023034e13c41c882d6807f146c01f401f8a36007c01fc51d007500ae04287bc803f0044368802b02da136c01f801f021a010403383190265007e28d803f005601ec0b68715003e105203dc4390a36010404f84150e2901062218714807f136c01f80fb094600fc07d8225005610e40b684fb0a36063c0a7403f805605b426d844100ce00fc28d8798807f08940f0402b80560044368402b80562234021402b832e00fc015816d008207942bb403f8abe00ac03d81a706b200fa03dc02b011e05b403d819f033604bc0bc851b029d01ee10a8756805722a403d80110a3a00ac3e1409181221dc2053c00f0ee102860d98042805f182c34d802e813b054c0124043929e010a04bc1730049021e405802e80fb058c098822680c7044c012404b834a0b5a017c09701a204f442480a70381009601286ef0df9009628a86f6804707140e54015831e008a001c22508ce0954022800280230054008853104ae018c3d64015810e00543d88025005e1eb42cc85170a2a084428c83cd0cb6028417c80190155009629e802f0f5a166404e802508c611b438a803700961a5c050891d0b91012e012846d08c61c5401b878108721ec400a84db005e1eb42cc85310a32032c05c807d0cb6073c37b80a10eba0f5c0a283ab0d3e238410183890c72182c07c804b03f6020c16c8477052221fa00ac0110029009601787ad004a126a03ec02f0f5a032c0a9807c817300bc3d685990a62146406580b9068a196a058c12d020a02c2017c011005d02ae37b80ab12f901ee00588da805b02641ec40118a2a145c01d869704ae00b42c2807b046a144c008407b8b0a075a016c58501aa03842a14011805a095c18c8269134a213c26484eb00e2100403d82af04ae15dc008824d023a03bc0db89aa805b0abc12b802c83af095c4d741d180121c6201dc7bd010a1daa01ac03b0069073e10c8034817302e401a41cd842600d2092c1250069023604680348343076401a406980d200d202ac1a100a9070e11d8034837f1b2401a41af874a00d20d2c64700690656144803483270d4c01a4191926e00d20c4c5eb0069014e029803480a3014401a4187841a00d20c0c1a10961016602c803482ff065401a405d834201720bec813006905be0df803480b7016c01a4161895600d20a6c1a1029905760e180348297052c01a4157843a00d20a9c28700690546140803482930a0c01a4033806607da0a0c3d711d504fe3fa811880131eac3f38009113e1faa004c7ab0fce04fc36f87b50f82002c3b782af0dbe1ed43e0800b0ede1eac3f38009001904fe119874a8037006c01a4139806e02fe05f8566826f064c01a4133833a119427d405784f6015a098c19d01e2040a097c197008104ae0188364824f128401a4121801e1daa088c007000a0b9a07fc1f90e3d03b6193832f03a903862c280d50221032e10f8034818709dc01a406984ee01a203ec16900f902760748542810317443ac405784aa0a9c0a8824d02c203fc02b809d00e2088c16880cb029201ec197813f010102ee0e881ce80af095402b82a70175030627486ce81530f4c467409f8b2a05bc0d28228811f05d40f1408580161b6a03ec11305b501ce0d681c6806b254401a406f82720b4a02bc0bd0802076c46f40358e4208cc01a404f800601bc107404d82e20782025c34106760c2a020c58d0266067c0e5403f82ea07a201ac7350a2a1cba009c547096a0382000c5650001000e0b8819f05b1000638d8121030e04dc00982490e9a05840a986e1109a1fb400187e7006a1fbc01f819f00820284360878b0166012c37e82870e6a0b3424585450972028411b80c3053a0a7c199869b0d421a8c098812b106a21dc2ea884100020f5402681c103fa080431a81ff08d60bb421e84e2809b107404740018d9a00041da404b8a8a12e4050803107ae079c37f822d0cea142c3ec8127084e10f448a879e80830954168811505220a9c3ae822f046e055c39a403f8fda26d43a64035909a1fb4370874d0142058401a8167079a0c0401f8127086900fe42687ed0dc205843a680a1000600d40b383cd055e1f9c1c68255007e100427782d10eba0a1c2a5873509161f6448a879f01b6075c1b583a107e2101201fc74d0dc202841e680730cd60abc3f3838d02c2095437e80ad020a21742b7879f07e2013c01f875d09b209cc19880ec807f0f3442986a70d4217b443b8729007e012a01ac2af04aa15dc16c83f101f210040cf86fd079a01cc3358822800721343f6874d071a05740b0825500ae0abc134858d080201c437e80ad010a00d40018728806b049c0be8591025d000e12a82690b1a01c403e807b010a067c20081cd055e01340208189004e119c17a832906560d3c0658003006a0a3202bc24b109a1fb402b8171079a1b843f7874d0142058412a822d024e1ca4319809e80af1fbc42687ed0dc21d34050838d02c2095406083cd04960b6407c8401065a01cc11686fd015a1a9c350866b024e1ca42f688770152012c1b3817f00ad030612a819f05b20e4406087d8810315740e140138e36061c09b8121069a1c3c3e1874d023e085c370808105220abc153875d00261f9c3a687ef03221c22009c39104aa004c3ec40818e9a0a9c3ae82af07220a4412a87ed01021f6423380c10302049c36c40818fda1fbc2a687e7046e) (ReplayFast.packedGroup 6 0x6c04080551002017402640558022003c02b813f0a75003e008805700921f64007807f0ed50046024808f0fb600343a3801b0e2a02f400887d904161f5c0b886db05f21ef402a80ab10021a84196888d078a01f202ac057001a1d1c04787db0036012438a80110fb20be43de820b0fae02f40b880cb00aa0182008c0bd00ae012404787db001a1d1c00d801104ae05a40ac87d70a2e150c3de80f307ae038436d808d12da030c3ac405780921aec00d800d0e8e015c05c876b0db6026404787db0092151406881690a2e046c3de80db03ce03a41d086ad108d015e38a80570db6028c29d87d88147006c04787db001a1d1c28b81410f7901fe0b4825d041101560ce8163036a015431d4049817a00ae097807e803700ac44f801b001a1d1c04787db0fb2010636d89b50b61006e00d889f0055006e020802b001a1d1c00d87d9001e00443b580a700c605a435386db0a2e028c41587bd028e03343ac4041803600343a3891d00820122030c07d11190106015801b001a1d1c04787db00221f5c28b815f00c100ae0068747006200ac29b87d8805716c400687470082023c01587da808300343a38041015a0296097806301fe09541034041817a00343a38715014a1f64020805e814b02f407f812f003600343a3891d0e2a004412b87d7014a07e43ac88b50c2216d436d86cf0f3205642a1843902ed029e04787db12222222052c063025e040c0a382d4812f040c0a3826a803700343a380a7012e1aec28b801a812f1dac04b80eb014a1f6204bc00d0e8e01243b58097021e027407d81a504ae0b4a04bc00d0e8e025c024c2330fb100960248070803b014c04f8025018e07540c9801d02fe03b204bc76b013a06ba00dc08f0fb6006c3de800d0e8e00ae4da86da803700343a380a7003603043b581710fae20fc29d81b1005607ba00dc00d0e8e029c3b5809d00c6012c060876b00c6006c3de8097013a045438a853b00fa06c200dc76b011e1f6c00687470342006c3eb820b0e2903063ec80c1025605a409040c18fb200343a380ad013a018c0d740bd8ed602e600680a70e8d02b63b580a7802e1b6a03fc03f00fd029600682330e8d023e2a7800d0e8e08cc441408d811a06e4047400d801a147c3ed400d801a1b6a01cc071021e0b5a015c1190e29003628c87d9007200ac3b585370a76227c29580ef01fe00340d8871480fb110c03e84148073029401c803f005601fc3b5404183620c64020403980561dac01c82750eb2152c0a283d3020a20e41f880a500fd00e6015876b014a03fc01c40a58a321aea049c10f00e1023e16982d5030e067a03ac36b01810106056816b08721054020819d01be13e2024c11d0091015621c888c80a303ec02a401d80a20d441a4801d02b9019e0a581610399015606f80ef0261012609b826a8087111c3d0843b0872038c224871d087603f2015c5250055001e24880930222001c1728310807700ec44f803b029203c201dc011007603543ec403b802200ec05380490fb100ee0a683bd004e007c00887ed0906010c01d813d06c202e405e875c80930044024801f0fda05c424183c5024e03541de81b5029a1f0c02a8361007601d40214055814a080c3ae805510021a842ac8545020604f202ac4a70001012600f80110fda05c424183c5033a01541b0804901aa119429083bd077e047c101875d035a023c0f6819f05de0c6449484f880ab05c40ce803b00aa11940ad40558a4a0d4400f813500ce0154067814480eb148c03a801102760f2c3ec413b80ea14b4299804880eb0d4400f852502760cc40678074827704ec06b8351003e060409a413b849e05c401d815b02e213c40d581a70275052645080de8077007c01d835108f6148c0c0403b807604d60a480668077049c23d8351026a06d401d40fb822601c2021c0ad008503c605680fa81bb0e4415682c9034e037427c407f81fe04f203ac14500cd01ae078806a8027151425c88410daa03dc03a843f00fe004c273815506da07f207dc03f0085039607d8130804b039401240e781ce00920a7c183004905360de802480a7014c012405980b20092087c10f0049051e13c8024828b0a14012405b80b60092063c0c70049036606c802481bb158c06e40438ae6010a09ec577008504c62ba8042825f059c021412b82ca010a08ec2b70085044e158804282070aac02140ff855e010a07dc4c90085037e06f804281df163402140eb8b12010a009c4850025026e165809a81c310fc07f404d844a013206ac0110489015e20a805681a300443d540bd878a06d44d48202810f1ff404340178466005a037c83f0fad00e6127806f0071002e05e800b025614da064c151004902f63de85230e8600c410885370f8502e615a8042815b05d402140ab8132129a04fc0eb0049026e1c882c9034e13ea030c48b00c1023e0d681c5028d019e127817103bd0176350856880af2744024c0110fb100fe0cb8042804f004426d8171014e272a00fc0110a36007c3ec40238b9a009200fc067003e0ca40dd803f032a008c0d3805d0a36147404782f50a3e02b404d827b017a015c0388199029a0124013832e8137007c0dd81c50786019c06440238a7605b4047801f0376008c01f851b08720f2c081408f803e06ec0b6819d010b0714102407b813602643a1406782da007c0dd803f0516)) (q (ReplayFast.packedGroup 6 0xe00680010f5a22843b8400180d6016400680050022001c001879f06c2036c370800f000200dc009809900ee00543ae88150c26177400440138002001c3cf8061004a1fb403381f9025a122c2fd86030ffa06a445a818b007d003e00186e1000e1e7c1b080050fce007c3f68001001e015c04c81390f8500460018409001a000c1b086e10002001c3cf878b0d820014008801b00ae1f0c08f814100521d7440a8019010e02cc40083d50bf61a1c35686a11092004a00dc0e10019004600186e1000e1e7c000803706c2003c04c8057017e1f0a007c0030dc2001c3cf800106c2015c3e1811f001e04b403c400f80061f9c002805100fa032c04e800f00520ab41c881a700a600d40b7847f02f9003e06580488013028403d80b480070014015800d0006110c4464003803600340e88007001e00140048171000e000c110800d01ba023404d400f821a2232002c061001a0084370800f000e1e7c21e8361003a1fb40008005091607e40968074800b0034003879f06d61b84000801109b605ac0628005008a1d72008c02d0cd602a2002c09d01fe001c0118189032206fc0088005012606940298047064e074c0444021801a20fc007c06100421fb4003879f06c20074370800101fe00dc00783d30132041405888bd11c2176411785e70eba034c0618128801f003401086e1000e1e7c000803702461f9c1b087ed0f161b0400e82bd004e003c096875d111608bc2a5860b0c26184440080830bba16d4350803302f607ac01781f100da18841518263031a068c2ac83d1078e07ca017c101016d009e010801d00810086119800d0a56001c29c873c803b018401087ed007a0072010c233001a001c39e844111190076006801d00ae1c444cb87c2803b0034296816b0a6e0002003c06100b201ac013802b000e1fb400e80430fd1007600680070fda1d3c02a802702e20674026803b010a025a003c06b000d006e41f800c802b01a40254007800e009c00d4007801a015c013801d057a14b42a28007002a00c4360878b0dc20d843e1807b065a1a6c3538673106a20ac36a8841000203dc21f802f00420254286861d01760a82018c01508fa003200ac0070a8a015c013801d006200540ce817101020cb434d883500b600340b8852d03920fc418c896509f100563e082f90b2d001e0068057003a0f141eb87c3000e11f43e040078102009c0b8819d0062071c18c84f3010a00540034031835a009e02c802700721fb2013c06b003a015c018804f004e1834370404f801a0d844cb8704806305ac01c8000804f00344d189970d8d007602c806b001a007402787ed0062000401387e701c2006a013c063004e0674039805b80760c64055403186c21b843c586c100ae016c3e1811f0fce0004014875d003600be006881510021a8411780310a8a25b401783c907aa020c41a8065108221240fa4029854e00a202ac71d0886017a027c04f0466015202dc08101450156006801d00c61c140528055107e074202ac00d04aa0174026822102e2089404680dd05b1013e4cb800c803b01ac00e80390fda00f637089b506c100e6450800c803b003402b88a10f85003602c806b0019005e00b8360801b018400e8361001a00e400e8001025a1e7c02b87c30dc2047c03c400d803a0d8400b801d000200e43cf86e1006e015c3e18361023e0034153808b0eb9003600e800100721e7c370803700ae1f0c1b0811f0fda02fc00e80570f8600e43cf86e106c2000408f800d00521dfc3ae402980c602740118191005217f40a7805b034a023c02a400d803a1fb402b87c3079a00e43cf836100021b8400b811f012200dc3ae82a70186064401e806f0fce177c0a080f9004600342fe403d803a0d8400b87ed01221d7415380c30322015c3e182f9004600a42fe804f001b030c0c4800d00e100e600e87ed00720c0c19c8107035a042c084866f00e201fc01e81428073007401c836081230074022c6e100ae26dc3e140398dc2015c306401d80d60072002c09f0009007600e80570016024200ec03904660112006c157001a02bc00e4045808a029a01cc89f0466046401c870512621d2a053c73d10f61c12047c64f02b9011607e80a7008a0954038808f0309012e0cf804a814705c40ce80cb00fa13ea037c0df014603bc03e80cb09e9012e09781030186012a004c06f0011005e37080170ee1010e021888c80cf04b44bb400d80ce0032003c0070019005600a800c8007000c006402980520032055c1330019029e07a800c8147035c006409f8386003204bc1dd0019023e08b800c811b1244006408188ca003203fc2f1001901f6093800c80df119c006406b8a460032030c51b00190176234800c80b3145400640578a420032027c09d021e06941778071026e013c0b74055813e039c02c80c7024a19ba028c1690455013e06c826e808302743f380ff01de032c16b810f009e01c201cc0df06320102007c31901de040c0a3800f0071013e08980e48093018c04e82d6807f025c3ae402580c604bc04e80ff0095006e01f812f035a07b407d813c80230324012400f823a0392006c08f0fb6006c007800d0e8e00443ec89a30db50106077806b00a10046007808f0fb600340208746801f004400780bd04aa012410d82a700de08940274049802202f436d808f0fb6012402b800d0e8e) (ReplayFast.packedGroup 0 0xd6000c0008057001500060008059002d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457980 : (runProg 6 (evenMask 217) (s2457980,get4 s2457980 0) p2457980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h64 h75 h91 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2457980 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,(R Z2432 u79 79),Z3519⟩,⟨(R u71 Z367 71),Z1534,(R (R Z2748 u113 113) u125 125),Z3820⟩,⟨Z765,(R Z1814 u67 67),(R u57 Z2921 57),Z3979⟩,⟨Z1018,Z2056,Z3293,(R Z4091 u50 50)⟩⟩,⟨⟨(R u65 Z69 65),Z1224,(R Z2590 u113 113),Z3611⟩,⟨Z456,(R Z1574 u27 27),Z2792,Z3876⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R u122 (R u121 Z2980 121) 122),Z3999⟩,⟨Z1076,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3316,Z4112⟩⟩,⟨⟨Z186,(R u122 Z1329 122),Z2655,Z3666⟩,⟨(R Z620 u5 5),(R (R Z1627 u28 28) u30 30),Z2833,Z3933⟩,⟨Z903,(R u37 Z1911 37),(R u122 Z3093 122),Z4024⟩,⟨Z1127,(R u101 Z2317 101),Z3373,Z4136⟩⟩,⟨⟨(R u7 Z305 7),Z1447,Z2683,Z3754⟩,⟨Z687,(R u37 (R u1 Z1677 1) 37),Z2872,(R Z3957 u76 76)⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z1997 71) 101),(R Z3208 u125 125),Z4066⟩,⟨(R u71 Z1172 71),Z2367,Z3443,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1205,(R (R Z2460 u44 44) u64 64),Z3545⟩,⟨Z386,Z1541,Z2767,Z3828⟩,⟨Z775,Z1834,(R u57 Z2925 57),Z3984⟩,⟨Z1022,(R u57 Z2070 57),Z3297,Z4096⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1228,Z2620,Z3615⟩,⟨Z483,Z1581,Z2796,Z3880⟩,⟨Z866,(R u101 Z1891 101),(R u57 Z3000 57),Z4006⟩,⟨(R Z1098 u30 30),(R u107 Z2255 107),Z3322,(R Z4120 u50 50)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u91 (R u75 Z1375 75) 91),Z2665,Z3690⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1634,Z2841,(R Z3941 u76 76)⟩,⟨Z907,(R u101 Z1933 101),(R u57 Z3111 57),Z4029⟩,⟨(R u7 Z1137 7),Z2335,Z3384,(R Z4147 u50 50)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1494 u89 89),Z2689,Z3758⟩,⟨Z702,Z1712,(R Z2885 u64 64),Z3962⟩,⟨(R Z966 u67 67),Z2027,(R Z3232 u64 64),Z4072⟩,⟨Z1182,Z2376,Z3454,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1213,Z2482,Z3568⟩,⟨Z443,Z1553,Z2780,Z3853⟩,⟨Z799,Z1865,(R (R u57 Z2929 57) u58 58),Z3990⟩,⟨(R Z1044 u5 5),(R (R Z2140 u44 44) u58 58),Z3303,Z4101⟩⟩,⟨⟨Z155,(R u57 Z1244 57),(R (R Z2642 u113 113) u123 123),Z3620⟩,⟨(R (R Z567 u11 11) u28 28),Z1588,Z2804,Z3897⟩,⟨Z881,(R u101 Z1901 101),Z3052,Z4012⟩,⟨Z1106,(R Z2275 u76 76),Z3330,Z4125⟩⟩,⟨⟨Z285,(R u91 Z1422 91),Z2674,Z3713⟩,⟨(R Z673 u30 30),Z1653,Z2853,(R Z3947 u76 76)⟩,⟨Z916,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4033⟩,⟨(R u7 Z1149 7),Z2343,Z3390,Z4151⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z1498 u89 89) u125 125),Z2693,Z3764⟩,⟨(R u7 Z714 7),Z1754,Z2901,Z3969⟩,⟨Z983,Z2034,Z3257,Z4076⟩,⟨Z1189,Z2382,Z3481,Z4167⟩⟩⟩,⟨⟨⟨Z61,Z1220,Z2486,Z3596⟩,⟨Z452,Z1562,Z2786,Z3868⟩,⟨Z811,Z1870,(R u122 (R u121 Z2976 121) 122),Z3995⟩,⟨Z1060,(R u107 Z2201 107),Z3308,(R Z4108 u50 50)⟩⟩,⟨⟨Z164,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2647,Z3653⟩,⟨(R (R Z572 u28 28) u44 44),(R u91 Z1597 91),Z2811,Z3912⟩,⟨Z895,(R u37 Z1907 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z4019⟩,⟨Z1123,(R u37 Z2291 37),Z3339,Z4130⟩⟩,⟨⟨Z290,(R u91 Z1429 91),Z2679,Z3745⟩,⟨Z680,Z1657,Z2858,(R Z3953 u76 76)⟩,⟨(R Z942 u27 27),(R u37 (R u7 Z1971 7) 37),(R (R Z3183 u30 30) u58 58),(R Z4059 u50 50)⟩,⟨(R u71 Z1165 71),Z2353,Z3433,(R Z4155 u50 50)⟩⟩,⟨⟨(R u71 Z361 71),Z1529,Z2722,Z3799⟩,⟨Z758,Z1763,Z2910,Z3975⟩,⟨(R Z995 u28 28),Z2052,(R Z3261 u125 125),Z4085⟩,⟨Z1195,(R u107 Z2409 107),Z3506,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1200,Z2435,Z3528⟩,⟨(R u71 Z368 71),Z1537,Z2753,Z3823⟩,⟨Z770,Z1818,(R u57 Z2922 57),Z3980⟩,⟨Z1019,Z2057,Z3294,(R Z4092 u50 50)⟩⟩,⟨⟨(R u65 Z70 65),Z1225,Z2594,Z3612⟩,⟨Z457,(R Z1578 u27 27),Z2793,Z3877⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2981 121) 122),Z4003⟩,⟨Z1080,(R u107 Z2250 107),Z3318,Z4113⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R Z1335 u89 89),Z2656,Z3668⟩,⟨(R Z621 u5 5),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2834,Z3937⟩,⟨Z904,(R u37 Z1912 37),(R Z3103 u123 123),Z4025⟩,⟨Z1128,(R (R Z2325 u105 105) u125 125),Z3375,Z4137⟩⟩,⟨⟨(R u7 Z306 7),(R Z1469 u30 30),Z2684,Z3755⟩,⟨Z688,(R u37 (R u1 Z1678 1) 37),(R Z2881 u64 64),(R Z3959 u76 76)⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z1999 71) 101),Z3211,Z4067⟩,⟨(R u71 Z1174 71),Z2368,Z3445,Z4160⟩⟩⟩,⟨⟨⟨Z35,Z1209,(R (R Z2461 u44 44) u64 64),Z3563⟩,⟨(R u1 Z404 1),Z1542,Z2768,Z3829⟩,⟨Z777,(R Z1844 u44 44),(R u57 Z2926 57),Z3986⟩,⟨Z1023,(R u57 Z2074 57),Z3298,Z4097⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1230,Z2626,Z3616⟩,⟨(R (R Z488 u73 73) u76 76),Z1583,Z2798,Z3881⟩,⟨Z869,(R u101 Z1892 101),(R u57 Z3001 57),Z4007⟩,⟨(R Z1100 u30 30),(R u107 Z2257 107),Z3324,(R Z4121 u50 50)⟩⟩,⟨⟨Z247,(R u91 (R u75 Z1384 75) 91),Z2666,Z3696⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1636,Z2843,(R Z3942 u76 76)⟩,⟨Z909,(R u101 Z1934 101),(R u57 Z3112 57),Z4030⟩,⟨(R u7 Z1139 7),Z2336,Z3385,Z4148⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1495 u89 89) u125 125),Z2690,Z3759⟩,⟨Z704,Z1727,Z2886,Z3964⟩,⟨Z970,Z2028,(R Z3233 u64 64),(R Z4073 u50 50)⟩,⟨Z1183,Z2378,Z3456,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1215,Z2483,Z3569⟩,⟨Z444,Z1555,Z2781,Z3854⟩,⟨Z800,Z1866,(R u122 (R u121 Z2973 121) 122),Z3992⟩,⟨Z1051,(R (R Z2141 u44 44) u58 58),Z3304,Z4102⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R (R Z2644 u113 113) u123 123),Z3632⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u91 Z1590 91),Z2806,Z3901⟩,⟨(R Z888 u50 50),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z4013⟩,⟨Z1108,Z2276,Z3333,Z4126⟩⟩,⟨⟨Z287,(R u91 Z1424 91),Z2676,Z3715⟩,⟨(R Z675 u30 30),Z1654,Z2855,(R Z3948 u76 76)⟩,⟨Z917,(R u101 Z1940 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4050⟩,⟨(R u71 Z1158 71),Z2345,Z3401,Z4152⟩⟩,⟨⟨Z334,(R (R Z1499 u89 89) u125 125),Z2698,Z3784⟩,⟨(R u7 Z719 7),Z1757,Z2906,Z3971⟩,⟨Z989,Z2048,(R (R Z3258 u123 123) u125 125),Z4077⟩,⟨Z1191,(R Z2404 u43 43),Z3491,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1221,Z2487,Z3608⟩,⟨Z453,Z1563,Z2788,Z3873⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122),Z3996⟩,⟨Z1067,(R u107 (R u75 Z2203 75) 107),Z3309,Z4109⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u58 58),Z2652,Z3661⟩,⟨Z599,(R Z1603 u79 79),Z2817,Z3921⟩,⟨Z897,(R u37 Z1908 37),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z4021⟩,⟨Z1124,Z2299,Z3353,Z4131⟩⟩,⟨⟨Z293,Z1431,Z2680,Z3750⟩,⟨Z681,Z1658,Z2859,(R (R Z3954 u50 50) u76 76)⟩,⟨Z944,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4061⟩,⟨(R u71 Z1167 71),Z2356,Z3434,(R Z4156 u50 50)⟩⟩,⟨⟨(R u71 Z362 71),Z1530,(R u101 Z2729 101),Z3801⟩,⟨Z759,Z1765,Z2911,Z3976⟩,⟨(R Z996 u28 28),Z2053,(R Z3262 u123 123),Z4086⟩,⟨Z1196,Z2411,Z3509,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1201,(R (R Z2456 u44 44) u64 64),Z3530⟩,⟨(R u71 Z369 71),Z1538,Z2755,Z3826⟩,⟨Z771,Z1822,(R u57 Z2923 57),Z3981⟩,⟨Z1020,Z2058,Z3295,Z4094⟩⟩,⟨⟨(R u65 Z71 65),Z1226,Z2615,Z3613⟩,⟨Z459,(R Z1579 u27 27),Z2794,Z3878⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1889 101),(R u122 (R u121 Z2982 121) 122),Z4004⟩,⟨Z1089,(R u107 Z2252 107),Z3319,Z4114⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u91 Z1372 91),Z2657,Z3670⟩,⟨(R Z625 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2837,(R Z3939 u76 76)⟩,⟨Z905,(R u37 Z1913 37),(R u57 Z3106 57),Z4027⟩,⟨Z1129,Z2329,Z3380,Z4138⟩⟩,⟨⟨(R u7 Z311 7),(R Z1470 u30 30),Z2685,Z3756⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),(R Z2883 u64 64),Z3960⟩,⟨(R u91 Z958 91),(R u101 (R u71 Z2000 71) 101),Z3230,Z4069⟩,⟨(R u71 Z1175 71),Z2369,Z3449,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1210,Z2469,Z3564⟩,⟨(R Z410 u11 11),Z1551,Z2773,Z3830⟩,⟨Z778,Z1850,(R u57 Z2927 57),Z3987⟩,⟨Z1032,Z2117,Z3299,Z4098⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1234,Z2627,Z3618⟩,⟨(R (R Z489 u73 73) u76 76),(R u91 Z1584 91),Z2799,Z3882⟩,⟨Z875,(R u101 Z1895 101),(R u57 Z3010 57),Z4010⟩,⟨(R Z1101 u30 30),Z2260,Z3327,Z4123⟩⟩,⟨⟨Z261,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2667,Z3708⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1641,Z2847,(R Z3944 u76 76)⟩,⟨Z912,(R u101 Z1936 101),(R u57 Z3118 57),Z4031⟩,⟨(R u7 Z1143 7),Z2341,Z3386,Z4149⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1496 u89 89) u125 125),Z2691,Z3762⟩,⟨(R u7 Z707 7),(R Z1735 u50 50),Z2887,Z3965⟩,⟨Z976,Z2030,(R Z3234 u64 64),Z4074⟩,⟨Z1184,Z2380,Z3458,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1217,Z2484,Z3570⟩,⟨Z446,Z1556,Z2783,Z3861⟩,⟨Z804,Z1868,(R u122 (R u121 Z2974 121) 122),(R Z3993 u50 50)⟩,⟨Z1054,(R Z2142 u58 58),Z3305,Z4105⟩⟩,⟨⟨Z159,Z1288,(R Z2645 u123 123),Z3635⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u91 Z1592 91),Z2807,Z3903⟩,⟨Z891,Z1905,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4014⟩,⟨Z1109,(R u37 Z2278 37),Z3335,Z4127⟩⟩,⟨⟨Z288,(R u91 Z1425 91),Z2677,Z3733⟩,⟨(R Z678 u30 30),Z1655,Z2856,(R Z3950 u76 76)⟩,⟨Z924,Z1957,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4052⟩,⟨(R u71 Z1161 71),Z2346,Z3403,(R Z4153 u50 50)⟩⟩,⟨⟨(R u7 Z337 7),Z1527,(R u37 Z2703 37),Z3786⟩,⟨(R u7 Z720 7),Z1759,Z2907,Z3973⟩,⟨(R Z991 u28 28),Z2050,(R (R Z3259 u123 123) u125 125),Z4078⟩,⟨Z1193,(R Z2407 u43 43),Z3501,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,(R u57 Z2499 57),Z3609⟩,⟨Z454,Z1568,Z2790,Z3874⟩,⟨Z833,(R u37 Z1875 37),(R u122 (R u121 Z2978 121) 122),Z3997⟩,⟨(R Z1072 u69 69),(R u107 (R u75 Z2205 75) 107),Z3310,Z4110⟩⟩,⟨⟨Z180,(R (R Z1313 u30 30) u58 58),Z2653,Z3663⟩,⟨Z602,Z1606,Z2830,Z3925⟩,⟨Z901,(R u37 Z1909 37),(R u122 Z3090 122),Z4022⟩,⟨Z1125,(R u101 Z2304 101),Z3359,(R Z4134 u50 50)⟩⟩,⟨⟨(R Z297 u69 69),Z1438,Z2681,Z3752⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),Z2860,(R Z3955 u76 76)⟩,⟨(R u91 Z945 91),(R u37 (R u7 Z1974 7) 37),(R u122 Z3195 122),Z4062⟩,⟨(R u71 Z1169 71),Z2358,Z3437,(R Z4157 u50 50)⟩⟩,⟨⟨(R u71 Z365 71),Z1531,(R u101 Z2736 101),Z3806⟩,⟨Z761,(R Z1787 u43 43),(R u57 Z2919 57),Z3977⟩,⟨Z1000,Z2054,(R (R Z3263 u123 123) u125 125),Z4089⟩,⟨Z1197,(R u107 Z2414 107),Z3510,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1202,(R (R Z2458 u44 44) u64 64),Z3534⟩,⟨(R u71 Z370 71),Z1540,Z2762,Z3827⟩,⟨Z772,Z1830,(R u57 Z2924 57),Z3983⟩,⟨Z1021,Z2059,Z3296,Z4095⟩⟩,⟨⟨Z87,Z1227,Z2616,Z3614⟩,⟨Z460,(R u91 Z1580 91),Z2795,Z3879⟩,⟨Z864,(R u101 Z1890 101),(R u122 Z2998 122),Z4005⟩,⟨Z1092,(R u107 Z2254 107),Z3321,Z4118⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u91 (R u75 Z1373 75) 91),Z2664,Z3689⟩,⟨Z635,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2839,(R Z3940 u76 76)⟩,⟨Z906,(R u37 Z1915 37),(R u57 Z3110 57),(R Z4028 u50 50)⟩,⟨(R u7 Z1132 7),Z2332,Z3382,Z4139⟩⟩,⟨⟨(R u7 Z312 7),Z1487,Z2686,Z3757⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R Z2884 u64 64),Z3961⟩,⟨(R u91 Z961 91),Z2011,Z3231,Z4070⟩,⟨Z1177,Z2370,Z3452,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1212,Z2476,Z3566⟩,⟨Z440,Z1552,(R Z2776 u50 50),Z3833⟩,⟨Z798,Z1851,(R u57 Z2928 57),Z3989⟩,⟨Z1038,(R (R Z2138 u44 44) u58 58),Z3300,Z4100⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R (R Z2641 u113 113) u123 123),Z3619⟩,⟨(R (R Z490 u73 73) u76 76),(R u91 Z1586 91),Z2803,Z3886⟩,⟨Z878,(R u101 Z1898 101),(R (R Z3024 u27 27) u43 43),(R Z4011 u50 50)⟩,⟨Z1105,Z2266,Z3328,Z4124⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1421 91),(R Z2670 u50 50),Z3710⟩,⟨Z652,Z1642,Z2850,(R Z3945 u76 76)⟩,⟨Z914,(R u101 Z1937 101),Z3158,Z4032⟩,⟨(R u7 Z1146 7),Z2342,Z3388,Z4150⟩⟩,⟨⟨(R u71 Z321 71),(R Z1497 u125 125),Z2692,Z3763⟩,⟨(R u7 Z713 7),Z1751,Z2894,Z3968⟩,⟨Z982,Z2033,Z3246,Z4075⟩,⟨Z1187,Z2381,Z3477,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1219,Z2485,Z3589⟩,⟨Z450,Z1557,Z2784,Z3866⟩,⟨(R (R Z805 u76 76) u79 79),Z1869,(R u122 (R u121 Z2975 121) 122),Z3994⟩,⟨Z1058,(R (R Z2143 u44 44) u58 58),Z3307,Z4107⟩⟩,⟨⟨Z161,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2646 u113 113) u123 123),Z3645⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1594,Z2808,Z3911⟩,⟨Z894,(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z4016⟩,⟨Z1112,(R u37 Z2285 37),Z3337,Z4129⟩⟩,⟨⟨Z289,(R u91 Z1427 91),Z2678,Z3739⟩,⟨Z679,Z1656,Z2857,(R Z3951 u76 76)⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1962 7) 37),(R (R Z3182 u30 30) u64 64),Z4055⟩,⟨(R u71 Z1163 71),Z2348,Z3432,(R Z4154 u50 50)⟩⟩,⟨⟨(R u7 Z344 7),Z1528,(R u37 Z2710 37),Z3787⟩,⟨(R u7 Z725 7),Z1762,Z2909,(R Z3974 u50 50)⟩,⟨(R Z992 u28 28),Z2051,(R (R Z3260 u123 123) u125 125),Z4083⟩,⟨Z1194,(R Z2408 u43 43),Z3505,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1223,(R u57 Z2506 57),Z3610⟩,⟨Z455,Z1569,Z2791,Z3875⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),(R u122 (R u121 Z2979 121) 122),Z3998⟩,⟨(R Z1075 u69 69),(R u107 (R u75 Z2214 75) 107),Z3314,Z4111⟩⟩,⟨⟨Z183,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2654,Z3665⟩,⟨Z609,Z1614,Z2831,(R Z3927 u50 50)⟩,⟨Z902,(R u37 Z1910 37),(R u122 Z3091 122),Z4023⟩,⟨Z1126,(R u101 Z2311 101),Z3372,Z4135⟩⟩,⟨⟨(R u7 Z304 7),(R Z1446 u76 76),Z2682,Z3753⟩,⟨Z685,(R u37 (R u1 Z1672 1) 37),Z2866,(R Z3956 u76 76)⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),(R u122 Z3201 122),Z4064⟩,⟨(R u71 Z1171 71),Z2359,Z3439,Z4158⟩⟩,⟨⟨(R u71 Z366 71),Z1532,(R u101 Z2742 101),Z3816⟩,⟨Z764,(R u107 Z1799 107),(R u57 Z2920 57),Z3978⟩,⟨Z1006,Z2055,Z3292,Z4090⟩,⟨Z1198,(R u107 Z2420 107),Z3512,Z1198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457980 ok2457980)
