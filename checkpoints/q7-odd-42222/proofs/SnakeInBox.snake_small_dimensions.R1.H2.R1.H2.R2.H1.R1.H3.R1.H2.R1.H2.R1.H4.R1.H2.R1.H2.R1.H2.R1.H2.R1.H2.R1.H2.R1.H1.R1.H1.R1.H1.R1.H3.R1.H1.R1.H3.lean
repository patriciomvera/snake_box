import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309887) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 126456320278586) (lf 88521357631641) (lf 88521357631641)) (lf 8389140525) (lf 139103053717709)) (node (node (lf 86321394720901) (lf 3178861) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 131407277777123)) (node (node (lf 15944596496389) (lf 15436144742) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907596) (lf 1695823) (lf 62129856716849)) (node (node (lf 1269787) (lf 11275206696) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 118761685926038) (lf 3350935))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 7084274890716363292816) (lf 136352327729216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 53332689952801)) (node (node (lf 9961593105864873607174) (lf 3359091) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 127005338443943) (lf 136354475212896) (lf 127005338443943) (lf 127005338443943)) (lf 1646665) (lf 136904835915977)) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 114912724066449) (lf 679987)) (node (node (lf 1286173) (lf 126455380754476) (lf 1286173) (lf 1286173)) (lf 12953510041) (lf 123709622493337) (lf 3326223))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 16644595832) (lf 12013854883) (lf 12013854883)) (lf 4362592289) (lf 6913024035)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11342749833) (lf 17047683192) (lf 11342749833) (lf 11342749833)) (lf 745549) (lf 62129722712165)) (node (node (lf 47830433718291) (lf 12215091228) (lf 47830433718291) (lf 47830433718291)) (lf 62125695639569) (lf 14430134419) (lf 16712007896)) (node (node (lf 990879889489084556) (lf 125356405981236) (lf 990879889489084556) (lf 990879889489084556)) (lf 1116998272919437480) (lf 14832853203) (lf 3522841))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 14228774996) (lf 55528894275589) (lf 55528894275589)) (lf 46734412161093) (lf 130307497681093)) (node (node (lf 82814444134824463330082835) (lf 12483354682) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1417261) (lf 7315529805) (lf 139104127393965)) (node (node (lf 13745439023113) (lf 17046929436) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 117112149942421) (lf 16980476124)) (node (node (lf 10671579287) (lf 15302312036) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 68725718556749) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473729) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 17047175226) (lf 123705863954585) (lf 123705863954585)) (lf 8389042205) (lf 9298167940976811344076)) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113757855906) (lf 138552693194836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7822338331541218279556) (lf 131407143526599)) (node (node (lf 46730922074117) (lf 16912449543) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 909391) (lf 13577312605488510795824)) (node (node (lf 87421711769747) (lf 98967589650476) (lf 87421711769747) (lf 87421711769747)) (lf 12148056213) (lf 123709622509781) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3457353) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 647235) (lf 1335331) (lf 1335331)) (lf 140200686117039) (lf 1585320401457250336)) (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (node (lf 6715398561535624495238) (lf 15301738596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1477220814650114056) (lf 136904835899561)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715651750) (lf 941365585509941392) (lf 1728691)) (node (node (lf 88521223397525) (lf 17047060524) (lf 88521223397525) (lf 88521223397525)) (lf 16711606425) (lf 136904298930377) (lf 3178773))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 2080963) (lf 1351717) (lf 1351717)) (lf 12953575585) (lf 15369789603)) (node (node (lf 10805715081) (lf 10200743943) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 876611) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 51132995625029) (lf 8255266875)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 1116998272785121432) (lf 1810525) (lf 3211553))) (node (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 99517145063587) (lf 15301640271) (lf 99517145063587) (lf 99517145063587)) (lf 55530236715013) (lf 1062977070778040484)) (node (node (lf 14161191059) (lf 13422878792) (lf 14161191059) (lf 14161191059)) (lf 97318390292645) (lf 7315628109) (lf 138554371571884)) (node (node (lf 1261021641035644936) (lf 102265856147496) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170915) (lf 990910679573217428) (lf 17114710206)) (node (node (lf 35736342749209) (lf 16912924796) (lf 35736342749209) (lf 35736342749209)) (lf 4362559517) (lf 123709890978005) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 12885549120) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 9298167940976408625308)) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412526040113757855876) (lf 126458199326806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56630687899719) (lf 1071984270166999238)) (node (node (lf 46732801122309) (lf 85772107743256) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 1712209) (lf 1007735)) (node (node (lf 120407060603027) (lf 13087637548) (lf 120407060603027) (lf 120407060603027)) (lf 12819292311) (lf 123709622509769) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 6644097059) (lf 14362894422) (lf 6644097059) (lf 6644097059)) (lf 140200551866551) (lf 123709823778976)) (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26940786663461) (lf 15435956326) (lf 26940786663461) (lf 26940786663461)) (lf 119310502125765) (lf 1117020815994978472)) (node (node (lf 117108525670533) (lf 126454038577176) (lf 117108525670533) (lf 117108525670533)) (lf 62125695688745) (lf 6107603027) (lf 7986798679)) (node (node (lf 121506572230805) (lf 12080144436) (lf 121506572230805) (lf 121506572230805)) (lf 12148088985) (lf 8265118743802991411352) (lf 3326229))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 123158724870216) (lf 55528894275619) (lf 55528894275619)) (lf 581699) (lf 59930162520133)) (node (node (lf 14027071633) (lf 11274616839) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 1679555) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 116558702215196) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 1531274456545771588) (lf 8389615709)) (node (node (lf 2080595991) (lf 1491011) (lf 2080595991) (lf 2080595991)) (lf 8254906427) (lf 68725718605909) (lf 3178789))) (node (node (node (lf 110511187435657) (lf 3424613) (lf 110511187435657) (lf 110511187435657)) (node (lf 125906229436579) (lf 1695856) (lf 125906229436579) (lf 125906229436579)) (lf 97926681079912863791333380) (lf 1062977070777794724)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 130303739125925) (lf 14027432077) (lf 62129856897071)) (node (node (lf 10268893333) (lf 109962437656616) (lf 10268893333) (lf 10268893333)) (lf 12282388627) (lf 1761367) (lf 3187075)) (node (node (lf 35736342732825) (lf 13087752250) (lf 35736342732825) (lf 35736342732825)) (lf 8389091381) (lf 121510733455517) (lf 3473717)))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (lf 1432179320012783646) (lf 12913148743045081579550)) (node (node (lf 647185) (lf 3457393) (lf 647185) (lf 647185)) (node (lf 56628003282983) (lf 17047404630) (lf 56628003282983) (lf 56628003282983)) (lf 127008023060679) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 12215058456) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 53331750363153) (lf 1007715)) (node (node (lf 120409073868947) (lf 116559775957036) (lf 120409073868947) (lf 120409073868947)) (lf 12282405033) (lf 119311441666201) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 15302418532) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 6913040483)) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 1333088032240467976) (lf 16643981424) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 7822230218758660702340) (lf 17046896664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695672361) (lf 14430150867) (lf 25233924214)) (node (node (lf 121506840682637) (lf 13893009460) (lf 121506840682637) (lf 121506840682637)) (lf 16711688361) (lf 1794139) (lf 3408153))) (node (node (node (lf 22541666230281) (lf 3211615) (lf 22541666230281) (lf 22541666230281)) (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 1603340847750594596)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 119860593524930) (lf 110016824868412175078228012)) (node (node (lf 7896026205551489900678) (lf 126454307012636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1466419) (lf 1531274456545656852) (lf 2072812)) (node (node (lf 6375858207) (lf 1695926) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 53332555767837) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 3359079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517145063557) (lf 16913129596) (lf 99517145063557) (lf 99517145063557)) (lf 112713432342661) (lf 13208400242012121219142)) (node (node (lf 29138736029715) (lf 15033171975) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577741) (lf 15906611405) (lf 139654017630414)) (node (node (lf 14563877013) (lf 117659019165736) (lf 14563877013) (lf 14563877013)) (lf 1482805) (lf 12618104419007622332438) (lf 3260675)) (node (node (lf 53328528744465) (lf 116560715481146) (lf 53328528744465) (lf 53328528744465)) (lf 4362510381) (lf 123709890928797) (lf 3244349))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 12483166266) (lf 106113677910173) (lf 106113677910173)) (lf 8389140509) (lf 121510330736797)) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (lf 117111747289221) (lf 128108608643239)) (node (node (lf 29139004497941) (lf 917511) (lf 29139004497941) (lf 29139004497941)) (lf 1062944631225090188) (lf 663631) (lf 62129722499121)) (node (node (lf 50031738740763) (lf 136350717116456) (lf 50031738740763) (lf 50031738740763)) (lf 12148170917) (lf 972895731106496662) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 138551351017536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691372719) (lf 53332555735073)) (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 40136939708425) (lf 136904835915945)) (node (node (lf 86321931657349) (lf 109961363914776) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 123709085556881) (lf 13651140118577370775602)) (node (node (lf 2214830101) (lf 11543642156) (lf 2214830101) (lf 2214830101)) (lf 16711688375) (lf 136903762026697) (lf 3490065))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 16912449603) (lf 12013887651) (lf 12013887651)) (lf 4362477601) (lf 7181459491)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 15637749925) (lf 17047715964) (lf 15637749925) (lf 15637749925)) (lf 745551) (lf 68727060930667)) (node (node (lf 47830836387863) (lf 102265050841116) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446929) (lf 14698569875) (lf 8389615723)) (node (node (lf 990878240020267148) (lf 126455917625396) (lf 990878240020267148) (lf 990878240020267148)) (lf 1116998272919437464) (lf 14832853147) (lf 3195163))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88253503491431971867082756) (lf 14362001487) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55530505183301) (lf 125909316706469)) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 6241755205) (lf 138554371768524)) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 121510599237829) (lf 2089198)) (node (node (lf 12819095707) (lf 15436529766) (lf 12819095707) (lf 12819095707)) (lf 102816283967642) (lf 68725718556701) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 12885450816) (lf 123708011454623) (lf 123708011454623)) (lf 8388976669) (lf 8265136760400524181660)) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 8412490009117514285188) (lf 17047388244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412634141899923931268) (lf 131407143526567)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 1712335) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 12215222316) (lf 102815008792731) (lf 102815008792731)) (lf 99517749035156) (lf 119311441764553) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3490121) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 1597519) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 1585320401323032608)) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 8486285992611741450374) (lf 136354743648356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1477224663142154248) (lf 128108474212521)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 1450033) (lf 1008921229322190992) (lf 15168323762)) (node (node (lf 88521223397517) (lf 12215287860) (lf 88521223397517) (lf 88521223397517)) (lf 12953493673) (lf 123709622395033) (lf 3195157))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 29139809902627) (lf 13422420040) (lf 29139809902627) (lf 29139809902627)) (lf 12953460897) (lf 15504007331)) (node (node (lf 11879456905) (lf 10201653272) (lf 11879456905) (lf 11879456905)) (lf 32438747488291) (lf 876635) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 109961632350236) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 51132995624981) (lf 8255135803)) (node (node (lf 2214846487) (lf 17047126068) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 53332555817045) (lf 3359011))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 125905424130211) (lf 15302516836) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 8707908163813707907236)) (node (node (lf 10403111059) (lf 647175) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 14027432133) (lf 1957999)) (node (node (lf 1261025489527685128) (lf 105564391079976) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 972894631594852500) (lf 17114710206)) (node (node (lf 53328528793625) (lf 2080950) (lf 53328528793625) (lf 53328528793625)) (lf 8389140539) (lf 139103322218715) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 13893107776) (lf 106113677893777) (lf 106113677893777)) (lf 35738356244527) (lf 53332690034775)) (node (node (lf 139271) (lf 3375473) (lf 139271) (lf 139271)) (node (lf 1368103) (lf 14362214486) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 1071984270166999206)) (node (node (lf 83417800140907063963435012) (lf 92369177608216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 53331750395977) (lf 974947)) (node (node (lf 120409073885339) (lf 109962706092076) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 136904298930391) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 6644129827) (lf 15033172035) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 123709555343520)) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 26940786663433) (lf 136354877866086) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769540) (lf 7449976939)) (node (node (lf 117110136348821) (lf 10201464856) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 5704933395) (lf 2039929)) (node (node (lf 121506572230797) (lf 13087703092) (lf 121506572230797) (lf 121506572230797)) (lf 16711590057) (lf 9150562459341049888920) (lf 3211543))) (node (node (node (lf 22541666164741) (lf 3195229) (lf 22541666164741) (lf 22541666164741)) (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 680003) (lf 55531981545509)) (node (node (lf 14027202705) (lf 11275395112) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 1794253) (lf 68726792429645)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 1531274456545771540) (lf 8389501021)) (node (node (lf 6375596059) (lf 1597622) (lf 6375596059) (lf 6375596059)) (lf 94905178124557991190806554) (lf 51133398294557) (lf 3309861))) (node (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413531813) (lf 16643981391) (lf 99517413531813) (lf 99517413531813)) (lf 97926681115943859833552900) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125901) (lf 14832738501) (lf 13503521126143666798638)) (node (node (lf 10805780631) (lf 11274936360) (lf 10805780631) (lf 10805780631)) (lf 12550824099) (lf 52232641372183) (lf 3195139)) (node (node (lf 53328528777241) (lf 109963645616186) (lf 53328528777241) (lf 53328528777241)) (lf 3959791645) (lf 139103053766813) (lf 3506485)))) (node (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 125357211287616) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405495) (lf 1843297)) (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 10846892702916925472774) (lf 125359358771296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 62128917192721) (lf 1007699)) (node (node (lf 837756402579759250) (lf 117659287601196) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282405017) (lf 136903762043033) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 15436636262) (lf 12013838499) (lf 12013838499)) (lf 9371810785588751483038) (lf 7181475939)) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 1333091880732508168) (lf 16912449648) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 8560262142083443769480) (lf 7181459499)) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446957) (lf 14698586323) (lf 25233924214)) (node (node (lf 121506572181645) (lf 116560312827956) (lf 121506572181645) (lf 121506572181645)) (lf 16711688345) (lf 6376104027) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3244383) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 1603336999258325028)) (node (node (lf 1812111379) (lf 1490951) (lf 1812111379) (lf 1812111379)) (lf 95669055742114) (lf 1679437) (lf 139104127590605)) (node (node (lf 7896026205551422750854) (lf 10469900316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 119311307530437) (lf 2072796)) (node (node (lf 10805829787) (lf 14228570196) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 68725987057741) (lf 3408169))) (node (node (node (lf 7379454317793297612932) (lf 3506535) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125906229469349) (lf 2080847) (lf 125906229469349) (lf 125906229469349)) (lf 125908377215173) (lf 13208400242012121219110)) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 14832738445) (lf 131407076245678)) (node (node (lf 14563942553) (lf 123156577386536) (lf 14563942553) (lf 14563942553)) (lf 3557187621) (lf 12618104422856248573974) (lf 3285391)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 4362510365) (lf 139103322218701) (lf 3277117))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 136351925076026) (lf 123705863954589) (lf 123705863954589)) (lf 3557138461) (lf 139103053717661)) (node (node (lf 95118293082253) (lf 3260781) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436549) (lf 14227996756) (lf 125906229436549) (lf 125906229436549)) (lf 125907840311429) (lf 131407277777095)) (node (node (lf 46731190542357) (lf 1106032) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693858444) (lf 647239) (lf 1657386792662171728)) (node (node (lf 50031738707987) (lf 138549740404776) (lf 50031738707987) (lf 50031738707987)) (lf 12148170901) (lf 118761685827734) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 17047224384) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 1585320401457348688)) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (node (lf 127005875298467) (lf 17047486560) (lf 127005875298467) (lf 127005875298467)) (lf 44535120437257) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 10201194520) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 123709085524113) (lf 1859795)) (node (node (lf 6241394717) (lf 136350985551916) (lf 6241394717) (lf 6241394717)) (lf 12282306713) (lf 119311307448473) (lf 3391763))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 16913031292) (lf 15235113123) (lf 15235113123)) (lf 1441187619047604256) (lf 106993846205060452603936802)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 15637815465) (lf 876623) (lf 68726792478821)) (node (node (lf 10256777031044682629126) (lf 105563585773596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 91880723694654925561987088) (lf 8043744303020015894674) (lf 8389615707)) (node (node (lf 990879889489035404) (lf 12080513076) (lf 990879889489035404) (lf 990879889489035404)) (lf 1116992775226982552) (lf 14698569883) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274414894044026257412) (lf 14362992726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 7315267629) (lf 7315497029) (lf 138554371768492)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 12282405043) (lf 121510330671253) (lf 17114710206)) (node (node (lf 12819095703) (lf 1491056) (lf 12819095703) (lf 12819095703)) (lf 4362559541) (lf 105181121531399715726917660) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 13087801408) (lf 88521223381137) (lf 88521223381137)) (lf 11658630516849915559964) (lf 9298167940976811344028)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 8412526037914533249156) (lf 123159664394326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670172895966150788) (lf 127008828350631)) (node (node (lf 46731190509573) (lf 2080775) (lf 46731190509573) (lf 46731190509573)) (lf 7449468971) (lf 1695943) (lf 1657386792661942320)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (lf 12819292339) (lf 136903762043093) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3539273) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 14228676692) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 123709823844560)) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 8486322024707362447494) (lf 138553766936676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1477224663142137864) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688749) (lf 1728595) (lf 8121147495)) (node (node (lf 121506840682651) (lf 102266661453876) (lf 121506840682651) (lf 121506840682651)) (lf 12953493657) (lf 136904298930329) (lf 3227925))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 55528088969251) (lf 116561655005256) (lf 55528088969251) (lf 55528088969251)) (lf 106115624206496) (lf 1035953273856082082)) (node (node (lf 14026940553) (lf 10469212167) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 12175328519692063703106) (lf 62129722662957)) (node (node (lf 118209782161559) (lf 10469629980) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 46734814781461) (lf 2072701)) (node (node (lf 4228128799) (lf 12483739706) (lf 4228128799) (lf 4228128799)) (lf 4228341811) (lf 68725987057755) (lf 3391779))) (node (node (node (lf 110512261111941) (lf 3228003) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517413499043) (lf 15435874383) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021381) (lf 1044961022799544484)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 130304007577771) (lf 14832771277) (lf 62129856929895)) (node (node (lf 1261025489527668744) (lf 11274838056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550856883) (lf 990909030104334484) (lf 17114710206)) (node (node (lf 53330676293663) (lf 105565599039546) (lf 53330676293663) (lf 53330676293663)) (lf 3959857197) (lf 123709890977949) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 116561118134336) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244511) (lf 53332690034719)) (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (node (lf 25841275035683) (lf 136353804124246) (lf 25841275035683) (lf 25841275035683)) (lf 98531217785703672605851654) (lf 1044962122311188646)) (node (node (lf 83418980840616371454885892) (lf 94568200896536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702699) (lf 62128917192781) (lf 974931)) (node (node (lf 102815008776339) (lf 11543371820) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 123709622509721) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 87650737709102135901454371) (lf 15033983072) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 1013430876934635680)) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 26940786647049) (lf 138553901154406) (lf 26940786647049) (lf 26940786647049)) (lf 7969930299079227113608) (lf 7315742819)) (node (node (lf 117110136283269) (lf 136349643374616) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605737) (lf 6107619411) (lf 25233924214)) (node (node (lf 88521223348365) (lf 109963242962996) (lf 88521223348365) (lf 88521223348365)) (lf 16711590041) (lf 9150593986187843141784) (lf 3227927))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741763391493) (lf 126457259802696) (lf 24741763391493) (lf 24741763391493)) (lf 811075) (lf 59930162274341)) (node (node (lf 7674638256168252833928) (lf 11543830572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 1794255) (lf 68726792429613)) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751733905) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 4228112407) (lf 13423263816) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 53332555767885) (lf 3211559))) (node (node (node (lf 110512261243017) (lf 3506533) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552453) (lf 16644694136) (lf 95119098552453) (lf 95119098552453)) (lf 117111747322053) (lf 61029808365607)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 97318390243469) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 14563877015) (lf 13892911144) (lf 14563877015) (lf 14563877015)) (lf 12550824083) (lf 12618104422856248672326) (lf 3227907)) (node (node (lf 53330676293661) (lf 12482895930) (lf 53330676293661) (lf 53330676293661)) (lf 8389091373) (lf 123709890928845) (lf 3522869)))) (node (node (node (node (lf 873787397950718084) (lf 3227975) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 53332690051153)) (node (node (lf 647199) (lf 3506545) (lf 647199) (lf 647199)) (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 101553310987325458780586000) (lf 811091)) (node (node (lf 981871590655615122) (lf 123156845821996) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711606453) (lf 123709622493385) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 917571) (lf 15235063971) (lf 15235063971)) (lf 9371810785588483047582) (lf 6778806307)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (node (lf 1333091880732491784) (lf 2080880) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 647245) (lf 109412288176133265261609002)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 14295916691) (lf 3080313)) (node (node (lf 720662262378037388) (lf 117659824472116) (lf 720662262378037388) (lf 720662262378037388)) (lf 16711491737) (lf 8255168603) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528088969221) (lf 17047289928) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 1603340847750348836)) (node (node (lf 5570207763) (lf 1491079) (lf 5570207763) (lf 5570207763)) (lf 102266259734699) (lf 5436448837) (lf 139104127590573)) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 119311307530389) (lf 16980476124)) (node (node (lf 10805829783) (lf 14362787926) (lf 10805829783) (lf 10805829783)) (lf 104466155454634) (lf 53332555702301) (lf 3424553))) (node (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 125905424130181) (lf 2080975) (lf 125905424130181) (lf 125905424130181)) (lf 117111478853765) (lf 13208400238163494748198)) (node (node (lf 46731190509587) (lf 15301640199) (lf 46731190509587) (lf 46731190509587)) (lf 792728653582860428) (lf 15906480269) (lf 139654017433774)) (node (node (lf 14563877001) (lf 125355600674856) (lf 14563877001) (lf 14563877001)) (lf 3557187605) (lf 119311441748119) (lf 3293443)) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (lf 8389140533) (lf 123709890863261) (lf 3326269))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 106113677910169) (lf 138550948364346) (lf 106113677910169) (lf 106113677910169)) (lf 8389042221) (lf 139103053652125)) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 6641602578041397330052) (lf 136353669906516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182341) (lf 131407277777063)) (node (node (lf 29138736029701) (lf 16644104312) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 778319) (lf 1657386792662171696)) (node (node (lf 10404368998033204142098) (lf 17047027752) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 118211594469526) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 13423370312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117047) (lf 1585320401457348640)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 1477224663142154308) (lf 136904835899593)) (node (node (lf 117108525703317) (lf 13892780056) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 1008921229322191048) (lf 1859763)) (node (node (lf 6241361941) (lf 138550008840236) (lf 6241361941) (lf 6241361941)) (lf 16711606441) (lf 136903762026649) (lf 3490067))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 2080835) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575601) (lf 15504023779)) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (lf 8560081976655523119240) (lf 745539) (lf 59930565189677)) (node (node (lf 87421443301523) (lf 10469531676) (lf 87421443301523) (lf 87421443301523)) (lf 91882494649641645491191824) (lf 1744981) (lf 8389615675)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 1116998272919339160) (lf 120960977617050) (lf 3178785))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119098552483) (lf 15033172047) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692805) (lf 1062977070778040516)) (node (node (lf 12013707411) (lf 1597575) (lf 12013707411) (lf 12013707411)) (lf 90673421184014633310388236) (lf 5167947789) (lf 130307430383788)) (node (node (lf 1261025489527685140) (lf 12215189544) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550840499) (lf 990910679573217476) (lf 2089150)) (node (node (lf 1318945) (lf 16644489336) (lf 1318945) (lf 1318945)) (lf 4362559533) (lf 105181121517887267174711324) (lf 3522861)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (lf 11658900736126495326236) (lf 9298154428528259072156)) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 131407143297191)) (node (node (lf 46732801187861) (lf 2080903) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 1958095) (lf 1657386792527724592)) (node (node (lf 102814874558611) (lf 105564659515436) (lf 102814874558611) (lf 102814874558611)) (lf 12819292327) (lf 119311441764505) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 6644080675) (lf 14362001475) (lf 6644080675) (lf 6644080675)) (lf 105015911309471) (lf 123709823844512)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 1384489) (lf 17047519332) (lf 1384489) (lf 1384489)) (lf 114912455614661) (lf 1049465172316979368)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622121) (lf 5839167571) (lf 8121147479)) (node (node (lf 86322065875085) (lf 105565196386356) (lf 86322065875085) (lf 86322065875085)) (lf 16711688373) (lf 136903761928345) (lf 3277077))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 55528357404707) (lf 117661166649416) (lf 55528357404707) (lf 55528357404707)) (lf 565315) (lf 1876069)) (node (node (lf 11879587985) (lf 10470088732) (lf 11879587985) (lf 11879587985)) (lf 10994520702001000833058) (lf 1695949) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 13892812828) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 51132995510293) (lf 8389615725)) (node (node (lf 6375612447) (lf 12886392896) (lf 6375612447) (lf 6375612447)) (lf 4228341803) (lf 53332555816989) (lf 3457315))) (node (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565667) (lf 917583) (lf 125905692565667) (lf 125905692565667)) (lf 97926090784102505085681668) (lf 1062975421309026468)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 95119232770189) (lf 15906513101) (lf 62129856929839)) (node (node (lf 88520954929301) (lf 13087604776) (lf 88520954929301) (lf 88520954929301)) (lf 12282388643) (lf 990910679573102740) (lf 3162371)) (node (node (lf 18143888220177) (lf 12482797626) (lf 18143888220177) (lf 18143888220177)) (lf 3959857181) (lf 139103053766869) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (lf 1432179870104141854) (lf 53332690001951)) (node (node (lf 385041) (lf 3441009) (lf 385041) (lf 385041)) (node (lf 56627600613411) (lf 138552827412566) (lf 56627600613411) (lf 56627600613411)) (lf 98531217821735768159698950) (lf 1071984270166769830)) (node (node (lf 86321931657363) (lf 98966247473176) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 62128917192777) (lf 974899)) (node (node (lf 120409073901723) (lf 13892943916) (lf 120409073901723) (lf 120409073901723)) (lf 12953510069) (lf 136903762043081) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 15301640259) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 1859683)) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 1333091880732508196) (lf 17047535718) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 6641530511650192507012) (lf 138548666662936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 26941055115281) (lf 5839151123) (lf 25233924214)) (node (node (lf 121506840682645) (lf 12080242740) (lf 121506840682645) (lf 121506840682645)) (lf 12953395353) (lf 9150593986187708924056) (lf 3277079))) (node (node (node (lf 40134925950981) (lf 3162463) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528357437477) (lf 13422690376) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 1603340847750594628)) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 1794243) (lf 110016824881924623630434348)) (node (node (lf 7895918115861830975622) (lf 125354795368476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446912512144) (lf 12544200348022960848916) (lf 16980476124)) (node (node (lf 6375596055) (lf 1491023) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 68725987057749) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 3539301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 16912449615) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 65427854647335)) (node (node (lf 15944596496403) (lf 14362402902) (lf 15944596496403) (lf 15944596496403)) (lf 130304007577765) (lf 13758931085) (lf 140203773452463)) (node (node (lf 10268876937) (lf 116559507521576) (lf 10268876937) (lf 10268876937)) (lf 6863008549520194945170) (lf 12618104422856248672278) (lf 3252619)) (node (node (lf 35736342700049) (lf 13893058618) (lf 35736342700049) (lf 35736342700049)) (lf 8389091357) (lf 139103322218709) (lf 3359035)))) (node (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 12885819456) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405471) (lf 53332690051105)) (node (node (lf 647215) (lf 3539313) (lf 647215) (lf 647215)) (node (lf 127004935774371) (lf 15033303136) (lf 127004935774371) (lf 127004935774371)) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 981886983952621714) (lf 125355869110316) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953510057) (lf 136904298930389) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 1597552) (lf 11476983971) (lf 11476983971)) (lf 1581121) (lf 7181492323)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (node (lf 11342766245) (lf 138555109113976) (lf 11342766245) (lf 11342766245)) (lf 630851) (lf 1941613)) (node (node (lf 17044108140563) (lf 98966515908636) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 14698602707) (lf 16712016089)) (node (node (lf 990879889489084564) (lf 123157382692916) (lf 990879889489084564) (lf 990879889489084564)) (lf 864791196094234776) (lf 104576584825608357357961242) (lf 3490073))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528894341157) (lf 14227767375) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 130307766132963)) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (lf 102266259726498) (lf 6241787981) (lf 130307497500845)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 121510330785941) (lf 16980476124)) (node (node (lf 12819112095) (lf 15033876576) (lf 12819112095) (lf 12819112095)) (lf 104466155454618) (lf 68725987057693) (lf 3457321))) (node (node (node (lf 9887797112474236461060) (lf 3457387) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (lf 125907571875973) (lf 13208400242012120989734)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907620) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557072917) (lf 118761685926086) (lf 3326211)) (node (node (lf 87046201075363972919820304) (lf 125356808634426) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362444829) (lf 139103322218653) (lf 3277119))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a562c47b0acd 0x18aa2e7c5cf0c26 0x13622eec5150bba 0x1542563c5f30c0e) (w 0x85c2264ac988ca 0x85410280b09597 0x2b3e1eb8300959b 0x1fa63cb88b70fd1)) (q (w 0x22ac568c8bd0fdd 0x2b5645e88aa95a7 0x20ca56bc5f70ead 0x242668775114e) (w 0x136256dc46b15b3 0x210256ec5eb0bf6 0x180426c4adf917a 0x1e2c4064ae18bde))) (q (q (w 0x2b9629f858695c7 0x1fc4573c89b10e5 0x1dd2575c65915d3 0x1e623bac0090eee) (w 0x2405087731172 0x2bb645788068eef 0x231c43c4aef915a 0x2bce2a1872a95e3)) (q (w 0xb7a57ac8bd1175 0x2bde18283010472 0x22d23c4c789108d 0x2c2423c73b0f16) (w 0x3ca57cc20b043e 0x1e043d04afb828e 0x2bf641087a18142 0x1d5257fc0850609)))) (q (q (q (w 0x4cc1c54b018b92 0x2c160c583de9607 0x18c3cb88b70f19 0x22843914b078142) (w 0x2c2610d80b09143 0x2c2e08d853d0ad1 0x1d9a586c7890fe5 0x22f43dc4b0f884e)) (q (w 0x2c4e29c857e9623 0x13623fac78b0fe9 0x1d6258ac5fd0bda 0x14ec3954b178d7e) (w 0x2c6e302875e9633 0x55258ec5390b01 0x1a4a58fc1e101d6 0x22b2590c6470d3e))) (q (q (w 0x7d43134b23915e 0x22f44314b258bb2 0x21a2593c8bb10c7 0x10443b3486990d6) (w 0x2cae302875a9653 0x15a2570cae10eb5 0x19243954b2d8bf2 0x1c942ad866c965f)) (q (w 0x2cc627c86e88ab7 0x13343cc88b91061 0x1bc43768b338142 0x2cde4638892966b) (w 0x1d0259cc23d0e55 0xec44c14b3b8d36 0xec44b54b3d876a 0x238400e4b3f875a))))) (q (q (q (q (w 0x22bc4384b4193e2 0x2d0e29e80f290e3 0x2c25a2c11b0039 0x271a5a3c8f314c2) (w 0x2d2e1de8b498762 0x1d7a516ca2d0039 0x2b7c4554b4d8dba 0x2d4636e8758969f)) (q (w 0x1e0c5a9c8ab0e75 0x1cea5abc86f16ab 0x218c4204b59969e 0x4845a148638c56) (w 0x1f0e45c87c296b7 0x1d725aec5d90ab1 0x211c4064b5f8b92 0x2bbc222480d888a))) (q (q (w 0x2d862978554908f 0x1c943248b450ad5 0x2d8e10e817e968b 0x18ac3c2c78510c9) (w 0x12e4275848c96cb 0x14ec2b44b678976 0x2dae210876696d3 0x21ba5b6cb5916b9)) (q (w 0xd340584b6f917a 0x2b5656a886e869b 0x2dc6285850d0975 0x2dce18c81df0161) (w 0x2dd6439889b1089 0x196a20fc41f0161 0x12e2574c38115d2 0x745bbc45708b2)))) (q (q (q (w 0x2dee396873696f3 0x196a5bec4270ec9 0x11d42954b7f8c72 0xe025c0c4bb0972) (w 0x11ec3364b838fea 0x230644d88c0970b 0x1db25b3cb8116cd 0x2d5c5bf468f8d1e)) (q (w 0x2e0624c858296ff 0x15523c3c7871161 0x223440f4b5996b2 0x12ec23b852a903f) (w 0x2a92295cb710972 0x13cc3ab4b878ece 0x1afc5af4b8989ea 0x2e2e323866c96bf))) (q (q (w 0xa045c6c6dd0cd1 0x2e46136838a971f 0x2c25c9c6470ccd 0xdcc00e4b95863e) (w 0x2e661ef8b9786ea 0x2e6e1fc83fd134d 0x15525cec3fd126d 0x2cdc43c4b9f961a)) (q (w 0x10a421580b090f3 0xfe41f2898c966f 0x2e8e39787389743 0xf82570cae112bd) (w 0x15625d2c0b105aa 0x17fc3ad486390c6 0x2ea62e4875a974f 0x2e525d5c3490161)))))) (q (q (q (q (q (w 0x2e561ef83e303be 0x107420f4bad83b6 0x13343c08838883f 0x143c3b48a7c8f03) (w 0x181429c85688ed3 0xf8a5d8c127175f 0x175c4314bb385ae 0x2ed60c580b090c7)) (q (w 0x2c25dbc4311449 0x262a5dcc433086a 0x2e1a5ddc9cd07da 0x26720efc20903be) (w 0x281a5c3caa30802 0x10b41ee4bbd87ce 0x20c641884cc977f 0x2d0a5e0c2d707b5))) (q (q (w 0x12642c34bc3831e 0x2f1e35f875e978b 0x2ed25e4c47b0ccd 0xb545df4bb585aa) (w 0x62c21783de977f 0x2f365df80b11797 0xf725e7c6bf0601 0x22bc4214bd185ae)) (q (w 0x28625e9c8bf1087 0x2aaa5eac20f0422 0x15da5ebc9c704b6 0x2941134bd98a5e) (w 0xc841ee42238446 0x126a113c6fd064e 0x1c3a24fc49f0d4a 0x1dca5edc3430a36)))) (q (q (q (w 0x18e432c4bdd9172 0x2e060a68b8097bf 0x1dc63b8882f0999 0x20be067831b0161) (w 0x159a5f0c12b0ad5 0x14fc2bf4be38a76 0x2f9e292863097cb 0x2fa613e84870cd9)) (q (w 0x19b25f5c5390e55 0x191c23d8bed8d3a 0x2fc629d856c97df 0x2fce141826f0039) (w 0x10643ce888d0ffd 0x170c0ce44198142 0x13e426c47ff81ca 0xa24007829097eb))) (q (q (w 0xdb420d83de8513 0x212e463884a8523 0x1a525f8c5ef17e1 0x2fde32384990d3a) (w 0x2c225fcc5170955 0x166c59d42098412 0x2fee38c86589613 0x19b2576caed0f75)) (q (w 0x21ac3df4bfd88fe 0x59c600c8b317ff 0x30040b44c038e7a 0xc12600c05d0e7a) (w 0x1dec41a4c05811e 0x95415e477b899a 0x20d6240866e84ab 0x19a2603c10b0aa9))))) (q (q (q (q (w 0x67c0df4c098d3e 0x30363968ab69817 0x1d02607c05d02d9 0x117c2ac4c118d4e) (w 0x30560f98c0e9827 0x2d8260bc4650ab1 0x1c742aa4c1988ca 0x1b3432c4c1b8cb6)) (q (w 0x176460b4c1d8c72 0x30860fd8166983f 0x1972611c293056d 0x2dbc3ed4c2588ca) (w 0x2c444204c278cba 0x1f7c44d87bc9623 0x21044378c1a9853 0x20ce41984cc90df))) (q (q (w 0x1c5432d8b750aa9 0x1e0c455873b0e26 0x145c315478390de 0x2dd60828c1490df) (w 0xe2a615c4f70cdd 0x22bc3ee4c2d8502 0x1cec5a785528fbb 0x2f7a617c72f0a5e)) (q (w 0x1b846024c3195aa 0x20ec45b87969867 0x30de28f8c358142 0xc0a3c3c7870fbd) (w 0x1a843a047df811e 0x30ee31c86789873 0x1f023ccc7990141 0x2b4c39e478b8f16)))) (q (q (q (w 0x22bc3dd47c18702 0x22bc432886e95a7 0x230443947bb8f76 0x1fa405048738cae) (w 0xd2c0584345868a 0x1c842a947e986a6 0x1fbc42088c18702 0x30f628b84ac8fdf)) (q (w 0x154a61fc71b0aa5 0x1d425c4c418bae 0x48c08b801c9887 0x311e085816c988b) (w 0x145c39e8b651159 0x31265958ac296cb 0x2b0c625c3fd1449 0x313e2088394989b))) (q (q (w 0x1d6a628c3eb1411 0x29f41f48961158e 0x2d5445d4ac79492 0x17e42ce856e96ab) (w 0x3156459873c98a7 0x171a3dfc7bf10d6 0x162c2b44c578bde 0x2b743ad4c598a72)) (q (w 0x196256eca4914fa 0x96c15e4c5b96be 0x317e1b3838a98bb 0x2b0a630c4091395) (w 0x10244b04c638812 0x20e641c84cc98cb 0x16d2633c4031449 0x31a62b6856f0a72))))))) (q (q (q (q (q (q (w 0x2c342a94c6b8c0a 0x1e163c2884c98db 0x15d4426c84b1045 0x192c3954c6f894e) (w 0x2d3e5a7855098e3 0x225a3c8c8a70f21 0x2052639c8ad115e 0x1dbc0044815914e)) (q (w 0x8340e2476f916e 0x184c2ba4c75810a 0xb5c1234c778a6a 0x99c16b82fc98f3) (w 0x31f6232878298f7 0x1d9a63fc13d0b01 0x1b4450f4c818862 0x321647080b09907))) (q (q (w 0x183630884d30c19 0x1822308c5170e1d 0x15e2643c4d109ae 0x22ac39e4c898a5e) (w 0x22ec646c8bd1917 0x323e38d85509177 0x22a2037c06f01a9 0x2cdc3b34c919096)) (q (w 0x14943194c938a4a 0x10dc21c80b0992b 0xd361aa834c992f 0x18ca1aacb0f1239) (w 0x108c0584c939926 0x8743064425884a 0x14bc2a94c99841e 0x9dc323866a9937)))) (q (q (q (w 0x2e2e13b8b8a8cd7 0x196a64ec37f0aa5 0x1ce22a6c71d0a9a 0x15fa5a7c52f169e) (w 0xd2c2264c9f8932 0x324a650cb370162 0x2c544a14c938b22 0x108422649f193e2)) (q (w 0x123622b848c9947 0x35427d80850c1d 0x243c20f8a08994b 0x32a604281bc994f) (w 0x1822655c72f13b9 0xf7a656c4cf09aa 0x22c5cb4caf8b86 0x32c62e18caf037a))) (q (q (w 0x6f4659cbb50601 0x1834658860909f6 0x182265accad190e 0x18346588cb509f2) (w 0x2e5c5e04cb5990e 0x45c0d88123003a 0x2f06643860d196a 0x1d5265bc25b133d)) (q (w 0x1c6c1828cb98d7e 0x6ec3f785530492 0x22bc45f85c901ea 0x22ac45e8841115a) (w 0x6b41018ba49977 0x2e963068cad196a 0x1ce41f88cbb139a 0x32d63a685470c1a))))) (q (q (q (q (w 0xf1265ec6bf0609 0x32ec39c4cbf80e6 0x1d342a3860d1977 0x278c2cc8c9e9983) (w 0x6f4660872d1956 0x13b430485c10b86 0xd4c038808501aa 0x1d342a3860d1932)) (q (w 0x2cdc1f88ca680e3 0x1d342a38cad193f 0x330e210890e9983 0x1c466083f111c2) (w 0x33161f889cc9983 0x11323cec88d0f39 0x151c6608cc79932 0x6f2664c9cf0e9a))) (q (q (w 0xf8416b82eb188a 0xdfc15e4c458316 0x2c46228cc49997 0x151c6568c870c1a) (w 0x27f2666c8dd0e9a 0x31140584ccf87e2 0x33241a58ccc99a3 0x273c64c8cc100e2)) (q (w 0x2e62038c74d0a8e 0x331a5ccc1b10246 0x262a660c74d0a8e 0x2bda038c40700e2) (w 0x170c30484f9159e 0xd4c0428cbb037a 0x151c30680a70426 0x2cdc5044acf8e9a)))) (q (q (q (w 0x33261f888e1198f 0x2b3c6648cc3083d 0x33363a68547195a 0x3542e184ed0c11) (w 0x21465f8cbb037a 0x1ccc1bc821306a6 0x32fe3a685470c1a 0x333465f88dd1969)) (q (w 0x32fe3b88810996b 0x32d4666c34f0789 0x210265ac73306f2 0x42c2a98c8d991a) (w 0x172465a87151232 0x101c4e780711316 0x16ac64c8c9480e3 0x32d62858632992b))) (q (q (w 0x326465a8b37194d 0x1d342a38c950b56 0x13543074ca787e2 0x29f420f44cf899e) (w 0x12642c244d58842 0x239c47784d88c1f 0x17f42f68ca719a7 0x33561f88a08994f)) (q (w 0x1d342a384cf193d 0x12409d817e899f 0x133c009804b0016 0x32641bc8c95194e) (w 0x4ee2d5874d0a8e 0x133e47388ef1629 0x23be20483f11285 0x27c209dc13b1981)))))) (q (q (q (q (q (w 0x29246224c9587e2 0x239c58a4c458162 0x239c3b38c4491cf 0x111c3a685471932) (w 0x311609d834b06a6 0x144464fc6eb0e19 0x6846228c94994f 0x151c64c85ab196a)) (q (w 0x1d9c6324c458e9a 0x4ee09d8c45088e 0x27ac46e89d91925 0x264458a44479956) (w 0x102449e4c45932e 0x329209dc13b188a 0x2b2a622c52500e6 0x17b410b8c45083e))) (q (q (w 0x29ac35584b29927 0x1d5453286c90b22 0x156438d852f08be 0x22f445f88410aa6) (w 0x1ce445688ab115e 0x143453889270216 0x2cdc66a49278a16 0x3256355867094cb)) (q (w 0x249c6498a651595 0x17242a3874d188a 0xde41e282170bda 0x4e2267c4cf0e66) (w 0x2c540de80190022 0x107c0c583e105d6 0xd4c1a582170162 0xde466684ce924f)))) (q (q (q (w 0x276458a44cf8e66 0x32544ab4a6593a6 0x117c3aa86bf0d92 0x154c2ac82490e36) (w 0x42c45f88410fde 0x24444ad88af117a 0x1ce420488ad1156 0x1b0c3678780988b)) (q (w 0x14c400487550efe 0x964125871b0a66 0x22fc42087ef0aa6 0x24ec45788bd0216) (w 0x256c4668947129a 0x311445688ab1222 0x133c3c0c7390812 0x85c4a044cf8b92))) (q (q (w 0x1e02223c4470812 0x133c4c88997162a 0x273c038813b088e 0x19c2038c4070b92) (w 0x2bec058413b84ee 0xb5c2e08b97003a 0x2140d9808b05aa 0x301418282ff0c12)) (q (w 0x111e3068cad190e 0x133e3cb88b70f8d 0x107a3c0c76b1449 0x1d342a38cad159e) (w 0x7416b830095f7 0x63c652806509f2 0x21430481bd09da 0x321c57d8bc11962))))) (q (q (q (q (w 0x151c3068cbb1932 0x330c2264bc18e9a 0x2f042a3874d1932 0x9d400e4bc1939e) (w 0x63c63d84f9180a 0x32c40de83c50c12 0x2bec5d28213010a 0x32ec643873306f2)) (q (w 0x31163a685470c1a 0x3104297858511ed 0x13c47d88cb0216 0x2f042db8c450096) (w 0x21044e785470e66 0x1c439c88ab117a 0x321c57d8cd09783 0xd4c1a5860d195a))) (q (q (w 0x23743a685471932 0xde45e0834f078a 0x331a57dc9cf0e66 0x1d342a38cad159e) (w 0xfc457d88e1139e 0x133e26780a0959f 0x11325e0c6eb0e09 0x151c4e78c99159e)) (q (w 0x33242264c458e9a 0x1afc18280850372 0x154c124871b0eaa 0x311448d810b0fde) (w 0x151c30689cf195a 0x22ac45e88410e9a 0x22b445788bf07e2 0x311657d85c90e72)))) (q (q (q (w 0x2b3c1f8876b1411 0x27f428b870d0dd6 0x2bec4f98a03112e 0x1ce445688af07e2) (w 0x22b6622832b00e2 0x27845f987e9088d 0x22f4420855108ca 0x62c0c7873d1156)) (q (w 0x182427c84fb037a 0x172464c8b991962 0x151c3068cad190e 0x2464662842111ba) (w 0x1d346468c410216 0x27544f58715139e 0x1c645689df00e2 0x6de10981b71749))) (q (q (w 0x1c34223c6eb0ed9 0x2fe2456c5170c1b 0x1c44c54acf891e 0x15342a84071880e) (w 0x14cc2988ad895f7 0x1fbc2a982590496 0x2dac4b04b999082 0x27c64fb89f0974b)) (q (w 0x25025f9c3f113e5 0x1c60388a650812 0x1daa532cb6b1579 0x9043954c458842) (w 0xc140188ca49927 0x3266065803e992b 0x13cc2768c9505d2 0x6cc0c78609003a)))))))) (q (q (q (q (q (q (q (w 0xb5c5fa81ad0362 0xf741ef8bcd195e 0xdb46568c870862 0x2fd616b801c8367) (w 0x1c447281b31449 0x2f320d9c74d0a8e 0xfc44f64c8786da 0xe020d9c1b3192b)) (q (w 0x1ce438b871518da 0x1fbe3f788bd1156 0x151c20d81b70899 0x96c55441b78e9a) (w 0x6dc1a98bcc98db 0x1d342a3836d195a 0x32c608587ee994b 0x280a652c9051949))) (q (q (w 0x6cc6528cb587e2 0xfc448d4ca580e2 0x1b3c3618b989977 0x2104620871b0eaa) (w 0x1cf445d88ab117a 0x27bc46f89f512d2 0x210665d810b07e2 0x2e661cf83a1199e)) (q (w 0x6cc03885c9036e 0x106c1ca41b7994a 0x1340258cbb86da 0x1c42e481b71732) (w 0x1d520dbcca50366 0x32b464348bb9176 0x2e641a9874d0a8e 0x32ec4704b998b92)))) (q (q (q (w 0x2e64025804d07e2 0x1c40d98ca5036e 0x28345098b148367 0x109c50441b78366) (w 0x2c5656583f10836 0x10925ccc9f71909 0x3216213890f14fa 0xde449387671411)) (q (w 0xd4c64283a10a8e 0x1612473c8e7162a 0x1da44734927829a 0x1da658a8353190a) (w 0x1da2473c7671271 0x1c40d981b707e2 0x6de20489448367 0x1341ca47698366))) (q (q (w 0x13ec1804b158096 0x2dac6324c8589f2 0x6ce0d9876911de 0x263c3b4cb0f1351) (w 0x1c620380710366 0x6ce0e083d705f9 0x45c0a3854301e5 0x2c400e84d90316)) (q (w 0x22c16a82d7172e 0x21418282ff180a 0x2ed417e4147860a 0x2e5c1ee4bb58382) (w 0x32b604582f3194b 0xc0408b812317e9 0x7025fac08518ea 0xbbc6524cb39966))))) (q (q (q (q (w 0x51c5fa8cb30116 0x745cb8bd0828f 0x2fd60e281170246 0x3296175808b1949) (w 0xf7a450c8c71141 0x745cb8cb3831e 0xbfc18282d70116 0xbc27780d4972f)) (q (w 0x64c0c7813909b2 0x2ed65da81c50382 0x51e0a38cad17e9 0x32ee32c871f0701) (w 0x51c5dbcbb7139d 0x23945098a0d00e2 0x8345e64147836e 0x6dc1b688e51426))) (q (q (w 0x51e64a8147139e 0x4e2347c68f0729 0x7140e08039031e 0x6ce04281b31983) (w 0x3254216842f0162 0x284c038854706f2 0x330e0a389cf11ca 0x2ed65cb8cad1769)) (q (w 0xbbc26c819307b5 0xdb45da8cc1011e 0x10244a28cc3192a 0x2834038854706f2) (w 0x51c4e788e51426 0x2ed65db8c9487b7 0x13d401f80c91799 0x63c0d484d9003a)))) (q (q (q (w 0xbf416b83df0326 0x32c41248b97195a 0xf6c4728a13141a 0x10244a28bb506da) (w 0x51e4e78147123a 0x175c50c82151799 0x2394509836d028e 0x10244a283db139e)) (q (w 0x32945fa4147992a 0x51c0388a0d176a 0xbb41ee43db91ca 0xec64380d309fe) (w 0x151c1bc83db0272 0x13640c781c506da 0x51c65281c10326 0x2ed4509807111ca))) (q (q (w 0x6dc64a8a0d139e 0xfc464389ec87b7 0x33c4e788e51426 0x2dca0a3c14707b6) (w 0x51c0db43db819e 0x6de2eb87ee828f 0x1fda5b9c42113d5 0x2dcc66247f7918e)) (q (w 0x22c4573865c972f 0x2e5e5cb8146976b 0x175c5aacb550ea9 0x2f360bb80d4976f) (w 0xe840a38b970899 0x6cc20f4b97828e 0x2fd616f82fc8367 0x151c1bc81b30899)))))) (q (q (q (q (q (w 0x6ce5cb814700e2 0x4e4007827517e9 0x2140e081c501ca 0xde466a8b370852) (w 0x1dcc0044ca58a8e 0x1c4652844c8ee7 0xf140d98b97028e 0x27645cb873306f2)) (q (w 0x51c20d844c8367 0xe45fa4ca58366 0x7140728139001e 0x108c21280850382) (w 0x151c1bc8ca5089a 0x6cc5cb814700e2 0x143c5be8a7c8847 0x6ce0a381b30846))) (q (q (w 0x51c0d98ca318c9 0x245ee87b2828f 0x1e763ce80a08847 0x12646214b7d8f6e) (w 0x2f7624c8690972f 0x23ba621c6390cf5 0x18c20a3c1b3028e 0x21020d9c76b194e)) (q (w 0x2cdc0d948418bae 0x2c7e0258b1e9947 0xb6a3ffc1b10ffd 0x12403d4ca58642) (w 0x127622c849c80f7 0x193224dc4590935 0x143c37e464d88ba 0x1be628786f88dfb)))) (q (q (q (w 0x1512245c4570915 0x134154454588b6 0x1bee28786fa8553 0xab2155c04d0555) (w 0x12c0ac42ad809a 0x556025815482b3 0x55a0adc04b02b5 0x142c29341578096)) (q (w 0x142e28585288a4f 0x1da03cc04900f1 0x115c24440778092 0x14a6287882e8913) (w 0x512417c4310ed9 0x140c28e41458086 0x124e02384928a3b 0x125a24ac0470929))) (q (q (w 0x10402f4497808e 0x186020806080bf 0x11ba031c04100c5 0x113c239446f889e) (w 0x1866283861888e7 0x11c237ac5090de9 0x140c28f4471889e 0x1bce28486f28a3f)) (q (w 0xa6a322c4550c89 0x11414e429b808a 0x2e461b48b90853b 0x127a5dfc36d177d) (w 0x14ec62b449f88b2 0x19ae34f866a98af 0x2d12583c041160d 0x2bc5d64b4588ba))))) (q (q (q (q (w 0x89e2878226815f 0x2d9a570c94915c1 0x1dfc0044b6796ee 0x1de63bc80088eff) (w 0x282004c77d0011 0x1e5c050477d8f36 0x2863cf80a08f2f 0x382060c7a30181)) (q (w 0x1e9c070479b8f4a 0x1e7e3e6823481c3 0x8d23d1c7cf0469 0x20dc26642358f96) (w 0x16fe42885be899b 0x1af2322c86d0c89 0x21f435e47a590fe 0x1e9e45187228d7b))) (q (q (w 0x8d2391c8a50e45 0x231c35e4235918e 0x1f2e44d88288d7b 0x1e8a3e6c89b1131) (w 0x226c3d247a39136 0x1f3e435882a8f4b 0x302414c86b109d 0x21ac07040c190d6)) (q (w 0x1e6e45e879a81c3 0x16fa3cfc8bd0f3d 0x22f43d345bf917a 0x209e45788268f4f) (w 0x1f823f3c80f0fcd 0x22dc40c47e1901e 0x206645b8856901f 0x1e5a415c8b71111)))) (q (q (q (w 0x22e43d54797916e 0x204e45c88128f57 0x220a41bc8b910a5 0x22e43b9484f9172) (w 0x20c645c88308ee7 0x1eb240ec8a71039 0x229c3da47ad914e 0x1f5e45387d68f6b)) (q (w 0x2212322c8a70c89 0x22343bc4851911a 0x2642f80088ef3 0x1332050c85f0141) (w 0x200c3c944cd90be 0x1ec640187b08f27 0x1ff23ecc8030fb1 0x200c3bf47fd9006))) (q (q (w 0x117622e801c8eff 0x7222bc4570039 0x116c00e44d189a2 0x116622c801c88b7) (w 0x7226bc4d70039 0x289c00e48039456 0x215e4c8801c90a7 0x7242fc96f0039)) (q (w 0x28e400e486b9492 0x21f64a4801c90db 0x7243fca3b0039 0x26cc00e48839462) (w 0x2226506801c910b 0x72446c9d30039 0x248400e48999482 0x228e522801c9137))))))) (q (q (q (q (q (q (w 0x72452ca350039 0x6426c401d947e 0x4600884d88033 0x124a00dc01b09b1) (w 0x114424a449388a2 0x11462288496892b 0x1252249c5050925 0x141422844958a0a)) (q (w 0x125e286849c88a3 0x116224dc50d0935 0x23b44014459809e 0x127e286849e893b) (w 0x215a26cc8e910a5 0x234c42f450d91aa 0x214e487886a9007 0x21f242bc8ff10d9))) (q (q (w 0x240443f485f919e 0x21b647b888290d7 0x221243ec8f31459 0x2394444487f91b2) (w 0x221646e888c9107 0x226a444c9071131 0x242c451488d9196 0x226e47d88a49133)) (q (w 0x2ba00ec9050039 0x253c57040af8152 0x14ae2958b669147 0x284c16b80191105) (w 0x15b2452ca130022 0x1ca41b988a788ae 0x22de00c887c915f 0x22e653082d70022)))) (q (q (q (w 0xf8a45ec19909ad 0x231e26b88bd06ea 0x233e49d825b12ad 0xf8a474c7290ad9) (w 0x231e2e188c706e6 0x107c058818b07c1 0x25f4364898091e7 0x23ee1ba8b4291ef)) (q (w 0x23ca480c63d1141 0x352482c34b06a6 0x10c41ee492180ce 0x13d42b6494986da) (w 0x13dc2b6496f89f2 0xd741af87749323 0x274e0c982909367 0x28361ba837309ad))) (q (q (w 0x121c01e86e30609 0x28ae04282fc944f 0x28b64b9896d0eed 0x2632518c2570579) (w 0x122251ac3e907fe 0x28e6336866909ea 0x250a51dc69b0c8e 0x28d651a893d07ce)) (q (w 0x114251fc33b0e1d 0x225a520c50515fa 0x29263878a458fba 0x2892570c3390e1d) (w 0x119c2ac4afd875e 0x6c00c888888cf 0x2dde3b389ca96cf 0x2fe245bc01b116d))))) (q (q (q (q (w 0x6442f4bad80ba 0x645a04bf98036 0x126425a4ca78036 0x33061f48a06995b) (w 0x1eec5ba4cc392be 0x18aa3ddc1f30bb2 0x145c60784ad0a9e 0x6c2864cc780ba)) (q (w 0x7ec6634cc98032 0x209c4348cc699a3 0x150400d845a99af 0x16142c0804f0a7e) (w 0x336e28a8b3299b3 0x22623dec7cb0f79 0x165c3a04cdd86d2 0x269a670c6a119bf))) (q (q (w 0xf945034ce387ce 0x4bc08e888899cb 0x33a63f0882c99cf 0x6c00c80111105) (w 0x64008887e99d7 0x14cc2a94ced8036 0x33260088cc899df 0xaf2678c5930c5d)) (q (w 0x7e40b64cf380ba 0x445b34cf580b2 0x329e0088ca696cf 0x24ba67bc6390cf9) (w 0x123c2534cf98d9a 0x33f6288863099f7 0x20e267fc6eb0e0d 0x196a680c5cb0baa)))) (q (q (q (w 0x1f3467f4d0388ca 0x1a5419286fc99ff 0x2b4c6684d058d22 0x202c4348807104e) (w 0x341e1428bfc99a3 0x3426323869b0cd1 0x342e08285d90aa5 0x335a686c8691139)) (q (w 0x227c44b889d0f16 0x111266bc5170e1a 0x334619f81fb19a2 0x6c00880191109) (w 0x7c44aa49d993b2 0x1bac3b14d0f83f6 0x1962689c7071a23 0x26e46764d1584ae))) (q (q (w 0x305a68bc6db19db 0x20923dcc7b915be 0x1ee45ba482596de 0x20ea3dcc1050bb2) (w 0x33ca68cc51f0ee2 0x1040b44d1b84a6 0xf945014d1d8086 0x32de1298cb69a3f)) (q (w 0x33aa5fcc01117f1 0xe8c4c54a139426 0x348609e839499d7 0x1c846034d238526) (w 0x21d43fa87890702 0x111a692c65b10ee 0xf944dd4d278822 0x22de00888b69a53)))))) (q (q (q (q (q (w 0xd5a694cd2913f1 0x34b60568d2b814a 0x199a697c6370cb1 0x154a698c4770d3a) (w 0x1962699c5310b96 0x4e269ac6c10c76 0x2c3c5604d3781ca 0x34ee5878ac29a73)) (q (w 0x34ec69ec3e51445 0xe744f48a071392 0x147c3144d3b93d2 0x1d6c69d8abe9a7f) (w 0x2f0635f8bc09a77 0x4400d80191005 0x350e36588329a83 0x26124bac9751a81))) (q (q (w 0x11ac4184d418eb6 0x351e69a865d1a8b 0x14cc45086530aa9 0x3526126825d0ee6) (w 0x352469a8d451835 0x155423687729a8b 0x1c841b083631a97 0x15344504d459a8a)) (q (w 0x35361b0824d0c7a 0x1641a0851b0181 0x114c22a88a08183 0x354631f88309a9f) (w 0x11c2267c4cf03fd 0x14cc2a9855509c6 0x1e5c3cc88110ee6 0x108e21181449aa7)))) (q (q (q (w 0x3026aac52f0a66 0x34cc6a240c183f2 0x4246a687729aaf 0x154a6abcd5701f6) (w 0x59a6acc5310b76 0x11126adc1e903ae 0x22826aec33d03ee 0x50423084511aa2)) (q (w 0x145c25684ab0a66 0x1dcc40e805d1802 0x1f3c3cc877d1aa6 0x22d43c58d1d1166) (w 0x2b7c69988a91a9e 0x2aba6a7c7391156 0x5a26a8c9a9169a 0x11c40008053028a))) (q (q (w 0x1e5c3ce88110f6e 0x113c2aa4d5f9a3a 0x6942a94d6188a6 0x154c27185549ac7) (w 0x14542ea86249acb 0x105e20b83d29acf 0xc443228653056d 0x11c2322c3310de2)) (q (w 0x1c3438385170ca2 0x1dc441988110c8a 0x22c43e688b50fc2 0x1ad438346458662) (w 0x2284322c6450d6e 0x22a4003800106c6 0x619888b10f9a 0x1ade14a822f056d))))) (q (q (q (q (w 0x35a6029802d0579 0x22d43f086b70c89 0x191619888b10f9a 0x1c1c28b86c108e1) (w 0x20cc40886ef0e1a 0x22841b087750ede 0x35940008d690c8a 0x22a46998d610aaa)) (q (w 0x347445887cd0fc2 0x619888b50f16 0xaec322c3110e19 0x22d43f0805d0a2e) (w 0x1ade19888b10f9a 0x175438784e50ab1 0x14cc0a24d6b8a2a 0x141c3144d6d8a5e))) (q (q (w 0x104c2224d6f8a06 0xd8448084709ae3 0x20e43b8877f1022 0x1d2416683d29ae7) (w 0x195415b4d7586c2 0xcc4386870f0622 0x116c22e872a9aef 0x35ee591873c9af3)) (q (w 0xcfc423c8470e79 0x35fe36e8aa89afb 0x21543ce86ef0ef5 0x2df46b645e58bca) (w 0x34740b38d7d0826 0x215639e88b50f16 0x2df626f84dd0ab1 0x35b620a81e91af9)))) (q (q (q (w 0x360628185090e19 0x360e1c58365078d 0x3616021804102d5 0xf4a6c3c05d0571) (w 0x5942224d898d72 0x1bbc4194d8b857a 0x36363b987750f32 0x363e08e812f1119)) (q (w 0x364615b80250575 0x364e1368c050035 0x365602c81f702d9 0x365e08e812f1681) (w 0x263a6ccc24d0cb1 0x344a6cdc339067e 0x109c1e24d138f9a 0x1cbc5ec4d9d889a))) (q (q (w 0x36862c8862e9b3f 0x6c00880190039 0x368e36d8a7194e2 0x5b26d2c6e114e1) (w 0xaf20f7c05903de 0x368c5544337866e 0x22de53088b69b47 0x2262530cb0f13b5)) (q (w 0x29e400d80110032 0x17946778d8c9b4f 0x1796383870f16fa 0x1c1c6a383110f31) (w 0x1e6428e86449b53 0x36a43658831107a 0x30d661a851c8c8b 0x36a6383870f0622))))))))) (q (q (q (q (q (q (q (q (w 0x22846d5c3630ee9 0x1bd43968675052e 0xc44050877d111e 0xd8c0c2879a8ceb) (w 0x11146c5877502c6 0x20ec3cb8413052a 0x19d4386851d107e 0xadc15e805300b2)) (q (w 0x132c260833f19e6 0x34ac0cf4d8b8e96 0x30143ef81c1062a 0x3ec2aa4c05811e) (w 0x195441c877f0a66 0xf4a695c6cb0d82 0x6142098dad861a 0x20ec3ba879706c6))) (q (q (w 0x17402c851d107e 0x362a0c2c74b0982 0x19163228daf8a62 0x35a433786bf0bc9) (w 0x1cac296855508be 0x1b7c6024db18b72 0xda43248db11b4e 0x27a2602c8990452)) (q (w 0x4fc6014db1872e 0x1b2c4184db381f6 0x1dd26a3cd351a8e 0x351407d81091a9a) (w 0x2eb26dac77d0f32 0x191c5f64db79482 0x1cb42aa8ab508be 0x2bfc0584bed8e2a)))) (q (q (q (w 0x1afc2e3818d0fd2 0x1bbc00087070a5a 0x242c53c8a770e92 0x22c43e688ab15be) (w 0x206430c4db9860e 0x35a423886271022 0x14bc5ae85d903e6 0x1d246dc800112be)) (q (w 0x21a445a87e114ee 0x1f346b586b71166 0x1cf44558adf1162 0x206639686788003) (w 0x36a26dccd230575 0x1c6423587991aae 0x197418880590e26 0x33cc15b82bd0cb2))) (q (q (w 0xce436682570e0e 0x9246118bf69aaf 0x1cb45f68a97156a 0x1bbc3834bed8e5e) (w 0x2b7c6db8d529847 0x36de45987cf1156 0x36dc35b8bed14b5 0x290c484872f0e5a)) (q (w 0x92c12c87e114ee 0xd6c1c0825b155a 0x22d43c58cf50fea 0x1cf44558adf0216) (w 0x353c3a4883897db 0x23c27f4db78f42 0x369c35f851108ee 0x1bbc00087070e1a))))) (q (q (q (q (w 0x34cc55688b10f9a 0x1adc52d88ab15be 0x11c460340018e7a 0x1dc43bf88110a66) (w 0x36dc35b80011072 0x9346d58d488003 0x35264558adf1152 0x226414980eb0729)) (q (w 0x1e7e114824d0f3e 0x1d243a5846b1071 0x18f41268d4d0cb6 0x35363d0877d0eea) (w 0xf1a6b8c1fb1ae1 0x313e21f8d5d189e 0x196c166846b0dad 0xaf411582ba9b57))) (q (q (w 0x36de045803e8457 0xa9406b8899025e 0x1edc1248395028a 0x351c09e841100a2) (w 0x5b43ce87991abe 0x35c46998c211afa 0x2dbc57181fb198e 0x35b445988690f9e)) (q (w 0x365419f83e912be 0x2ad46b2872f0f16 0x1c542aa845f0e5a 0xf9c4d388ab15be) (w 0x22d41f289c906ca 0x290c53b89e90e7a 0x19d415d4cc79212 0x1c3c52d86b300ba)))) (q (q (q (w 0x18bc28885910e1a 0x35a46638aa30c62 0x1c543978555152e 0x29dc52189090e22) (w 0x22ac56f87e11152 0xcfc6b688b10f9a 0x1cf445a878b1b2a 0x35143218d4e8ceb)) (q (w 0xf4402988a11072 0x21541e687a10f32 0x35c46998d7d02da 0x2b8c4548d6b03f6) (w 0x1f344558b6f15be 0x365419f8d6d1162 0xf3639e88b50f16 0x22a46da8d491b5d))) (q (q (w 0x2dbc56f87e115c6 0xf3445887cd1156 0x36546b687990efa 0xf4639e88b50f16) (w 0x1d243a58d651071 0x9746c548558e36 0x21546da83d10a62 0x1f8457188a90f42)) (q (w 0x1f344558b6f15be 0x1e2c6ca8d6d1162 0xf461e6873d116a 0xaea2f2cd2b0bc9) (w 0x19543838da9030a 0x130429885551aee 0x61619f824d0bca 0x61469a8645056d)))))) (q (q (q (q (q (w 0x1f8457188a90fee 0x1f344558b6f15be 0xcfc1f48d6d1162 0x1cf445a878b1b2a) (w 0x9346aa8554830b 0x6146008cf308ca 0x22ac56f88b50fc2 0x61619f8d6d0e7a)) (q (w 0x1796029825d0579 0x22d43f083d1030a 0x6161e6833f0e7a 0x360c097811d1809) (w 0x2ab41f389a70502 0x1ccc33a83cd030a 0x1f8453b8a431212 0x22c43e688ab15be))) (q (q (w 0x35b41f289c9087e 0x2aec19f83e912be 0x22d43c58d95140e 0x1dd20c2c9370e7a) (w 0x35f41e7877d0f3e 0x242406081fb1ae2 0x22cc4558a771486 0xcfc6b688b515c6)) (q (w 0x18bc2c8850a879b 0x325c1e68aa30c62 0x269c04780850116 0x29dc52189091aae) (w 0x1f84454890b14f2 0x1f344558b6f15be 0xfa44af8d6d1162 0x1c4c38b807d1576)))) (q (q (q (w 0xd943978a971586 0x22d41f289c913d2 0xa0467143cd8e7a 0x3d421f87331b06) (w 0x3046b88d4c879f 0x30608480fb067e 0x313a1e8c1e30365 0xa4c09e89e906ca)) (q (w 0x1640fb82bb02d6 0xf4405883071a9a 0x29e453b8a431212 0x42407d833f1216) (w 0x3045518ac3126e 0x355c1e689a7010a 0x71403e83cf155a 0x3d407d8109037e))) (q (q (w 0x290c4848733030a 0x2b8c45488b314ee 0x2dbc56f878b0fc2 0x272445887cd1156) (w 0x35b439e88b507ca 0x281c55d83e912be 0x192433740c1926e 0xf36249867c830b)) (q (w 0x1df21e7c64908b9 0x30454443d183ee 0x2722060cd3b0eb6 0x19164f48bed072e) (w 0x1f3432281b31545 0x27a4213873d1162 0xe5c1f689c88367 0x6cc0e387e9134e))))) (q (q (q (q (w 0x27a4213844d0656 0x288a0d9c90b14f2 0x44af46459b62 0x92412c824b04b6) (w 0xfb41c089a707de 0x33d432289c906b6 0x290c4848d6b1a66 0x22d43fa878b14ee)) (q (w 0x22c43e688ab15be 0x27a2000ca230e7a 0x328c1a9844d084e 0xfb44d3890b14f2) (w 0x455186451392 0x6cc39e88b10f9a 0x24dc5118abb1586 0x19146ce40019512))) (q (q (w 0x288c39980010656 0x1fa46ce40019586 0x36c44e483ed134e 0x29e43998001038e) (w 0x65118ac31216 0x40858db11391 0x651189371512 0x9520d9c7d104c9)) (q (w 0x304000425580a6 0x669d875b140e 0x1caa060c6ed0cf1 0xf944b246458a7e) (w 0x2c3c4b3467592d2 0x2fb60008d408f3f 0x29a451b88fd1665 0x34746b08b32980b)))) (q (q (q (w 0x191c34e8668989f 0x4fc3778796998f 0x20f441d87751062 0x1c3c383851d107e) (w 0x2ccc6d98d7299c7 0x34d432e87130e3a 0x338c19882b50cb2 0x300c0b6805300b2)) (q (w 0x22d43c588a9181e 0x22c43e688ab16de 0x1bbc4184d2b8e7a 0x34ee0ff84cf0f92) (w 0x1dd41b185330f35 0x304c337479b907e 0x1e6a609c6bf0ea6 0x30040b4851d00a6))) (q (q (w 0x2f469d81cb0392 0x1e2c455870f0e0e 0x1cf445887cd116a 0x350631e8d988f37) (w 0x361456f8d611a55 0x2dbc6a088b50f16 0x2b62695c73d1156 0x195c22a8d458c76)) (q (w 0x34ac07d81090a9e 0x350445a878b1b0a 0x34ae39e88ab16de 0x352628185090e09) (w 0x175c2e885e11a56 0x2bd43a386c90eaa 0x1cf445887cd1156 0x353641d851c9a57))))))) (q (q (q (q (q (q (w 0x5b42ac805308e1 0x3846b94d4f981e 0x197438f87130e3a 0x14c15a86591a6a) (w 0x72c0e48c0102d2 0x1e6c1988341099e 0x22cc4548d1d1ac2 0x350456f88b50f16)) (q (w 0x38639e88ab16de 0x36226abcd6908e1 0x14742aa87050e42 0x1dbc408883b08e2) (w 0x354c6d981d503a2 0x22a43fb8ce30662 0x22c43e688ab15be 0x14c6018c0f1b0a))) (q (q (w 0x22d43c5816d00b2 0x7441e94ce38e7a 0xacc11a4d5383aa 0x20ec28e870f056a) (w 0x1e943778d530f2e 0x338c1b08643059a 0x22c43e688a90fee 0x1646018c0f1b0a)) (q (w 0x1cf445a878b02da 0x124c33e86f48f4b 0xcc415987150e3a 0x1c14387855516c2) (w 0x20f4408851d08e2 0x20c43b8888f1036 0x22a457887a5099a 0x22c43e688ab15be)))) (q (q (q (w 0x5b402c8053181e 0x1e9639e88b50f16 0x277c671cda113a9 0xa044c54d5f9956) (w 0x353a6b5c3590716 0x32fe6b08d33197e 0x35b6229844f0aa1 0xe2c045836b1109)) (q (w 0x262c4a08281038a 0x3d441c877f0452 0x1e641688d529ae3 0x99467983310682) (w 0x1dbc3b987e30fa2 0x1f8445487f70eea 0x20446ab47e3916a 0x2ccc3b883310d6e))) (q (q (w 0x18926b9c8b50fc2 0x35ca6bbc5030a0e 0x1e2c68e85591a66 0x22ac56f8d6d116a) (w 0x35ce45988691aee 0x7260e681c907a5 0x1e6c69d86b906c2 0x347445487f70e0e)) (q (w 0x1f346a488b50f16 0x1c3a69dc73d1162 0x1f8a6c4c341017a 0x5a41158d571ad2) (w 0x1d523f1c0590682 0x362e2f08d698d9e 0x1dbc0e487c703fd 0x22846b886430d76))))) (q (q (q (q (w 0x1d546c485d10a96 0x362c45887cd0fee 0x27441fb88ab15ea 0x236c08480fb0e8e) (w 0x22a41fa80f51ad6 0x7ac6b9454b8e7a 0x22d43c58cf5197e 0x21a46bb88ab15be)) (q (w 0x174407046439166 0x286c3648d2b0eaa 0x22ac57a8d8b1422 0x1e9235dc7470e7a) (w 0x2b7c6b08d8b1a56 0x174445887cd1a92 0x22ac57a87470eaa 0x351432b47a58e7a))) (q (q (w 0x282c4718a1b1a82 0x474097889a8f8f 0xe5c4ed4cbf92aa 0x35ae19587069a8b) (w 0x1f1c6b9c2811b05 0x3d407d81090a9e 0x192444147c79422 0x3d408e812f1826)) (q (w 0x15426cac2811b06 0xda44294d998a62 0xa04045838b06d6 0x258455789a9038a) (w 0x36a63248c129b3b 0x27926d7c6511141 0x13344434db5872e 0xfac1f889ae910f)))) (q (q (q (w 0x1641a0822a9b77 0x1fac1a3822a9b7b 0xd1e3cc80a10ee6 0x2b7c236825d1835) (w 0xa9434947eb96de 0x36a46cb4c1b8c96 0x250c1408d8301ea 0x27b4200898d0806)) (q (w 0x283c6d08a169b2f 0x72c0e78c011b3e 0x8a43cd8331099e 0x360c08e812f1106) (w 0x1aec3d282811b12 0x22c43e688a91096 0x25144718a0b1422 0x1f1c2eb8a1907ee))) (q (q (w 0x17841fa898f0ba2 0x2bd43a383eb0eaa 0x1ccc39e88ab16de 0x1aee5f683eb143e) (w 0x263c1fb8d951289 0xfac36486d11436 0x1cf44558adf0e66 0x23344a38b328f37)) (q (w 0x20cc31e87748f8f 0x191c40c8a6c9b2b 0x206628485050c6e 0x1aec3cd83eb143d) (w 0x153c32b46bb97da 0x2dbc695863b01c2 0x17842e885d707ee 0x22ac57a87470eaa)))))) (q (q (q (q (q (w 0x1cf445887cd1a92 0x277c67189dc8f37 0x73c0e58c011b3e 0x34ec19884cf072e) (w 0x212c68e87a51b12 0x10fc45a878b1152 0x17842e885d707ee 0x22ac57a87470eaa)) (q (w 0x1cf445887cd1a92 0xb3420b44cf8992 0x1dcc400818706c2 0x1fdc3cc80a10f86) (w 0x357c2a544178992 0x361447e84a9072e 0x22d43c580470082 0x175c21f88b30f9e))) (q (q (w 0x153c45887cd1a92 0x22ac57a87470eaa 0xcc461144a98e7a 0x23fc6508aae8a97) (w 0x20060e2808514d6 0x23f61b583691109 0x200414083970716 0x20060e381c50116)) (q (w 0x200447fc3971281 0x20041cb898a9003 0x105e21f841713bb 0x8ac15e876f0365) (w 0x105c0d9c0590682 0x3ec08484a90a96 0x13243cd84cf01ea 0x22d43f088a906f2)))) (q (q (q (w 0x17441fb83f5087e 0x22ac57a87470eaa 0x1cf445887cd1a92 0x1cb438e867c882f) (w 0x11c437a82b30aaa 0x147402987050e1e 0x367c60081690926 0x7fc04d81cf0396)) (q (w 0x1f2441e888b1022 0x1dc40708d891036 0x212c6b087a51062 0x22d43c588a915e2) (w 0x17442eb83f715be 0x2bd43a387550bc2 0x22c43e68d491156 0xe5c46d40e18e7a))) (q (q (w 0x115441c877f039f 0x2742264cd410cae 0xe5c6b844cf872e 0x1e6e07a8801133e) (w 0xb2c383831307a5 0x1e6c59981870662 0x1dec3e288a90fee 0x352441c877f06c2)) (q (w 0x1dfc6de88b10f9a 0x132425484cf1072 0x38407d81090a9e 0x22d43f08d49082e) (w 0x10fc45887cd16de 0x17842e883f707ea 0x22ac57a87470eaa 0x72c60740e18e7a))))) (q (q (q (q (w 0x18ec32b42cb9802 0x3860708db4882f 0x724238800305a1 0x353c0ff809b0596) (w 0x1dc43e487e51022 0x7262ac8831099a 0x20640ffc2810cdd 0x1f8a165c99514d2)) (q (w 0xb2c3b881c91022 0x1c84298853308be 0x190c2a9855907ee 0x1d1c68e8d610ea6) (w 0x22a457887f706f2 0x2b7c45a878b0fc2 0x1afc21f873d1156 0x1b3c36886c90d86))) (q (q (w 0xb2e1cb89e08393 0xe5c46d8d7113c1 0x41407d8109099e 0xa04323866e85a3) (w 0xe5c4f0898b13c6 0x27743cc44a98e5a 0x9942388cf30662 0x1dbc3b987d11022)) (q (w 0x60c1e944c986f2 0x113440884110f2e 0x174195833108e2 0x8cc11782b9056e) (w 0x13241b087a70462 0x154422f84a9039e 0x1f843fb82d10a62 0x3ec4558adf116a)))) (q (q (q (w 0x3d408284cf0212 0x6ca0c1c73d1152 0x2cdc6ce40938126 0x7141958085089a) (w 0x23b44a68d81132a 0x1d4c04981830a02 0x41407d8109099e 0x1b4436781c901ea)) (q (w 0xde43a386c30d92 0x22c43e688b50fc2 0xada049c6bf0e7a 0x1e9a0c1c3110616) (w 0x36d20d9c3630a66 0x2fb435d80e10126 0xd8431e87a68127 0x4bc08e887c81c3))) (q (q (w 0x73e1f58a148393 0x24c6a2809317da 0x8be1f5891c8127 0x8c619583531945) (w 0x189a119c3971231 0x8ba0e5c1cb03ae 0x24e5f680930466 0x1f441498265056d)) (q (w 0x19241b7876f048e 0xbd40c4887f0452 0x113419587e905d6 0x6fc0458085084a) (w 0x3d407d8109038a 0x1b0c36489c10c86 0x22d43f085d70eaa 0x23644d888d71312)))))))) (q (q (q (q (q (q (q (w 0x22ac57a8d8b1372 0x109c1188aca84cb 0x1f3413289bf1396 0x23641fa89891162) (w 0xfdc1f8893f1372 0x1ccc1e287470e7a 0x24c6dd83f1138a 0xfc44dd423197da)) (q (w 0x8c60498bed0462 0x24c11883f1122d 0x365c4ff409397da 0x18c44fe42318d92) (w 0x2bd45f687550bae 0xcfc38785111156 0x1cf445887cd13da 0x1dfa132c09313f2))) (q (q (w 0x35cc41c89ff1a82 0x3d407d810909ba 0x1d0c3a285530aa2 0x1c3c132871b0ea2) (w 0x237c399833f0462 0x2dbc56f89f513de 0x1cf445887cd1156 0x10044c6891b13f2)) (q (w 0x280c0498bed13da 0x350456d42318126 0xb461cb89cc84cb 0x8c217ac63b1a29) (w 0x1552118c09305a2 0xd4c57f42d18a66 0x27f46518a08884b 0xcac1a98a031082)))) (q (q (q (w 0x2384203898d028e 0x1cf445887cd13ee 0x8c44d683fd13da 0x24e5f6809313f2) (w 0x18ac2a884dd0a3d 0x2712118c1fb0bae 0xdac39544a987e2 0x209c45f44c98a86)) (q (w 0x175c28b8755095a 0x1336364805d08ca 0x1c1c28d85151669 0x4741c544cf8e1e) (w 0x250409788848a03 0x1aee07a8c408c87 0x1e6e32b871d0aa1 0x164c3a047a588ca))) (q (q (w 0x1f2619282a88f8b 0x34523f1c6950d22 0x1f3438748018daa 0x195c41284ac9033) (w 0x1b2426684650e32 0x15aa266c51700ba 0x209623d866d0e4a 0x1e3a420c12d18bd)) (q (w 0x1dda470c46f1026 0xbd23bbc1430282 0x4040b642f58d8e 0x17a4317410180a6) (w 0x15a401d848a8d8f 0x7740aa48ed8ace 0x2ffc63f81669373 0x29ae1fd8a2293bb))))) (q (q (q (q (w 0xe02536c25b1a49 0x29b438f871d173e 0xe8c4f44a6d84b6 0x2cd611f82da95b7) (w 0x2f425cfc3751965 0x2e7c44c8bd186e6 0x31fe13083809847 0x1d9259ac31d1669)) (q (w 0xe746dd4325864a 0x1f344044ca393da 0xff41f589ac9967 0x27343a389e899c7) (w 0x34962d2856a9a3b 0x15a2695c5f70eb5 0x198c3954d3b8e52 0x353e32386948cc7))) (q (q (w 0x33ca6afc9f7194d 0x34343874d71867e 0x30a40b54d0d8c56 0x2822614c05d057a) (w 0x59a223c411088e 0x1e2c60a4d7383e6 0x7d46864d89916a 0x2d02686c5d90a2e)) (q (w 0x29b26c5c121026a 0x17ac6534a6d8216 0x1f846794d978bf6 0x365a6cfc8771b3b) (w 0x1bea6cbc75b13ee 0x36863b38763064e 0x1d026d4c46514d9 0xe8c4e64dbd8b3e)))) (q (q (q (w 0x17cc3038ca69b7f 0x329e3ad89f793ee 0x19e26e0cb0f1411 0x7ec222487990f2) (w 0xe741bf89ac9b87 0x1e2c3f0816d1ae2 0x145c02e870f113e 0x26b26e2c1fb067e)) (q (w 0x2dbc32c825b073a 0x20126e4c8951b8f 0x1d942088dc31b8e 0x372438386eb1412) (w 0x1a844ff8a010c72 0x27f46e289f30d4e 0x36fc4f6833f1b2e 0x371c1d4891a9b8f))) (q (q (w 0x370c22387069b8f 0x21244228ae30f9a 0x42c3ad85c90aa6 0x168c4fd89f90a5e) (w 0x246c6e289f319be 0xe743a089ad0752 0xcfc6cb89fd1b8e 0x111e58b8dbf13da)) (q (w 0x1b9c66fc4f90eb5 0x111c4e64d978eb2 0x37162d18c38888f 0x1c326e3c6cd0e0d) (w 0x1dfc40b4dc98a2e 0x329c1fd89429b97 0x26b2653cdbf13da 0x111c4b48ca70766)))))) (q (q (q (q (q (w 0x329e01e8488888f 0x30525efc25b17bd 0x111c5014dbf8206 0x336e28d8cda888f) (w 0x19e26e6c47d17c1 0x14e42b34dcf8e3a 0x350e3608d429ba3 0x1c2a6e9c52f0ae9)) (q (w 0x1fa385c4451966 0x199a03fc7970f2a 0x332c0b64795994e 0x1f7643287dd15a6) (w 0x18a2653c46513fd 0x1b6c2444ccb8a2e 0x3756324866d0cd2 0x375e1b782a50729))) (q (q (w 0x376613782831681 0x338a6e0cdc113d9 0x1c645aa4ddb873a 0x2c9c3124b558e26) (w 0x12442554b278eaa 0x377e07a89dc9bbb 0x2fd26eccdd91319 0x31025fac2750116)) (q (w 0x1c326f0c52f0216 0x96c15b4de38de2 0x281c6ed8dc09bcb 0x1c643aa4447888e) (w 0x2f7a6f4c6571bcf 0x184c5994deb8d92 0x21342bd46138c2e 0x31be2328c6e909b)))) (q (q (q (w 0x1dca223c4471399 0x2cb26f6c0fb0212 0x93456c4b2d8266 0x175c3134def8d8a) (w 0x37ce31b86569be3 0x2d026f8c1fb1be1 0x1d9a6fac36906d6 0x16142a0815503ca)) (q (w 0x9243364df78afe 0x37ee35487409bf3 0x18a26fec18d0b8d 0x249a05bc0bb016e) (w 0x9c23949278932 0x2e405d870e9bff 0x38061d589ac8173 0x80c0584e03880e))) (q (q (w 0x96c32e4e058426 0x382612887749c0f 0x382e18583090cf5 0x2812706c7d70ef9) (w 0x1d92707c4470e7a 0x1962708c6f70852 0x20442374e1395aa 0x1e1c39d4e158ede)) (q (w 0x69c3154e17856e 0x163c2c24e198346 0x18ec6ca4e1b829a 0x27341fd8dc09b2b) (w 0x384e709873a9b83 0x195a70ec7170e3e 0xe0270fc5550e3a 0x388612d835f01f2))))) (q (q (q (q (w 0x30ba711cc3f0ea9 0xddc6bc4e25821e 0x389e00c801119a6 0x38a600c8011026d) (w 0x38ae2a180e50b8d 0x2b92713c01b1c4d 0x135c43684590096 0x13f627e8c2a9c5b)) (q (w 0xc8e18f8323048d 0x2b7c2eb8c131c45 0x30ae39c88ab15ea 0x38be35284990d2d) (w 0x38c653a86db16cd 0xf7a4a7c94f17f1 0x116434a4bf986ce 0x38ce323827d04d6))) (q (q (w 0x24a2535c40914d5 0xa3271ac10f0206 0x116271bc00d002e 0x7840ab4e3986de) (w 0x38ee0fd8c0e83c3 0x1af666d87010d79 0x24ca71ec36b1105 0x2c3c4f44e3f8d92)) (q (w 0x390e58789609c83 0x15a42b3812108ad 0x391e37586969c8b 0x1db2246c4f50919) (w 0x4bc4414e49994a 0x9a413c88529c97 0x78607581e09c9b 0x122a727c3f71289)))) (q (q (q (w 0x39462b5856909e6 0x394e30185f10021 0x6f243cc8790e09 0x1a143b14e558102) (w 0x395e58789e08d0b 0x1d8a72cc6fb0ec9 0x15143954e5b8df6 0x15e441487229cbb)) (q (w 0x245c1fe891c8e47 0xec2444829926e 0x118c2348ad89cbf 0x1e163c2857a9cc3) (w 0x18aa731c18f0385 0x161a732c51903fa 0x307a733c54102a2 0x97c60e4c1f820a))) (q (q (w 0x126e027849a983b 0xa8c6a7c69f1a9d 0x2bc46e785789cd3 0x6b40ce45799096) (w 0xbc41ef80d509fe 0x3401e803105d2 0x14e454a4dcf8106 0x13ac2854e6b950e)) (q (w 0x1af638186bc9cdb 0x29f400d801910a5 0x17a42fa801a9cdf 0x2bb657681669ce3) (w 0x15aa739c517094d 0x33403b4e7588f6 0x12ac3de816a80ef 0x39de28c81f90f7b))))))) (q (q (q (q (q (q (w 0xada73cc3f91351 0x124c0604e7b867e 0xaaa060c8211072 0x1dfc0604e7d847e) (w 0x2b0a060c5310a66 0x35461fe83f91aa2 0x39be53e80111cdd 0x6fc045818f10a5)) (q (w 0x111c5024e7f838a 0x125e0278496940b 0x37d224fc04f093d 0x29d45b34df586ce) (w 0x265e4cb8cc894eb 0x363a5b3cd7f1345 0x4cc0e44cc9824a 0x2be05280ae8393))) (q (q (w 0x29026bfcda51345 0x191c6984a41808e 0x14061b585009a63 0x22ba651cddb1945) (w 0xfd470148af86ea 0x376e1988de29b1f 0x2e026f1c69f1c65 0x23445164b818b32)) (q (w 0x61578000945b 0x35523e3c94d0f8d 0x3c5fa4d558086 0x37560078dd497eb) (w 0x15e2701c44f1c29 0x2dc429545798e62 0x1dde02187768a57 0x336a309c5070c25)))) (q (q (q (w 0x113c7304b718a06 0x289e01b8a2699b7 0x133a6c6c5091b19 0x140c35e44cf9b02) (w 0x13402786968d7b 0x2d3e3978b4e9c2b 0x39da229c4531aa9 0x120c513405b80b6)) (q (w 0x35562f78756944f 0x171a719c7250ccd 0x64c0e14e618326 0x15a47298e509cef) (w 0x192c1338c789ca7 0x9fc44c4c7986e6 0x1db45614e8184da 0x334466b84110dd6))) (q (q (w 0x335e55d833f03f6 0x17f436f852309fd 0x308c04281930022 0x242c53c8c8707be) (w 0x12140084e8386da 0x29e41ef8c230326 0x335c551836d1d06 0x36a41ce89c894f3)) (q (w 0x18ba53cca79155a 0x2d5c68a4cd78b2a 0x92c3ba4e838c72 0x1edc0a2425984b2) (w 0x2040e24e858f3a 0x64c1ef4e878426 0x3a2e16a82fc9d13 0x3a3630185f113b1))))) (q (q (q (q (w 0x388a747cadf1181 0x5aa748cadf15ea 0xc12749c1f900b2 0x9c41c54e958116) (w 0x3a660c981c09d2f 0x387a5c1cb831169 0xa045814e9b88ca 0x1ee017807a9d3b)) (q (w 0x1c1a74fc48711d1 0x10741f04ea1912e 0x3a9621083dc9d47 0x2c8c32c87130e6d) (w 0x1e1c6794ea790e2 0x1b6c4ec4ea98e7a 0x3a444554eab8ebe 0x3ec6774ead8e7a))) (q (q (w 0x3ac608487ea9d5f 0xe02759c10b0aa5 0x2146504eb59c3a 0x28345d94ca18382) (w 0x18044ec4bb38326 0x30c0484eb78bde 0x1d62048c1bf0386 0x16bc24d4eb999be)) (q (w 0x4c42b54ebb8b36 0xff44e54ebd88fa 0x1b246138cf29d7f 0x283c5118a1b12d6) (w 0x1972613ca1f123a 0xff44b24ec18d92 0x159c0d8856a9d87 0xc64482843c8363)))) (q (q (q (w 0x3b1e36f801a9d8b 0x6a764c26d1605 0x18143af8ecb8dc2 0x3b3600a800f1766) (w 0x540078bb30035 0x2ecc047801a9d9f 0x1c2a768c015001e 0x2e7448b470b867e)) (q (w 0x2922769c44503f6 0x2a7a524ccf30a2e 0x20d276ac97b067e 0x26aa41ac26f0dbe) (w 0xcfc4b24ed787fa 0x3b1c1814ed9938a 0xff44df4edb84de 0x3b7e20d89ea9dbb))) (q (q (w 0x2892770c3fd1439 0x3b8e5618ebf9d7e 0x2afa5bdcc3116f5 0x30c65558ab90d92) (w 0x2712772c3fd1435 0x26aa636c98118da 0x92432c4ee78862 0x3ba618082fd0d7e)) (q (w 0x5463d83511755 0x31e614f8c789757 0x380a775c3fd139d 0x3b7a776c027094a) (w 0x25247754eef9d4a 0xb5c5e88eef1896 0x25244d54c4b86e6 0xdcc7648c4b1396)))))) (q (q (q (q (q (w 0x25244f44c4b85ae 0x3b346258eef9586 0x1dc46a64c4b85ae 0x3bc641e851c9a9b) (w 0xf02779cb6f1915 0x1dbc3c64ef58e66 0x35b407f87729def 0x32b62cb8cac9df3)) (q (w 0x3c5d986070035 0x295a77dc75d002a 0x283a77ec9331b52 0x1bf277fc91d1b52) (w 0x3bec777431b8636 0x10445e846fd85ae 0x3bbe16b8eee9df7 0x702780c39d13d1))) (q (q (w 0x3b2c7774f0389f2 0x3c00a8bb30dfa 0x3bbe13689ca8dfb 0x3baa782c26d1355) (w 0x547688301120a 0x3c1678282d70dfa 0x28545078465184d 0x306c35083a907fa)) (q (w 0xcac133874d0636 0x25241248edb0602 0x3c144a489cb05ae 0x9b437e8301120a) (w 0x3c5d982d71da2 0x1a4a613cc4b002a 0x3c161b986a1044e 0x1f846b883a9122d)))) (q (q (q (w 0x26ec4da8c2510ee 0x3bfc50a4f07935e 0x3c1478383a907fa 0x1afc16b89490746) (w 0x3c161b98c709dff 0x2ecc62580170a8a 0x2302783c015001e 0x231445f87f51086)) (q (w 0x231608585d70eaa 0x54702841d17a1 0x3c2e64286089e13 0x3c364df81471541) (w 0x2f362268bcd083d 0x4e41808ecf09de 0x1bf43a68f0b038a 0x241417e826d1766))) (q (q (w 0x3c00b82d71da2 0x3c2e78480151896 0xdcc16b8ea513d5 0x4e464281c49e1f) (w 0x3c2478783a10036 0x5c48282fd04da 0xb5c00a800f1766 0x2592784cc4b1da2)) (q (w 0x31e44e089c51dfe 0xa94123826d0492 0xb5c18083730c96 0x126411386989e1f) (w 0x192c15289491e0e 0x3bf2783c2d706e6 0x3c3c4c38ee51dfe 0x91c124826d0602))))) (q (q (q (q (w 0x25241b9864b054a 0x2852772cc7905ae 0x3c3c1d48ee507fa 0x1ac41138c1a9dcb) (w 0x3b4476d8f071dca 0x312c00a800f1766 0x25247848c790dfa 0x306a113c37305ae)) (q (w 0x252463c86b10636 0x3c5d98ed11db6 0x306e16b8015044e 0x3b6c4a48c27155d) (w 0xbdc0078bb31da2 0xdcc32582a5048e 0x306c16b8015044e 0x1a6424c8e5c85ef))) (q (q (w 0xbdc4a480170636 0xdcc32582a5044e 0x540078bb305ae 0x1c450a42279896) (w 0x3c2411389ce85ef 0x278218dc6fd07fa 0x2ecc16b8ed11db6 0x306e1138015001e)) (q (w 0x29c052843d17a1 0xd5a21ec2271e12 0xc5e17e8247062e 0xb5c1b9843d1dde) (w 0x3c2463c864b1da2 0x152c3cb443d8636 0x147441e883b1062 0xaec2e8870f00ba)))) (q (q (q (w 0x7a43f08e910f9a 0x22d445588b103f6 0x309e19f873d1afa 0x33c44ea84cd13bd) (w 0x279c6388545195a 0x3d40928919184e 0x5c26d84f9038a 0x276c46d89d70d92)) (q (w 0x34c149801b13a2 0xbf412380cf0196 0x89c32589ab04da 0x123437e8c1b0636) (w 0x2ecc7688edb1896 0xf745dc80b3001e 0x32e00a837305ae 0x123612e846d1d81))) (q (q (w 0x9b418180cb0879 0x261a065c2d71da2 0x91c19182ad1292 0x3b0a156c2d706e6) (w 0x273a156c2ad04da 0x3b12191c6fd1dae 0x34b41ee83191cb6 0xdcc191826d05fa)) (q (w 0xc6600a82d71da2 0x8f41564323855e 0xb5c63d82fd12d6 0xc0c0c58f02855b) (w 0xf6c18c82671756 0x3b441918bd1055a 0x3b3c37e801505ae 0x55b))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281422377),(4,14942159955973048942596),(8,119860593524869),(12,119860593524883),(13,119860593524899),(14,89070240825456),(45,3578997151557035933713),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(55,62870636635070971071570060),(56,8154023897059201384501),(59,941344691298836612),(60,900803498022609028),(61,900812294652600457),(63,1582216129874555527191914881269764),(72,66498447125092136012382340),(73,544757697216952384430357291049),(80,14942214005766452543494),(87,102816283893919),(91,1585320401456734217),(92,1657386792527208457),(96,2194621922925877764432064081780312815494373252957877616644),(101,314455138449097384293025131264414906302505),(112,126035018231859363464044579),(128,10330361346456203501573),(157,8707908163811694452905),(162,1252047977422446610),(163,3570132465858263811203232050970677),(170,819742003801809042),(171,963857191877664914),(172,963870386419859607),(173,963870386419851410),(193,1333126515751460900),(194,1062975419295498403),(216,7969952822025031753883),(217,126035018231857714397929491),(219,37783396411918896077242388),(228,815240603533221972),(229,1585320401322631191),(231,954868682508107835),(239,88521357598816),(240,117658147291287),(247,10330361344806667583505),(255,8707894651363544965293),(260,8301962670360853946502),(273,1008911880453062808),(275,69823066983576950417940637),(277,1333091880732483592),(279,864774699727937560),(280,3925393994790513550715408113581772389744844816),(281,106115020029976),(282,124825206662251983023669283),(298,10920688689159931633669),(300,119988322805682997972582406),(306,32519615815149817487233661240018547543614477615108),(324,1026919682631073957),(328,106115422937242),(333,1324083581899038754),(334,1324114368627269666),(340,819750800968704162),(341,1035923583082487970),(342,569514684835377077358049910941),(357,125357279060068),(360,1531270607113715731),(378,1603340297994346537),(379,66800973817955370804969525),(395,37554585544326720830197337870600110220),(397,69823066983571452188663861),(402,140200484659367),(411,10920675176161690656776),(418,1582186420220897410657437207363590),(419,221503727522053223302350765908105495425871774283251716),(422,7600927850414539522182),(426,1148518520494489624),(486,886463599936526395144426553382),(487,1031449119036588164),(488,980472087565787576298069237766),(493,927846538478362758),(523,1603340848153272388),(524,23576378033472625478598662),(527,7600927858112328761478),(529,212945635287622766310694371332),(530,8707732492637753811089),(547,16711630906),(552,179227241136199),(553,3136320309993406652420),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(563,12544200348022356475909),(567,11953868503918762827780),(568,11953940561512800755716),(569,11953940565911115702276),(580,954875284611965060),(581,1026932878649892996),(582,107599010140682712871411717),(585,179226167279687),(586,179227241021511),(587,15436677319),(589,14362935495),(590,89070240825423),(591,128107467563177),(596,98964436025403),(612,124259512262803),(615,61146779985817524696903957444972232710),(616,923326993851793540),(618,869299743993495686),(619,986377388634980484),(620,900808995714924616),(638,1031448573240443021),(640,99516809453715),(645,114912656949392),(646,774708206148550700),(654,12396644407632368042000),(655,12396716465226405969936),(659,123159329734856),(660,1076457628526428294),(661,574471886044213639015920894084),(674,981902380739747986),(677,13577312604388931788841),(678,13134536690778379681813),(685,8560320693827207323812),(700,15237506057473788264470),(735,126035018123768025208995866),(743,12986944727088997072925),(750,12987016787980898795549),(754,10920927381589449711621),(774,13577952160616398061616),(775,1040450275608436886),(776,13577312604388260913200),(777,2150175607069896720337866078683142),(780,1576312102422495262),(801,6715430083433273114652),(802,124259512541362),(806,126459139874978),(817,1031439776610664613),(821,8707903660212067082409),(826,837768498012233768),(834,140203370799303),(839,77077544292515455434113174),(859,113945427899728757258526745),(861,12544457075192960294994),(862,37726371512884956802973384372658518878577282498566),(867,1013430327178862752),(889,1648379043718709294),(890,1648378493627318318),(892,17047609574),(893,16040902830),(894,7600900826617349382268),(901,279807698323392388059248271392),(913,302093036513265115335368261654),(948,106115154411564),(951,14351864145614343290884),(952,14352044320389790793794),(953,14499438098204019703812),(954,14647012050793696116740),(955,1764762774112797123438590556241924),(956,14794586003383372529668),(957,14794766178158820032578),(958,14610172612439680614406),(959,15089733908562725355524),(960,130854770163776),(961,4464566976133883789332),(962,13023932792477858709526),(963,3088681),(964,3514709),(965,3547417),(968,3252489),(969,3350793),(970,584377824689863854081204355237),(971,14351918195407746891782),(972,14462598659850004201478),(973,107606942218116410311876676),(974,14794640053176776130566),(975,140200685928488),(976,15089787958356128956422),(977,128451984121095870547787811),(978,107606942218116410311876681),(979,15385134061506068627506),(981,3219733),(982,3252501),(984,3350805),(986,3252503),(988,30528955996465789566951449),(989,34155733455309677091069977),(990,24181209932196912868540424),(991,2302073),(992,544964695325704212),(993,3219739),(994,136904768757975),(995,386269332112014665571836854288),(996,1076460377775333538),(997,3481929),(998,3481969),(999,3514697),(1003,3252519),(1004,3350823),(1006,106689659152058162130133000),(1007,8707786535833684967581),(1008,3547433),(1009,70126220951332925597876386),(1011,3547437),(1012,7600927850414807957638),(1013,15385039467768126275589),(1015,4464526443736230821908),(1018,3547445),(1019,3383611),(1022,3350845),(1023,121506639339669),(1024,13134644785966536302633),(1025,756693807639068712),(1030,4464643526332030255136),(1031,3187015),(1033,3219781),(1034,3252549),(1036,1914091971287842864),(1038,3252551),(1039,3285319),(1042,70126147119328882098208916),(1043,3449161),(1044,1135012671294472216),(1045,3187055),(1047,140203705983159),(1048,14499618272979467206722),(1049,14610298737421724516418),(1050,8449626716386507464867),(1051,3219805),(1052,15053020595190753755202),(1056,959369537115160729),(1057,3449173),(1059,544971293200875552),(1061,3383639),(1062,12138489076939800231958),(1063,3219821),(1064,3285357),(1065,139648849559684),(1066,1010261835289819438783794733076),(1067,1026909785281298532),(1071,729668911339962396),(1073,37782510914157414717849620),(1076,3514721),(1077,1035916984536039526),(1078,963859390498111574),(1079,12987016787981905764384),(1080,3449189),(1081,1715930838434857028),(1084,292188005484523999757662289990),(1086,954852191243370580),(1087,810737003167514676),(1089,864780198695960640),(1090,100066430959748),(1091,13466600604851732316226),(1092,1116981777828708472),(1094,729666712316706840),(1100,1134996176338190460),(1101,1008895386771816544),(1104,15237560108916392214578),(1105,117108458356764),(1106,65893984305373307922112576),(1107,544758000333823975430472908932),(1110,111230584099769534061813808),(1111,66498779234051551420006532),(1115,119860996178004),(1116,65894279507321682803384404),(1117,563017031751663708),(1118,8080516166485946712196),(1120,102770058275970783453151252),(1122,309521886043776930732528926745),(1123,8154447271713762754692),(1127,8412471988114417819676),(1136,9777152703221035737092),(1139,12751929368),(1140,990909029164671124),(1142,68916889258320926755881160),(1143,102265051390005),(1145,510089633756239082487679156358),(1147,1026913082406707240),(1149,7859155233203050152083),(1150,100067706298500),(1151,106115020062748),(1152,124826092412244734289264675),(1154,510089633756252594936701231238),(1168,62870636635070970534658181),(1171,8523368657784315240601),(1188,140200283398314),(1191,119860458913820),(1207,1067470223769706644),(1210,119860459012136),(1224,8117526774615312072845),(1227,119860459044908),(1241,14647012061241271173124),(1244,819743653069250706),(1257,986394433817075869),(1260,14631403702),(1262,129665264115498192266797076),(1272,1013431424675954716),(1275,1139532214243139642),(1282,12483231802),(1286,986391134744920196),(1289,119860459208768),(1299,9298118388183951843461),(1301,6494033130150792765585),(1302,415961757322706005379592093700),(1304,10920927381589718278152),(1306,102266125385793),(1308,70126147164364328548991108),(1309,75264155698213596261810308),(1311,13577312604387119996973),(1312,3763523139640452431888),(1314,3023145),(1316,279807093454622676578401026073),(1328,140201961201748),(1330,12953542768),(1333,138551350435869),(1334,3726625146244608368665),(1336,14631403632),(1338,136354073247864),(1340,23021427489384611300713194129662254826808347533337),(1378,8449599696438547857609),(1379,139654955802683),(1380,12544240884268099321929),(1381,1013416031782568093),(1382,8301962670360853979270),(1383,12101960390808229715976),(1384,3416373),(1385,3449113),(1386,3088741),(1387,139104060448981),(1388,2150158270771006118228631549427716),(1389,138555176788092),(1390,17047724257),(1391,3416405),(1392,13577312604387119833129),(1393,3547457),(1394,120410953269398),(1395,3481957),(1396,30528992813381748808515604),(1397,1391671665264181284),(1398,1445673074249875476),(1399,3088705),(1400,3383655),(1401,124259512238227),(1402,3416445),(1403,8707700969090300878988),(1404,8301962680807086891142),(1405,881516070392514679996881862677),(1406,139654688317504),(1407,8707655931444088512657),(1408,1711489362825265260),(1409,959366238378950813),(1410,855786745484271773),(1411,193140408490553001469529890820),(1412,1121523316177952921),(1413,990910679572750483),(1414,2793781),(1415,17114341559),(1416,2793753),(1417,118761685950662),(1418,104465887019143),(1419,2072685),(1420,124259512524978),(1421,139104060350621),(1422,118761685950614),(1423,100065961246871),(1424,1071983720276500646),(1425,3449209),(1426,12986944728738130567197),(1427,37783433354953239219109968),(1428,2089023),(1429,16980287645),(1430,8302007727800892956829),(1431,125908175700131),(1432,138554371711148),(1433,2150158270771006118235229424582662),(1434,11544125607),(1435,9408767325230800699526),(1436,115460667646115),(1437,136904701681880),(1438,99516070953000),(1439,99516070494248),(1440,837758600931737658),(1441,7859114700806403817619),(1442,567045152502920110435027959940),(1443,954858789118541908),(1444,1116985626589069364),(1445,92919001186356),(1446,139103590645933),(1447,544986138285875268),(1448,16980418733),(1449,27918278774),(1450,563016481123360860),(1451,23958855798),(1452,4464643537328488874004),(1453,7859128224799693914259),(1454,12544222866020157857812),(1455,16979435613),(1456,1531271707766587412),(1457,68010047216041584393093256),(1458,4464621025928092917792),(1459,1139541005369638956),(1460,990912329042010260),(1461,17114341563),(1462,36574359911839825651802132),(1463,3416421),(1464,2292174757820739162940200003551238),(1465,106115691405494),(1466,84628386424220445135052825),(1467,12752158772),(1468,574469467638996418572978274436),(1469,544994935452770340),(1470,1531270607986597908),(1471,4464643547225368592420),(1472,8523364151435908800665),(1473,1697886199932551188),(1474,8560320698775009566884),(1475,1135030262943187009),(1476,16980222149),(1477,8560329707622390669481),(1478,9335097462319832473764),(1479,9335097462319832539309),(1480,99517413482644),(1481,1062977070912282820),(1482,62266579594166224563601542),(1483,574474001664461016664517189785),(1484,837765198806908986),(1485,138550008356917),(1486,1134990673343586328),(1487,104466155282579),(1488,102266124640309),(1489,25233924183),(1490,106115422715932),(1491,16980385949),(1492,2072669),(1494,99136086609449551411879961),(1495,9335025397028340605076),(1496,9335025397028340605081),(1498,1697916439925129252),(1499,37783433413511580186583125),(1500,9408767324131020636294),(1501,102266796605493),(1502,1135009369000779821),(1503,102816619552941),(1504,1657456070417588304),(1505,64382199778489626327679123),(1506,1040449725517078678),(1507,16980344941),(1508,8707908163813708046537),(1509,842273747578904733),(1510,34564106544687543879804660734814683270),(1511,792728653582663789),(1512,104466155413667),(1513,3121493),(1514,725165861937872960),(1515,9150611980239077974053),(1516,12618104422856248696854),(1517,13577312604388260847633),(1518,8781695141208057897161),(1519,13134568225872584024105),(1520,7969952822025031721093),(1521,990912329042010308),(1522,120411020517574),(1523,1013430875927609489),(1524,8560320698775009304709),(1525,124259244089522),(1526,66498742336053757865033852),(1527,1040457422299799716),(1528,1139531116543770772),(1529,900822188444680245),(1530,56221544649715656646959237),(1531,1040457422434017446),(1532,104466155479194),(1533,1603349094557589540),(1534,8560320698774203957381),(1535,3514649),(1536,4464440851152175808532),(1537,544953148775776276),(1538,564532698138107373520033136656),(1539,12544168821175362166809),(1540,8707903660214080315556),(1541,544759510605645776477924524178),(1542,139653412757623),(1543,10330505466592283009044),(1544,136904567357641),(1545,841868446055898504834054791188),(1546,84628386370159656615223316),(1547,12544240884268099248148),(1548,12544240881519320178708),(1550,13134590743870720876589),(1551,102762421346442267177754649),(1552,10330613566177009647636),(1553,76169337240737896247361660),(1554,13134568224771998818340),(1556,22064667280065436634521622),(1557,4645231397704560354186831107629076),(1558,1031423832416952468),(1559,544986138285875220),(1560,1135043460841013357),(1561,9334975835989278490781),(1562,1947311891813782304172406491709446),(1563,2271830445472209030955562512285702),(1564,136904701575369),(1565,13208400242012121243718),(1566,12101573072442572177416),(1567,1531291499445788692),(1568,12544348973407935283220),(1569,13208400242012121243686),(1570,140203706032315),(1571,10330559516384881221640),(1572,139652272201852),(1573,7859240819739455676573),(1574,139654889734197),(1575,3791507817615253956627998588333557120564887568),(1576,139650460000321),(1577,8301994210404001357972),(1578,3506297),(1579,139102919499930),(1580,990910129817329812),(1581,13135221246718840119332),(1582,10920927384338698674184),(1583,102816485245076),(1584,139650057347101),(1585,139654888595485),(1586,139648446734389),(1587,139650862653469),(1588,614085967448973804700899147924),(1589,5132063715691063278097326744469652),(1590,1026919682362179621),(1591,2393574425531799634104970014957638),(1592,127007687327907),(1593,3088753),(1594,8117346601489669456017),(1595,12618104424505784590406),(1596,1040434329870999715),(1598,4464566976134219333652),(1599,11363649242107861958661),(1600,17114292407),(1601,864759855247261741),(1602,995408229403304106),(1603,62266579616690819971547270),(1604,12618104419007823659030),(1605,3407993),(1606,2793593),(1607,1531291499445788740),(1608,3088727),(1609,124258908168355),(1610,864793391425650741),(1611,9408767324130752200838),(1612,59243896047190635223023749),(1613,1531274456680013844),(1614,12544200348022960726053),(1615,1657456062095818800),(1616,42373605005846630055969309873677746310),(1617,1121501872815267965),(1618,131403183644834),(1619,8412553013876390142010),(1620,6383294111765882896529),(1621,117659958976631),(1622,75264155635161002522738824),(1623,995415926924337330),(1624,4464526443736230821913),(1625,3023169),(1626,102262970908725),(1627,1026915276597567525),(1628,1711498158918287452),(1629,107605761626495690282926100),(1630,792728653180010605),(1631,8264956585624875040796),(1632,1135009369000779805),(1633,1135009371148746817),(1634,102266796220469),(1635,1062976521022021796),(1636,815240603533221912),(1637,12987016787982039982112),(1638,74960522079073560826323096),(1639,1008908579501768757),(1640,279803768465896887926399508505),(1641,14631403655),(1642,139650460000309),(1643,1013430876867133593),(1644,7969961827025800052868),(1645,2150185509078721673959301611405318),(1646,9297974263098257735804),(1647,16980484301),(1648,136904701567177),(1649,102266662002753),(1650,1135009369000779829),(1651,9150400301163470823544),(1652,2695465),(1653,136902151077932),(1654,119860459110452),(1655,1531274456545263635),(1657,10920801280799883427865),(1658,10330613552982870097937),(1659,13208400238163696074790),(1660,8412399906884638056472),(1661,1477290084553793604),(1662,123709823385681),(1663,1914161240856166448),(1664,123314344747336099095494722),(1665,13134536697925339783204),(1666,1144041864204927174),(1667,8560320698774204096645),(1668,1121526065091354788),(1669,12544222866021097381913),(1670,279807093454676733519435530269),(1671,1008892082800304153),(1672,2089071),(1673,1914170036949188656),(1674,13134568224772871004201),(1675,9335119980317432512564),(1676,2271892346101135253292025345753104),(1677,89463204114834492072730649),(1678,138550948839547),(1679,102262098108469),(1680,855784546461073431),(1681,855784546460033047),(1682,7859258841836089974932),(1683,17113669695),(1684,954865387664212033),(1685,16980386005),(1686,105564995911839),(1687,1603406269162233892),(1688,1062976521022054601),(1689,1531277205727518740),(1690,1603343596932341796),(1691,7822230220408129495172),(1692,136352395354232),(1693,990910679572963476),(1694,1135012667535614005),(1695,7140240110045289805714232455725072),(1696,1603340847750127651),(1697,119687825596956837415600194),(1698,116561186037844),(1699,7971868421698958719153862389284900),(1700,202317723697231),(1701,65305221562288814459220574658107686918),(1702,2150173129678439523142843855552528),(1703,1040457421292904614),(1704,1144035258342580277),(1705,94905178111042243969409047),(1706,139104060399829),(1707,6572233602312347882243692461105177),(1708,1531276106215890964),(1709,10330604558978157584404),(1710,11806208975237504245777),(1711,119860459159610),(1712,186922681524244),(1713,12544168821173013159956),(1714,1531270608053706772),(1715,12987016787982040080461),(1716,14020088513050473889869),(1717,1657421977235603564),(1718,186923151433795),(1719,193520556695584),(1720,89464679944441726964629529),(1721,10330613546385800347668),(1722,11585037197538547228698),(1723,193520556802127),(1724,801729803912790148),(1725,3448953),(1726,4464621008333893345312),(1727,1139541012483276844),(1728,202317723459632),(1729,74960485181075215837495444),(1730,153933775577095),(1731,10920801276951391404057),(1732,113944837495814414101848084),(1733,7859150744447635071034),(1734,153826074712310752356334116195437035700228),(1735,869296994006310957),(1736,1333091880732508165),(1737,584373592600742293711931859101),(1738,2048768509300306193827614299308036),(1739,16980410540),(1740,1531274456948449348),(1741,864785694038827049),(1742,15975209156996300570649),(1743,13171304057792448725017),(1744,2089190),(1745,1139541012483276900),(1746,1139541012483776624),(1747,138553096503420),(1748,3726625148993387438105),(1749,33253131950722045235812230309988944503817061564451),(1750,777463221004173498805844828186),(1751,1022575349041144902542183407666),(1752,138551418593404),(1753,4464494889400304607251),(1754,12953493616),(1755,59243748473242993550229637),(1756,732917933985686815728478642184),(1757,105565196886075),(1758,136904768757973),(1759,84628386370166254490329113),(1760,102258474131485),(1761,11806353092076257017881),(1762,136904701550793),(1763,13577312605488040771629),(1764,13577312605487772540976),(1765,11990680904179520684036),(1766,7969952822025367265413),(1767,2431064375634437656085536154981390103377748101),(1768,990910679707459780),(1769,12618104422856248696902),(1770,76473118411316372855619747),(1771,1040435979809480854),(1772,8449446546009173213228),(1773,13577312601638340780073),(1774,12101528030949210136584),(1775,129665264115498200118591513),(1776,102763306790158905553362969),(1777,8523427179288354660498),(1778,10920927384338698674214),(1779,1711436585126092892),(1780,114861087508179586625798212),(1781,107599010140683813456879657),(1782,118780098020886115820675078),(1783,1393944954803470532306562123364968728857985028),(1784,106390084249006641368277017),(1785,1603406269162233924),(1786,99517815881786),(1787,9408812373322172383384),(1788,1044961022799544357),(1789,136904567357609),(1790,990912328638914717),(1791,11953940565911115702281),(1792,869296994005762100),(1793,207996898847158477818741964804),(1794,7600927848764735201414),(1795,13134568224770857803817),(1796,982954919004746136508650536964),(1797,13208400238163494576175),(1798,10883930309550351187974),(1799,25234456634),(1800,140203236270255),(1801,4464643549974147907620),(1802,130857454854279),(1803,4464643516984772050980),(1804,1585320400517308437),(1805,968391031162069145),(1806,544994935318143012),(1807,107606942218116409841975316),(1808,11363649242107258019859),(1809,114860497212369227316109332),(1810,4464526444837890072605),(1811,8043708269823272599732),(1812,65894058146388948857061525),(1813,120960977117331),(1814,986377388634964054),(1815,8781690628810659405990),(1816,9335169524312118607992),(1817,1062977070777917636),(1818,954846687443263509),(1819,1026919682362613907),(1820,896316943174353028),(1821,84628386370172851560062996),(1822,7084364974254185283648),(1823,684615870152744984),(1824,140204645556348),(1825,106115154280476),(1826,544758907139085341769740632196),(1827,1044962120431878255),(1828,1148522370128240802),(1829,58035117792526344540799040),(1830,1144013822497169554),(1831,864776898751234107),(1832,68916741670855888258367620),(1833,564565947767651439914572292244),(1834,5903665253400882323589),(1835,140203034943588),(1836,140203169136814),(1839,954875284611965077),(1840,990912328639144093),(1841,8117409651884117090444),(1842,12986944727637813633041),(1843,118210789040275),(1844,1040457421293019305),(1845,1117008714118381652),(1846,114912388489360),(1847,17047437516),(1848,1013431426489106595),(1849,12101573072442572193860),(1850,8449581680390569533588),(1851,8117553783565471350924),(1852,139649519984693),(1853,10920981434130827100196),(1854,1035923583283822759),(1855,628940037776913479627451900052),(1856,9297974259800998035580),(1857,36574359961389319372251177),(1858,212949262507803467967247810566),(1859,8117436673481881297029),(1860,986392784549593245),(1861,6899875013320668119180),(1862,121510330548381),(1863,126041880303552395066245140),(1864,15385147566806989971476),(1865,10330613552982870114321),(1866,8707655931444088512645),(1867,1031423832416870548),(1868,8117553783565672751244),(1869,107606942218116409842016276),(1870,8449568151997353664669),(1871,8449599694786998206597),(1872,1891573973285437488),(1873,869297544165146778),(1874,1148524020402372778),(1875,1896081970825044004),(1876,4464440855001540362265),(1877,1139536614571851958),(1878,4612231013362102345748),(1879,1531274456545304595),(1880,15385039467768126316549),(1881,12544200348022960726041),(1882,93091752708836572814147604),(1883,139103053717686),(1884,2072781),(1885,136903761911961),(1886,7969952822025367298181),(1887,139650863104125),(1888,13134644792563807584292),(1891,8744788135113588580515),(1892,7859128224800969089181),(1893,9335119974269313196195),(1894,76472417331445034755842205),(1895,7600977395508267212957),(1896,7600900826617349382285),(1897,792357794110791564582921420848),(1898,1008898681950707761),(1899,100067638747201),(1900,810740296265924657),(1902,1008905280966885441),(1903,139650930303163),(1904,1035933475800924213),(1905,139654889734324),(1907,1148522920890761268),(1908,107600891978832145730543714),(1909,105565331103797),(1910,207998410152006948694886785030),(1912,14462679743887837822992),(1913,2924665),(1914,864791196094234745),(1915,9777071615334374490116),(1916,7971828801270250571536676159537156),(1917,102815948365887),(1920,138555176689788),(1922,127007687401635),(1924,7600927855912366137501),(1925,67707446826275146149683357),(1926,337597330020722469243183307324646488711232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3540e281770271 0x5c19488f31c0a 0x13bc6428c4b001e 0x9b411b8ecf0602) (w 0x3b4400a890505fa 0x2f3409c417785ae 0x5dc20f8213038a 0x3214277826d0df2)) (q (w 0x2414752830105fa 0x3b441b98017055a 0x312c00a800f05ae 0x106c0bb42ad9d9e) (w 0x2a942eb8e9082ef 0x79c0e2863101ea 0x303439b880d1156 0x13bc5128a8b1582))) (q (q (w 0xe7419586bf09f2 0x3afc13682fd0606 0x1bf462586f902ee 0xb5c15689491d9e) (w 0x7540b341779da2 0x5de77d8176855b 0x259c20880cb139d 0x31e4784822707ba)) (q (w 0x26ac1b982d702ee 0x27940bb82270636 0x39ba065c177044e 0x1d8c53e43199d72) (w 0x17cc00d431b8a1e 0x1cb45ab8c1c8647 0x1c1c35e87048653 0xc8e3038322883f)))) (q (q (q (w 0x1cea21ec3671abd 0xae2266c465176a 0x9d474a44db8612 0x1be61408c5e8a1f) (w 0xaa2479ccb30e19 0x18f411a42a9847e 0x29f65e98754846b 0x2d5e23286c90aa2)) (q (w 0x9c4142853d08b5 0x2ece12c88329757 0xcfc02e87dd1995 0x68c6b147dd83f6) (w 0x2f36706829c976b 0x189a5e9c25b1d69 0x70a0d3c1a70346 0x12442ba4c1b8116))) (q (q (w 0x309e0d78302983b 0x2600487d304c5 0x161a3e9c34f028d 0x1dfc4104c7b82aa) (w 0x32ce22f84b69043 0x1112678c4911ce5 0x119460348f391e6 0x38361fe8abe9ac7)) (q (w 0x301c1c0845f1bf1 0x1fd438a87170216 0x37e64558adf116a 0x396e24c858b1625) (w 0x18142f78601129d 0x180c2f88da69cbb 0x3a565448e7392be 0x137e31384df0c51))))) (q (q (q (q (w 0x2a1c4ae8605157d 0x26645a68a829d4b 0x3b0e23d856e9d7f 0x27a44ed86051281) (w 0x3b3e5b38aba9d8b 0x712768c3fb12b1 0x17ac53a4edb842a 0x3452772c75b0bf6)) (q (w 0x13f42444eef8d9a 0x1c4c7774efb806e 0x2c3658683809ddf 0x3bf62f6853f1cc1) (w 0x96c3648aeb0701 0x2b12575c7130e2e 0x117c5744ac58b16 0x1c5c2b3856901ea))) (q (q (w 0x7ac1a34ae98e26 0x3aca1a3ce9302d6 0x1c5c0858b0d0e2a 0x29f653e8c40961b) (w 0x29d277fcae70cad 0x2572781c5ef0c02 0x2ebe07a8103175e 0x3c1e2b3803b0ad1)) (q (w 0x35e2610c10b1841 0x3c3e18d80190022 0x28143ad8caf1d72 0x2c545e8873307ca) (w 0x1ccc1f28a0506da 0x3ae42f98e6e9e23 0x3c563ad89611e27 0x28141fd8f110862)))) (q (q (q (w 0x26a2788c73307ca 0xf945028f111902 0x2812788c73307f2 0x17cc218894507de) (w 0x3ae43ad8a130ece 0x253a78bc733144a 0x3ae45d38f198bd6 0x3c4478b4f1b8eb6)) (q (w 0x334c6bc4f118746 0xc6c65780190022 0xfbc2f989409e2f 0x27ac5b58a051c4e) (w 0xefc75c875b0e66 0xc6c0ae83791e22 0x257c1fe89449e23 0x12143384f1d94d6))) (q (q (w 0x120c2b74f1f8506 0x29e452d4f218262 0x29e61fe89851512 0x313278fc6df1e3d) (w 0x3c8e78883a31902 0x34f264ccc9915fd 0x34f63998a051946 0x3c965118407131d)) (q (w 0x3c8c69e4f279736 0x27aa791cf110746 0x3c8c1df8b730ece 0x7125b9c15d06f2) (w 0x23c17e8c850072 0x276c0858aea990b 0x3ca64b389e513c2 0x3cae12d86c90cb1)))))) (q (q (q (q (q (w 0x6f40e285c3033d 0x28141f889e89e5b 0x3c8c788873316e6 0x26a42038ac296e7) (w 0xfc45b58a049e23 0x3cbe789875a9e47 0x313478ac3fb1e29 0x17cc4ec4f31944a)) (q (w 0xfec4e74f338eb6 0x3cce75c8f331282 0x2ad2775ceeb13d1 0x3ccc7754ee19dc2) (w 0x2dcc1dc83a71e67 0x17ec2f58e6e96e7 0x2b3618d8acc9e6b 0x321a058c31b0161))) (q (q (w 0xc6c5ca4c878636 0x2be618d8af8972b 0x2cda104c31b0411 0xc6c5dc4b378636) (w 0x325e18d8c969773 0x6a1edc31b07b5 0xc6c482401b8636 0x336618d8cd8920b)) (q (w 0x623f4c31b0fd1 0xc6c00840198636 0x364e18d8d928023 0x389a702c31b1c09) (w 0xc6c7144e278636 0x312e18d8c4a9c53 0x39c237ec31b0df9 0xc6c6504e718636)))) (q (q (q (w 0x3b1e18d8ec69943 0x3b32765c31b1d95 0xc6c1a64ecd8636 0x394e18d8e52869b) (w 0x3c22785c31b1e15 0xc6c1134f098636 0x5de18d8176844f 0xc8a065c31b0195)) (q (w 0x14e4562431b8636 0x3cde1ba889a8647 0x35e279cc25b1ae1 0x646698f3b8022) (w 0x25640818c0e9e7b 0x6c4364f3f94aa 0x3d0e52282ba9e83 0x2ab27a2c55b0e55))) (q (q (w 0x3d1e12d88cf1656 0x19627a4c5c90add 0x1d645514f4b962e 0x285c3988a1c9e9b) (w 0x3d463008a129e9f 0x90612082371e89 0x3d165448b511331 0x3d227a9c1e107bd)) (q (w 0x5aa7a4c0f508be 0x17cc4ba41d583aa 0x3d5e5a889a89eab 0x3ae43ad85f3116d) (w 0x25827adc9511eb3 0x25427aecaa50bfe 0x2c327afca810bfe 0x2a2c4d48b0d84a6))))) (q (q (q (q (w 0x36a45444f61930e 0x2c3c4ef4f63955a 0x3d9e5758abc9ecb 0x34f27b4ca8b0216) (w 0x2b343174d3d9902 0x12c02785829ed7 0x29f62eb8a7c9edb 0x3dbe3b384311945)) (q (w 0x1f027b8caeb153d 0x1cf27b9c71704b6 0x3dde3238f759bf2 0x3d746a84f798d3a) (w 0x3df61bc83c89ef7 0x29d27bfc15d16e6 0x3e061b684311d12 0x3e0e29c8f031589))) (q (q (w 0x15ac30086051c51 0x162c29c847b158a 0x2b143028ed09c53 0x162c2bf4ed18a72) (w 0x1afc30889929f0b 0x25a24c9c75f169a 0x180c53a4f8787ca 0xdb43954f898be2)) (q (w 0xf947758a071f17 0x6c26c4f8d87fa 0x12cc75e80769f1f 0x1a742c584990972) (w 0x27b275ec53908f6 0x11f42b74f919b76 0x3e563648a1e9f27 0x29d27cbc3fd1309)))) (q (q (q (w 0x3aca7ccc6070be6 0x22e44a44f9b9752 0x26644fc86070be6 0x31027cec9db12a2) (w 0x181c78b4f9f991a 0x2d34065836d0862 0xf944aa899d13fa 0x25727d0c3fb07f2)) (q (w 0x228a7d1c3fb174e 0x1cbc5494fa59656 0xfbc5d389449f4f 0x3eae2188f869f53) (w 0x2dcc7d6cf030eb5 0x3ec617889489f5f 0x101c5e48a05134a 0x191c5f7869d07e2))) (q (q (w 0x172474380b09f67 0x1d540c58b151112 0xa441b68b9f177e 0x28144d288bf1896) (w 0x101c07a887112ba 0x2bac32c840907e2 0x3ecc5558bd71862 0x109c1bc87130e22)) (q (w 0x2ae45b98abf1582 0x2a544f387311566 0x180c7904fb396e6 0x2e7c53a88891e43) (w 0x28144d28c4b13a6 0x10241f8840712ba 0x16d456089e7084e 0x2afc7d9815d16e6))))))) (q (q (q (q (q (q (w 0x3ece5b98f7f1f5e 0x1fc457387131e95 0x2ebc5558bd70702 0x2dcc1bc87171f06) (w 0x312c4444baf8b16 0x28144d28131023e 0xfc4203856b12ba 0x115a7c1c47b0812)) (q (w 0x17242b78b9f08fa 0x22fc2108c4b0eaa 0x25744388a05134a 0x40c32c83f1080e) (w 0x2f5c6188aeb01ea 0x1c4c3888f831556 0x2dcc55f8ac106f2 0x162c7b68baf1572))) (q (q (w 0x2dcc54385391efe 0x4c47c48c6895d7 0x312c5cf8889090e 0x257450289a50842) (w 0x2ebe20483f1080e 0x3e0e24086df0ce1 0x2afc560815d175d 0x2a1c7d98aeb1f5e)) (q (w 0x2aca5d7cb731efe 0x123c33b86eb0d2e 0xae45d687050526 0x21c43f087cf112e) (w 0x1ac432c887710ea 0x1c4c5558bd71862 0x2ebc52c851700ba 0x3ecc5758faf06f2)))) (q (q (q (w 0x2ae45b98aa1150e 0x10144ae467796e6 0x2d4471889a50be6 0x279a575c75b0eb2) (w 0x1afc0058425190e 0x2f445cf87551112 0x1024502895d0842 0x2dcc560871107e2)) (q (w 0x22fc4d283810492 0x212442184070fea 0x2bac55f85d71882 0x42c5b987150e2e) (w 0x3acc62d8abe9093 0x1fc43c48ae71882 0x2aac5eb83810fe6 0x1c5438987171092))) (q (q (w 0x42c5b98f7f06f2 0x19de5b98aa10cee 0x39ba424c6051699 0x1d6c5d7ceb90bde) (w 0x3cae3898f2a97af 0x3356395836d19a9 0x2dbc7958aaf0c8e 0x30344f5873d1156)) (q (w 0x2b0c3978a990a72 0x3e2655e867717ae 0x29027d7c36d1a41 0x3ece67a8c0f03d6) (w 0x11cc2e484e50ea9 0x3d4083856d1f6b 0x117c40d88131f66 0x1adc5d684ad08a2))))) (q (q (q (q (w 0x1cbc39687110a2e 0x2bd445a878b00ba 0x1cf445987cf1156 0x3e267c48a8a9f6f) (w 0x4c47dcce950ad9 0xdc41b78899090e 0x2a5c32385390e56 0x68459589e9156a)) (q (w 0x253a7ddc72f0e5a 0x1b6c07a810317e2 0x1a741248bc90702 0x11ec38b864717de) (w 0x40c0f989dc9f7b 0x2a444ac85390b16 0x22d445987f51f7a 0x3ef6397872d0e7a))) (q (q (w 0x14e456285ef1c51 0x5741bc8fbd151a 0x36fc5274ac58e5e 0x3e2c4f94e2992a6) (w 0x40c60a83ef13aa 0x3cfa7dec647129e 0x17bc7de895903e6 0x38a429c875b0c02)) (q (w 0x1cb439e88b50f16 0x1b6c3ab4e298e5e 0x3d945628e289e7f 0x281a562c6771efe) (w 0x191c29c8f8b07de 0x27a455a8a9712be 0x1cbc3968fbb158a 0x3dca562cf890cee)))) (q (q (q (w 0x1cbc4a98a8f0206 0x278a714cb2b1cb6 0x1cb47148fbb961e 0x3d2c4ab4e299efe) (w 0x294a7a3c7131e8e 0x3d1c0818f73182a 0x22d4455878b16de 0x30565958e290e7a)) (q (w 0x2b9c32c86bf1e99 0x40c12d83810fe2 0x2cac60a89551536 0x305633b87130e2e) (w 0x38a632d845f1f71 0x3dcc45580f516de 0x2a5c29c87130e7a 0x684556825b0e5e))) (q (q (w 0x3dcc081895e9e8f 0x2b1460a8aad1e8e 0x266a562cf890cee 0x101c5e489fb1f62) (w 0x2fbc34e8cab07e2 0x3056323872f1d7a 0x1e2c35b8fb31759 0x1ade45987cf116a)) (q (w 0x293c4f985391f15 0x3ed275ec3f10d6e 0x117c40d856f1026 0x145c5d684ad08a2) (w 0x1c4452785b500ba 0x3e2c5f9445182ba 0x41c22885391f6e 0x1cb45b98ebd01ea)))))) (q (q (q (q (q (w 0x22ac57a864f0e5e 0x114639e88b30f9e 0x32ac4ea85391f6d 0x5743238c1508a2) (w 0x19dc562864f1f12 0xfc41488a0088a3 0x295423d858b0362 0x278c54885391f6e)) (q (w 0x1cbc3968f7f08a2 0x6c633b8ac50c9e 0x1cac4f2836d1969 0x1cbc3238a930a72) (w 0x6c22b44518cee 0x12046698a558032 0x11445584bf3890e 0x2b1433b872d0362))) (q (q (w 0x14e47c58cce8363 0x2a7454689df0c8e 0x19dc397872d0362 0x3e2c47741b1958a) (w 0x25644a085390c8e 0x1cbc396840912a6 0x3056204895488a3 0x2b1433b81b108a1)) (q (w 0x1cbc72d8a8e8363 0x1cf44558b6f1e56 0x3edc52944518cee 0x3cac547853908a2) (w 0x1cbc39e88ab16de 0x114633b8ac50362 0xc245018faf068d 0xaf415c83f10526)))) (q (q (q (w 0x41c07c878b0fc2 0x101c7b9805d116a 0x29bc51e8a570e7a 0x109c5548c6d1206) (w 0x27947bf843f06f2 0x3e242288fa71cb6 0xd1e33b8ac50362 0x22ac5b78f2b1561)) (q (w 0x1cb41a38aa70e7a 0xd1e0d88ac50cee 0x2a6c54f8ef31e55 0x6c45628677068e) (w 0x6c45308f7e8363 0x4414341b19f12 0x114635b873c868f 0x1d6c5a885c91ec1))) (q (q (w 0x2aba35bc1b10a8e 0x42c56186b71ee6 0x19b235bc6770362 0x4400d828708ae) (w 0x3ae42f98cd30032 0x369a143cb510eb6 0x269c00086df13a6 0x94c2e4845f0ce2)) (q (w 0xe047598c070492 0x22d445587f515be 0x2fdc1538e050e7a 0xa1c4f48a971216) (w 0x1c5438b86470d3a 0x1cbc7bf815d06f2 0x19dc0d8810b0a8e 0x17241298cb0850f))))) (q (q (q (q (w 0x2ad45a8875b1342 0xce47544a618e5a 0x265c6d184d904a6 0x17cc00c80110036) (w 0x2d443ac875b1d72 0x114455d44d98c9e 0x298414384d914b6 0x6c4085872f0e5a)) (q (w 0x172458642878cee 0x2a8c5a8875b133a 0x395a143c1b1050e 0x19dc0d8810b1ee6) (w 0xa1c228c6b71efe 0x1c547cf8aa4850f 0x1c547cf44d98216 0x6c4143810b14c3))) (q (q (w 0x1fa47864aa78cee 0xa444ce8ac58316 0x1347028093080e 0x1a745ee8bf70dee) (w 0x2a7454689df0c8e 0x2dcc0ae8379154e 0x1c42a3872f0e5a 0x6c414384d9087e)) (q (w 0x2b12546cf7f0cee 0xdb414881e7162a 0x1e2c4fe899d181e 0x1cf445a83f1080e) (w 0x29844ef8a51084e 0x42c21f8b7306f2 0x6c41438a8d09b2 0x2a6a26ccf7f0cee)))) (q (q (q (w 0xa1c0858aa71ee2 0x6c2143c4d90362 0x342a26cc6771ef2 0x1cb438a8959191a) (w 0x19dc0d8828709b2 0x22ac56f8f9a89b3 0x2aea530c7150e7a 0x29844af8a5b0f76)) (q (w 0x342c5888b748f77 0x6c426c87ba94c3 0x226a26cc2870cee 0x1eee00c80110036) (w 0x1adc7bf84d91ec9 0x42c7cf445188a2 0xa1c2288c1509b3 0x6c638a86770362))) (q (q (w 0xa1e3b3842713cd 0x11465b98aeb157d 0x2a6434e84991a09 0x3d5a33bc6470e5e) (w 0x2b0c5d38961080a 0x4400c8f408d6f 0x2a9e5878caa951b 0x66a562c5fb1e7d)) (q (w 0x14fc32285c701de 0x278c32389d90bd6 0x1d9c213842b0842 0x1cb45d38ac5154e) (w 0xfbc4af4ac59c82 0x114456286b695d7 0x14e42c48ae888a3 0x316c75946b78bee)))))))) (q (q (q (q (q (q (q (w 0x1fcc3f8878915ce 0x1adc545810b0702 0x2abc397825b1532 0x1c4c38b8ac11586) (w 0x6c42288b730e2a 0x2dcc14346b79efe 0x14942c88632850f 0x36a457c80b113aa)) (q (w 0x10a44f089db11ba 0x34ac3b384270856 0x1adc1438e41154e 0x11460d88f7f08a2) (w 0x191c4f5853919a9 0x2b043978a99181a 0xd4c64346b796e6 0xfc4788844d1412))) (q (q (w 0x27ac10b890f0e9a 0x2a9e0d884511efe 0x85c553841b0125 0x2a2c038840912c2) (w 0x3dfc21f815d0d6e 0x2b044f584510362 0x17d471346b796e6 0x10a457c862f0d8e)) (q (w 0x3db43b384270842 0xfc45024aa78b12 0x1adc7918450958b 0x14e45534ae79efe) (w 0x1d9c2138cab13b6 0x1ada574c379154f 0x2be40494b0d8ece 0x109c210842911ba)))) (q (q (q (w 0x5745748547161a 0x2b9c7bf81b10d6e 0x2ba40388aa695d3 0x1adc228843f06f2) (w 0x1ade5738f7f0362 0x258427582170c69 0x3d9c07a81030ade 0x1cbc54c85891cde)) (q (w 0x1ef2553cb731582 0x18bc31681e70a22 0x126409e8a5d00ba 0x2a9c5f28581091e) (w 0x2a6460685390b12 0x1ef65b98ac10e5e 0x1adc5578f6908a1 0x25840818f66954f))) (q (q (w 0x2abc55387bd0bf2 0x1adc22881b11efe 0x279a553c7670f7b 0x16247944ae796e6) (w 0x32ac46e8af90c5e 0x2a9c213842915ce 0x6c43de86b708a2 0x116458946b79efe)) (q (w 0x162473880110032 0x276c2f48aa78bea 0x1c43b384271956 0x11443de86b71e46) (w 0x6c67bf843f0362 0x6c44c3879f1efd 0x4c43018e868363 0x1ade1b88e3888a3))))) (q (q (q (q (w 0x2a6429c8be90e56 0xa8c34f8d4f0e5e 0x303432381b113d6 0x1caa3cfcb731582) (w 0x3dd454547bd8a82 0x303434f86470f3e 0x1e7e5b98ac10362 0x1d6c2e4886f1579)) (q (w 0x297439e88b310d2 0x1cbc54c8c0d1cb6 0x2dcc5608a2503f6 0x28941fe8ac3154a) (w 0xd4435282c695cf 0x321c124805114ba 0x28241c08c471ac6 0x1fd43c58adf12c2))) (q (q (w 0x22d445583fb07ca 0x1c5c1fc89a90e7a 0x27ac151890f0e2a 0x6c45b98ac1181a) (w 0x17cc3ad4ae98216 0x2b9c5748a8a95f3 0x2a940fd879f155e 0x27ac0d8839f144a)) (q (w 0x2b9e0f083948f3f 0x2ba6218836d07be 0x892586c3e5140a 0x6fc0e181dd0186) (w 0x279c1518b0c9623 0x28843cf81b102ba 0x398453a4b0d96e6 0x2694502875f0dc2)))) (q (q (q (w 0xfe41f2895d1d4a 0x14e460acabf07f6 0x2dcc5108547161a 0x1cc47358c14961b) (w 0x2c345b985471566 0x28841fe8b731442 0x17c400c4b0d96e6 0x27ea62dc603182b)) (q (w 0x2a4415183e515d2 0x6c40ae8ae99956 0x2c34397872d0f3e 0x3b343268f8a98db) (w 0x25644d08a011da2 0x14e43968ab513c6 0x32361f283f907f6 0x32d62a38e5d1d29))) (q (q (w 0x353a646ce5b1919 0x3aaa667c2a30d6e 0x23744e68ec5141a 0x3e345f4872b199e) (w 0xfec2a3869f0c8e 0x34846014cd587ca 0x280c682c43106da 0x10c41b683949a43)) (q (w 0x179c27184a69a57 0x161c42c848f106e 0x332c6ad85bb0c32 0x34ac4f9851716ca) (w 0x4f43c587cf10d2 0x1cf460188b51166 0x179e0fd82a31a42 0x1d7c3708e6113b1)))))) (q (q (q (q (q (w 0x27344a08ec51316 0x20de29c854713d2 0x13d458a8e611e1d 0x31ac218836d0ebe) (w 0x255c4ff8c790c0a 0x17245b24d21933e 0x117c6358c691296 0x2dbc3898d210cb6)) (q (w 0x281a635c73d1156 0x3692635cc6b1902 0x280c302875f1cc2 0x31ac55d895b1346) (w 0x33542f380f506fe 0x151c0d88b7302ba 0xf9441b85390e5e 0x32340fd83fb07f2))) (q (q (w 0x179e3cf8b0d18da 0x3b347c58b4d0c99 0x25644d08a010c0a 0x64c3dd4ab5956a) (w 0xdb43af83df0dc2 0x26744fe86050862 0x2ad42f38aa31146 0xfec1fc83e5106e)) (q (w 0x14e4586872d0f3e 0x18043dd45e798da 0x1cbc3968ae8956b 0x2fa4667872a95d3) (w 0x2512635c69f0c8e 0x17243028b6503e6 0xf4c16482fc98db 0x66c20889ed035e)))) (q (q (q (w 0x1db4417818103c6 0x1b8450985c71c56 0x9241718c69131e 0x1964195845f0dd6) (w 0x1afc38786570e0a 0x2dbc3e68c6d0ebe 0x22a445588b10fee 0x396c50785170e7a)) (q (w 0x57438987110e2e 0x285c29c8c6b1436 0x1cb450e89cf0e5e 0x1e7c5118b731432) (w 0x287c2f381b1161a 0x12c42b641af8bce 0xff40d742e38ad2 0x27b4375882e8963))) (q (q (w 0x1b2428b83f10e0a 0x22c43e689cf143e 0x31ac50d8a190e7a 0x273c29c8e5b141e) (w 0x6bc2588a1d142e 0x6c4586872d0e5e 0x1e7c58781af8f3e 0x179e75b875a8963)) (q (w 0x6c2258c4b113d2 0x2e7c4424b0d873e 0x27344c5842118f2 0x712636c3f1080e) (w 0xbf416a8e8d1c0a 0x4c41a782750116 0x101c63689cd1316 0x2c344a088dd07e2))))) (q (q (q (q (w 0x1e7c0d884b10812 0x1cc455944b1835e 0x1cbc5484a95952a 0x6ba548ca950e5a) (w 0x6ba143c79f050e 0xa1c396879f1f76 0x1b8453a41af8962 0x12c60ae83c2850f)) (q (w 0x29d454ac6e115fd 0xd44444819304ea 0x1bf46438b9f07be 0x2694502843106da) (w 0xfec1fc83e512ba 0xff4559cabf120e 0x2dcc4f3879f0362 0x2c345878a20961b))) (q (q (w 0x2c363cf8b7313ce 0x9d445c83511529 0x2c5443e8193190e 0x252463c8b9f07be) (w 0x25444cc89f906da 0x28541fd83f907ca 0x1cbc5748a16952b 0xb1c12487c095d3)) (q (w 0x1f0608581b10e2e 0x12dc4a4803b1e59 0xd4406780d305b6 0x2c403380810f82) (w 0xe540a8815308ba 0x1a5437b87270c96 0x1e7c35284991c5e 0x2060d882a3161a)))) (q (q (q (w 0x6c4586869f1eed 0x301c65389f281a7 0x22ac09e8adf1a56 0xf94069873d1806) (w 0x2c343cf871503f6 0x34e08581b10546 0x286c34f86471bf1 0x1cf44558adf1ac6)) (q (w 0x2c3438a80d3141e 0xfbc4a240d38362 0x25245d08c6d93da 0x19c3e0835105b6) (w 0x2c34040845d0162 0x192c3cf8e2f0dee 0x1c9c1ca815302a2 0xa8c35284990d2a))) (q (q (w 0x1a543938b150362 0x2a5406986a50932 0x2c3457481af0546 0x2063cf815d0362) (w 0x54e2f9860713b1 0x5741bc80810785 0xf944fc408196e6 0xd443e04a95942a)) (q (w 0x1cc75c87590dce 0xa8c58686a517ee 0x34c3cf8c970362 0x6c40ae8b0d15d2) (w 0x1e7c0408431152a 0xf945a040d3835e 0x2c00a88830f83 0x1e7c21880d30026))))))) (q (q (q (q (q (q (w 0x5741bc83c30102 0xff4544408196e6 0x341450340d3942a 0x42c0fd83fd07ca) (w 0xd440428cbc95d3 0x263c45f8c870eaa 0x101c124884313da 0x6dc2eb8c411b76)) (q (w 0x1c543888ae91446 0x3c743cf81b106f2 0x34c0858b0d1dd6 0xff44414843835e) (w 0x4c00580151216 0x32361fe8ce495d3 0x32366468f911445 0x3bac1518ae91085))) (q (q (w 0x42040c1b10102 0x64c13a83511866 0xf7c4358843990e 0x10c41b68b9f162a) (w 0x25644d08a010dfa 0xff41fd83f907ca 0x20450e89e31dc2 0x2c34396879f0362)) (q (w 0x2c54421889a8103 0xdb45cf8c7907be 0x2a8c4ce89fd0862 0xff41fc83e512aa) (w 0x2a744ef8a1907f6 0x1cb43cf81b10102 0x6041e94081961a 0x3ba42e482c91942)))) (q (q (q (w 0x1fdc56f8b6f1d66 0x21439e88a91156 0x2d444a089e11c0a 0xd344e68bbb07de) (w 0x10442158421166e 0x1c4438b8e110ece 0x276c46e87150e26 0x6c43cf8081161e)) (q (w 0x27a20c0c1af161a 0x2c3c4ed818109b2 0x2040d7879f0e2a 0x2043cf8f65161a) (w 0x2c3439680811f76 0x148c73740818f3e 0x64c0c788531242 0x8541a880850382))) (q (q (w 0x26a45048c79190e 0xfe41f289611eba 0x186c4878a2507f6 0x6be5598a208303) (w 0x13661fd83e51285 0x10c45d3871798da 0x2040d881810ece 0x28841fe81ae8303)) (q (w 0x1e7e1bc8c8c835f 0x604435cc4d1902 0x2dcc7d18a208303 0xfec5d38940953b) (w 0x3bac0c08081139e 0x303456041818302 0xf946408a009567 0x6c40d7872d143a))))) (q (q (q (q (w 0x6be5b981811566 0x27a454e872d13c5 0x6040d789cf07fa 0x127c34941818102) (w 0xe7c4f541af8d32 0x250224fc1810362 0x10844e68ba707de 0x2b2a54ecb0f0ece)) (q (w 0x262c4a08421069e 0xfc42038409139a 0x6c45878a9d13d2 0x2060c08081093e) (w 0x321a0c0cc75190d 0x6c64d48a09041a 0x3cf224fcb9d1239 0xdb43ad8eb90be6))) (q (q (w 0x244448a891b0196 0x2a761fd83f907ca 0x220a559cf151449 0x123c7234acb822e) (w 0x2c363898d0295d3 0x2a72564c7151591 0x127a5b9c0810752 0xcfc6e44b9d8102)) (q (w 0x3cc45b98d3c9777 0x2041d4891c96e7 0x2c3452b4b7396e6 0x1c32636ca851552) (w 0xa9434a4c8d9a4e 0x26940c08a04992f 0x328648383f907ca 0x2222653c1231af1)))) (q (q (q (w 0x28140918117044e 0xfe41f28ca1134a 0x328636e866e844f 0xfec4ae8f99044d) (w 0x2a44113c081126a 0x32f65b98a211c1a 0x2dcc51082271c19 0x2efc1558d2a844f)) (q (w 0x25744d28a0502ee 0x5341fd83f907ca 0x32f41138081126a 0x89e5b98a211e62) (w 0x24d20d7c6f7035d 0x2dcc1138081074a 0x2dce0a9875a844f 0x2b5c3ab8d551569))) (q (q (w 0x89e1138f32997b 0x2eea667cf551275 0x1f3c44b84a715d2 0x1194586887510e2) (w 0x17b46d34ae98a2e 0x339675c8e2699ab 0x4400c801b10ad 0x15541bf865a9a07)) (q (w 0x1c543898adf16de 0x348610680b09a0b 0x2ec2693c0191119 0x1b7c53a4d3d8b1e) (w 0x2e3613b8b8c9aab 0x24626d1c1231b6d 0x369604083a30776 0x89a6dbc25b1619)))))) (q (q (q (q (q (w 0x81c0584da59b4a 0xb7c18042078432 0x36ee141866e8433 0x36945604df9890e) (w 0x1d6a113c227161e 0x38464ae8e0d9f32 0x89e6d2822713cd 0x3dea67eccfd0e11)) (q (w 0x2c5c3874da587f6 0x38ae28b88b10f9a 0xcfc33b8a5d0e7a 0x19de5128c4d044e) (w 0x2f826d2c64f1b49 0x53458e4be1890e 0x36966d28c4c963b 0x1f840bf805118b9))) (q (q (w 0x1cf47b988b501ea 0x1cbc54c89eb029a 0x38be11380811272 0x261a33bc6771549) (w 0x27ac33b8e39874a 0x289233bc0811272 0x19de33b861b1b4a 0x27ac71c833f1c5d)) (q (w 0x19dc55780811272 0x2d7c32b4677944a 0x3d5c55784651592 0x2b7c5b783f9189a) (w 0x2a2c52e873d1156 0x1c4c33b858f0b32 0x1cbc54c80811272 0x19de55e8227144a)))) (q (q (q (w 0x2b2612d8ef31619 0x24e44f583a10ced 0xf940d846778102 0x27ac1fd896107f2) (w 0x19dc48780811272 0x20449c83a1144a 0xf9448d41b193d6 0x247454e8b9c8cef)) (q (w 0x266a54ec0811232 0xfe454b89531092 0x89c39783fd07f6 0x2126113872f14fe) (w 0x20dc5d8836d09b1 0xfe41f28f8d0e56 0x2a7429c83fd07f6 0x3e7475f4da58c8e))) (q (q (w 0xfec1fc83e501a6 0x6c44248da51c5f 0x2c7450a48498c9e 0x1cbc4248a17139e) (w 0x2a32424ca9d044e 0x10c41b68caf0c0e 0x254c4cd89fb169a 0xfec1fc83e5152e)) (q (w 0x32ac6d2ca1707fa 0x38e611381b10e5e 0x14fc5a88eb9132d 0x79c5b24e419702) (w 0x34ac0bf89f31c8f 0xadc15e829300a2 0x17242a980f506fe 0x1f8456f87cd1326))))) (q (q (q (q (w 0x1cf445a88ab1162 0xf941fc8715067e 0x3b3c3ac4e57844e 0x6c47d08e411cae) (w 0xfe41fe814d0c9e 0x194106817e9c83 0x308c72bcc870246 0x3c74793890b0862)) (q (w 0xff47208e5b8f3e 0x212471c814d0362 0x1145e64e41953a 0x262c0a98b4c979b) (w 0xfec1fc8eeb1282 0x1c3a720ce411cc3 0x39ae35f86dd1b36 0x5fc2c28051159d))) (q (q (w 0x154c5b280f503ce 0x145c735875f0b92 0x1f3c4558adf0e2a 0x1cf445887cd1166) (w 0x2b3e4e7814d143e 0x2c5456f86bb0301 0x1cf4218836d1156 0x1e7c78e8f2700e2)) (q (w 0x283c38a8acf1446 0x6c454e89cf124e 0x38e47208a19044e 0x2c540c046bb9092) (w 0x49c302843106da 0xf944a9899b13f6 0x6c439783fb07f2 0x2a5a424c2271956)))) (q (q (q (w 0x1cbc4248acf87fa 0x181c0084849844e 0x21b40c081931c73 0x1bf458a83df173e) (w 0x2a5c4cd843106da 0xf941fe83f913f6 0x3dcc07a810f12a6 0x32ac547884914fe)) (q (w 0x2a7411381b10e5e 0x2c5478748498d76 0x1d7c21886fd0dc2 0x3e7454a89511332) (w 0x2e0470d87290a7e 0x252a70dc74d0932 0x602720ca4d1762 0x2a544cc8f7301ea))) (q (q (w 0x89c5d88a831f3a 0x37941498d2a9ce3 0x3854738895709b2 0xcfc5dd86b10dd6) (w 0x1f840a682af0e66 0x1cf445887cd116a 0xfe41f28e1b1c82 0x89c0d88a9d07f6)) (q (w 0x2a540268d2a9c2b 0x256c0a68bb11ce2 0x6c41fc83e51c2a 0x255270aca9d07f6) (w 0x276a70dca811762 0xf9470d8e15106e 0x1aec54e83fb07f2 0x60241bc74d1092))))))))) (q (q (q (q (q (q (q (q (w 0x3c9c48581271d2a 0x34c7758f1d0f3e 0x2a7441b83fd07f6 0x2e7c72b8856906f) (w 0x10c41b686fd162a 0x38563a6899f13fe 0x34ac1498e7b14ad 0x385412d8b0d13e6)) (q (w 0x22d445587e116de 0x5340d889270e7a 0x295e11383e507f2 0xa4c3f08e7b12b5) (w 0x1cf44678d2b116a 0x13661fd82af09b2 0x5340d8822714ae 0x1afc0a9875e919f))) (q (q (w 0x43c5b789410cb2 0x295e39e8f731156 0x1c4c46789e104b6 0x212435d8a9d044e) (w 0xff472d4837906e 0x2a740d888cf829a 0x20dc77588371092 0x285c58e89ce906f)) (q (w 0x273a424c2270e5e 0x2a743978a17124e 0x283a586c227106e 0x212450a8b0d1592) (w 0x20dc50d8227153a 0x27c43ad46bb8d76 0x1d9c1f283fb0862 0x54c104862e906f)))) (q (q (q (w 0x1bdc41b88dd1282 0x1aec0d883fb0ec6 0x4466c4837953a 0x13c1048cd70bf6) (w 0x13e2c085850a7e 0x826113872f159d 0x20dc10488cf1dd5 0x1e7a104ca9d0362)) (q (w 0x1a3c21889ed1f52 0x5342c085850e52 0x1aec1048a17139e 0x89c0d8872f153a) (w 0x1aee3038c748413 0x64c07a8c870022 0x3dcc5cf8b1510da 0x10c41b686fd07be))) (q (q (w 0x254c4cd89fb151e 0xfec1fc83e51b4a 0x1cbc4958a171956 0x6c43a68081044e) (w 0x89c3978a17159e 0xabc3998f7c8dfb 0x27dc38b4837844e 0x264c15b82931a56)) (q (w 0x21261f283f9067e 0x3272436cb670eb1 0xcfc4c988490b92 0x1f8456f87cd10da) (w 0x1cf445a88ab1162 0x3984717814d1f42 0x89c0d887150c9e 0x20dc2cc858f07f2))))) (q (q (q (q (w 0x27fa424c6fd0412 0x27f454a89f315d2 0x1ac415b82931a56 0xabc0d88733067e) (w 0x22d43f0858f07ca 0x89c10485990e7a 0x31b441b86fd029a 0x1cf44558b6f0b1e)) (q (w 0x82441b85991092 0x602436c2270dfa 0x1724467cb1502f2 0x27fc2a9843106da) (w 0x96c65b837f1506 0x1c540a684d910da 0x2b7c2c783e50362 0x20dc424873d1156))) (q (q (w 0x136611386fd0412 0x27844ed8db713a9 0x1cf44558b6f09b2 0x166411388490b1e) (w 0x136637e8209106e 0x13b42798dcf007d 0x22c091801118ea 0x321c0c5819300ca)) (q (w 0xdb44a483df1846 0x3c74775890b0862 0x20dc26c879f1e4e 0x284a26cc1b107fa) (w 0x251441bc5f30c0e 0x17242a98b650346 0x287c28b8e6b0ebe 0x1f344558adf0e2a)))) (q (q (q (w 0x285450c873d1162 0x24742cc8a0f0b1e 0x136437e82090102 0x36dc50d41a3844e) (w 0x1cf44558b6f0346 0x283c2c78a15044e 0x824040891d0b32 0x233a0d1c4d90dfa)) (q (w 0x27b44c7843106da 0x10241f88407128a 0x28540d18a2300e2 0x136448e89cf0b1e) (w 0x82411381b10102 0x10c433b41a38dfa 0x246433bc76709b3 0x1bf40d18595123a))) (q (q (w 0x68e0d880810412 0x826008801b1a4d 0x181c043c0870389 0x54c20289408dfb) (w 0x54e5a8875b1316 0x96c2f38a5713b5 0x1c4c587815313c2 0x54e0d881a3044e)) (q (w 0x1c4e0d88b0f0345 0x24a2424c03b0cd9 0x38143f4814708a2 0x8240c5888d190e) (w 0x3c2c5cf8bbf162a 0x24541b689d30522 0x1024203891b1222 0x24dc213843f07e2)))))) (q (q (q (q (q (w 0x6c40d1891902a6 0x68a228c081044e 0x276a436c4510742 0x22c0e280711d1a) (w 0x83c5cf88850246 0x25044c584211e12 0xfc42048407139a 0x89c0d1843f0362)) (q (w 0x54c228886d13d2 0x21b62f589d888a3 0x1c44ed86c7154d 0x27a42ca821d0c5e) (w 0x89c0408cab1232 0x54c0d18451087e 0x210c44641538e26 0x31e45cf8b1507be))) (q (q (w 0x244448a891b06da 0x68e1fd83f907ca 0x244a228c6010411 0x136404081530346) (w 0x2041aa80810362 0xe944bc41a38362 0x68c113872f02a6 0x1b1e2cc892689b3)) (q (w 0x321c09186bb12e9 0xf7c58a88030326 0x258c4b4836d173e 0xfec1fc83e51276) (w 0x54c1d28dd712d6 0x13660d184d9029a 0x25ac0a98fab0361 0x68c1d284d902a6)))) (q (q (q (w 0x27620d1c1b1161e 0x2e5c25d84eb17ca 0x166424c80750d4a 0x2ec41fd89408363) (w 0x119468244bb8b1e 0x262a25dc4bb13b6 0x191c34f8b8d07f2 0x246425d8caa89b3)) (q (w 0x89c39e88ab0102 0x12ec26c89e08977 0x20448c81b113aa 0x89c655815312ce) (w 0xedc4e741b18346 0x24640a989670362 0x25aa0d1c1a30102 0x244c4c283fd0742))) (q (q (w 0x6c60d181530102 0x6c41d281a31739 0x3baa0d8c1b1073e 0x259c1db81b10346) (w 0x6c4040891902a6 0x321c05382aa82a7 0xadc12989a102ee 0xdb46958b150526)) (q (w 0x1f841f28a010862 0xfec39e8959116a 0x204498814d181a 0xcfc3998a9113c6) (w 0x54c113872d12fe 0x1cb40a98a1d1562 0x24c44f183a5044e 0x89c39681530102))))) (q (q (q (q (w 0x1cb44f18c0d161e 0x35e2040c22702a6 0x325a0a9c121026a 0x180c67641778c96) (w 0x10b41ca41a38be2 0x2f2c05841b1854e 0x5245e141b18362 0x48c43e414986da)) (q (w 0x48c44c4227822e 0x63c79d4253822e 0x31d40de85f30c0e 0x12ee042820d0196) (w 0x321c25d8117194d 0x258225dc36d0196 0x1e7c4e444d987f6 0x2bec60b46bb99c6))) (q (q (w 0x1c4e2328b6f15be 0x236303808d0389 0x26223e0c7c110fd 0x210e5d089ad07ce) (w 0x2622467cf9712c9 0x24c65cd89c90802 0x21f2113c127044d 0x17c473749538116)) (q (w 0x282425d89a892b3 0x31341f283f9121e 0x172c41844bb89b2 0x272a26cc62709be) (w 0x21fa25dca250976 0x43c64d44df8246 0x100c561497f8bb2 0x12ee1cd84ba9327)))) (q (q (q (w 0x266e13882851105 0xe541ee831d0555 0x26861fd893c8557 0xf724f1c7171359) (w 0x2c211fc395047e 0x27ee009818f1952 0x280602180470af5 0x38e252bc23f0555)) (q (w 0x8040de4a8f8be6 0x2a5618e8e7c9523 0x1ce254ec5f30f75 0x8046904aa79922) (w 0x229e22d88a69563 0x226a564c8691165 0x24fa567c123022e 0x295a574c3e907ca))) (q (q (w 0x39744a84a5786da 0x2c3623e803e95f7 0x278a58ec4e51c05 0x62c54849e387d2) (w 0x2d9e2e285449523 0x15d25c6c5ef1ea1 0x3d46174b978a5a 0x11ec35584b89737)) (q (w 0x1f2c4584b9d80ea 0x11fc1418da28f97 0x28240658e789743 0x18625d8c85307ca) (w 0xf42b54bc38a62 0x266c1c54be59ca2 0x3036236865a9337 0x1a5400782371475))))))) (q (q (q (q (q (q (w 0x3bfa51dc6470fc6 0x1caa636c8450e32 0x8dc3e44c9186ce 0x197211bc6950d22) (w 0x11ac5a784e989d2 0x1de43d781128f93 0x1544126825d0a66 0x119456f8713182e)) (q (w 0x20864108494992f 0x28ea565c1231595 0xdc2454a3b8d36 0x1a743238b8e993b) (w 0x2ad62f78ab4971f 0x2e82443c8870dad 0x48c60d4ba180d6 0x329e09188029837))) (q (q (w 0xe2a654cd7d1575 0x36440304cb784fe 0x303612e8c0c99af 0x317c065827f1111) (w 0xfac2008a05134a 0x34165478b4c99b3 0x2bca690c49b1475 0x78c0ce4af386ea)) (q (w 0x1ae035803e833b 0x221a0f1c0ff19dd 0xfac4c6488789c2 0xdcc3954cef934e) (w 0xf740ce83e29a4f 0x116c7908010833b 0x312e625853b0a7a 0x3a2a6c8c3750e55)))) (q (q (q (w 0x9d41634da38692 0xb4607f82d09b4b 0x18aa6dbc11118fd 0x2fe0fe8445017e) (w 0x306e0c985f31835 0x28fe3668517147d 0x1d7270ac69f0cd9 0x38be3038e1b8dc2)) (q (w 0x317a71cc12b1689 0x2eac2b54e418492 0x27aa5d5c47b17de 0x13cc4ac44bb8976) (w 0x23ec0ba8e450ad6 0x9fc429853d031e 0x26a450488410196 0x100c20083eb12c2))) (q (q (w 0xf3a420c12d121e 0x1a9c338866908fe 0x138e27184e8879f 0x1dcc274c78f00c5) (w 0x1c841ae835f1ac6 0x18c09f8ef686bf 0x3a3a4accb070ce3 0x2dbc65d4d6395a2)) (q (w 0x11144028ad11977 0x17cc1044e57867e 0x14543154e5b8c0e 0x32bc3054e618baa) (w 0x39ae2f98e98995f 0x32ba738c5c91ac5 0x61a657c75b1d72 0x5b20c3c5310a66))))) (q (q (q (q (w 0x3a2445b4e7980a6 0x1fe63fc840e9cf7 0x284a73ec7710f19 0x9e44464e878dc2) (w 0x1ff441c4e8d84d2 0x3a661b383dc9d1f 0x200a010c02100fd 0x258c065811d025e)) (q (w 0x2bb4222407f9276 0x3a963038f3e95db 0x2262755c0cb1991 0x32c6734ebd825e) (w 0x39e60848e7899cf 0x2572742c0431d09 0x190a673c9a519ce 0x262c4a080cb0a02))) (q (q (w 0xd9c1c5807f0732 0xde01b84889d7f 0x3b164f483991309 0x6275ecebd12bd) (w 0x398c079808f0a86 0x1e622a1c18f1622 0x9b44014b1183ee 0x1432766c96304fe)) (q (w 0x3b34139826904f2 0x3b3e31c8d149d9b 0x3b4613f826d1111 0x137a770c23d08b9) (w 0xcec6e344df822e 0x53c0c480f29dd3 0x53e08e864281e7 0x2504280864318bd)))) (q (q (q (w 0x17b42fe80188c87 0x3c260428b949dff 0x63c77f8e63037e 0x16402e8c349e17) (w 0x3c2e0098f0a986b 0x6fa786ce891b4d 0x21fa787c18f1dfe 0x7140df808b031e)) (q (w 0x2df461a4f158196 0x195a5bec04102ca 0x28b261ac44f08aa 0x197406b863d08da) (w 0x28b61248ecd0cb2 0x3b32790c07f18bd 0xd9c03f8f211e16 0x257c08e8ebc80ff))) (q (q (w 0xf460f483d09d7b 0x3c2e731808f0031 0x9fc1c488851dfe 0x25044c580cb0c86) (w 0x3ca613f8c5e9e47 0x17b40df82151729 0x190c79183890326 0x262c46e83670196)) (q (w 0x3c6e1fd8f1a9e47 0x21b63ad8eb910d9 0x386a795c6e113b1 0x3c643ad4f318bf6) (w 0x3cce51a8f311e33 0x3cee00c80111f1d 0xa6a79ec2e10dcd 0x3ec00447d78fae)))))) (q (q (q (q (q (w 0x195c70f80550c7a 0x1562328c25095a 0x3652588c1e91621 0x387c32b80fb0212) (w 0xecc48b4f3f88ca 0x4145764f41877a 0x1b7c0084aed83e2 0x33b251cc6691472)) (q (w 0x7845fc4f478dbe 0x1d52155c3650556 0x1be27a5c5e10da6 0x271c4d28a0519ce) (w 0x348c0b54f4d8806 0x10fc1d886ba9a47 0x7dc1a184449ea3 0x356c6ac8c4e83ef))) (q (q (w 0x1c34270851c989f 0xcfc15d4d598e0e 0x3d56020804511a2 0x271a7abcd170ebd) (w 0x1c742ab4f618736 0x23f61b288fc8aaf 0x3272154c31d0551 0xda4764431d89ee)) (q (w 0x2ad62fb8ab4993b 0x137a35dc43f0d75 0x192441a44df824a 0x3b262f98b4c906b) (w 0x278a5c5c69f1715 0x16946e649e38342 0x52608f81489b9b 0x38525e5c36d1795)))) (q (q (q (w 0xdc40794e158c8e 0x333e27c8cce81e7 0x39fa049c2af0125 0x11546ca4e7f8196) (w 0x8fe1b7823e9b2b 0x221a010c0b50041 0x165402740b58a06 0x6c61b681b0809f)) (q (w 0x373a26ccd6f09b1 0x1041af4887814a 0x30638a80c086bf 0x373e27684ef0eb9) (w 0x824f1c43f13c5 0x1b2475340218082 0x3a0e3968e828083 0x2502753c1111df1))) (q (q (w 0x134c4434ef99e46 0x30629780c0910f 0x26f44e189271369 0x260c5a48934924f) (w 0x3c8e1d889aa9693 0x24fa7b3c2d70339 0x178479f4f698e2e 0x35e27b6c6c916ae)) (q (w 0x2d9a7b8c0110036 0x9cc62f40f181e2 0x3dce4d28ce716cf 0x28da7bac2450c99) (w 0x115622784550cb6 0x28de0e880df1d09 0xf5c09c80391455 0x1f644484139831e))))) (q (q (q (q (w 0x11c022867c9457 0x4d4090888c808f 0x246c37c89148cfb 0x150a7bbc3eb0802) (w 0x3b2c3af454398b6 0x3dee768838a9ef3 0x3dfe08f81311119 0x3e261b68e890411)) (q (w 0x4ac22d88350035 0x3e3629d8bf30ade 0x20927c7c03d08ad 0x11ec3558b851c72) (w 0x3c1c08f8456904b 0x3c1c7224e398ace 0x269e74089a69c8b 0x3e4608f81311135))) (q (q (w 0x7127cbc53d1ca1 0x38e42b44f998262 0x3e6e200898a9c73 0xae231fc63f0cf1) (w 0x36e40b44f9d852e 0x3d326dcc78b0fc2 0xd9474e4f4d8802 0xfac1fe8f4c9d3b)) (q (w 0x3e7e1b38b029e9b 0x1d027d0c5ef19d9 0x37c0b346a38d46 0x295c5e5815681bf) (w 0x19240a94fa38a7a 0x3eae55a875a9f53 0x22327d7c273078d 0x387a7d8c0130016)))) (q (q (q (w 0x36627d9c4cd06fe 0xfec4e44d998ba2 0x270c24c89bc9f6b 0x2454755891a9387) (w 0x100c20083eb1222 0x10fc49b88291eee 0x3aae065898a9053 0xda3cac7950cd1)) (q (w 0x10045de403789ee 0x3ed25deccef09ef 0xcf415e4cef8806 0x3c247874f7780b2) (w 0xd9c009811d1cc6 0x3c3e04583029e13 0x365432d8def0cad 0xad40b54def9b32))) (q (q (w 0x3ede6ca865a9f6b 0x3ee649f8f151311 0x2502766cecd1e41 0x1caa321c6430196) (w 0x15146528f21848a 0x3a245cf876507ba 0x28bc47a8b328a8b 0x28be142838a91eb)) (q (w 0xc843b64ca5825e 0x3d46014fbb87ba 0x4bc7944fbd827a 0x25845e88b9f10a6) (w 0x100c2088b291352 0x4bc65b4fbf8802 0x2c42fe8086996f 0x21e16c801b159a)))))))) (q (q (q (q (q (q (q (w 0xb663978aa71ba5 0x298a553c3eb1409 0x31426e9c5051ba6 0x2692628cfbf1652) (w 0x164c6fb4d559aaa 0x23d653188f49bef 0xbc27f82ed01a9 0x17f42918f150076)) (q (w 0x3a245668ced10fe 0x321c0658085173e 0x252449f836d177e 0x1d342018ce31262) (w 0x7341564f1591b2 0x374e2838dd2855b 0x1d346288b291dc5 0x1c7435e4c51887e))) (q (q (w 0x2c1c01385550e36 0x358430c86291996 0x1e7442e8d3302da 0x332c00180628d7b) (w 0x34cc35e8619059e 0x21743be879102da 0xe05087e50f3a 0x29c05682251e59)) (q (w 0x2a8a056cbf50116 0xada167c95f0bfa 0x647b846bd84ae 0x3b8e29885528fcb) (w 0x1bea3f2ccd30fc9 0x38bc3f243218642 0x23f41c280ac9e5b 0x58c0af8db8815b)))) (q (q (q (w 0x3efe75c87e482bf 0x1caa7e0ceb919d9 0x144440c4d2f9a5e 0x3f0e44b8ee89033) (w 0x34fa7e2cfaf0715 0xe5269fc6191aca 0x1a04343872b0afa 0xec01784b7096a)) (q (w 0x12647338d791ef6 0x18ac288876d0df6 0x14b468544b58bb2 0x399e3038cec8afb) (w 0x18aa7bdcaf91f81 0x3b945504fc18a36 0x4142ec8c2e9543 0x32b66568e589dcb))) (q (q (w 0x39665c486db1725 0x2ca46288add1585 0x32bc0c9831895bb 0x27aa18cc36717f2) (w 0x1b847374caf9652 0x1cec56a8e9a9f8f 0xc645638a089f93 0x2b0c2a3841115ba)) (q (w 0x3c5a18ccb2918a2 0x26a45048bd106da 0xfe41f2875b1d72 0x2b0c20883191396) (w 0xc665948caf18a2 0x3a1256ecf351549 0x22d43c58c0319ea 0x1446594c518e7a))))) (q (q (q (q (w 0x32ce29187e4995f 0x2602469c39911a5 0x17b43f24f358732 0x3f361cc897a9f97) (w 0x352a7e7cb9f1af1 0x3bfc7844d4b9bda 0x2044d54eff831e 0x1d0435683be9e13)) (q (w 0x3ae478c4fd18b52 0x202668988089e33 0x28fc2e48bc700a9 0x1560fd886f0a2e) (w 0x10dc3758acd19f9 0x33f62ff87670ec6 0x334a689c5f319d9 0x4c00580151c5a))) (q (q (w 0x3f4e54e875a9c5b 0x1db43478687096d 0x1a143e24687872a 0x19cc37d46859bee) (w 0x1f1621883c68d1f 0x339c66c8df7973e 0x1004201843f12ba 0xfa66cc3eb140a)) (q (w 0x3362673c06704ea 0x281420084031ee6 0x1fc4b14cd987d6 0x100c77c407f9276) (w 0x17247484f738802 0xfac7b98a049fab 0x33641d989669ee7 0x2fec3aa4fd782ba)))) (q (q (q (w 0x20145b78af517f7 0xcfc4f08dc30d92 0x27942eb82490502 0x3f5c4ef898b0c86) (w 0x100420183191ee6 0x33641ce83eb140a 0xe744f48f7382ba 0x26f27b9cf73157e)) (q (w 0xfc65680f51936 0x11e40348adf110e 0x3b4c4da88050a42 0xe9c4678ed919a2) (w 0x26fc676887f0bae 0x3c545cf8e89010a 0x10c44a48bbf190e 0x24fc0658ed706da))) (q (q (w 0xff44e388d9138a 0x33bc498831902ba 0x27a2769cf730d76 0x10c453c4ed7874e) (w 0x32b253cc54713d2 0x369c034852108f2 0x2efc6438e891846 0x242c4f4836d0862)) (q (w 0x1a0c34684b6995b 0x295c7c5852108f2 0x3c46d380691a56 0x3a241ef8c2303c2) (w 0x27a41b68431190e 0x257c76b8a79195a 0x3b4c55f890b1392 0x3dcc35d893119de)))))) (q (q (q (q (q (w 0x339a23cc54702ba 0x13bc27a89210352 0x22c05883510a1e 0x21fc16a8ced0316) (w 0x2e7c1ee8e8907be 0x1c3a25bc0cb11b2 0x383423c4683978e 0x271c1cc89e68d1b)) (q (w 0x38bc7c089e694f3 0xfe44d283fb12ba 0x11e453c83e5140a 0x29e41d98f7a94f3) (w 0xecc5744c2388f2 0xecc4d54cad940a 0x308c6568c811c1b 0x32045b94a7994f2))) (q (q (w 0x1d9c218894096e7 0xfec1f28a0516e6 0x12d253cc47914f2 0x2efc1b38907047e) (w 0x1a1c15544b58862 0x279c21884b5047e 0x18ac22f80510a22 0x2b4c434855902da)) (q (w 0x2014403880b15be 0x2bb42228a59027a 0x2ae42ec833f19a2 0x271c4d283671542) (w 0x4141fd83ff140a 0x1a344ae81f107d2 0x11e418c815d1306 0xd9c3f242ab94f2)))) (q (q (q (w 0x11e43ad85f31d72 0x1d6c2f98eb919da 0x202422244b588f2 0x7ec6bf8687867e) (w 0x28141f38ccf0f76 0x3ae453c8319096a 0x2e9c0d087590d7e 0x12d623c875b0be6)) (q (w 0x2814346cc81077d 0x57425a837907ca 0x368225aca79087e 0x1ec06a46858d0a) (w 0xbc4176852718be 0x9145dc82db05e6 0x170c32283e31c5a 0x15c434282230c16))) (q (q (w 0xd9c3ac875b1d72 0x21b203dc4310866 0xbb623c87670862 0x324432f86810d5d) (w 0x16c42e087410ec6 0x57403d82ed0c16 0x3ae453c8547087e 0x1d9c25a87590eb6)) (q (w 0x1f9203dc4790556 0xd9c3ad8eb90bd6 0x1564657816c85db 0x20144038adf15a6) (w 0xcfc38584450a22 0x1a2407a89e512ce 0xbc437d8c5f0d42 0xf8c375824505b6))))) (q (q (q (q (w 0x17042e187631922 0x1ec1768d0f0c16 0xd9c3b384330862 0x3ae453c83190a8e) (w 0x1d6435f875b0b92 0x1a3425a84790556 0x1ee53c843f02ba 0x24ec4ad8d0f0d0d)) (q (w 0xc6450283e91e32 0x11e43ac86bf14f2 0x143203dc07b096a 0x5448582458802) (w 0x18c2155c0130016 0xaac5668bb91966 0x1d9c2198efd06ce 0xbb41708ef885db))) (q (q (w 0xbb60d087670862 0x27a223cc4331ed5 0x2f9c2d944b58802 0x10cc5668bb908f2) (w 0x151c0ae85450556 0xaae1b3807b0e66 0xaac17083991df1 0x3f2a155c1a105da)) (q (w 0xaae1b382ab0bfa 0x3af2176c4331f75 0x1f143b34245848a 0x1ec399843f02ba) (w 0x3e6c4f442ab8556 0x6fa286c39908f3 0xb6a061c1c30186 0x63c5cf83e30866)))) (q (q (q (w 0xf1c7de823e8a4f 0x1ec399843f02ba 0x68408e812f048a 0x1ccc21f815d0f8a) (w 0x14345c381fb00f6 0x91611c8e48847f 0x360c1e384311292 0x10fc0ae850d047e)) (q (w 0x3afa11fc07b0e66 0xb840d082af04e6 0x10c458a8fce8a1b 0x10fc0ae850d078e) (w 0x32dc065807b0e66 0x8fe1558367047e 0x27244d584311e29 0x10c41e142ab847e))) (q (q (w 0x1ec399843f02ba 0x12dc1b683c28a1b 0x1ccc21f815d0a1a 0x12de11f807b1262) (w 0x12dc4678d7d1389 0x8fc15589bf03f6 0x53a11fc07b0632 0x1ccc258414f8342)) (q (w 0x10fc1bc807b0557 0x19ba11fcc81047e 0xfac4e644b19d8e 0x14366be8a02896f) (w 0x8fc2a2c4b713d1 0xfac18c850c8b63 0xe6428689688cbf 0xfac35d85b10632))))))) (q (q (w 0x24a286c07b047e 0x57428681e713e2 0xe644b481a10a8e 0x8fc03d86bb0b62) (w 0x7ec32f450d87d6 0x1a160e58e848cbf 0x350430a86c51061 0x20ec23587750f2e)) (q (w 0x8c42a8883f107a 0x37c415a805d0a9a 0x3abc18c81fb1afa 0x27f2343c32f0bae) (w 0xe644b4850d0cbe 0x1aec2d8807b07d6 0x50d847e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281422377),(1,93412322037213714660913464331847287108905265649199574540041461586437385355270),(4,1338767792904755849467804898082820),(8,14631403653),(12,14631403667),(13,14631403683),(14,89070240825456),(16,23576857594766550171230217),(27,116561655931021),(32,15532721526544901382180),(35,1612353544697692167),(39,9335065929422369661078),(42,151404298617301506852875408647644319893796153837883330636443492358),(45,3578997151557035933713),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(53,60755754297986471634763909),(55,62870636635070971071570060),(56,8154023897059201384501),(59,941344691298836612),(60,900803498022609028),(61,1148483881381928985),(63,68008977250850352933437468),(64,974901),(67,4564081959202345858818721358971014),(70,9334975827192111595653),(72,66498447125092136012382340),(73,66498742336049359281397801),(80,14942214005766452543494),(86,304924906006036075923489807026269403152530),(87,102816283893919),(88,95668115996806),(90,307042983687591156904517713964),(91,1585320401456734217),(92,1657386792527208457),(95,106397278479194287239577617),(96,32702359267595289713600295000233718136685224574980),(97,990878240020267153),(101,102815948365981),(105,1135023667215499317),(111,10330320811310509621267),(112,126035018231859363464044579),(120,117661972979867),(121,7748456757111532191891),(128,10330361346456203501573),(156,288591186260611489379531695316354353766545),(157,8707908163811694452905),(162,1252047977422446610),(163,3570132465858263811203232050970677),(164,7859155249146438557843),(167,819754648856666261),(169,7859128224800230776966),(170,819742003801809042),(171,963857191877664914),(172,963870386419859607),(173,963870386419851410),(175,8782753830911025242528471134183447),(187,1044962120432017571),(192,544750141319921844904694808710),(193,1333126515751460900),(194,1062975419295498403),(195,10404346509172259651611),(206,8043622687135627444370),(209,995412627718119476),(211,1585320401456832533),(215,77077544414125838975705254),(216,69822365989273455750676614),(217,126035018231857714397929491),(219,37783396411918896077242388),(228,815240603533221972),(229,1585320401322631191),(231,954868682508107835),(234,10330460425648139870216),(239,88521357598816),(240,117658147291287),(241,1531274456545533971),(247,10330361344806667583505),(251,11806425149670294757393),(255,8707894651363544965293),(259,869290396399902854),(260,119860458881048),(268,71333486338787744800850060),(273,1008911880453062808),(275,729669461565677652),(277,1333091880732483592),(279,864774699727937560),(280,3925393994790513550715408113581772389744844816),(281,106115020029976),(282,124825317342716425280978979),(283,70126220951332925597876389),(287,77078319001705207187382297),(288,70126147164367078200500387),(290,1148522370128240805),(297,9297888682611179692156),(298,10920688689159931633669),(300,119988322805682997972582406),(306,32519615815149817487233661240018547543614477615108),(323,9335169524311380041848),(324,1026919682631073957),(328,106115422937242),(333,1324083581899038754),(334,1324114368627269666),(340,100067035119783),(341,864791196093849625),(342,1261042532360593428),(357,125357279060068),(359,9298154421375527026716),(360,1531270607113986067),(364,544987237797503046),(369,8117526774615044055188),(374,140200283357359),(378,1603340297994346537),(379,66800973817955370804969525),(395,37554585544326720830197337870600110220),(396,5704785983),(397,139103053308061),(398,125357748953229),(400,16040902827),(401,1031445275377049801),(402,140200484659367),(404,4464621029227231617069),(411,10920675176161690656776),(418,1582186420220897410657437207363590),(419,65893984251321865720864930),(422,869292046204256390),(426,1148518520494489624),(431,462800802240091335288811390850228853743620),(486,886463599936526395144426553382),(487,75264340165648283627307142),(488,119686534126683053747281926),(493,105015240040582),(523,1603340848153272388),(524,23576378033472625478598662),(527,309076906121601301258089025502526181272444323773005830),(529,212945635287622766310694371332),(530,8707732492637753811089),(542,981896881100972090),(547,16711630906),(552,9335047916675744858136),(553,3136320309993406652420),(554,195728371114020),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(563,12544200348022356475909),(567,11953868503918762827780),(568,11953940561512800755716),(569,11953940565911115702276),(572,138550680322113),(580,954875284611965060),(581,1026932878649892996),(582,107599010140682712871411717),(585,179226167279687),(586,179227241021511),(587,15436677319),(589,14362935495),(590,89070240825423),(591,1135012669414613016),(596,98964436025403),(600,69219342083151319486726307),(602,138550679445549),(603,102266796220481),(605,17047224473),(612,124259512262803),(614,36574359961388218787110948),(615,61146779985817524696903957444972232710),(616,923326993851793540),(618,869299743993495686),(619,986377388634980484),(620,973127260261581627911116963872),(621,10920693193859070722056),(623,729669461565677620),(625,1603336998922854436),(628,14462571634952765513732),(635,138550947881005),(638,1031448573240443021),(640,99516809453715),(645,114912656949392),(646,77078318866579626180223001),(647,8707655931444424056965),(654,12396644407632368042000),(655,12396716465226405969936),(659,77075920884451479804682387),(660,1076457628526428294),(661,574471886044213639015920894084),(673,37222704510648721182580007225554796691),(674,138550948839489),(677,13577312604388931788841),(678,13134536690778379681813),(683,12544231877068844466196),(685,8560320693827207323812),(700,15237506057473788264470),(702,12544736282975888711705),(728,77078318979187209050529817),(735,126035018123768025208995866),(743,12986944727088997072925),(750,12987016787980898795549),(754,10920927381589449711621),(755,16980287670),(774,13577952160616398061616),(775,1040450275608436886),(776,13577312604388260913200),(777,2150175607069896720337866078683142),(780,1576312102422495262),(799,13208400242012389695558),(801,6899902038216967225372),(802,124259512541362),(806,126459139874978),(817,1031439776610664613),(821,8707903660212067082409),(824,98012288615576076472239108973829457756164),(826,837768498012233768),(827,9408663719890926346264),(830,7859128216003466666008),(833,13577943169909817737264),(834,7139648368661476395425973189885968),(835,9829273175357282677299385773543956680586551760828418987036488715139596292),(839,16040444007),(849,136904701575337),(859,109413689352324),(861,138550948823105),(862,10920927381589718278182),(867,1040449724912951449),(889,1648379043718709294),(890,1648378493627318318),(892,1031427131153162388),(893,16040902830),(894,9334975827192111595665),(905,15385039471619370197028),(907,105565599793205),(913,302093036513265115335368261654),(948,106115154411564),(951,14351864145614343290884),(952,14352044320389790793794),(953,14499438098204019703812),(954,14647012050793696116740),(955,1764762774112797123438590556241924),(956,14794586003383372529668),(957,14794766178158820032578),(958,14610172612439680614406),(959,15089733908562725355524),(960,130854770163776),(961,4464566976133883789332),(962,13023932792477858709526),(963,3088681),(964,3514709),(965,3547417),(968,3252489),(969,3350793),(970,71335183677961896250147016),(971,14351918195407746891782),(972,14462598659850004201478),(973,107606942218116410311876676),(974,14794640053176776130566),(975,138551351525429),(976,15089787958356128956422),(977,128451984121095870547787811),(978,107606942218116410311876681),(979,15385134061506068627506),(981,3219733),(982,3252501),(984,3350805),(986,3252503),(988,30528955996465789566951449),(989,123159933714528),(990,124259243802771),(991,2302073),(992,6862999532423120715841),(993,3219739),(995,386269332112014665571836854288),(996,107598862512679231085453348),(997,3088713),(998,3481969),(999,3514697),(1001,32071134673644622428321234520367431733),(1003,1787954343518199842),(1004,3350823),(1006,279803768797938281252567457817),(1007,8707786535833684967581),(1008,3547433),(1009,70126220951332925597876386),(1010,14631403698),(1011,3547437),(1012,869292046472691846),(1013,15385039467768126275589),(1015,4464526443736230821908),(1018,3547445),(1019,3383611),(1020,14610379787920023584796),(1022,3350845),(1023,121506639339669),(1024,13134644785966536302633),(1025,756693807639068712),(1030,4464643526332030255136),(1031,3187015),(1033,3219781),(1034,3252549),(1036,1914144748181749808),(1038,3252551),(1039,3285319),(1040,252561531298705554139634515972),(1042,567041827846181647724343140486),(1043,3449161),(1044,1135033010379825176),(1045,3187055),(1047,140203705983159),(1048,14499618272979467206722),(1049,14610298737421724516418),(1050,1031441426414936227),(1051,1139532214645792832),(1052,15053020595190753755202),(1056,9371905355681153130561),(1057,102266662387777),(1059,544971293200875552),(1060,8560320698771720806533),(1061,3383639),(1062,12138489076939800231958),(1063,3219821),(1064,3285357),(1065,139648849559684),(1066,1010261835289819438783794733076),(1067,1026909785281298532),(1071,729668911339962396),(1073,37782510914157414717849620),(1076,3514721),(1077,138551351500853),(1078,16980385974),(1079,12987016787981905764384),(1080,3449189),(1081,1715930838434857028),(1084,292188005484523999757662289990),(1086,954852191243370580),(1087,810737003167514676),(1089,864780198695960640),(1090,100066430959748),(1091,34564086254850300066267488124841107589),(1092,1116981777828708472),(1094,729666712316706840),(1100,1134996176338190460),(1101,1008895386771816544),(1104,15237560108916392214578),(1105,117108458356764),(1106,65893984305373307922112576),(1107,66498779121444518171295876),(1110,111230584099769534061813808),(1111,66498779234051551420006532),(1115,119860996178004),(1116,65894279507321682803384404),(1117,563017031751663708),(1118,8080516166485946712196),(1120,102770058275970783453151252),(1122,309521886043776930732528926745),(1123,8154447271713762754692),(1127,1135006073418686504),(1129,100617461751848),(1136,9777152703221035737092),(1139,12751929368),(1140,990909029164671124),(1142,68916889258320926755881160),(1143,102265051390005),(1145,34156213048133198765490208),(1146,529870376669163829950157144080),(1147,1026913082406707240),(1149,7859155233203050152083),(1150,12148170884),(1151,106115020062748),(1152,124826092412244734289264675),(1154,58337570675921678262050950),(1168,62870636635070970534658181),(1171,534845411969048621400455708724),(1176,138550546104385),(1188,140200283398314),(1191,119860458913820),(1193,64079451742694310860136532),(1196,869827075031431587910174327554077882369228804),(1207,1067470223769706644),(1210,119860459012136),(1215,12544222867120810532893),(1224,8117526774615312072845),(1225,139654888693789),(1227,119860459044908),(1229,69218087537911223741988928),(1232,774704902177202220),(1235,9297974255401676275756),(1241,14647012061241271173124),(1244,819743653069250706),(1249,7416487432919978786868),(1257,986394433817075869),(1260,14631403702),(1262,129665264115498192266797076),(1265,102266661511197),(1275,1139532214243139642),(1277,463042169349179571497212215443),(1280,1540295950055694343),(1282,12483231802),(1286,986391134744920196),(1289,119860459208768),(1299,9298118388183951843461),(1301,3006759),(1302,3969779037689236455134318191088179580894429200),(1303,1031423832416747653),(1304,10920927381589718278152),(1306,102266125385793),(1307,3173191286739557343248),(1308,574473397570499607670585401508),(1309,616563963479765780579032154280),(1311,111225344823623436009480237),(1312,3763523139640452431888),(1314,3023145),(1316,279807093454622676578401026073),(1322,981896882174345348),(1323,8486358060652213633174),(1328,29319587441482592480895001),(1330,12953542768),(1333,138551350435869),(1334,3726625146244608368665),(1336,14631403632),(1338,136354073247864),(1342,37783433354953238615048212),(1350,119861130395734),(1351,139103053258885),(1352,6899798442230055862412),(1354,126455314186407),(1358,9335061429123290472544),(1360,139104864895072),(1363,102262970974273),(1368,783714856385847430),(1369,139654956843061),(1370,139103053717600),(1378,102262970974261),(1379,139654955802683),(1380,3088737),(1381,7084279393766033498176),(1382,1013405584475791494),(1383,8264871014483444801632),(1384,3416373),(1386,3088741),(1387,139104060448981),(1388,2150158270771006118228631549427716),(1389,138555176788092),(1390,139654957080672),(1391,3416405),(1392,13577312604387119833129),(1393,3547457),(1394,120410953269398),(1395,64684541936387269961408664),(1396,98966516015163),(1397,1134992876326314037),(1399,3088705),(1400,3383655),(1401,124259512311955),(1402,3416445),(1403,8707700969090300878988),(1404,16980336797),(1405,1139532212229275676),(1406,139654688317504),(1407,8707655931444088512657),(1408,1711489362825265260),(1409,959366238378950813),(1410,855786745484271773),(1411,193140408490553001469529890820),(1412,1121523316177952921),(1413,990910679572750483),(1414,64382716224268346938425477),(1415,17114341559),(1416,118477608307068424572575750),(1417,118761685950662),(1418,104465887019143),(1419,2072685),(1420,124259512524978),(1421,139104060350621),(1422,269896318663066720822047588356),(1423,100065961246871),(1424,1071983720276500646),(1425,3449209),(1426,12986944728738130567197),(1427,37783433354953239219109968),(1428,2089023),(1429,16980287645),(1430,8302007727800892956829),(1431,125908175700131),(1432,138554371711148),(1433,2150158270771006118235229424582662),(1434,11544125607),(1435,1148524020670529670),(1436,115460667646115),(1437,136904701681880),(1438,99516070953000),(1439,99516070494248),(1440,837758600931737658),(1441,7859114700806403817619),(1442,567045152502920110435027959940),(1443,954858789118541908),(1444,1116958681775538200),(1445,92919001186356),(1446,139103590645933),(1447,544986138285875268),(1448,16980418733),(1449,27918278774),(1450,563016481123360860),(1451,309521886228262389718572482633),(1452,4464643537328488874004),(1453,7859128224799693914259),(1454,12544222866020157857812),(1455,16979435613),(1456,1531271707766587412),(1457,68010047216041584393093256),(1458,4464621025928092917792),(1459,842272647731814548),(1460,990912329042010260),(1461,17114341563),(1462,36574359911839825651802132),(1463,3416421),(1464,2292174757820739162940200003551238),(1466,84628386424220445135052825),(1467,12752158772),(1468,574469467638996418572978274436),(1469,544994935452770340),(1470,462799971472631115473171297037757012189193),(1471,4464643547225368592420),(1472,8523364151435908800665),(1473,1697886199932551188),(1474,8560320698775009566884),(1476,16980222149),(1477,1040457421158719657),(1478,1139532216055365696),(1479,9335092958718527447213),(1480,99517413482644),(1481,1062977070912282820),(1482,6899884012822066233478),(1483,12618523270816203464774),(1484,837765198806908986),(1485,671102871106412629),(1486,69218973125754597615673497),(1487,104466155282579),(1488,8449514104402369257605),(1489,25233924183),(1490,106115422715932),(1491,16980385949),(1492,2072669),(1493,571997517122971441599870042246),(1494,99136086609449551411879961),(1495,139654957080789),(1496,9371653134859157119029),(1497,17614096554156082120614530692296097798),(1498,1531270608053346333),(1499,37783433413511580186583125),(1500,1148522920890466438),(1501,111225344864155832655814697),(1502,138550948757569),(1503,102816619552941),(1504,1657456070417588304),(1505,12913148740845991256094),(1506,1040449725517078678),(1507,16980344941),(1508,8707908163813708046537),(1509,102816619421853),(1510,30830486299435568262791184),(1511,792728653582663789),(1512,104466155413667),(1513,93091752708836572814188564),(1514,725165861937872960),(1515,17047724245),(1516,12618104422856248696854),(1517,13577312604388260847633),(1518,8781695141208057897161),(1519,13134568225872584024105),(1520,8449581680390569140357),(1521,990912329042010308),(1522,68916741670855888258506900),(1524,8560320698775009304709),(1525,124259244089522),(1526,66498742336053757865033852),(1527,1040457422299799716),(1528,1139531116543770772),(1529,125908712857797),(1530,56221544649715656646959237),(1531,1040457422434017446),(1532,104466155479194),(1533,114861087508179586625798180),(1534,8560320698774203957381),(1535,3514649),(1536,4464440851152175808532),(1537,544953148775776276),(1538,564532698138107373520033136656),(1539,12544168821175362166809),(1540,8707903660214080315556),(1541,544759510605645776477924524178),(1542,13134536697925339521029),(1543,10330505466592283009044),(1544,136904567357641),(1545,841868446055898504834054791188),(1546,995412629328732307),(1547,12544240884268099248148),(1548,12544240881519320178708),(1549,76472638606797828695203973),(1550,103367511472574634396368969),(1551,102762421346442267177754649),(1552,84628386424216047893815318),(1554,13134568224771998818340),(1555,71333006696414731956347029),(1556,22064667280065436634521622),(1557,4645231397704560354186831107629076),(1558,1031423832416952468),(1559,544986138285875220),(1560,1135043460841013357),(1561,9334975835989278490781),(1562,195720318328899),(1563,2271830445472209030955562512285702),(1564,136904701575369),(1565,13208400242012121243718),(1566,12101573072442572177416),(1567,1531291499445788692),(1568,12544348973407935283220),(1569,13208400242012121243686),(1570,140203706032315),(1571,10330559516384881221640),(1572,139652272201852),(1573,65289853522527713026613382),(1574,139654889734197),(1575,3791507817615355368676016846771254045834379280),(1576,164712784223663466885564147153891708010514),(1577,8301994210404001357972),(1578,3506297),(1579,139102919499930),(1580,990910129817329812),(1581,121510330343571),(1582,10920927384338698674184),(1583,102816485245076),(1584,139650057347101),(1585,139654888595485),(1586,139648446734389),(1587,139650862653469),(1588,614085967448973804700899147924),(1589,8523427203480563409065),(1590,1535795100147032132),(1591,2393574425531799634104970014957638),(1592,127007687327907),(1593,3088753),(1594,8117346601489669456017),(1595,12618104424505784590406),(1596,1040434329870999715),(1597,64987511328610068534067346),(1598,4464566976134219333652),(1599,11363649242107861958661),(1600,17114292407),(1601,864759855247261741),(1602,61963942288379895728021637),(1603,6899906537417474179206),(1604,12618104419007823659030),(1605,3407993),(1606,13577952118282985660464),(1607,1531291499445788740),(1608,124258908332213),(1609,124258908168355),(1610,864793391425650741),(1611,567607771393764297027767861804639975571462),(1612,4787133991249287026654715388723333),(1613,1531274456680013844),(1614,959366238043398301),(1615,1657456062095818800),(1616,9335083949869669654692),(1617,1121501872815267965),(1618,1031423832416821381),(1619,50780861876043571369492520),(1620,76166901973223211176108064),(1621,117659958976631),(1624,4464526443736230821913),(1626,121510330073116),(1627,815249400700051589),(1628,1711498158918287452),(1629,126041880375618785197195284),(1630,139104060350560),(1631,8264956585624875040796),(1632,1135009369000779805),(1633,1135009371148746817),(1634,102266796220469),(1635,1062976521022021796),(1636,815240603533221912),(1637,12987016787982039982112),(1638,74960522079073560826323096),(1641,14631403655),(1642,9298172444575498739836),(1643,6004246896784072951436411433779209),(1644,77078171400728273652482113),(1645,2150185509078721673959301611405318),(1646,9297974263098257735804),(1647,16980484301),(1648,136904701567177),(1649,102266662002753),(1650,1139530564975902900),(1651,59243748495756043683463301),(1652,2695465),(1653,136902151077932),(1654,119860459110452),(1655,138550545227805),(1656,99136086636484344456749124),(1657,10920801280799883427865),(1658,10330613552982870097937),(1659,13208400238163696074790),(1660,8412399906884638056472),(1661,1477290084553793604),(1662,61149660447020730037504443106064171056),(1663,1914161240856166448),(1664,123314344747336099095494722),(1665,125358956970084),(1666,1139536611417235589),(1667,8560320698774204096645),(1668,1121526065091354788),(1669,12544222866021097381913),(1670,279807093454676733519435530269),(1671,1008892082800304153),(1672,2089071),(1673,9335047908976948912180),(1674,13134568224772871004201),(1675,9335119980317432512564),(1676,2271892346101135253292025345753104),(1677,89463204114834492072730649),(1678,138550948839547),(1679,102262098108469),(1680,616563963479774794375490879656),(1681,693303852728554641983300378632),(1682,7859258841836089974932),(1683,124258908332195),(1684,954865387664212033),(1685,1148520721598955670),(1686,105564995911839),(1687,13135027634266732011556),(1688,1062976521022054601),(1689,1531277205727518740),(1690,1603343596932341796),(1691,7822230220408129495172),(1692,136352395354232),(1693,990910679572963476),(1694,1139528917520195737),(1695,2158015653693237681309153966724878229000589587866806550544),(1696,1603340847750127651),(1697,119687825596956837415600194),(1698,116561186037844),(1699,7971868421698958719153862389284900),(1700,202317723697231),(1701,65305221562288814459220574658443231238),(1702,2150173129678439523142843855552528),(1703,1040457421292904614),(1704,1144035258342580277),(1705,94905178111042243969409047),(1706,9150652539580336504876),(1707,6572233602312347882243692461105177),(1708,911225422852347120575190532112),(1709,10330604558978157584404),(1710,11806208975237504245777),(1711,119860459159610),(1712,186922681524244),(1713,15384998935372285378580),(1714,1531270608053706772),(1715,12987016787982040080461),(1716,14020088513050473889869),(1717,1657421977235603564),(1718,186923151433795),(1719,193520556695584),(1720,89464679944441726964629529),(1721,10330613546385800347668),(1722,11585037197538547228698),(1723,193520556802127),(1724,801729803912790148),(1725,3448953),(1726,4464621008333893345312),(1727,1139541012483276844),(1728,202317723459632),(1729,74960485181075215837495444),(1730,153933775577095),(1731,10920801276951391404057),(1732,113944837495814414101848084),(1733,7859150744447635071034),(1734,153826074712310752356334116195437035700228),(1735,869296994006310957),(1736,124258908332179),(1737,71334666952927559860641949),(1738,250093812170447533423001124868),(1739,16980410540),(1740,1531292598890307652),(1741,864785694038827049),(1742,15975209156996300570649),(1743,13171304057792448725017),(1744,2089190),(1745,6899870508621260685452),(1746,70124191570778093303955589),(1747,138553096503420),(1748,3726625148993387438105),(1749,33253131950722045235812230309988944503817061564451),(1750,777463221004173498805844828186),(1751,1022575349041144902542183407666),(1752,138551418593404),(1753,4464494889400304607251),(1754,12953493616),(1755,11363649259700249575429),(1756,8782753830911025242528470597271560),(1757,8707894651363544899717),(1758,136904768757973),(1759,84628386370166254490329113),(1760,102258474131485),(1761,11806353092076257017881),(1762,136904701550793),(1763,13577312605488040771629),(1764,13577312605487772540976),(1765,11990680904179520684036),(1766,959382182840967301),(1767,16980254925),(1768,990910679707459780),(1769,1540348728224424015),(1770,76473118411316372855619747),(1771,1040435979809480854),(1772,8449446546009173213228),(1773,13577312601638340780073),(1774,12101528030949210136584),(1775,129665264115498200118591513),(1776,102763306790158905553362969),(1777,8523427179288354660498),(1778,10920927384338698674214),(1779,1711436585126092892),(1780,114861087508179586625798212),(1781,107599010140683813456879657),(1782,118780098020886115820675078),(1783,32522202727454306824080022823246494179316704788484),(1784,106390084249006641368277017),(1785,1603406269162233924),(1786,99517815881786),(1787,631424380520752037011685310611),(1788,8707894651364685750405),(1789,136904567357609),(1790,990912328638914717),(1791,11953940565911115702281),(1792,869296994005762100),(1793,207996898847158477818741964804),(1794,869290396399935622),(1795,13134568224770857803817),(1796,982954919004746136508650536964),(1797,13208400238163494576175),(1798,136901412855860),(1799,25234456634),(1800,139104864895004),(1801,4464643549974147907620),(1802,1040457421158686884),(1803,4464643516984772050980),(1804,1585320400517308437),(1805,139102986543277),(1806,544994935318143012),(1807,107606942218116409841975316),(1808,11363649242107258019859),(1809,114860497212369227316109332),(1810,4464526444837890072605),(1811,981896881436541108),(1812,484603965497956821950978144110462424612892),(1813,13909984504411643781168),(1815,139101979648157),(1816,9335169524312118607992),(1817,1062977070777917636),(1818,954846687443263509),(1819,1026919682362613907),(1820,66498890031626627358892166),(1821,84628386370172851560062996),(1822,7084364974254185283648),(1823,684615870152744984),(1824,102816485113893),(1825,106115154280476),(1826,66498890031626628634001542),(1827,5940396589418304733257),(1829,58035117792526344540799040),(1830,1144013822497169554),(1831,864776898751234107),(1832,68916741670855888258367620),(1833,68916741670855888258441364),(1834,5903665253400882323589),(1835,18777536190782666353022592745950412820),(1836,1139538264577581261),(1837,1139532212296941592),(1838,139103053717532),(1839,954875284611965077),(1840,12987016787981436035104),(1841,8117409651884117090444),(1842,12986944727637813633041),(1843,9335047916673530306612),(1844,1040457421293019305),(1845,9335038892430503157900),(1846,114912388489360),(1847,17047437516),(1848,15385579899724216172564),(1849,1135028616427438108),(1850,8449581680390569533588),(1851,8117553783565471350924),(1852,10330559509787811454981),(1853,64080595566944165240741972),(1854,9777251790109821993026),(1855,76774906955189633609343124),(1856,9297974259800998035580),(1857,4464598511229094699049),(1858,25994783020972103023345680),(1859,9335119974268373672000),(1860,986392784549593245),(1861,6899875013320668119180),(1862,6678482553739794333720),(1863,11695713173775615361090),(1864,15385147566806989971476),(1865,10330613552982870114321),(1866,1135028610454421532),(1867,1031423832416870548),(1868,104466155479210),(1869,107606942218116409842016276),(1870,8449568153097066619037),(1871,8449599694786998206597),(1872,1891573973285437488),(1873,869297544165146778),(1874,139103590523037),(1875,973123632967559884220785664006),(1876,4464440855001540362265),(1877,842273196816441388),(1878,4612231013362102345748),(1879,1531274456545304595),(1880,15385039467768126316549),(1881,12544200348022960726041),(1882,93091752708836572814147604),(1883,139103053717686),(1884,2072781),(1885,136903761911961),(1888,13134644792563807584292),(1889,8449599696438547783828),(1890,138550612820008),(1891,1067479020399337635),(1892,1139536614504374429),(1893,1139541012483776675),(1894,56523960545023601475387420),(1895,13134568225872583958569),(1896,9150400307211321622648),(1898,1008898681950707761),(1900,810740296265924657),(1901,8302025711408915816588),(1902,1008905280966885441),(1903,139650930303163),(1904,1022407834921386116),(1905,1531274456948449300),(1906,4464548962836026728473),(1907,1148522920890761268),(1908,13577312605488040910893),(1909,138551351492661),(1910,207998410152006948694886785030),(1911,13134617770966043172905),(1912,14462679743887837822992),(1913,2924665),(1914,864791196094234745),(1915,9777071615334374490116),(1917,69219342056131922356371597),(1919,8301877105817029943443),(1920,138555176689788),(1921,1139547059999383672),(1922,127007687401635),(1923,990910679573217413),(1924,12215287927),(1925,66498963701488990584733843),(1926,76169853763090456987803772),(1927,8707642418995938959493),(1928,139654889570357),(1929,139654957080733),(1931,8154379719369760850082),(1933,139103320940597),(1934,138551351279669),(1935,1044961021390069893),(1936,115460667695267),(1937,100066900779060),(1938,1135012670756880437),(1939,138551351410741),(1940,842272647731642501),(1941,1139541012483850413),(1942,1139530564438958237),(1943,17047724189),(1944,139103322087597),(1945,9335065913478242377756),(1946,100617461563432),(1947,8264983616569360810080),(1948,732894659137920337414279471129),(1949,119860459274312),(1950,130307430383661),(1951,3969995447304090084824900767981379097775513606),(1952,136900539482136),(1953,1661854653530554376),(1954,1031440871222575148),(1955,8744788135111843749940),(1956,972894623742074901),(1957,14020088513049668526157),(1958,1117018610058854465),(1959,1035945574925262912),(1960,1135009372021399617),(1961,7896062250293172306071),(1962,1333157856262234119),(1963,9335083946572611223604),(1964,139102449279060),(1965,139102448680988),(1966,1144053408404865052),(1967,9335047913369357680668),(1968,1116993323170463796),(1969,623990696393527666154492207129),(1970,140202766508128),(1971,65893357053016709761564818),(1972,864793395117391900),(1974,266421884743334269874449421134515372553545868600614918),(1975,1148554807063535741),(1976,981896880899375238),(1978,126459139874987),(1979,10920765248154238132241),(1980,1139531666634940579),(1982,1116998271979683893),(1983,7859042644861767557144),(1985,8560320691627646886052),(1986,968391031967523014),(1987,837761894030155816),(1988,61662227405367843709190168),(1989,124258908332215),(1990,4645216558143371616924891262107782),(1991,887299847174111366),(1992,8265100700813488201824),(1993,8117540287063193190533),(1994,864759855247564864),(1995,68916741670850387210559620),(1996,8117526747124300087429),(1998,10920936384940078293000),(1999,959369537115160733),(2000,9335047913926362038324),(2001,38219645841897747386616868247365197976),(2002,139102516117532),(2003,117655865319536),(2004,69219378954113222767190150),(2005,16980287584),(2006,139104865656952),(2007,74960485185585962894532760),(2008,89070643503128),(2009,59157542131311154715855844551925727285),(2010,84626615338611193600483350),(2011,59152694558651509091994531376534700036),(2012,544750141209182828712700510236),(2015,16980328626),(2016,12987016787981905428497),(2017,15495773989153834278957),(2018,614076294640320210781328310420),(2019,1144053409479606445),(2020,841835801074019975150191583252),(2022,1008906933992423464),(2024,75263934211172925856710808),(2025,1139533864718540896),(2026,15385579921718140117012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fc35d83990b61 0x42fe8cd48cbf 0x261455d8d7d03ce 0xc642a3815d0cbe) (w 0x197e11f850d00f6 0x14cc42e883b1a7d 0x21a4628879d0f2e 0x22d43c58c0f1166)) (q (w 0x1cf44558adf1a66 0x1dd46ba84d88d13 0x18a428f883f107a 0x36cc0e58d5b0baa) (w 0x1fdc6be8a370d12 0x357445988691152 0x2b8c222832f1cf2 0x22d43c58c0f0632))) (q (q (w 0x13660fd8c030e7a 0x204442a80e108e1 0x1ddc6b287970f42 0x14bc3978b610286) (w 0x2b7c6078c0309b2 0x1e2c73c8d5d1156 0x22d45718445065e 0x3860fd83190e7a)) (q (w 0x350431e8dab0469 0x1e64440877306c2 0x153c7db44718f2e 0x1e8a26cc5d50b96) (w 0x2d43ba82cd06c2 0x365428f8659107e 0x18ac2a8861509ba 0x153423884d90c4e)))) (q (q (q (w 0x3ec15a82b300ba 0xe646548984816b 0xc6432f8aa303f6 0x143435d85b100f6) (w 0x100c4a0423f847e 0x1b3c6ab85588567 0x204c38787530d92 0x7a419f8b1116fa)) (q (w 0x1c1c35f8cc6859b 0xa0441786eb0df6 0x17842e88d4c88e3 0x1b24748854b0e1e) (w 0x252c166847112ae 0x23344a38db91802 0x22ac56f87e1129a 0x2b8c6ae88b10f9a))) (q (q (w 0x256c6be833f02be 0x24f41cc893b0632 0x22d41b384310802 0x57e03d84030e7a) (w 0x1b243cc83110e0d 0xaec11589571bda 0x57c07a81650df2 0x256c6be833f03d2)) (q (w 0x253446689470c36 0x2efc45887cd0fc2 0x24f41cc893b1aba 0x1cf445a8ae30802) (w 0x57e18c807b0806 0x57c6878d7d12b5 0x24fc15983991276 0x27a403d83190806))))) (q (q (q (q (w 0x320411f843f1e3a 0x100c1f5894282bf 0x8fc0af8cc302cb 0x211c19d898a82bf) (w 0x279403d81e98632 0x8fe7d78c5e8457 0x57411580cb029e 0x53e03d8733087e)) (q (w 0x351c60c802500c5 0x1e5c3cc80030f1a 0xf0a001cd331b0a 0x1ccc21f815d029e) (w 0x2e9c0af414f80f6 0x53e0a781fb13be 0x8ae4ef886d02bd 0x2b7c4348eaf0d09))) (q (q (w 0x300c61788ab1166 0x275c4a085d90e7a 0x3d419983430456 0x53c4f281e9047e) (w 0x57421f807b0e66 0x7a603d8319108e 0x8ae1ff83f9127d 0x8ae11589a11311)) (q (w 0x26aa11fc3fb12b5 0x53c0f4894107f6 0x7a40f8894083d3 0xe6449d414f829e) (w 0x53e640814e83d3 0xace3ae860714e1 0xb3650183e71345 0xcec2228aef1c1d)))) (q (q (q (w 0xc644c5847187ce 0x387c23689588a1b 0x1d7c35f89e11d36 0x27646b08ec90be6) (w 0x59c0b688850452 0x32dc7e280f5023a 0x35f4399843f02ba 0x22ac5b78adf1c5e)) (q (w 0xccc3c58d8503ee 0xc6445a8ae3088a 0x1cf445988691ade 0x2b44b345b18a1a) (w 0xcac4ef85b106d6 0x1cf445a8ae3088a 0x5744f28d7d0a1a 0x53c03d8319087e))) (q (q (w 0x277a056c15f174e 0x57c5d380ad03f6 0x143668f89c4815b 0x27122d8c14f1405) (w 0x26fa2d8c5b107ca 0x26aa32fc9fd07ca 0x53c05689cd07ca 0x75c26e8c36815b)) (q (w 0x189c315855102d6 0x13642a68713016a 0x35741248aa9065e 0x21a46c18c2d088a) (w 0x2b8c3c58adf16de 0x22c407a80fb0212 0x22a445a88ab1166 0xf9c157873d01c2)))))) (q (q (q (q (q (w 0x29bc4818f35059a 0x57454f8a03147a 0x1ec3998319087e 0x2b41b2814f0e9a) (w 0x25a205ac15f174e 0xe644b140e18732 0x215411683d2859b 0x74409f87731a8e)) (q (w 0x18c583878f0f26 0x15435f8e1f004e 0x3b242f9897d0ebe 0x59c0b68d330fca) (w 0x25b44b98e2f0632 0x18546ca41d191a2 0x18ac3818a2d0cb2 0x9244be84d90c4e))) (q (q (w 0x3ec0848d83185a 0x23444b9815d01ea 0x352c274454d9cc2 0x15544be802708ca) (w 0x1c841b183611d92 0x15340b681d10fca 0x1f3422281f70666 0x2b7c5b787cf10d2)) (q (w 0x22c43fb8ae30f16 0x22a445a88ab1166 0x38bc4b688d10e7a 0x3f3407082cd0732) (w 0x10fc05a8d7d08e2 0x53c03d87330632 0x2e9c056836506f2 0x181c54e40b582be)))) (q (q (q (w 0x79c0fd8fcd0002 0x151c0ae8ba7016a 0x2b40a7815f0e9a 0x19c205ac5b10003) (w 0xc01281d184a2 0x1afc4ff8f3f1d6a 0xb844fb875f169a 0x27d44f788df1afa)) (q (w 0x2dbc3fa88a91806 0x34cc3c58c4703ee 0x398408588ab15be 0x111419988b310d2) (w 0xc6470788b515c6 0x9642189ad13fa 0xb367648e671699 0x21541b0822d1aa5))) (q (q (w 0x1e4c09f87731a8e 0x9c0318b070f1e 0x1fdc601816d1c3e 0x2b7c45a878b1152) (w 0x11c639e88ab16de 0x107e20f87491665 0xf4c03187491cf9 0x107c0e581d302d6)) (q (w 0x18ac1b0822d0e02 0x19642a780090c4e 0x3ec0848d950cae 0x1afc67685b908e2) (w 0x26c44db88d705c2 0x22d43c588a90fee 0x22c43e688ab16de 0x1cf445988691cc2))))) (q (q (q (q (w 0x24689875e8013 0x235c6be8e2f00aa 0x22ac5b78adf1362 0x7dc45887cd0f9e) (w 0x111419988b310d2 0xf9439e88b515c6 0x21405840098632 0x244e0405595ee)) (q (w 0x941f289bf059a 0x57c03d80b5174e 0x260a780011086 0x383c45888190c61) (w 0x33f2012c44303ce 0xf9446c873d18e6 0x14343ae86bf004a 0x7ec32f84430bfe))) (q (q (w 0x1ec05680010012 0x357a000c14f02be 0x3ccc3ad83e90bd6 0x2732004ca351e62) (w 0xc645018d7d01c2 0x2b60f48940804b 0x941f4895b1afa 0x1ec0048d0f0632)) (q (w 0x260a7800102be 0x400489e31ed1 0x27ac000c43f029e 0x2b04012c39d0013) (w 0x17f4737407b8002 0x8540de8e7f0326 0x214c045812f190e 0x2d6065890f1dfe)))) (q (q (q (w 0x386097811d10a5 0x1c6c6f6883d0461 0x3a443aa8d410f4a 0x175c0008a47121a) (w 0x2b7c18c81fb1afa 0x5aa07dcaf516de 0x313c30986870d0a 0xcbc07d86c50da6)) (q (w 0x370c6ae8eaf1be2 0x2b7c5b78eb110d2 0x22ac4598ae30f16 0xe644c3873d116a) (w 0x175c07086f9155e 0x2405a8aa503f6 0xc6420089a90196 0x45238a7b121a))) (q (q (w 0x2e9c56140b580f6 0x2af205ac001016a 0x53e0fd80fb9afa 0x1ec18c80b5154a) (w 0x40048399130e 0x2d61ce89ea80f7 0x241cc80fb130d 0x25840f880251582)) (q (w 0x96000831900f6 0x28241f58ac71585 0x214a012c001004a 0x32c7648d050032) (w 0x27ac1d3898680f7 0x39c43ae40fb8002 0x111435f880502bf 0x3ec12d833f1cae))))))) (q (q (q (q (q (q (w 0x38bc0fd807b155e 0xc645d38aa5157a 0x258421f8c4d0216 0x28241fc89a907f6) (w 0x401289cb07ca 0x3ee1308e0880f7 0x63c4298fc70a1d 0x3d7410a81c11cd6)) (q (w 0x258404280cb154a 0x9c60341d386a2 0xe04557872106be 0x42c523824904ee) (w 0x11b40e841f7930e 0x3f241998eb50006 0x1b745578abd1c3e 0x311c0fb8aff0d7e))) (q (q (w 0x29ec4868319088a 0xd44059810b148e 0x2b7c3fa8ae31152 0x22cc43488ab16de) (w 0x1ce445a878b1842 0x74c040807b1582 0x25844878009190e 0x26a41f28a09130e)) (q (w 0x272c62683fb07f2 0x7ec000843f004a 0x261c0048c8703a6 0x258421f8c4d121e) (w 0x28241fc89a907f6 0x401289cb07ca 0xf440c18d588007 0xcfc1c089b3107e)))) (q (q (q (w 0x96c6d48eb11afa 0x24347ae8d51157a 0x22ac0858a4714f6 0x22c43e687e10fea) (w 0x1ce445a8ae31aba 0x1ec56080030102 0x944e58c4d07f6 0x53c18c8001087e)) (q (w 0xc6403d8ac10006 0x100455f40018002 0x24c2004c9a50007 0x10044b140258766) (w 0x260048025130a 0x240008b2b150d 0x18141d98976804b 0x2cac4dd407b8eb6))) (q (q (w 0x24012807b07f2 0x2cac4cc40258002 0x260008009004a 0x3a947448b9f1ee1) (w 0x1eea012c36d0862 0x257203dc6030be2 0x53e4d2800907fe 0x53c00483b30455)) (q (w 0x24ec1ff8962829f 0x1d8a004c009029e 0x2a1a0a7c517193e 0x25d20e8c0011f5a) (w 0x57466c41d38bde 0x2fcc33741f7957e 0x7dc1fe89c6845b 0x1b458641f7957e))))) (q (q (q (q (w 0x7460e881f68463 0x7de053835117e9 0x34c00083b31375 0x44bb81d1087e) (w 0xe9c70681d084c3 0xff444c42cd83a2 0x1f921afc11f0633 0x4c41af43618a76)) (q (w 0x1bec1eb876486bf 0xc746d181c305fa 0xb0c162835f0ade 0x17e43a08fd10d46) (w 0x32c1bc843f02ba 0x289c01f42c59bf6 0x312c72943d18116 0x124051852a883f))) (q (q (w 0x305422c84570093 0x32c2b5856909e6 0x116c22c804888e3 0x12606584710a7a) (w 0x12413a808b0461 0x8c6485841e8093 0xff411886ad0091 0x9846fd82c506be)) (q (w 0x2406582cd03a2 0x8c62f88e768093 0x2c2162c3750a85 0x339c47481c5015e) (w 0x368c00584830c06 0x8c400882750116 0xd7c16283190116 0x57406580490b3e)))) (q (q (q (w 0x9840e88009087e 0xb3421f8f1d059a 0xe9c166843f0f3e 0x3ea437c404983a2) (w 0x100c49d40af86ce 0x54c58c8f66859b 0x1be40578f9f0242 0xb12057c3670502)) (q (w 0x6840998ecd00fe 0x10fc0ae82cd05c2 0x1244c282610012 0x26145538049119e) (w 0xfec4dd40098092 0x3d644a883b30093 0x3e843ad407f8002 0x1fc1d98eb904c3))) (q (q (w 0x242f3807e859b 0x1804713431983a2 0xc64640871686bf 0x10fc03f8b2b059a) (w 0x1d6a03fc1d10012 0x1fc4bb8eb903a6 0x2e5203fc0010012 0x162459641d18186)) (q (w 0x7340ea42cd8a72 0x134c331848a839b 0x30c0c8845683ab 0x1f946fe82250146) (w 0xc662b6803d08ea 0x17c420fc6030fc9 0xe6c09983970632 0x394a18cc3651606)))))) (q (q (q (q (q (w 0xe6c09983190b6a 0x3cc22b4319873a 0x180c00840f38152 0xf45668c690be2) (w 0xe6c1ce81330016 0x180c00d4471886e 0x545668c690be2 0xe741cc81330516)) (q (w 0x13a623884370736 0x28c0d68b431af1 0xe5c1b2822518d2 0x10e41cd839d0266) (w 0x13a464e84710722 0x242c1f588e48723 0x8545668b2b1732 0x10dc21883970722))) (q (q (w 0x86414543918872 0x67c009801707b6 0x134c30184f50386 0x11c41c8831d0916) (w 0x10dc21883990266 0xa1422c42198872 0x107a1c8cbef04e2 0x222220fc5f106ca)) (q (w 0xd945814471873a 0x263c1fa89ec89d3 0xf72286cbbd1446 0xd942868431048a) (w 0x34ac1128c0a848b 0x12c02680a30152 0x91464e8cb71af2 0x4cc29e853b09d2)))) (q (q (q (w 0xe6c20f839706ca 0x220c1f58b40848b 0xd943f281911d02 0x6fc0e282ef1292) (w 0xd9464e8b030632 0xbbe20f8133072e 0x16d423e84750a1a 0x4cc2b6839d0ad2)) (q (w 0xe5c1cd8245083e 0x3e7c59c828a8633 0x11f423a82ef0632 0x9142b685690b6a) (w 0xe6420f83650266 0x3b82122c39b073a 0x3e2c5cf8b15007a 0x15b41b284311f3e))) (q (q (w 0x152177c41f0266 0x89458a80a7019e 0x4cc0e2828b0432 0xe6420f839706ca) (w 0x3cc4b7838b0736 0x162c18e83650916 0x107c099856d0ad2 0x156122853905de)) (q (w 0xd9402a803d0715 0x14e420f81330ada 0x76c0cf4055848a 0x122c26981c3038a) (w 0xbbc02a8017001e 0x15b42b4858b063a 0x107c09982450a72 0x16741b08b2c80ab))))) (q (q (q (q (w 0x1432053cc5308ea 0x8640df41db872e 0x35e40548b15033e 0xd94099853d0a76) (w 0xc941ca4245883e 0x85410c80130162 0x70c0e281e1033e 0x15b40ea831d01e6)) (q (w 0x107c1b28133048a 0x9fc05382cd0736 0x4cc0ed8c9d1606 0x3b6a053c05506ca) (w 0x78445381b1006a 0xbbc58a8fa3010e 0xf7c5cf8bcb1d12 0x29c2188f9f07ba))) (q (q (w 0xd940998055059a 0xd61cd8399083e 0x2c5402ac27108b5 0x3e7c5cf82ef194a) (w 0x3a7428683650862 0x1d6a01ac397006a 0x29e01a8087883e 0x6ba02ac28500a9)) (q (w 0x95c4b540f38542 0x11e20d7ca1b131e 0x136438941b1814e 0x22ac07f811116de) (w 0x204232873b0f06 0x4c408f888283ab 0x86619c86bc83b7 0x672122c5891ba1)))) (q (q (q (w 0xfcc4c742cd918e 0x2c8c777873685df 0x9b4177431990e2 0x251401c81211106) (w 0x102c4a242ef8266 0x67426986e6864b 0x27b41928a230ebe 0x8e44c7813305de)) (q (w 0x220c136838704e2 0xb32177c0390242 0xfcc4f642cd91ca 0x8e417782cd131e) (w 0x4cc441894504da 0xb3601c83870242 0x672177c0810e6d 0x9bc44143259632))) (q (q (w 0xe478e8f27023e 0x22921b0c2cd135e 0xbc43af85ef0c02 0x47c78e871707c6) (w 0x99c44180e501ce 0xe1e16689af0072 0x273a20fc58d0935 0xc9438b4479874e)) (q (w 0x32c595879e864b 0x2e343ad448b935e 0xc96245832489b3 0x26ba1b0c4d906c1) (w 0x8f411c82cd064a 0xa241468e370476 0xe1c11ec2cd0072 0x22ac3fa8cba8513)))))))) (q (q (q (q (q (q (q (w 0xc9607a82ef116a 0x1b3419284791441 0x286c11e8267131e 0x8f612482cd135e) (w 0xe411e8289051d 0x1b7c00c423d859a 0x287c1b0823c84cf 0x2a2c0008938847b)) (q (w 0x263c6cd8d1a8513 0x4ee354813a851f 0xb3670282d51d45 0x2442192c6ed0c7d) (w 0x17bc22843619f3e 0x11466398734870f 0x2452245ce890031 0xc843b244e98196))) (q (q (w 0x225c0a7452b87ba 0x15363398da08a87 0x1d522aac815107d 0x2cca2d8c7430d8a) (w 0x1d522f3c3410662 0x424233463f90e6 0x197e6f08a1688cf 0x284a331cb1d0cb5)) (q (w 0x116c2b346718dbe 0x6c008801908ae 0x31cc387468599a6 0x263a343c33b0e7a) (w 0x1cbc4de46899d0e 0xfdc49f468d8102 0x23bc57546a19392 0x9ac22c46a18d42)))) (q (q (q (w 0x20943558b9d17d2 0x11f423a8a5484d7 0x5bc07189b88d47 0x5be219876681c7) (w 0x220a354c6471811 0x32c00c88a51e1e 0xc5618a82de8d5b 0x143404583050606)) (q (w 0xdac1b383691106 0x17e450a46af8716 0x63c44146bd80e2 0x32c0e281bf0116) (w 0x22944a483c08d8b 0x285425d86030be2 0x1ccc15786c500e2 0x1b4e0658acb06f2))) (q (q (w 0x1b4c558816f0975 0x1e7c203898f11ca 0x1d4c75a416f9446 0x22d43fa810b1962) (w 0xa72369c0810e6e 0x17467982b90612 0x19743b98e030faa 0x138c7ca8d4116f6)) (q (w 0x2dbc3f088e31416 0x1fd400f86d31c42 0x20439b88ab116a 0x2d5432c46e784b6) (w 0x1c6437387548df7 0x2bd45b78f950cb2 0x96c04087371156 0x7460c781d08dcf))))) (q (q (q (q (w 0x1b9c380c8af1106 0x101c4c780cb11ca 0x1b9e12d86d3142a 0xf8437d83db179d) (w 0x6b430185f1114a 0x239437385c90372 0x1b4c50a81db16de 0x101c4c780cb04b6)) (q (w 0x6e604087371156 0x1b142e48f950df5 0x1b4c50a81db0372 0x263c065816f123a) (w 0x22ac5b784070f3e 0x96c0408a230e6e 0x32c56586c482df 0x2f540dcc79f1e4e))) (q (q (w 0x288c35e861b123a 0x32c0ed86c48d7b 0x14ec338866e8dcf 0xf22381c56d0e4a) (w 0x1c5e399870b82ba 0x1af635e82af06f2 0x180c2f886710d59 0x1c0c24387008e93)) (q (w 0x76c47287490dce 0x5244e746e78196 0x76c1418883058a 0x286c3cf80cb0dce) (w 0x2e7c63a8bb88293 0x32c444180f5123a 0x239412482831ac6 0xdd40e841db8196)))) (q (q (q (w 0x1ab424284fe83a3 0x22c0e181930ce2 0x18ac28881d11106 0x32c47286c503ce) (w 0x20cc3618a1e858b 0x388c2ac825909ca 0xb1407a81b71a66 0x1c42eb81e303b6)) (q (w 0x52450a8a250f3e 0x22cc56f8af510d2 0x284450587391156 0x5bc50d808111c6) (w 0x3c9451186bd1432 0x12ec05389ce8293 0x28920b7c149135e 0x26bc39983c7006a))) (q (q (w 0xd6157816f0292 0x5be7a584651bdd 0x3d461586491c95 0x2e845c8888283b7) (w 0x9661408501024a 0x1cb412c81db1b05 0xa042808cc7143a 0x283c50f86c91436)) (q (w 0x28545118733055e 0x5244d786bf006a 0x72c114845283b7 0x4bc0b48c411106) (w 0x360c02e846701ea 0x9662eb82af123a 0x21a412c81250d5d 0x22ac459878b15be)))))) (q (q (q (q (q (w 0xa04280873d116a 0xd450a8a230e66 0x322a12cc149135e 0x175c0d0815d192e) (w 0x1d3c757816e858b 0x2b7c5b78af51d62 0xb1448e873d1156 0x282c0ed82591436)) (q (w 0x175c0a488e31422 0x1afc5118035142a 0x2894293899a82df 0x76e092850d06ce) (w 0x288c0b78c83131d 0x9662eb88ba82df 0xb161b38df71335 0x42416282651435))) (q (q (w 0x3a44757855101ea 0x27b44558adf16de 0x1d1c3a187450e72 0x289412c87110e36) (w 0x238c5088a0b123a 0x5244d78733055e 0x288c01a8a150bae 0x3a3c206410982de)) (q (w 0x2dbc2a8880108d6 0x1d1439a88ab15be 0x2d54388871b0e86 0x284450583cb04b2) (w 0x175c0b781490342 0x9965118035142a 0x9664f6874704b1 0x288c01a8a1504ca)))) (q (q (q (w 0x964511426582de 0xd60b78035142a 0x1be41c5827103b5 0x99450d803506ce) (w 0x5244d78109024a 0x15d40a08820806b 0x1b2432b41098aee 0x14f4258845a8293)) (q (w 0x3b1c0c2416f8e4a 0x96616681c083b7 0x3e62132c8a90e79 0x368455b42c58116) (w 0x119e22f865c88a7 0x5be29d856102dd 0x2b82018c03101a9 0x17343aa44b18da2))) (q (q (w 0xdac5ad44bb8e8a 0x149e3c988908a03 0x15a22acc1290715 0xc022b0c5390b1e) (w 0x381416682d50356 0x15de62d81be8603 0x34d22e6c1a90599 0x1b0c5d946ad81f6)) (q (w 0x34cc74881b70d9e 0x22ac56f85d703c6 0x32820dbc0810e72 0x1ab459946af84ee) (w 0x1b2471146ad8efa 0xdfc37d46bd8bae 0x2b7c2eb86c90d7a 0x1cd44558af516de))))) (q (q (q (q (w 0x1e2461f46c58102 0x230c43a8bfa8dcf 0x146c1a0870e8e03 0x106c1b683dc8e07) (w 0x20ca3a4c3c9078a 0x34445dd474f8e8a 0x1e9651586f48f47 0xb7a033c0671b49)) (q (w 0x34ac48747bb8036 0x28c026804b1732 0x1f1646e80ab0152 0x2d1c053840310bd) (w 0xe5c441843b0002 0x23f41cd83951f62 0x54005804b0026 0x2ac05480a3009a))) (q (q (w 0x12e3e283cb11ba 0x242c02583f111b1 0xfa442f404b8f8a 0x28e1cb88dc809b) (w 0xf2c46e84710f81 0x2c00988830f8a 0x21c02640a9802a 0x12c3e288dd0792)) (q (w 0x5400580131106 0x1f02026c0a90e66 0xf2c46e804d0736 0x4c00588830f8a) (w 0x1f02026c2af002a 0xf2c46e804d11a6 0x4c00588830f8a 0xf9446c404d802a)))) (q (q (q (w 0x21f400088cb0736 0x220c3e288dd009a 0x13600a800b0026 0x38bc3ad85f319a5) (w 0x21c1f688d4810f 0x12c3e280a311b2 0xfbc42f404b809a 0x13405188d90096)) (q (w 0x1f1400a800b0026 0x4e36487048017 0x217a00ac10718fd 0x13c4285404b9656) (w 0x21e2e88ee2809b 0x1542051cccd0899 0x11942eb8b5718da 0x2ae33984968153))) (q (q (w 0x193221dc64708a5 0x1a2c22944718ce6 0x13c63408452892f 0x114a323c69108a5) (w 0x1a4c229464d8d2a 0x1a2e34b84528d03 0x114a348c69908a5 0x1a9422946938d3a)) (q (w 0x1a5e34f84528d2b 0x114a34cc69b08a5 0x192c22942a38546 0x1a6e37b84528c97) (w 0x114a24cc49908a5 0xa7c22942a5854a 0xa861508452853f 0x114a153c2a708a5))))))) (q (q (q (q (q (q (w 0x2fdc229469d9676 0x1a965f784528d3f 0x114a37bcb0908a5 0x19ac22947c198e2) (w 0x1f1667084528cd7 0x114a402cd0908a5 0x34c42294807998e 0x1f8e3f184529013)) (q (w 0x114a405cdc508a5 0x2e4c22948199bae 0x20965ee84529043 0x114a423cde308a5) (w 0x2e0422948559a9e 0x21ce63c845290db 0x114a452cbc508a5 0x183c22948bb9e0a))) (q (q (w 0x232e3398a948c1f 0x114a0bbc17708a5 0x31ac22948d39716 0x2366590845291ab) (w 0x114a46ec6731e9d 0x28ec22946c78d8e 0x23965c7845291bf 0x114a477cd2108a5)) (q (w 0x19cc52b4237846e 0x241e70a84529207 0x114a485cbab08a5 0x30e4229490f9cd2) (w 0x25be72c845292b3 0x14aa1c8c39108a5 0x1aa4229452b8ce6 0x3ce07984528d53)))) (q (q (q (w 0x3dd2190c6730641 0x2ca447944538ce6 0x1c6c38e863e8ce7 0x175c23286c90152) (w 0x18fe19c87068153 0x220c000804b10f9 0x12e43f888307f6 0x3972479cc911abd)) (q (w 0x443e899b87d2 0x134426b88f29343 0x23ce005845b08ba 0x12c47989a10eb5) (w 0xff443f404b887e 0xfac025889911e6 0x23cc025889891e7 0x23ce0818d728097))) (q (q (w 0x2502021c0430845 0x912211c9cd1d56 0x1a6433642458bee 0x2dac50f49a18876) (w 0x29c24f8ca031373 0x1cfc3f14a1d8be6 0x1b943f483d0944f 0x4c4243803d0066)) (q (w 0x2c05840338016 0x2c60058b44807b 0x321a26ac00b09a9 0x2c5ca46e58016) (w 0x14a600585289457 0x2ee2516c00b166d 0x2c1ed4a358016 0x51e005814687b7))))) (q (q (q (q (w 0x2412268c00b09a1 0x2c46349058016 0x116e005845a918f 0x135a51bc00b16f1) (w 0x2c22e44d78016 0x115e005845688bb 0x1fa2457c00b115d 0x2c50647e98016)) (q (w 0x22f600588bc941b 0x381251dc00b1af1 0x2c1a64a3d8016 0x54e0058152869b) (w 0x602103c00b040d 0x2c45341818016 0xf3e00583ce914f 0x312a485c00b1215))) (q (q (w 0x2c7224a558016 0x29e60058f8c94af 0x3dc254ac00b1c71 0x2c0574a9d8016) (w 0x960058024815f 0x9aa3e9c00b0fa5 0x2c7c7426b8016 0x2ac60058ab0956f)) (q (w 0xb32351c00b0d45 0x2c02a42cd8016 0x74600581d080ab 0x5ba12cc00b04b1) (w 0x2c180416f8016 0x2e00585cc8603 0x173630085ef14e1 0x2af2563c25f16f5)))) (q (q (q (w 0x32c0ce49f193e2 0x2af20cec01705ae 0x2b364f28acb961e 0x3652569c12d0ac1) (w 0x2862570c2d10222 0x1f8a575caa51eca 0xea41de82371baa 0x1a7434c8ebb0b5e)) (q (w 0x16bc4ac4aed8876 0x2bfe1fc8aea95df 0x2c0e4ce8e2f1fa5 0x2bfc58183fb12a9) (w 0x3cda575caa315d6 0x3d945524aff86e6 0x2c1e1cf89de9607 0x22aa584c4d507bd))) (q (q (w 0x37cc326415f82be 0x2fc2171c2e308be 0xdbc3954b0d81ea 0x16941354b118c96) (w 0x2c562f7875a84d7 0x2a8c0008fab1501 0x2bac1cd89be9547 0x28be0948a2e963b)) (q (w 0x1112590c43b0e55 0x2b7c45a8ae3176a 0x9fc2ac4b239156 0x2cb631b872a8ab3) (w 0x277a59bc45f0cb6 0x2a8c4964b1d963a 0xb846cb4aa3963a 0x2ce61cb89de963b)))))) (q (q (q (q (q (w 0x2a8c50c8aeb137e 0x2bae59c8a189547 0x1fa59ccd9f1849 0x100c4aa4b3b855e) (w 0xe44090890a968b 0x14f402a855a968f 0x2d5e3758ea096ab 0x2c663258b190339)) (q (w 0x1fa4175818b04b1 0x3e4409c4b5b920a 0x71412c8cbf159e 0x135404280cb0426) (w 0x101c4ce413992aa 0xa4c3264b619546 0x2de62d2890a96e7 0x91a5bec6ab17f9))) (q (q (w 0x10045754b81854a 0x2d844df8aa3133a 0x2d861cb8a18933b 0x2e1e38887191c25) (w 0x137423785550a39 0x15561f589fc8a3b 0x2a8a5a2cb451545 0xff45514b8b8806)) (q (w 0x26fc7cf8554971f 0x2a8c0008a81171e 0x9cc76e4555968a 0x15564ce8aa30aaa) (w 0x24b25a2c74d1ea1 0x26fa2aac5550762 0x14aa2aac555171e 0x6fa5c9c36d0862)))) (q (q (q (w 0x316c061c0c31456 0x32c57f889b031e 0xfc44df4a2b933a 0x15de0c78576972b) (w 0x28625ccc07b0589 0x1f5a2aac555160e 0x33dc33c88330622 0xf23ebc639064a)) (q (w 0x122a1a4c3510692 0x22c042889b09aa 0x2a8a245c99d0196 0x2e544ef8b6107d6) (w 0x23c2454b079546 0xba4482448b933a 0x28f43f48e8a85d3 0x1dd43a74b618406))) (q (q (w 0x350424685b10eaa 0x12363648b6f15ea 0x1d3e5818b8b1431 0x2b3c55186f91db9) (w 0x27f43a789550196 0x4496899d160e 0x2e2e5408b031432 0x35c44d808b00d5)) (q (w 0x11942358a51091a 0x196432b824908be 0x2dbc57a87550e32 0x25ec5338a3311f2) (w 0x27f40658acf0aaa 0x4496899d160e 0x1b245408b031432 0x277a035caa3153e))))) (q (q (q (q (w 0x225438386eb105e 0x2e2c54d86c900d6 0x2c1c4fe874f12aa 0x2a7c50c8ed5154a) (w 0x1ae5518b030aaa 0xf741fe8367137d 0x22c548803d05aa 0x31d451a8b9f1136)) (q (w 0x178c4aa80cb159e 0x2a944ce806b0b92 0x24b45518b0713fa 0x2a045818a190002) (w 0x26745cc8a2a80d7 0x9fc515448d80d6 0x4cc1f589fd1f3e 0x2e3c4df840312aa))) (q (q (w 0x1d3e035899d1546 0x22c1418b610919 0x26740658f911456 0x1ec035448d80d6) (w 0x1ee551840912aa 0xcc16a88e907b9 0xb141018a3d0602 0x2d842bb403396b6)) (q (w 0x2bfc146889b0916 0x1ec5ad81390066 0x27f40658f91091a 0xde420483f112aa) (w 0x15544ce8aa30e9a 0x1ae3a78a1900d6 0x1ee39e8ad51d81 0x2baa09cc1351e51)))) (q (q (q (w 0x1ae03589bf0e9e 0x23a433785c91971 0x2c2146c727090e 0x18aa058c47b0b4a) (w 0x2a52245c5130bb6 0x1d02246c0cb14aa 0x19e220fc80b083e 0x2532289c5050a12)) (q (w 0x101c2028a77174e 0x1d3e7c589f48aab 0x144a44dc54d14f5 0x212c57885750e3a) (w 0x1b2431c88788a27 0x284403f8a7a90f3 0x249415787330772 0x14bc63748f9877a))) (q (q (w 0x297c5768a6314d2 0x141428185a70b36 0x24b65778a4b0a0e 0x225c5dd8f1b00d5) (w 0x11942534955904e 0x1a7453485050a06 0x2cac4a6497b9136 0x25544bd8a5f07f6)) (q (w 0x2bbc5258a6f125a 0x25cc44d85090102 0x24b61dd8a1111f2 0x284449683fd14ed) (w 0x16a4035492d8776 0x25566e584728b53 0x29a24bdc3a313ad 0x267634c8a6f1e72))))))))) (q (q (q (q (q (q (q (q (w 0x26fe28285030955 0x36f403587dd14dd 0x292c47c89730a0e 0x28440008a5f1016) (w 0x226c496892512f6 0x26fc41687e1133a 0x297c4058a4b00ba 0x24944bd8a110002)) (q (w 0x226c47c8973125a 0x1f2e3e5873a905b 0x29ca47cc05d0956 0x24b6040882d0f96) (w 0x16044bdc14d13ad 0x159a4ceca630a72 0x9142fb8a63172e 0x91628385050b42))) (q (q (w 0x46c095801b0939 0x37442b586010bde 0x25322fbc5390b1e 0x17242ef856f024e) (w 0x163c2fb8a770c4a 0x15b22fbc5070a06 0x17240d2894d024e 0x141c28186251ade)) (q (w 0x17dc53185750a5a 0x22cc43485070a0a 0x20439d88a91096 0x28420d2c82d14e6) (w 0xe041fe80f516c6 0x20439d88b50fea 0x25522fbc82d14e6 0x4f42fb825b0496)))) (q (q (q (w 0x15ec53b87210a6e 0x16844ce82450aea 0x14142a381a500d6 0x28a425e88eb0a0e) (w 0x1cec454884b08be 0x6964168a730102 0x2844537833f1b01 0x29ec1f889f516d6)) (q (w 0x25ec027424594ee 0x29ec3b38763064e 0x2d7c312404f848a 0x14242818a6f0e0a) (w 0x175c6bb42458a0e 0x1ac1228a770497 0x69452f8dd3009e 0x22c442588690f9a))) (q (q (w 0x14402b88a91166 0x24b4255873b094e 0x140c04088f9124a 0x13e4168a730a0a) (w 0x29da028c7cb094d 0x172435f86c90ec2 0x21a43e686250e0a 0x29bc39a88b31162)) (q (w 0x141c28485030102 0x352202bc82d14e6 0x1afc53781a588a2 0x15c53486971042) (w 0x20b4539889b0102 0x14202bc04f12e6 0x140c040805708be 0x15e4168a730a0a))))) (q (q (q (q (w 0x117c232866b14d1 0x9162828503094e 0x29da29bc2770d51 0x14dc53486c915ae) (w 0xcec4ca824514be 0x1f346a48d810d7e 0x1cdc45988b10f9e 0x13c4b9889b0102)) (q (w 0x29cc537805700d6 0x2dac4fa4245905a 0x17de53b8a7b07e2 0x284402b806b15ae) (w 0x2040d247cb848a 0x1afc4168a7314de 0x15544ca41a58f96 0x1ac02789730d5e))) (q (q (w 0x29a421d845f00ae 0x22cc3e784a708ca 0x140c28280810e76 0x69452f882d14e6) (w 0x91450885f71136 0x15e24c864c809f 0x12720d2cc730e09 0x91600d80190022)) (q (w 0x1aa2aac6db1011 0x85c035459d8b3a 0x167e2cf806a842f 0x1aa2c9c59300d5) (w 0x168403545ad8b5a 0x17de2ff806a8b43 0x1aa10ac21500d5 0x17e403542118422)))) (q (q (q (w 0x17ee2fd806a8bf3 0x1aa2fec5fd00d5 0x149403545f58bea 0x148e291806a8a4b) (w 0x1aa2d5c5ab00d5 0x165403545918b22 0x16262c4806a8b2b 0x1aa10ec21d00d5)) (q (w 0x17ac03545e98bd2 0x17b62f6806a8bd7 0x1aa105c20b00d5 0x87c0354205840a) (w 0x86e10d806a843f 0x1aa2ffc63500d5 0x18bc035462d8c5a 0x18c6318806a8c5f))) (q (q (w 0x88a035c63300d5 0x186c2da42238c36 0x182630d86088b6b 0x892305c61b0c15) (w 0x186c2db42258c36 0x186e55a8f5e8b6f 0x3072319c3cb0d41 0x10fc3e946358e62)) (q (w 0x75602781d48d43 0x912357c6c90e01 0x1c063ad85fb0bd6 0x1d6435f8d4914dd) (w 0x172431288670f9a 0x1c043ad85070a06 0x141c28282d88e03 0x1f4e6bd88968f97)))))) (q (q (q (q (q (w 0x144a433c33f1d51 0x144e39885070a0a 0x17ec3ae426584ca 0x23e6193868e91d7) (w 0x7c431785f91299 0x140c339492d83ce 0x34431646738a12 0x17a412249558c5e)) (q (w 0xf44aa897b8bea 0x1d9c3b181e5064e 0x26762c485390b02 0x29ea4dfc4991f09) (w 0x25ec2b3499d933a 0x277e228870492f7 0x27f641682ef14e5 0x2866349843b1791))) (q (q (w 0x26435f86c9180a 0x130c25e809f013a 0x226c3808a77098a 0x27f2514c04f1496) (w 0x28a42848503034a 0xa140968076834b 0x242c25c84b304f6 0x16745a3847b0d4a)) (q (w 0x24b43398a7a80ef 0xed45088925067e 0x167c1d983af12e6 0x12ce53781a5136e) (w 0x1424281872f13bd 0x29bc364899d14c6 0x29ca25cc70114ee 0x12ce53484b90966)))) (q (q (q (w 0x12e64db839d13ad 0x31c0354673834a 0xc843b58a2d043e 0x265414082ff060a) (w 0x360435f86d10656 0x29dc28485030e0a 0x26dc2288a6f0e02 0x29cc531872f034a)) (q (w 0x29bc4ce84b30ce6 0x1de34980768ed7 0x129c296845f12f5 0x22cc42587cf0aea) (w 0x1dc52587351152 0x141c28285030ed6 0x298c39781a5136e 0x2674259867314e6))) (q (q (w 0x14da0d2ca7b14de 0xcfc4ca897304ca 0x1c146c086bf0da2 0x284439b88b10f9a) (w 0x1cbc2848503034a 0x12cc3398a7314c6 0x1c0453b8a6f133a 0x275c4878972834b)) (q (w 0x144c3e784ab00ba 0x292c24d88a91166 0x16842ce8735124a 0x19cc539872f034a) (w 0x29bc4ce8a630966 0x4a0d2c5050a06 0x1c0453b85090a06 0x11ec0288a4a8027))))) (q (q (q (q (w 0x146282850308be 0x14e4132c57514c5 0x2534099856d0a5a 0x21a431285c90bbe) (w 0x1cd445488b31096 0x69428385050a06 0x146028870114ee 0x29dc14184071329)) (q (w 0x292c44d86a50e02 0x172459344b3809e 0x39c4fa88e90e8e 0x8ec259849d06ea) (w 0x29dc0d285070a06 0x199c35f86a50e02 0x11ec44d86930876 0x99224ec04f1496))) (q (q (w 0x218438d884b17d6 0x14142818d77164e 0x1c0453b81a50a0e 0x1a4c21d86670d7e) (w 0x13c525847b1136 0x99602889b7093a 0xfc44eb852d0e9d 0x1ce4454884b0aea)) (q (w 0x9942e4832314c6 0x1c0453b85070a0a 0x13c525889b0876 0x4a028c051136e) (w 0x29bc0288a6908a2 0x35dc6bd886480a3 0x1f1c3808a770bbe 0x26dc53d89d7014e)))) (q (q (q (w 0x27404c80510102 0x131426184bd013e 0x20b425c4051834a 0x1460288a73034b) (w 0x297c0d287cb14e5 0x11dc122426580a2 0x1afc2bf8e330a7e 0x1f3412587050b22)) (q (w 0x1cf445988b110d2 0x29dc284850314de 0x14452f86930e02 0x29cc13288f50932) (w 0x27425e84c3034a 0x1462628099013e 0x13c4db839913ad 0x7fa04cc0511496))) (q (q (w 0x352422f89950d7e 0x1f3c3e684a70962 0x140c39e88b31162 0x26dc3808a770a0a) (w 0x29bc0d28a73009e 0x144525809912e6 0x16442bf404f8876 0x29bc3e9801280a3)) (q (w 0x694539804f14d2 0x2b2431340139136 0x20c42498324809f 0x4c42d8859103a) (w 0xcb438640998c32 0xfdc4e6409d8de2 0x2454000898e813f 0x7fe18d875a834b))))))) (q (q (q (q (q (q (w 0xb4c01e4245926e 0x9961f5891a8497 0x4bc08e888d0196 0x223412281250002) (w 0x69408e812f0002 0x7fc4414245824a 0x273a191c11d025e 0x1146122832d8732)) (q (w 0x92e69680cf0495 0x6c27e87df0382 0x9b46c98d2d033e 0x19140cfc6490196) (w 0x17b223bc64906d2 0xf3c00d8a21006a 0x61423b84f30912 0xc8c51186c91436))) (q (q (w 0x474097888304da 0x11de50f86bf12d6 0x6140cf84f30035 0xc8c51186c91436) (w 0x4bc441826d143e 0xc0a0cfc6bf023a 0x6ee0dd85c11e42 0x201c510872d16b1)) (q (w 0x61422f8489079e 0x288a0c2c8830a8e 0x61450d8f950ebe 0x14bc0cf84d30376) (w 0x151c35f8477142e 0x220c1b4826d01ea 0xc0a0c2c11d025e 0x67e0da83050496)))) (q (q (q (w 0x273a0ddc5c50e55 0xc1c3bb424b873a 0x59c0b6803d00b2 0x24c0f38205042a) (w 0x17b445a846d0f16 0x1cbc01a873b16b2 0x286c191824b1442 0x8a450580f50a8e)) (q (w 0x47409788830196 0x49448e852f12d6 0xb4c18b43238026 0x6d41028215007a) (w 0xf3e1258a20862f 0x29f42f683170126 0x19247648a230e8e 0x3d42a3852f0646))) (q (q (w 0x27b41b4826d024a 0x47409788830196 0x191218bc18512d6 0x474097888306d2) (w 0x1b8c6134323942e 0x192432584530b8e 0x4bc441826d0646 0x17b429f84d3023a)) (q (w 0xc8e2f6875b142e 0xc8c0ff8035079d 0x25ac08e812f1106 0x14a43c04317862e) (w 0xf416982fd07b6 0x220c1368205042a 0x6d60da811d025e 0x230c50b859713b9))))) (q (q (q (q (w 0x1d54296852f141e 0x175c53e80a91442 0x288c01a8a1b0e8e 0x287c0cf8e870ce2) (w 0x25ac06589ed01ea 0x49448e81b503ce 0x474097888304da 0x22aa0cfc317030a)) (q (w 0x151c39e80931faa 0x67c0ff8a23079e 0x32c09280f5030a 0x25ac08e812f1106) (w 0x4940d2824508a2 0x14bc5918ba2830b 0x4146c4873a833f 0xc5e00d8346836b))) (q (q (w 0xc8e1d483bb139d 0x1cea1a3c2a311b1 0x10621e7c10b1706 0x4c3be43db8026) (w 0x114600988328833 0x282229c0130f2d 0x4c3cc40a18026 0x1276009879c88ef)) (q (w 0x20e2258c0130f41 0x4c41844b38026 0x12f6009877a8973 0x351a261c0130ee1) (w 0x4c59944c58026 0x140e0098d0089fb 0xd12282c01319b5 0x4c06043458026)))) (q (q (q (w 0x141e0098d948183 0x3a12010c0130041 0x4c7b645098026 0x14a60098fb68a27) (w 0x34622bac01315b1 0x4c2f3457f8026 0x17160098d428b2f 0x1ab22f3c0131799)) (q (w 0x4c0db46458026 0x19ce0098ae0836f 0x284a009c0130fad 0x1bdc47746ad8bf6) (w 0x20dc3ad46f795de 0x10144c74701928a 0x1d3e38087590dba 0x2c323b5c6eb0c8d))) (q (q (w 0x136450a477188be 0x1dde2d48c1089b3 0x2e423bdc81308dd 0x2384031477d825a) (w 0x1e5e40a84508f03 0x14e44df479988de 0x2444c881c28f3b 0x1e861b2872a8123)) (q (w 0x1f1e6798ce91759 0x30a3e5c5eb116d 0x186c3ad40c38326 0x7140c789528c37) (w 0xc123e9c0cb037e 0x324443803f09ea 0x22e41eb803d01a2 0x164c24d47d785aa)))))) (q (q (q (q (q (w 0xfec7ad47df8b52 0xb1a409ca1501a6 0x1b545bd482d80e6 0x1f2e75c87ca9063) (w 0x27e41f58f591511 0x20cc2188a8a9067 0x1ccc21f8fc4906f 0x21410681bc9073)) (q (w 0x72441c8a8b146a 0x20dc41980cb06ce 0x26ec7ac80d28393 0xb6a0e4c43f0392) (w 0xd9c1f1831f03fe 0x100454483f91376 0x7244cc83e713f2 0x1d9a0ffc1931d12))) (q (q (w 0x13c39e431f946a 0x22fc5c38754809f 0xf2419c6c90082 0x276a105c20b043e) (w 0x1d6a41bc7670862 0x20dc54548398bd6 0x21963478762906f 0x27e44ed8397039d)) (q (w 0x18dc3d041cf906e 0xfa450a489b8cb2 0x20dc4fc89db072e 0x73c5448f5912a2) (w 0x201c77d866e839f 0xa0440348378876 0x9c252851c900f 0xaf432e870f0172)))) (q (q (q (w 0x2dbc36682570672 0x22d445588970fc2 0xf6a252c7370632 0x1aa28ec7070626) (w 0x1a4245fc62f09da 0x16a446f48e18c6e 0x85401e47df8fbe 0x23d60e78d2891df)) (q (w 0x1e6e56f8b6f0f35 0x1d6c561490b9156 0x2b7c3648e1e924b 0xeac512492d96de) (w 0x25361d889390002 0x264a4a9cbaf1585 0x2a2c0998961175e 0x10044a94973929a))) (q (q (w 0x25345458b671352 0x2ebc1f58ac292a7 0x2a2c4b989531412 0x24924a9ca25129a) (w 0x63c048492587d6 0x2d9c13c8e4d0a7a 0x319c4b081331f3e 0x1d6c561894d1516)) (q (w 0x28944a989251412 0x1aac5c240918756 0x1c3417287048d57 0x2b0c0388a8a85cb) (w 0x253673585f1124b 0x39bc30186071249 0x96407089cb129a 0x3860658a25037a))))) (q (q (q (q (w 0x27aa492c3b51271 0xe8c4f5494d8522 0x1abc37388c492a7 0x175c085825b0d92) (w 0x22c5cf88528d5f 0x2b02373c0cb060a 0x80c0c580e112a6 0x10fc48287e905d6)) (q (w 0xba4180844c81c3 0x38437342e99dbe 0x386174842509aa 0x13e473789d313d5) (w 0x1abc54540e181c2 0x2abc4c38ac30066 0x9d43708abd1396 0x214c737827f0506))) (q (q (w 0x63c0c9841d16c2 0xc0451e81ab1272 0x39fc10782cd042e 0xce0708b5b0196) (w 0xb5427780d50079 0xe4642802f060a 0x7040c7818b10a6 0x2c22017c0cb011e)) (q (w 0x964042808b141a 0x2c0178e6f0326 0x2e0708b5b0066 0x272c017c39713d5) (w 0x3182019cac100e2 0xcc0058961075e 0x2532019cac3087e 0x151c75c860b0b86)))) (q (q (q (w 0xcc56e800b0066 0xcc5d78a8a8067 0x2c63089608067 0x3192019c0331586) (w 0x20c18240e18016 0xbc019425986a6 0xe7c71b83048067 0x39bc3f480890dc2)) (q (w 0x2efc45e8195007a 0x3845618b4d0522 0x5c006803306f2 0xcc1cb89ca8067) (w 0x303423585748067 0x35043aa87190cae 0x155c60640898b62 0x452070c10d08da))) (q (q (w 0x3640a287b30f56 0x95c3668e12821b 0x31520cac72d0c72 0x1bd438442cd8f9e) (w 0xc061b587bc85d3 0x3c44504800b12c1 0x2e3a683f10812 0x43220ec9550a15)) (q (w 0x18a40e68e190ae6 0x38ec0b585e5175a 0x1f8441388691b86 0x225c44e8ae30f16) (w 0x17419f8517113e 0x1356364895a884b 0x19a205ec0bd0c49 0x2f4313450b8876)))))))) (q (q (q (q (q (q (q (w 0x9f613e8b7c817b 0x25121b0c3611251 0x9c44464035806a 0x13a47bf4557994a) (w 0x280a274c91b1222 0x170e4ad89a316b6 0x2aea2f2c5a10c5d 0xa7c02b46af87fa)) (q (w 0x8344fd40578c96 0x2e7c51a8433086a 0x23e43b346e7822e 0x306c6bf82b28f67) (w 0x24cc55e86e7003a 0x32c5958a850002 0xf94501823f1346 0x1494035401d8d5e))) (q (q (w 0xfe400e406b8436 0x8fe2188e88803b 0xf2159c53d08b5 0x1caa0efc21b03be) (w 0x1624589421b86e2 0x17c43018a708d5f 0xe840ad47bd92b6 0x3340bf8b0b0ac2)) (q (w 0x3362b78e6d014a 0x56e3a585350e45 0x5fe14d87d90965 0x1e8214dc24908cd) (w 0x126c34847238876 0x23162f586308fb3 0x260a482c6db0031 0xfb4502494d874a)))) (q (q (q (w 0x25ee03f8ac092e7 0x28824c8c1bb0b8d 0x253449a8d3912f6 0x24dc2038916929b) (w 0x25ee1d08397122a 0x1d024c9c5a912b1 0x17bc5f149958b4e 0x26941d4898a933b)) (q (w 0x17dc3ad49b7922a 0x274e0fa886e937f 0x262a4ebc39d1315 0x33ac4d247698ed2) (w 0x3ae42f7899693bb 0x5740d289990eb6 0x24c23b4c769136e 0x1da64d2876913ae))) (q (q (w 0x1da63b489dd131d 0x8da4d2c6991041 0x12ec28249b7883e 0x38846a08e071a6a) (w 0x1b245688b6f15ea 0x26241cd81a48a0b 0x1ae2d5806a93af 0x1aaa4eec39b1311)) (q (w 0x1a5402b46ab8c92 0x240e218890280af 0x35f24efc1531b05 0x24f40f889a31652) (w 0x26a44b18769014e 0x26644ee8399122a 0x24f64c4898f13ae 0x360a4c4c3650715))))) (q (q (q (q (w 0x258a4ebcc0f01ea 0xc841ee4963874a 0xde4595822a8643 0x16246e849999332) (w 0x263c0d2899893bb 0xa8a0d2c963127a 0x3c9a4b1c2931886 0x1c2a0d2c93d034a)) (q (w 0x694157893d06f2 0x265a385c7690e66 0x5cc176803d0dfa 0x26a4695823f02e2) (w 0x24541b6822b1796 0x26341bc89310e16 0x366c6f2829307ca 0x1cdc45a87e11346))) (q (q (w 0x24f44c787690102 0xc3c1ed4171834a 0x267c01289a882e7 0x263c11581711086) (w 0x2c3c49e8f2706f2 0x2d4a0b8c98b1352 0x1d1422841a59d22 0x1d443d3422b8e86)) (q (w 0x105c31c86f48dfb 0x1dac382470b8cae 0x198635f86650cc2 0xe2a066c0cd0bfd) (w 0x192469345ff80aa 0x1c1418583448ed3 0x1dae096856e868b 0x11bc015802702d9)))) (q (q (q (w 0xaee66b82ba8f4f 0x183248ac1fd1f81 0x2cc1a1851b146a 0xd0e3758d6a8167) (w 0xe2c25c80f51a65 0x385c15d82490f1e 0x14e42c48568927b 0x11f409a856a9317)) (q (w 0x19642ed8506931b 0x3e61bf80f90df6 0xdfe29c85890b01 0x22ac5b78adf1f65) (w 0x25344f3498f8e76 0x161e58f8586932f 0x3d621a1c3430899 0x3a0c4b249999656))) (q (q (w 0x14ec02a822c933f 0x23ba4d1c7250a7a 0x17ac35648ef840a 0x14cc29885748d5b) (w 0x172c2a849a98aa2 0x7b40fe847693eb 0x14642dd862893fb 0x3c8c48c45199cca)) (q (w 0x14d40a184fc8b77 0x14d624886350af6 0x11ce227879708e5 0x20b22bdce5d0eb5) (w 0x390c4a046358d2a 0x119423580c09423 0x2bec3ad40c18c72 0x2a4c5b28a4e9453)))))) (q (q (q (q (q (w 0x3abc25d80889457 0x175c56f8b6f15ea 0x28b621983dc8113 0x272c3d987631395) (w 0x28ce38587068f67 0x1ece4da87b312b1 0x68e05481a31375 0x27140d185fd19d9)) (q (w 0x137c0de81c50326 0x24fc06580851562 0x100c4988433146a 0x1d344e087b319c6) (w 0xeec4d741a39396 0x17ac67641a38346 0x256675c875b09bf 0x17cc43489d3127d))) (q (q (w 0x2c5c3088ced113a 0x25643ad85c91d72 0x25664e289af0f66 0x256226fc5fb09bd) (w 0xeec7a089af1db2 0x2ddc0ae81a31392 0x1d6c26f89c88347 0x10940a749599392)) (q (w 0x7ec4e28ed9147b 0x245a525c9650002 0x29464dd8a4f8002 0x25622cdc58d0b36) (w 0x2cec0ae83bf1ede 0x27045258733135e 0x1ecc39989af1676 0x3864016810c92b3)))) (q (q (q (w 0x5ac6b88ddd095a 0x21a46e18e3b039a 0x2b8c3c587e1104e 0x53c44f8897113a) (w 0x174000851703f6 0x3eac5c986ba821b 0x271408680011376 0x1d041df89590d32)) (q (w 0x2cec76c896502ba 0x4363d989af0e66 0x1bac1498f431775 0x10ec34c86470c9a) (w 0x37744138542829f 0x145c52589c1029e 0x26f424d89b500ba 0x4342cd859f0b46))) (q (q (w 0x2cec4dd89651db2 0x271439989af0002 0x53e58789aa821b 0x14d2256c6c90c21) (w 0x12441928e0b0c26 0x1e1466545358e62 0x4360a7810c8a87 0x53e08683bb122d)) (q (w 0x16be4da85af0f65 0x1bda0d1c69d0345 0x2d2a37bc3bd0752 0x1f343d147318e66) (w 0x25945d48551108a 0x2a423289c90e62 0x26ec29786f71382 0x166c2d385ad137a))))) (q (q (q (q (w 0x26bc4e2854d0346 0x43448b85af029e 0x175c3aa410d9396 0x68e6dd8170829f) (w 0xf32297c5930e81 0x1edc3208297103e 0x35a21e6c1450086 0x10044d745938bb6)) (q (w 0x16ac2ce8a508b37 0x1cd463986108b5b 0x1cc636887068b5f 0x17de6d385f7129d) (w 0xb3e2fb85fb059d 0x5c203fc07f1225 0x453f427784ee 0x192c22e45f79256))) (q (q (w 0x1e8e000892e8f0b 0x6c008801908b1 0x111e1f884468f67 0x14f429d84f91539) (w 0x1ede73a8ec30e52 0x5c2137c26f02e1 0x3b240b84807900e 0x21167d68abe903f)) (q (w 0x1a724acc5ab0c5d 0x17b416747df8fbe 0x294607383769497 0x129e2558dff094d) (w 0x271a255c3a51355 0x30ea52ac10d0e7a 0xc2c3824a5f8e5a 0x211c3554a638e1e)))) (q (q (q (w 0x14e429e82b30936 0x211e5a681708d57 0xb14104836b09ad 0x18147e28c9d1c5e) (w 0xfac1f3893702e2 0x4cc399843f03ce 0x299e4888939014e 0x223416281f70449)) (q (w 0x824394836b1bfa 0x3f1464e8e2f1226 0x24cc0b88605067e 0x11141f583e7126e) (w 0x10fc053813314ce 0x2b8c39989111272 0x24620fbc3cb116a 0x181648982258732))) (q (q (w 0x2b8c2228933067e 0x396c0e24a67916a 0x3f141b5888d0116 0x79c3998911087e) (w 0xf9c0b88b9114ce 0x2fb2534c3eb126e 0x24dc53483991cb6 0x7dc1e5891107d6)) (q (w 0x912533ca6703ce 0x7dc4948a6707ce 0x1c3a0fbc911087e 0x22ec29685530c46) (w 0x7b472d8bc7099e 0x247c499833b088a 0x10fc1228cc91192 0x4cc49480f51a66))))))) (q (q (q (w 0x22ec20089369177 0x10fc0998929048a 0xcbc30248bb95be 0x1c4c760857e8c0b) (w 0x175c5b780290056 0xfc03489228e27 0x26a413f845f08ca 0x44c06b8007111a)) (q (w 0x2b7c1bc88c90e26 0x247c25987b10bae 0x15fa003c911010a 0xf40038c170d7a) (w 0x247c27e81c705da 0x32c1b38adf1192 0x1be449785b11222 0x1e2eb862b15ea))) (q (w 0x2b7c2358c8f1e95 0x181400342ed95ea 0x22cc43480bf1272 0x24bc22185d705da) (w 0x22ec20081710df2 0x22c43e681f71236 0x244445588b515c6 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1135043453592805421),(3,34438650753962317761345107563067642291889973198872),(4,9408974450673028759577),(5,139650929762357),(8,14631403653),(9,487303957835889038578107016753813226061858),(10,11363649242107861999621),(12,14631403667),(13,14631403683),(14,7516725301),(16,2804112281281264459785),(18,9408979014204228296861),(23,17047232693),(24,62870636617056572025176197),(25,9371815286989154263187),(26,76169410730434827995389980),(27,116561655931021),(30,11678236816),(32,15532721526544901382180),(33,25994340245071138465660932),(35,1612353544697692167),(36,954862082686722077),(37,729663412841750553),(38,114912388055181),(39,544988887534764064),(40,968389382096076896),(42,1031440325292630162),(43,968384432145981542),(45,3578997151557035933713),(47,9740061028098951421956),(48,9740205143287027277828),(49,9740205152083120300036),(51,70124191570778093304029317),(53,110511187435616),(55,62870636635070971071570060),(56,8154023897059201384501),(59,8449568162992670687328),(60,900803498022609028),(61,4612231016111485255716),(63,9408596165900206874664),(64,974901),(67,1531292598890307604),(68,69288544848914773775552537743010766854),(70,9334975827192111595653),(72,17047134377),(73,66498742336049359281397801),(76,487303957835889036764718332371164675457054),(78,13577312601638340780077),(79,102266796220445),(80,1823983139865886726),(81,614076597166927524317113876632),(83,1148535015250239645),(84,4612194980717128228937),(85,13423403111),(86,99516271624220),(87,1031441425207042221),(88,8449631219985866236036),(89,111230584086258735179636753),(90,17047691445),(91,1585320401456734217),(92,1657386792527208457),(94,1585320401457348625),(95,106397278479194287239577617),(96,487303126865562620373051041710881246330884),(97,8117553783566880710804),(101,102815948365981),(102,4462664967283018238938338359935072),(105,1135023667215499317),(111,10330320811310509621267),(112,881516070392514679995069865989),(113,100066363891861),(120,117661972979867),(121,9408857408767146664038),(124,3969702806628675575002344205336100402433671172),(125,119989614136321549866778630),(128,10330361346456203501573),(132,3813588059175486948344135645567639285800157188),(134,16711581748),(156,959369537115234437),(157,9187541524126652276905),(162,1252047977422446610),(163,435807185773673309542933856309),(164,13134644792563807830084),(167,14020088513050138386517),(169,959366238378934421),(170,819742003801809042),(171,963857191877664914),(172,963870386419859607),(173,292183471311629576360560050198),(175,113950593614076341609857044),(178,102265051390017),(183,69218862436267560658968708),(184,1409068),(185,2324550983508281131014),(187,1044943977483362406),(191,262470491963644309505755635746),(192,66497819985342022083092628),(193,1333126515751460900),(194,7084364962158684577836),(195,10404346509172259651611),(202,4464621029227231551529),(206,981887535050760355),(207,36573216159653064612380701),(209,8707894651363544571948),(210,37783396506507135253389332),(211,1585320401456832533),(215,8412580083309285474341),(216,77078319118811997477773377),(217,126035018231857714397929491),(218,299617156397791854489147514905),(219,20771641885505120832108639064814682118),(220,623988277804180849720545509429),(221,124259512238235),(228,524944309248168434415839117377),(229,1585320401322631191),(230,1261042532360593416),(231,14228562004),(232,8117409654083744333971),(233,9335047913926361940008),(234,299612018463058492315960377350),(237,8449590678241492107427),(239,95668317397088),(240,117658147291287),(241,1531274456545533971),(244,824258248080424988),(247,10330361344806667583505),(251,62643540793872766990698706634314842136),(255,542281817175320146372903731265),(258,88521357631584),(259,106114550341785),(260,119860458881048),(261,106114550341728),(264,88521223381088),(266,88521223315552),(267,106113677893728),(268,10920981453922304860198),(269,124258908299411),(270,106113677860960),(271,106113677795424),(273,864779649611399265),(274,99517144956952),(275,729669461565677652),(277,1783494180170465346),(278,8707894651365021622436),(279,864774699727937560),(280,8080633273820288024716),(281,106115020029976),(282,124825317342716425280978979),(283,70126036357782601903415398),(286,959372284820365376),(287,9408825868726885040285),(288,70126147164367078200500387),(290,58035117770003944061804588),(293,136902084042816),(297,9297888682611179692156),(298,10920688689159931633669),(300,8707732492637753712773),(304,1139527817404776500),(306,837753101963763736),(307,1067479020399337619),(309,69219342060636069860417682),(311,125905155678252),(315,125905424130092),(318,1031448572972048517),(323,9335169524311380041848),(324,139652205051969),(326,7707882690307532032794962535882874),(327,6004068663643959567901621242634265),(328,106115422937242),(333,1603389780313079909),(334,1324114368627269666),(335,92919941062758),(336,96218610196582),(337,100616656707686),(338,100616522457190),(339,100617059360870),(340,100067035119783),(341,864791196093849625),(342,1261042532360593428),(345,117112149655684),(349,732940295017587030204640067600),(354,8117526754271327133829),(357,125357279060068),(358,2695289),(359,995415372738592796),(360,1531270607113986067),(364,544987237797503046),(369,3969848463933044107413788465882294475675189349),(370,1657386792661942317),(372,7464832940408710992644651044175918),(374,15385147562958699274317),(375,25233924149),(378,1603340297994346537),(379,66800973817955370804969525),(384,124259243827347),(394,102266461053090),(395,8043699249428938686629),(396,15532703507747539623977),(397,139103053308061),(398,125357748953229),(399,17114292368),(400,1076464777097003111),(401,16711360576),(402,13208400243661657137222),(404,4464621029227231617069),(406,105565264355392),(411,10920675176161690656776),(417,111229993817512309664129132),(418,500914421643760207100079347978242447507462),(419,1071982617677865062),(420,97318390276254),(422,106114751733918),(426,1148518520494489624),(431,76472712533407704160846004),(432,56523960527012504185045016),(447,118211795402848),(451,1139532216055037976),(456,69218862391245859177250918),(486,487303957633022843814656816015414491496452),(487,36574359857779036729409561),(488,5111694635776075894001662027694213),(493,2324550987356571828230),(523,1603340848153272388),(524,1783450743219552262),(526,8117540284864371687520),(527,1121523864859893862),(529,819744746271768604),(530,502275550969509189735221492740559246458905),(541,15369789542),(542,981896881100972090),(547,136901680930869),(552,1783483732595408962),(553,1751925545827958790),(554,195728371114020),(555,108312768168068),(556,109412279795844),(557,116009349562500),(558,124805442584708),(563,1603389776487817252),(567,11953868503918762827780),(568,125359560605799),(569,32040223973972566092587012),(571,1765436344710070278),(572,136902083944512),(580,954875284611965060),(581,12987070831176427577376),(582,8117540287062253871261),(585,179226167279687),(586,179227241021511),(587,131406874599526),(588,118210990497894),(589,14362935495),(590,1805968741356404742),(591,1135012669414613016),(594,299617156988159735089160626217),(595,812186592452325406393152118854),(596,98964436025403),(597,98967389151284),(598,111225787599526601201098800),(600,1841997538375368710),(601,1837526928123854914),(602,138550679445549),(603,102266796220481),(604,1769972933713297474),(605,1711436585126076507),(606,1806001730732261442),(609,1751958535203815490),(610,973128469445673671771711619108),(612,124259512262803),(614,36574359961388218787110948),(615,61146779985817524696903957444972232710),(616,112710814679172),(618,702630268662226972),(619,120407396073604),(620,139101106503744),(621,10920693193859070722056),(623,1139532213839986740),(625,1603336998922854436),(628,64380908375745644525223960),(632,131407277744230),(635,138550947881005),(638,262470491963644309505084358662),(640,959366236768223379),(641,15053020599040051159106),(642,567611759503721874787141960905917011795974),(643,30529029805961730265759748),(644,3173047162755119988752),(645,1062977070777532518),(646,138551351525548),(647,8707655931444424056965),(649,32522202727457796615533376603334396060916017995782),(652,106389051204305369654624273),(654,7464206541236014892538159475851270),(655,12396716465226405969936),(657,114912723607648),(658,114912455172192),(659,3006729),(660,7220787909991565470433678442151940),(661,1148522371134931047),(663,136904768675936),(666,267918644973835445682101410525890890516797705836167174),(667,1062975417752035430),(673,2393604136999695111361822189682710),(674,138550948839489),(677,13577312604388931788841),(678,2089063),(682,1139536613565079654),(683,567031248453825798374935379992),(684,815249400700018821),(685,8560320693827207323812),(688,990910129816936596),(698,262470491963644302907209203716),(699,7859155236502054797459),(700,15237506057473788264470),(701,16980287516),(702,12544736282975888711705),(703,277330608654923735874344075280),(707,7933045816480721232024),(708,119311441764448),(712,119311441666144),(713,14020088513050473930829),(714,119311441272928),(715,2292174755704602402217194485432326),(717,864790092890669101),(718,119311307448416),(719,136903762026592),(720,119311307055200),(724,136903761928288),(725,119310501748832),(726,8006792250477536354356),(727,36574359983910066019967024),(728,1711436585059000412),(730,9150562459340244189281),(731,9150562458240732561505),(733,100066899951640),(735,126035018123768025208995866),(737,66498041319215767084171292),(738,14610330273066020192322),(742,139103053717616),(743,12986944727088997072925),(750,12987016787980898795549),(754,990909026748538976),(755,3763342978062366261264),(756,121510733455456),(757,139103053766752),(758,121510732996704),(762,121510330736736),(763,963886878691082305),(764,121510330343520),(765,139103053652064),(766,121509793472608),(767,8449559144798098718866),(772,9298154428528259072097),(773,8154442781860312612961),(774,13577952160616398061616),(775,972895730502123622),(776,13577312604388260913200),(777,2150175607069896720337866078683142),(780,1576312102422495262),(781,139094664052764),(790,120960776274016),(791,120960775880800),(792,120960239009888),(793,138550545973307),(794,60755016450748669288915046),(799,13577312605488510509097),(801,6899902038216967225372),(802,3969686469751628235214570046566183951954739206),(803,1071984269831225446),(805,15235047526),(806,1044959371652808806),(815,6896549161611433551316247430733849),(816,911195506218352655899030241360),(817,484580203275624973057231107908693196324868),(821,8707894634869326946406),(824,8744788135112649056320),(825,56494238589368225162860045810008236038),(826,837768498012233768),(827,9408663719890926346264),(830,7859128216003466666008),(832,1071984269830963302),(833,13577943169909817737264),(834,990911779286196428),(835,4464621031974601498669),(836,9335119974268372779052),(837,1071984267951915110),(838,117659824758903),(839,16040444007),(840,1071980969417031782),(841,128108474212454),(842,128106594902118),(843,128108473950310),(844,136904835899494),(845,140203772993638),(846,136904567357542),(847,1031442525658071142),(848,477897147441575260404673323061),(849,119861063262405),(850,1031441426146426982),(852,1062975417483559014),(853,567040921078020953258503209062),(854,1139532214645293120),(855,118211795796064),(859,109413689352324),(861,138550948823105),(866,37783396483985289161383989),(867,968384433085423718),(873,37783396429933294586724377),(882,842273747243344016),(883,9408681745840482754707),(889,1648379043718709294),(890,1648378493627318318),(891,1121522215524966502),(892,1031427131153162388),(893,107599010176715359255232548),(894,126035128912322157192298546),(896,139101106339868),(897,13577312604388260651025),(901,110629847076477989730943022),(907,864790095776915481),(913,1031439775671165030),(920,13577366650333440639021),(932,9150427332657712267416),(935,1139536612691542069),(948,125908175773859),(949,8117540287062857916569),(951,14351864145614343290884),(952,1139531116542730261),(953,14499438098204019703812),(954,14647012050793696116740),(955,136904567234656),(956,14794586003383372529668),(957,14499519186090680950788),(958,959366238043398297),(959,15089733908562725355524),(960,207996898847158481117142654980),(961,4464566976133883789332),(962,124804368728166),(963,3088681),(964,3514709),(965,3547417),(968,3252489),(969,3350793),(970,71335183677961896250147016),(971,1463728159052103746),(972,262470492258837264976979705860),(973,15385071001765033975876),(974,118211795820646),(975,138551351525429),(976,124258908299445),(977,1026904284635766849),(978,1328622920084013102),(979,802269773363694759718796132377),(981,3219733),(982,3252501),(985,14631403719),(986,3252503),(987,8744788134014546944148),(988,30528955996465789566951449),(989,981896881436475563),(990,121510329974812),(991,2302073),(992,115460667629670),(993,3219739),(994,136903627710566),(995,279803768023161510011229995033),(996,107598862512679231085453348),(997,1139532215987470420),(998,3481969),(999,3514697),(1001,544757697253868390576249012308),(1003,163146333734382680936274844585809190060947875738722388),(1004,8781668110262699606118),(1006,279803768797938281252567457817),(1007,75264081834659612935897184),(1008,3547433),(1009,70126036357782601903390822),(1010,14631403698),(1011,3547437),(1012,106114751766686),(1013,15385039467768126275589),(1015,4464526443736230821908),(1018,3547445),(1019,3383611),(1020,14610379787920023584796),(1022,3350845),(1023,121506639339669),(1024,13134644785966536302633),(1025,756693807639068712),(1026,1121526064956604518),(1027,8707894637618642337836),(1028,1062975419899781222),(1029,136903493492838),(1030,4464643526332030255136),(1031,3187015),(1033,116561118134325),(1034,3252549),(1036,855784545454309478),(1038,3252551),(1039,1139536614504243244),(1040,1062977070777794662),(1042,8781695138458540515430),(1043,3449161),(1044,1135033010379825176),(1045,3187055),(1046,70125113921492577663877265),(1047,140203705983159),(1048,4612231010613926928420),(1049,4612231016111485452324),(1050,1031441426414936227),(1051,8707894643664815759462),(1052,16980336736),(1056,9371905355681153130561),(1057,102266662387777),(1058,136353737048184),(1059,139103590645804),(1060,8560320698771720806533),(1061,3383639),(1062,12138489076939800231958),(1063,3219821),(1064,3285357),(1065,139648849559684),(1066,1031433177661751398),(1067,1026909785281298532),(1071,729668911339962396),(1073,37782510914157414717849620),(1074,17114185831),(1075,36574175336301700571234329),(1076,3514721),(1077,138551351500853),(1078,7933045818130055766118),(1079,12987016787981905764384),(1080,3449189),(1081,842268249416818790),(1084,309520677302483313534431789126),(1086,954852191243370580),(1087,810737003167514676),(1089,864780198695960640),(1090,100066430959748),(1091,34564086254850300066267488124841107589),(1092,1116981777828708472),(1094,729666712316706840),(1100,1134996176338190460),(1101,107602146402471199420227620),(1104,15237560108916392214578),(1105,117108458356764),(1106,968389382095683686),(1107,8117526748223207784580),(1110,111230584099769534061813808),(1111,8117526761969183522948),(1115,119860996178004),(1116,65894279507321682803384404),(1117,4650206322710655636602683293999705275457060888),(1118,986391133604241540),(1119,118761014427744),(1120,102770058275970783453151252),(1122,1139531116207931488),(1123,995415926722871428),(1125,94019519832167),(1127,1135006073418686504),(1129,1031432078418583654),(1130,8449568167940607778918),(1132,1071982616738316390),(1134,963875881360351296),(1135,616563358389612630462206115942),(1136,1071965574106234979),(1138,9335083936124767674470),(1139,12751929368),(1140,990909029164671124),(1141,139104060285024),(1142,68916889258320926755881160),(1143,95668317429856),(1145,10330613559580208341014),(1146,116560715481153),(1147,1026913082406707240),(1148,16040583271),(1149,7859155233203050152083),(1150,12148170884),(1151,106115020062748),(1152,124826092412244734289264675),(1153,9408681751338779066471),(1154,1139541013222342803),(1155,1031432078150107238),(1157,13909331475868269846596),(1159,1031433178601300070),(1162,12987016787981905698833),(1168,62870636635070970534658181),(1170,139654688317464),(1171,534845411969048621400455708724),(1174,126035128889805807785902100),(1176,138550546104385),(1182,139882752658871887297266486864034421155866886753865381580470681616),(1188,140200283398314),(1190,136351723749416),(1191,119860458913820),(1193,17047691457),(1194,120960775757920),(1196,990902429678772320),(1201,108205613125040442998374501),(1207,1139538264443166822),(1209,102262634881069),(1210,119860459012136),(1213,1135013221251776536),(1215,12544222867120810532893),(1220,100617461989524),(1221,990910129816895584),(1222,7969952822025367494789),(1223,299617156803692288304013148213),(1224,1017934476763349170),(1225,136902687375456),(1226,136904768659609),(1227,16643981352),(1228,16979828820),(1229,1139532216054325307),(1230,1139531116745236676),(1231,445709193491759224618117136429),(1232,1121522214451314790),(1233,1062975420436734133),(1234,1121526064956866662),(1235,9297974255401676275756),(1241,14647012061241271173124),(1243,616564265600544713496077836390),(1244,140200282816576),(1247,16979828832),(1249,7416487432919978786868),(1257,106389641527147772022104093),(1259,381157460913991240447317247857715174440985),(1260,14631403702),(1262,990910129817288800),(1263,5030565002197467701726012245295256),(1265,102266661511197),(1272,7516717114),(1274,12544222869319834026052),(1275,1139532214243139642),(1277,463042169349179571497212215443),(1278,14462684238689358585862),(1280,1540295950055694343),(1282,12483231802),(1286,120409074065540),(1288,12953288732),(1289,119860459208768),(1292,1062975420436652134),(1294,1139532215451099248),(1299,616562451879706344231133266022),(1300,139098690584604),(1301,64684910592001032067924000),(1302,1148520721263485098),(1303,1031423832416788613),(1304,10920927381589718278152),(1305,7464833013851139010680759196713006),(1306,140200551866512),(1307,70125667436400930001584260),(1308,574473397570499607670585401508),(1309,97867407704196),(1310,2843498837225973763243398526989708590045200409),(1311,111225344823623436009480237),(1312,3763523139640452431888),(1314,3023145),(1316,279807093454622676578401026073),(1317,995381837633945628),(1319,810731501515186228),(1320,6863008549520194945173),(1322,25234407476),(1323,8117540287063797440674),(1327,13208413752811003355206),(1328,29319587441482592480895001),(1329,1657386792527724591),(1330,12953542768),(1333,138551350435869),(1334,3726625146244608368665),(1336,14631403632),(1338,136354073247864),(1340,567043036882735793081651765394),(1350,119861130395734),(1351,139103053258885),(1360,139104864895072),(1363,102262970974273),(1368,95668317429913),(1369,139654956843061),(1370,139103053717600),(1371,108312969625746),(1378,102262970974261),(1379,4464598511229094764589),(1381,12953510000),(1382,1581168),(1384,3416373),(1385,990910129817165977),(1386,3088741),(1389,138555176788092),(1391,3416405),(1393,3547457),(1394,120410953269398),(1395,64684541936387269961408664),(1396,98966516015163),(1398,9335174023512558084198),(1400,3383655),(1401,124259512311955),(1402,3416445),(1403,8707700969090300878988),(1404,16980336797),(1406,139654688317504),(1408,1711489362825265260),(1410,855786745484271773),(1413,990910679572750483),(1415,17114341559),(1416,115461003173990),(1418,16980336853),(1419,2072685),(1420,7859155246398733312102),(1421,139104060350621),(1422,16980410413),(1424,125908175700070),(1426,12986944728738130567197),(1428,2089023),(1430,14094319715),(1431,125908175700131),(1432,138554371711148),(1434,11544125607),(1435,13135027644716790095908),(1436,267425576998862690459324809241),(1437,1148510821765619737),(1438,99516070953000),(1439,99516070494248),(1440,837758600931737658),(1441,7859114700806403817619),(1442,837762449692139585),(1444,1116958681775538200),(1447,544986138285875268),(1448,16980418733),(1450,8560320693827207323829),(1451,1891643242719313968),(1452,4464643537328488874004),(1454,12544222866020157857812),(1458,4464621025928092917792),(1460,990912329042010260),(1461,17114341563),(1462,36574359911839825651802132),(1463,3416421),(1464,2292174757820739162940200003551238),(1465,1044959371652284455),(1466,84628386424220445135052825),(1468,69218862391235961693569126),(1469,544994935452770340),(1471,4464643547225368592420),(1472,68311061118291729234288742),(1474,8560320698775009566884),(1476,16980222149),(1478,1139532216055365696),(1480,99517413482644),(1485,671102871106412629),(1487,104466155282579),(1489,25233924183),(1490,106115422715932),(1494,99136086609449551411879961),(1495,139654957080789),(1496,9371653134859157119029),(1499,37783433413511580186583125),(1501,111225344864155832655814697),(1503,102816619552941),(1504,1657456070417588304),(1505,12913148740845991256094),(1507,16980344941),(1509,102816619421853),(1512,104466155413667),(1513,93091752708836572814188564),(1515,17047724245),(1516,12618104422856248696854),(1517,13577312604388260847633),(1519,13134568225872584024105),(1520,8449581680390569140357),(1522,68916741670855888258506900),(1524,8560320698775009304709),(1525,124259244089522),(1528,1139531116543770772),(1529,125908712857797),(1532,104466155479194),(1534,8560320698774203957381),(1535,3514649),(1537,544953148775776276),(1543,10330505466592283009044),(1545,841868446055898504834054791188),(1549,76472638606797828695203973),(1551,102762421346442267177754649),(1556,22064667280065436634521622),(1557,4645231397704560354186831107629076),(1558,1031423832416952468),(1559,544986138285875220),(1560,1135043460841013357),(1561,9334975835989278490781),(1562,195720318328899),(1566,12101573072442572177416),(1569,13208400242012121243686),(1570,140203706032315),(1572,139652272201852),(1574,139654889734197),(1579,139102919499930),(1580,990910129817329812),(1581,121510330343571),(1582,10920927384338698674184),(1583,102816485245076),(1584,139650057347101),(1585,139654888595485),(1594,8117346601489669456017),(1595,12618104424505784590406),(1597,64987511328610068534067346),(1598,4464566976134219333652),(1600,17114292407),(1604,12618104419007823659030),(1605,3407993),(1606,13577952118282985660464),(1607,1531291499445788740),(1609,124258908168355),(1610,864793391425650741),(1612,4787133991249287026654715388723333),(1613,1531274456680013844),(1614,959366238043398301),(1617,1121501872815267965),(1619,50780861876043571369492520),(1621,117659958976631),(1624,4464526443736230821913),(1626,121510330073116),(1627,815249400700051589),(1630,139104060350560),(1632,1135009369000779805),(1634,102266796220469),(1637,12987016787982039982112),(1646,9297974263098257735804),(1647,16980484301),(1649,102266662002753),(1650,1139530564975902900),(1654,119860459110452),(1655,138550545227805),(1656,99136086636484344456749124),(1657,10920801280799883427865),(1658,10330613552982870097937),(1660,8412399906884638056472),(1661,1477290084553793604),(1663,1914161240856166448),(1665,125358956970084),(1667,8560320698774204096645),(1669,12544222866021097381913),(1670,279807093454676733519435530269),(1674,13134568224772871004201),(1675,9335119980317432512564),(1678,138550948839547),(1681,693303852728554641983300378632),(1682,7859258841836089974932),(1685,1148520721598955670),(1686,105564995911839),(1687,13135027634266732011556),(1689,1531277205727518740),(1690,1603343596932341796),(1691,7822230220408129495172),(1693,990910679572963476),(1694,1139528917520195737),(1696,1603340847750127651),(1698,116561186037844),(1706,9150652539580336504876),(1711,119860459159610),(1712,186922681524244),(1713,15384998935372285378580),(1715,12987016787982040080461),(1718,186923151433795),(1726,4464621008333893345312),(1729,74960485181075215837495444),(1730,153933775577095),(1731,10920801276951391404057),(1733,7859150744447635071034),(1734,153826074712310752356334116195437035700228),(1735,869296994006310957),(1736,124258908332179),(1740,1531292598890307652),(1741,864785694038827049),(1742,15975209156996300570649),(1743,13171304057792448725017),(1745,6899870508621260685452),(1747,138553096503420),(1748,3726625148993387438105),(1750,777463221004173498805844828186),(1751,1022575349041144902542183407666),(1752,138551418593404),(1753,4464494889400304607251),(1754,12953493616),(1755,11363649259700249575429),(1759,84628386370166254490329113),(1760,102258474131485),(1761,11806353092076257017881),(1763,13577312605488040771629),(1764,13577312605487772540976),(1766,959382182840967301),(1767,16980254925),(1768,990910679707459780),(1772,8449446546009173213228),(1773,13577312601638340780073),(1774,12101528030949210136584),(1775,129665264115498200118591513),(1778,10920927384338698674214),(1779,1711436585126092892),(1780,114861087508179586625798212),(1781,107599010140683813456879657),(1786,99517815881786),(1788,8707894651364685750405),(1790,990912328638914717),(1792,869296994005762100),(1793,207996898847158477818741964804),(1795,13134568224770857803817),(1800,139104864895004),(1803,4464643516984772050980),(1805,139102986543277),(1806,544994935318143012),(1807,107606942218116409841975316),(1808,11363649242107258019859),(1809,114860497212369227316109332),(1810,4464526444837890072605),(1811,981896881436541108),(1812,484603965497956821950978144110462424612892),(1813,13909984504411643781168),(1815,139101979648157),(1816,9335169524312118607992),(1818,954846687443263509),(1821,84628386370172851560062996),(1822,7084364974254185283648),(1823,684615870152744984),(1824,102816485113893),(1827,5940396589418304733257),(1831,864776898751234107),(1832,68916741670855888258367620),(1834,5903665253400882323589),(1837,1139532212296941592),(1838,139103053717532),(1839,954875284611965077),(1841,8117409651884117090444),(1845,9335038892430503157900),(1846,114912388489360),(1847,17047437516),(1849,1135028616427438108),(1850,8449581680390569533588),(1852,10330559509787811454981),(1853,64080595566944165240741972),(1857,4464598511229094699049),(1859,9335119974268373672000),(1860,986392784549593245),(1862,6678482553739794333720),(1864,15385147566806989971476),(1865,10330613552982870114321),(1866,1135028610454421532),(1867,1031423832416870548),(1868,104466155479210),(1869,107606942218116409842016276),(1871,8449599694786998206597),(1874,139103590523037),(1875,973123632967559884220785664006),(1878,4612231013362102345748),(1879,1531274456545304595),(1880,15385039467768126316549),(1881,12544200348022960726041),(1882,93091752708836572814147604),(1883,139103053717686),(1884,2072781),(1888,13134644792563807584292),(1889,8449599696438547783828),(1890,138550612820008),(1891,1067479020399337635),(1893,1139541012483776675),(1895,13134568225872583958569),(1896,9150400307211321622648),(1900,810740296265924657),(1905,1531274456948449300),(1906,4464548962836026728473),(1907,1148522920890761268),(1908,13577312605488040910893),(1909,138551351492661),(1910,207998410152006948694886785030),(1911,13134617770966043172905),(1912,14462679743887837822992),(1913,2924665),(1914,864791196094234745),(1915,9777071615334374490116),(1920,138555176689788),(1921,1139547059999383672),(1923,990910679573217413),(1924,12215287927),(1925,66498963701488990584733843),(1926,76169853763090456987803772),(1929,139654957080733),(1931,8154379719369760850082),(1934,138551351279669),(1935,1044961021390069893),(1937,100066900779060),(1939,138551351410741),(1941,1139541012483850413),(1942,1139530564438958237),(1943,17047724189),(1949,119860459274312),(1950,130307430383661),(1954,1031440871222575148),(1955,8744788135111843749940),(1956,972894623742074901),(1958,1117018610058854465),(1961,7896062250293172306071),(1962,1333157856262234119),(1963,9335083946572611223604),(1968,1116993323170463796),(1969,623990696393527666154492207129),(1972,864793395117391900),(1979,10920765248154238132241),(1980,1139531666634940579),(1982,1116998271979683893),(1985,8560320691627646886052),(1987,837761894030155816),(1988,61662227405367843709190168),(1989,124258908332215),(1993,8117540287063193190533),(1995,68916741670850387210559620),(1998,10920936384940078293000),(1999,959369537115160733),(2000,9335047913926362038324),(2002,139102516117532),(2003,117655865319536),(2005,16980287584),(2006,139104865656952),(2010,84626615338611193600483350),(2012,544750141209182828712700510236),(2015,16980328626),(2017,15495773989153834278957),(2018,614076294640320210781328310420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c489850f1119 0x1eb42298113065e 0x1b2428f883f1076 0x1854232846d0d7e) (w 0x14c404389f50976 0x110c3158627000e 0x2fc57a8adf0656 0xde406588b310d2)) (q (w 0x5c437c892f05da 0x246c45d88c90802 0x2b8c45887cd03ee 0x22ac2eb8911116a) (w 0x24bc71f84ba800f 0x27ea197c91b0df2 0x3262302cb9f086a 0x182401e84f909e6))) (q (q (w 0x6f40e281930316 0x1814446827f0116 0x7b419784fd060e 0xbb4003844503ce) (w 0x1be4065892f0b62 0x175c05f840102e2 0x2bd4464891f0a8e 0x22ec49c88b310d2)) (q (w 0x22c43e681f71236 0x244445588b515c6 0x3f140d84007926e 0x10fc0038929014e) (w 0x22ec1b387331272 0x22c43e681f71236 0x244445588b515c6 0x9ec67c82e6800f)))) (q (q (q (w 0xf8c1e3807d0592 0x2e7c0c78431037a 0x9241b38939087e 0x139c010407d8676) (w 0xb24173865d0306 0x252415e86cd1dd2 0x155c48983c7125e 0x79c0f6807d1d1a)) (q (w 0x24e421f833b088a 0x8612483671222 0x3f14717823f0411 0xe2c499802102e2) (w 0x246c1b388bb000e 0x1f845b787cd03ee 0x22ac4588ae30fce 0x244449c843f116a))) (q (q (w 0x3bcc77740078e66 0x1f618c8fc28043 0x2fe142869317f9 0x10c448d8427045d) (w 0x26fa0d8c8e71272 0x1cf41f48911000e 0x246c48e81b1126e 0x239c2088431084e)) (q (w 0x6c604089171272 0x19bc0fbc28102e1 0x822117c6bf0da2 0x8fe3ad85eb0bf6) (w 0x16ca140c39d0fbd 0x172448a42c98a4a 0x1f2435f86130ebe 0x3b4495889b17b2))))) (q (q (q (q (w 0xa4c1ca813d02a2 0x9244468e171a6a 0x30b46c18b91125e 0xf9c0b88245196e) (w 0x10fc464891f0826 0x24cc19f873306ca 0x22a442583991226 0x22cc43488ab16de)) (q (w 0x24a439c80070822 0x24440d88939014e 0x38bc7c440ed847e 0x345424c88e0848b) (w 0x55c3758923032a 0x34ac3838611125e 0x396c59a8bc7004a 0x2f2c5cf824502e2))) (q (q (w 0x1044076891b1292 0x22c40038b6f0f9a 0x8fc48887391156 0x6c4499833f1272) (w 0x1d7a003c3991226 0x5c44ef838705e2 0x7640b9893c804b 0x239449786c11afa)) (q (w 0x20bc375868f0e0e 0x248c0128929164a 0x1774059860d0a2e 0x1f8456f88690f9a) (w 0x22d445588b31162 0x5c45df8bd10e7a 0x246c218894907fe 0x24e421f88c9123e)))) (q (q (q (w 0x24cc19f873306ca 0x7d41cc89130362 0x1c1f4823f000e 0x1c1f28916800f) (w 0x3b6124882c804b 0x5c412283fb1221 0x9448d843107f2 0xd5449c8007122e)) (q (w 0x136c62e40079272 0x963c7806108ee 0x371a0abc1110fd5 0x2d440b842458672) (w 0xe7433b891685cf 0x24d41d1891d1272 0xcbe48c8007800e 0x3a5a1aac33902e1))) (q (q (w 0xabc1e2438786d2 0x1b741aa870689b7 0xf2c4f843558d7e 0x76e0ed817089cf) (w 0x26ea2abc5cd0eb5 0x373405845cd839e 0x17e424640b18e4a 0x1d6c2f58e86891b)) (q (w 0x12340b846058eb2 0x1d340058c4c891b 0x273c1d2896a8017 0x185622b856a8c13) (w 0x5c217ec2fd02e1 0x2b2c50f42d585aa 0x1af600e89c48cef 0x101c55d4713943e)))))) (q (q (q (q (q (w 0x1a8635081708f5b 0x1ec61d883b70e25 0x744e2839913c9 0x1f9e53287c9943e) (w 0x280c3e483ab0951 0x181c50e44a98fce 0x12a62548abb0eb6 0x287a3e4c3eb1405)) (q (w 0x280c254895b07d2 0x1fae0828c2e8fcf 0x20ee10e85950c5d 0xfbc4e283ab0fcd) (w 0x1f9e50184a912b6 0x2a1245dcabd1372 0x22ee45d80010aae 0x256c1d58403143d))) (q (q (w 0x12a645d8abb0952 0x12a44e2801d09cd 0x1ec4499401d8fce 0x433b401d803a) (w 0xcde02c83368953 0x12a654284a913c9 0x2792273c5f30185 0x12a625489330736)) (q (w 0x5c233bc3ad1265 0x9cc0b8435386a6 0xd461a8817084e7 0x5c2141c28302e1) (w 0x9b40b8427f84fe 0x9d613a817084db 0x5c236ec6dd02e1 0xbfc0b84305860a)))) (q (q (q (w 0x1b86370817085ff 0x5c236fc6df02e1 0xc0c0b8408f811e 0x1ec657b81708607) (w 0xb6a16ec2e105b9 0xb8414542db85c2 0xd3e1a781708517 0x5c216bc2d702e1)) (q (w 0xbc40b8408b8116 0xbee17d817085e3 0x5c2374c2e10dd1 0xbac0b8434b8696) (w 0xbe617c817085d7 0x5c2169c2d302e1 0x20c0b842f385e6 0x21604281708107))) (q (q (w 0x5c2372c6e502e1 0x2efc0b847e79722 0x232663a81709177 0x5c20a3c14702e1) (w 0x22e40b847e98fd2 0x23861708d9a9173 0x5c2473c2e11669 0x221c0b84835906a)) (q (w 0x247e5e88170910f 0x5c2495cc9d02e1 0x3b2c0b8493d9d8e 0x26e678f81709353) (w 0x5c24efcc2d02e1 0x32c0b846f98df2 0x6060c081708197 0x3c9a4f8cf8302e1))))) (q (q (q (q (w 0x27ec0b84a1d85c2 0x24c6170893093f7 0x5c2421c2e11085 0x38bc0b84a659836) (w 0x190e321817094cf 0x5c2534ced102e1 0x29e40b84a399472 0x143e287817094df)) (q (w 0x5c2539cf2d02e1 0xa1c0b840af815e 0x29de6d18170850f 0x5c21e8c3d102e1) (w 0xb840d74a799f8a 0x1436170850c835f 0x5c253dcf7902e1 0xb84147426784ce))) (q (q (w 0x19c63388170851f 0x2cc209dc13b02e1 0x30cc0b84a7d85c2 0xb16162817094ff) (w 0x5c2051c0a302e1 0x21cc0b848e591ca 0x5be0b7817090e7 0x5c2033c06702e1)) (q (w 0x234c0b8466b8cd6 0x14de29b817091a7 0x5c218bc2e1062d 0x6740b843498692) (w 0x2a0658c8170833b 0x5c209cc13902e1 0x1df40b845598ab2 0x2a4678581708efb)))) (q (q (q (w 0x5c20e4c1c902e1 0x37e40b8425984b2 0xce01981709527 0x5c23e9c7d302e1) (w 0x1b9c0b84a959c36 0x1f5e3eb81708dcf 0x25ea54dcf2b02e1 0x3d1c0b842e185c2)) (q (w 0x5c6302817092f7 0x15a2302c5470951 0x2a762fc81330b3e 0x14f42b78ab70715) (w 0x17e4099892b0e52 0x2ada54ec59f153a 0x24f43344a9f84da 0x24f61f58e4e8cd3))) (q (q (w 0x6161fb81851289 0x1c94074884908b5 0x30e0618a9081d3 0x25842018fab1585) (w 0x2bf41da8289153a 0x1e8e3d18a1a9093 0xed4548c39d1231 0x2a8c00089ce9547)) (q (w 0x92a551c39d075e 0xfdc5024aa5875e 0x2b2e13f82b29593 0x73c5528a9d02c9) (w 0xacc7284acf9546 0xd9c09c8a8102a6 0x167c405869d159e 0x2192567caa3039e))))))) (q (q (q (q (q (q (w 0x21241b3852b0866 0x73c54e8165159e 0x2f920b2caa51546 0xe2413f826d0566) (w 0x5960b28f0084db 0x8fc0b88001039d 0xebc1da81651f56 0x14ae2ab8aba82cb)) (q (w 0x14ac52d833f1479 0x1fc2a383791016 0x28140578aad0766 0x1ccc1da893703f6) (w 0x17bc3f2452b82ca 0xd9c295875b1d72 0x27a2295c733140a 0x14ae29583e90af6))) (q (q (w 0x1ca415981531f25 0xe2a424c5a314ae 0x1ca4159815304fe 0xe2c3938a2690cb) (w 0x163424d813504fe 0x12b2513c84914ae 0x255c4ad8425067e 0x2bc18e8e631296)) (q (w 0x4842b683eb140a 0x2cec4328a270096 0x151c1bc81fb0012 0x21240b2852b0e9a) (w 0x7442bb40af8e66 0x28ec1da81531222 0x14aa0a9c3670272 0x2bc0a98a0507d6)))) (q (q (q (w 0xda454040af8e66 0x1ccc0578aa702a7 0x12c44640af8a56 0x14ac20180ae83a3) (w 0x1096201852a815f 0x15de21287bd015d 0x28ec62d8a3d1295 0x28141b3813902a6)) (q (w 0x202c2a3837907d6 0x15dc19f842503f6 0x1ccc1da89190012 0x14ac3a68165015e) (w 0x17c43018d028013 0x2bc212800912ae 0x26842b1869c8013 0xe74057800903ee))) (q (q (w 0xacc39540098a9a 0x6400881d0815f 0x1f9c565838a82a7 0x4e40ce82b282cb) (w 0x14ae2f78010884b 0x153629d855f14f5 0x2655280090169 0x2d647481650ad9)) (q (w 0x3022bbc6a717f9 0x454840c188da 0x240e7824b076a 0x7dc139897c8013) (w 0x1e8e3d18a828d4f 0x2462004c3af0011 0x273c4ed87bd8002 0x21961cd88849093))))) (q (q (q (q (w 0x7dc513c6dd0cdd 0x14cc07e8552947b 0x39e40e583cc8a67 0x30bc0da81f302ce) (w 0x22d43c588a915e2 0x2b7c75788b310d2 0x6d639687391156 0x26020a9c01b02a5)) (q (w 0x452643cd803a 0x454449239246 0xacc6c84981926e 0xfd4004810c949b) (w 0x17ac1674a5787e2 0x2a46744815294f7 0x3de0a080f702cd 0x277a0a0c1d70c31))) (q (q (w 0x277a54ec36b0242 0x2a8e09a8a930e4e 0x4cc08f8bb11395 0x9bc0ed4aa58262) (w 0x381c7a4875483b7 0x2b445b78af50702 0x2b3e200895e9597 0xe8c1ce8c811ed1)) (q (w 0x1d6a568c9611282 0x77a56bc74d14f6 0x1ff42594327864e 0xe6c7b44ad9881a) (w 0x4488843f1282 0x29ee3a68a7a95bb 0x284656e8a111289 0x22f41a480670079)))) (q (q (q (w 0x32044b04067832e 0x23020cbc9411422 0x28460858bd30ea6 0x2dbc40086d51bcd) (w 0x1b0c5db480195ea 0x12c33e46c38e86 0x19f60968121026a 0x1f344558b6f1465)) (q (w 0x228c4a847439162 0x250c49e88a3832e 0x1e1416b8b80927b 0x4b4090867d078e) (w 0xe2609c83670712 0x3b0441984e31dd9 0x1e16364870f1a82 0x255a3b0c2f10ec1))) (q (q (w 0x35c45186f90f0a 0x1f9c124885f057a 0x24f409c838918be 0x254446682af067e) (w 0x2dbc45a87e1032e 0x1cf445887cd1156 0x2514568895d12b6 0x10044514389815a)) (q (w 0x24fa1c4c9450712 0x3e9478e493d9e3a 0x24fc0cb895107fa 0x28a21c4c9450712) (w 0x2dc44624a29832e 0x1bc437685110b72 0x1b6c383870f129e 0x23164a388cd0d7e)))))) (q (q (q (q (q (w 0x186a519c3f91289 0x186e4a28acf032e 0x10643d481150559 0x370c12a87750ede) (w 0x35c1cd8911066e 0xadc42f8299052e 0x23341248271050a 0x2b8c30d8197128e)) (q (w 0x1cf445a87e10f16 0x2b444ae8a33127e 0x251449d83350712 0x24fc1b283990716) (w 0x23144ad41159466 0xab44a5847b0cde 0x10046e18e3b12be 0x1e2c5718389066a))) (q (q (w 0x1cf445887cd116a 0x9c4324822301ea 0x4b448889450cfa 0x28cc49f819712a2) (w 0x7a4568895d0c36 0x2504519893f022a 0x217c3938a92822b 0x1f9c4ef86dd153a)) (q (w 0x1be44a183eb12be 0x4540cb8951128a 0x257c65a884683d3 0x24fc1fe819712a2) (w 0x7a608a894503d2 0x7dc1b2816f0e55 0x157453781368447 0x250c7c5853d0abe)))) (q (q (q (w 0x2a4c111893f07ca 0x32d209bc19712a2 0x1d7c78e422387fa 0x192433e893f0446) (w 0x25140cb8951026e 0x2cba09bc1e9022a 0x4dc4a0422386d2 0xfac3b48942826f)) (q (w 0x14ec0f489450cfa 0x65c4a886df129e 0x45409b86dd12be 0x45409b86dd127a) (w 0x24fc1fe88a2822b 0x32d42b64137928a 0x25844a4894083d3 0x250c62f867d05ae))) (q (q (w 0xe245bd83eb0492 0x28a44af811512ae 0x2544568895d128a 0x255c26a8137032e) (w 0x4de514895f022a 0x256a0cbc53b0849 0x1cf44ae43378d9a 0xcdc4ab442595a2)) (q (w 0x2b219bc137022a 0x10944558b6f1d9e 0x255c1c48ac7127e 0x2b444ae8137022a) (w 0x14f402a40ad866e 0x4de0eb816a822b 0x18ca19bcba50159 0x2b419b894311fe))))) (q (q (q (q (w 0x1982056c8a30e9a 0x1f3445987cf19f6 0x259219bc45f1162 0xe2621f83b7167e) (w 0x25a2212c3ef1b81 0xa7226acdc11c02 0x60c17a8d410f4a 0x22ac3f08b6f0432)) (q (w 0x8663668257116a 0x225c383855d8e7a 0x1b3419c831916f6 0xebc560455f84ae) (w 0x2b041ff80088c37 0x3122319c61b144a 0xa2431980ad0802 0x2b04004861b144a))) (q (q (w 0x186e560892502ba 0x18ce4208bd71585 0x92406b87850579 0x24ac7cf813903a2) (w 0x100c1f580ad1412 0x22c43f08b6f0f9a 0x2b0c39e88b51156 0xcfc2a3890d17ae)) (q (w 0x18cc55e8091130e 0x186c55e855f0c36 0x2a52319c091130e 0xe6c4f546618bf6) (w 0x2a2c00089390edf 0x2b2319caaf0c66 0xbc5124217842e 0x2292319c633005f)))) (q (q (q (w 0x297409e8a99036a 0x4145b28c03185e 0x2a2c2f585c103e6 0x3c4c5d78e6f015a) (w 0x291c3ad8eb90b92 0x186c0488987157a 0xb9a0dac3ad1272 0x1d6c78980ad07fe)) (q (w 0x6d60da8a250c66 0x2a2c0fb8aa51b05 0x100c0008401015a 0x1ccc21f876f1272) (w 0x2440da8ac30c66 0x3184017c02f0c36 0x6d60878d328123 0x6d46df81f30f4d))) (q (q (w 0x205c2dc8e6f11d6 0x1dfc35f85c50d96 0xd744d986590cb6 0x96c71083810e3e) (w 0x272c0818a47121a 0xb9c55741b5805e 0x247c429801f036a 0xe8420d80331272)) (q (w 0xfbc2028a251412 0x1e2c56f8b6f07f6 0x1cdc45a88ab0fea 0x2b0c01789cb0102) (w 0x7e55e89eb0122 0x254c51283a90511 0x272c6318bd71582 0x7e4f5801f005e)))))))) (q (q (q (q (q (q (q (w 0xce19c86d10c21 0x3cbc005c00b1585 0x7c056802f1396 0x2462fc80ac803f) (w 0x10ec46a8be90d55 0x6d648786970546 0x261c4f5839f1565 0x2c01789cb003e)) (q (w 0x2b2005c02f1396 0x2f6a00fc4051332 0x17c0fe85190b8a 0x94407d87730f1e) (w 0x11940ea8c3d05a2 0x21a43e788ab15be 0x1cdc45887cd1166 0xffc2bd402f8102))) (q (q (w 0x3ee06580ac80bf 0x9ac08d853d1a49 0x2e40b641fd88f6 0x4c41e840b983f2) (w 0xa2609380ac84d7 0xb463cf848d1e39 0x2a108c2110159 0x1ccc1d7896b00fe)) (q (w 0xea62f5897480ff 0x2b21e8c3b500fd 0x100c1e38977014e 0x244c1e8843f0002) (w 0x25ac1cb8966814f 0x30a053c985014e 0x29c00540c398b6 0x4ce09980ac814f)))) (q (q (q (w 0xe2c22f82491d81 0x9d453b441b816a 0x288401a896a891b 0x166e2cd89c88a33) (w 0xc7e005820d063d 0x17e61a4827505f9 0x2a30dc7650015 0xbc4c146338ece)) (q (w 0xf344be897112ee 0x3952017c96d11a2 0x287a1eaca3507aa 0x238450f46ab8066) (w 0xf543b34765866a 0xc7e091831f0016 0xf5650786ab1445 0x288a355c1a11495))) (q (q (w 0x221217bc9af05ee 0xdd41b9831f06da 0x96c5138856863f 0x26ba3b7c4570492) (w 0x4344e3477f880e 0x17ac2fd8a8c8f0b 0x17de2fb8a168f4b 0x33b23d4c923141d)) (q (w 0x44bb48419c4a 0x210453a485392d6 0x17ac16787cb0f4a 0x7a167c74d0b92) (w 0x1a123e5ce1d079e 0x562342cab50b42 0x38e0ee80e31316 0x26ea0acc99f1381))))) (q (q (q (q (w 0x26d20eec1050206 0x288a420c9c11d36 0x11fc0d1485f9302 0x11fe15386808347) (w 0x2a340cb290015 0x1b6c342469b8d36 0x17c405646db997a 0x1aae35580ac8be3)) (q (w 0x1e82451c4a90e25 0x17cc05648c58a76 0x23561fa8a04919b 0x192632482711709) (w 0x2b2404c8091425 0xde47b041c5838a 0x23fe218800a91c3 0xc12486c2d707c5))) (q (q (w 0x23844f34315862a 0x244674480ac91c3 0x231e16b88c70eb5 0x14ec2d085e90ad1) (w 0x15a469d81649247 0x5963948164924b 0x2a495cc450015 0xe6c4f0493996d6)) (q (w 0x143e1a4850e9277 0x19723e9c7d313f1 0x1422270c4dd09c2 0x174607816b01b2) (w 0x14261fe85cc81b3 0x204444887a70e15 0x104c28a84530962 0x1c3c3838611082a)))) (q (q (q (w 0x2b8c0fd833f1b86 0x22ac5b788b50f16 0x1cf445887cd17b6 0xf2c47883da8e17) (w 0x134406787d6927b 0xf43e98b9f011e 0x2b41ef8a9109ce 0xdb44a488bb0b92)) (q (w 0x276c31380f50206 0x5740e381d9055a 0x104448f81fb0796 0x143c43e47d38016) (w 0x2f2c4bb86bf173e 0x276c6f28707015a 0xccc187831307f6 0x104448f87d3127a))) (q (q (w 0x2cc45a87e10f16 0x22cc43488b10f9a 0x722287c00b0e7a 0x276a0e4cb9f031e) (w 0x29fc45c81ff06da 0x21f4045827505fa 0x25dc19580cb0392 0xfec6be880d015a)) (q (w 0x7260fd80810a1e 0x35f44bb839913b5 0x7fe0e489bb03f6 0x69e0ec81a70559) (w 0x1ffc27d8d2d0609 0x1afc1c5875f1e2e 0xc4c15b87070492 0xcfc0d383db061e)))))) (q (q (q (q (q (w 0x10fc4ed839912ee 0x2fe405983cb11e2 0xd9c208800b123e 0x2b45338e7a8167) (w 0xd9c0ff84110166 0x21a43e681c91376 0x22cc458878b0fc2 0x228c47a873d116a)) (q (w 0x22da059ca89087e 0x299c10a80851cd6 0x18cc51a83fb015a 0x2c47a80b30b9a) (w 0x2ce54185091512 0x2a1c00488130219 0x2a059c43f0166 0x73c02441c98ec6))) (q (q (w 0x7fe16a8a2c8093 0x7fc558808d116d 0xc7c43e822709ce 0x2c47a86e70196) (w 0x34c2e6408d9252 0x2cc02480ad011a 0x1e9c3a14049887e 0x114c0508811111e)) (q (w 0x1241fc85cc811b 0xfe41fe8f448093 0x2432024c0490b9a 0x320400540a18376) (w 0x2c77387668167 0x89e67183fd01a7 0xc3e1ef8a350015 0xf6e01e8a351609)))) (q (q (q (w 0xd2404182750609 0x34c42140a5814a 0x1c3c2728b4e89cf 0xcfc6b385150c32) (w 0x22c43e688b310d2 0x44a260c5d50982 0x15442df802b01b6 0x2b7c298874b1a66)) (q (w 0x207c7528cec89f7 0x143e310860c8a13 0x1b04284c5091381 0x166452f89268bab) (w 0x1b6430989bd0926 0x1bac4da87070baa 0x235c4d8876d115a 0x220440e89ab1392))) (q (q (w 0x245c46b84530832 0x1f344548af10002 0x22cc43489151162 0x35f220cc00b14aa) (w 0x1112249c4130a1e 0x130220ac1ed082a 0x124c20c849d10ba 0x105445887cd11ae)) (q (w 0x21a448a88b515c6 0x10660058a551166 0x1c8438d81871b59 0x21742a887c3093a) (w 0x1fdc26084e510b2 0x24544558adf1152 0x15420c3c8b310d2 0x12f436c85310caa))))) (q (q (q (q (w 0x2f0c2a8449390a2 0x10ec33744c1969e 0x130422f86551382 0x60c124849310ba) (w 0x1acc35f89b11bb6 0x194439681b28927 0x1b6437a802b0226 0x22443a58d330982)) (q (w 0x13f442e87af1102 0x124c24e84530962 0x1c3438786b3030e 0x10642088d7d0c42) (w 0x235c4d88001122a 0x21a44558adf0fc2 0x105445887cd1166 0x228c52a88b515c6))) (q (q (w 0x139c0248227087e 0x26b457483e912ca 0x35f2089ced901a6 0x228c76c8187991a) (w 0x44c30f861d0016 0x295445887cd087e 0x179c15d411392ca 0x1e346a081b3899e)) (q (w 0x146c5b884530d82 0x104c22086291996 0x35f431186828833 0x172c42389c10832) (w 0x235c4d880010b92 0x21a44558b6f0fc2 0x259445887cd1166 0x295445a8ae3082a)))) (q (q (q (w 0x2b943948a728833 0x270c4d5814d10da 0x207424a82d9137a 0xada16cc9b5122e) (w 0x195406d8779052a 0x15442df802b0f5e 0x14c43a58d3309f6 0xa6415d444195be)) (q (w 0x11042e2879105b2 0x13ea14cc8d71362 0x27f427e84418f56 0x26c400085d50532) (w 0x10543f088ab11ae 0x189c6b388b515c6 0x21a43128517017a 0x6ca14cca551166))) (q (q (w 0x114c3d5878d09f6 0x189c20a800113fa 0x6ce3128517017a 0xaec22884410f1d) (w 0x1bc4377831105b2 0xa646a087070366 0x2b8c46b89b10002 0x22ac5b788b50fc2)) (q (w 0x2f46b388b10f9a 0x22cc43486250a2e 0xfa420c850914aa 0x3b644e4896515d2) (w 0x89c21f81131146 0x139c06989ad0092 0x12400089170956 0x215c09188c881a7))))))) (q (q (q (q (q (q (w 0x27fc3d186e707b6 0x211c4ff87a3063e 0x2a6c05283c08227 0x22140ff8a6507b6) (w 0x2124211831f0dce 0x44a052c0ad139a 0x1e8c065831f03fe 0x292089c84713fe)) (q (w 0xf941fd843f07f2 0x1ccc06980a58016 0x3d42e481808367 0xa666b08d6d13de) (w 0x183419f83a51005 0x32c21886e70246 0xcfc0c342d98302 0x61c1d28968830f))) (q (q (w 0x172430f861d05b2 0x400388b10f9a 0x2b404087390016 0x24020c3c04907f6) (w 0x13f43b985310b7a 0xe9433a42d988ee 0x36ba1edc3111bca 0x34cc2de89f506fa)) (q (w 0x20bc1ed84fd0a62 0x1c3c37586b30d96 0x18ac0f684430e1a 0x1f3445a87e11152) (w 0xfec05682991162 0x2b7c4598869122a 0xf6e04087391156 0x20432284cb05b1)))) (q (q (q (w 0x1664481860e85b3 0xbc4bc8675029a 0x185c0ec83a51afa 0x34c00581b3000e) (w 0xbe02480010e66 0xb641998b290889 0x2b8c4548db7005e 0xa645b788b50fea)) (q (w 0x78c4598869122a 0x20439c88ab15be 0xf6c28a86210c9e 0x1c1fd80ad030e) (w 0xf9400581b30002 0x154a017c04901a6 0x2b7c017872106fa 0x12404087391156))) (q (q (w 0x34c1f281b3030e 0x44c64089f6805f 0x6cc1f2843f005e 0x34c1fd80ad0016) (w 0x61e1d28f54805f 0x1f840c383f9005d 0x1c0408739116a 0x12400080d30366)) (q (w 0xf02017c43f1146 0x22c0de83d70bf2 0x226421a84311562 0x1b9c3b381ff04a6) (w 0x6ce18f87330196 0x24dc503800b07f2 0x421f83e5005e 0x34c1fd80ad044e))))) (q (q (q (q (w 0x6cc005402f8092 0x24dc1fd80ad0d76 0x34c21f83f90002 0x27ea0d9c049044e) (w 0x2e7c216842f1562 0x1b9c653818085b3 0x182199c9690196 0xccc19f8c5d02ae)) (q (w 0x44c262878f074a 0x22d43f083e508aa 0x400388ab16de 0x332c42385cb012a) (w 0x2b431385c91146 0x10fc1fc800b07f6 0x20439c88b310d2 0xcca04ac1ed0092))) (q (q (w 0xe941e0c11304b6 0x189c2e4809507ca 0xfec056843f03da 0x20439c88b310d2) (w 0x124000800b000e 0xe94003409587f2 0x1dba0f6c0490002 0x6418d897508ba)) (q (w 0xfe42f98607151e 0x6cc0f683fb015a 0xf941e0431b81a6 0x1c21f81ed0636) (w 0x2b41fc80010016 0x6cc02480d307f6 0x34cc14a8ea683db 0x1e4c26284530a06)))) (q (q (q (w 0x55c03080250f1a 0xcfc15b8c5d016e 0x2dbc69a8adf0002 0x941d28332804b) (w 0x44c451818703aa 0x22cc43487e1087e 0x22d41f28299012a 0xfe40058001000e)) (q (w 0x20439c88ab15be 0x9602483fb015a 0x1e343b9829508a5 0xadc15e80610f1e) (w 0x40c38517067e 0x228c39c88b50fc2 0x358c08883a512ea 0x17cc05e862503c6))) (q (q (w 0xa6401285c90c0e 0xfe404a81ed07ca 0x2b4000843f000e 0x21a44558adf07f6) (w 0xbc04087391166 0x9602480d30366 0x1ccc06980a50365 0xfe43c24025804a)) (q (w 0x25653e856c805f 0x1e12052c407157d 0x2c3c00540b7880e 0x100c18f80ac817b) (w 0x47c44c40d399c6 0xdd406141118262 0xff473989808187 0x219c52d411387f6)))))) (q (q (q (q (q (w 0x15b42418010830f 0x22c11885390226 0x260408880c31132 0x1e7c1fe83f90196) (w 0x44e1fd80ad087e 0x30a20f1c6e513d1 0xcfc3ee87c70ae6 0x296c2d183c883db)) (q (w 0x2a5c24f821503da 0x92416281e70226 0xde444c8275119e 0x4440618ab70ade) (w 0x10fc3cf80cb1302 0xff41fd80ad07f2 0x33c04582fd1576 0x30c44c82c503c6))) (q (q (w 0x32c1fe89810222 0x2b41fc843f0f3e 0x221c135411387f6 0x8c41ec83d71b4e) (w 0x44406188990116 0x34406781130196 0xb140e181e30192 0x44406188990116)) (q (w 0x1e7c06583fd1302 0xfe41fd80ad087e 0xff44c085471d2a 0x13cc01f40c387f6) (w 0x19478684ed110e 0x1b940c089490862 0x2264045831f0016 0x2b4065825305b2)))) (q (q (q (w 0x10fc3cf80c313d2 0x1961fe83f907f6 0xf4061c1ff0015 0xc3a067c18b0193) (w 0x33c1fd80ad063e 0xfec056831f07f2 0x18dc31c80f2819f 0xf470386570cea)) (q (w 0x14ec5f88dfd08be 0x2c6c53386bf1abe 0x26fc0128d3d024e 0x27fc39b88ab16de) (w 0x28144fb8081108e 0x2b4067837907f2 0x2c03283e507f6 0x940bc862e819f))) (q (q (w 0x28144fb88c9024e 0x1d6c03240d1841a 0x3cc5478a3a81e7 0x344373831f0196) (w 0xfec0568065019e 0x2c1bc83f907ca 0x8fc01289348197 0x54a067c0490002)) (q (w 0x32c3ac86e115f2 0x1941fc83fb015a 0x32e3008a9480cb 0x369a068c6df02a5) (w 0x1bac30d40f38bd2 0x2a4a089c7070223 0x4024815d01a2 0x49e47780ac81a3))))) (q (q (q (q (w 0x1a720c0c5ef02a5 0x7f20f1c6f70b4e 0x2e6c1c540b18162 0x7b62e48ced0f4a) (w 0x7f67d58eb9059d 0x16843b541ff8eb6 0x10ec03b87d88463 0x94e0248a1480ef)) (q (w 0x2382026c0c70099 0x24534426b8012 0x1fe1d9807e852b 0x2fa0cbc367032d) (w 0xdcc0ce40bf8876 0xa663968b7e833b 0x17fa162c0270f01 0x16ec4b342cf8e52))) (q (q (w 0xc3e2ec89d285b3 0x19a2140c3b30501 0x113c3cc431b84de 0xcce29e8a6e863f) (w 0xa3a0dcc1b91e39 0xdcc540428f80ca 0xbb62f082ec8783 0x263a168ca1d05a1)) (q (w 0x2453c43d788ca 0x5660ac878487b7 0x4221f2c009078d 0x96c56541099402) (w 0x1056213800a87fb 0x2a20cc4210015 0x10dc00544218872 0x109e214800a8847)))) (q (q (q (w 0x2a214c42b0015 0x10cc005442b886a 0x63e0c780ac8017 0x2b20c8c1910159) (w 0x62405641ab8356 0x62e0c580ac8313 0x2b20c6c18d0159 0x64c05641ad835a)) (q (w 0x10b630180ac8327 0x2b2047c08f0159 0x4740564125824a 0x47e08f80ac823b) (w 0x2b208bc1170159 0x834056420f841e 0x84e10980ac841b 0x2b20d4c1a90159))) (q (q (w 0x4c4056412f825e 0x48e09180ac8263 0x2b2045c08b0159 0x80c0564085810a) (w 0x80610080ac8407 0x2b2217c5ed0159 0x85405644318bfa 0x81610280ac842b)) (q (w 0x2b20dfc1bf0159 0x70405641c38386 0x2b60de80ac8383 0x8820cdc1a10335) (w 0x68430541bd8342 0x88637581c88343 0x1340e244338e0a 0x2554102803c886b))))))))) (q (q (q (q (q (q (q (q (w 0x45c44144378c5e 0x23e431944398246 0x47444144418392 0xd244164443825e) (w 0x149406a4453807a 0x22c246803d042a 0xd240ce888300da 0x1b60c5818f0326)) (q (w 0x1cc292808501a9 0x12360b88a2280e7 0xefc4d7874d10d5 0xefe0ae824b08f2) (w 0x1e243ad85c91181 0x42c43b88750fea 0x184c30e8a628927 0x1f340848cf51936))) (q (q (w 0x1fc44258bff0f12 0x285c1c087ed0fe6 0x1c7c38e846d08d6 0x34d46a089930f8a) (w 0x124c5ef86590cba 0x282c47183bf1446 0x42c12d8a1f0102 0x11e44b58da9141e)) (q (w 0x288a084c24b135e 0x42450f86c9162e 0x424191891c8213 0x1bac208861a8213) (w 0x1cac07883de8647 0xdb4326838f01e3 0x1ddc29787df0936 0x11e42a3843b0d32)))) (q (q (q (w 0x92c4d7874f0f3e 0x20221c7c1091436 0xefe21d8af30ce2 0x19c418d81a31105) (w 0x220c14185768347 0x68c0c983e305ae 0x68e21d8699077e 0xbcc16b80e90385)) (q (w 0x1e541f185c105e2 0xdb426981931f16 0x79c07a886281d3 0x13cc0c781c10386) (w 0x1e5422f8037156e 0x19c418d8a39134a 0x68c507851701d2 0x10ec2a38a1f06da))) (q (q (w 0x29ac3cf8a1d1446 0x1a6412589af0e9e 0x273c1c781091436 0x63c26840e98882) (w 0x68e07484d88213 0x212c0f588611995 0x118c29a861309fa 0x1b2425681490976)) (q (w 0x184c42641498c72 0x444382438f894e 0x27b447f838f0d9e 0x21d4192814914ae) (w 0x282c43d88c3113a 0x68c51185a7123a 0x283c24888dd0a2e 0x163450b8a1f0b46))))) (q (q (q (q (w 0x273c07482530b3e 0x52647184b1102e 0x2eb41c7c47912d5 0x124402d81490f9e) (w 0x168c507858d142e 0x167c2d3891d143e 0x150a02dc0e904a6 0x286a0a4c1eb0c2e)) (q (w 0x25ac35f86c90276 0x2eb404e8a6308be 0x15e4411889319e2 0x24740a4805b0de2) (w 0x145c0d18a230b4e 0x124450f88dd0b3e 0x163450b85a3141e 0x4ea02dc0e904a6))) (q (q (w 0x27604e8a630d7e 0x31dc192848b08e5 0x22744258af110d2 0x58c4b5809d1126) (w 0x37745d6845f004e 0x288c2d3891d19e2 0x23742cf85170346 0x168c5078491143e)) (q (w 0x3a4129858d142e 0xc24386409d9436 0x209c57888970cfe 0x27209dc6f11046) (w 0x288c378813b10f2 0x23742cf85170346 0x168c5078491143e 0x3a4129858d142e)))) (q (q (q (w 0x4ee47f861a813b 0x68c51189cf1946 0x1b3c2cb817e8293 0x1c1433f870d0c82) (w 0xc940a486eb0cf2 0x212c578889718ee 0x282c4718823104e 0x167c28b81a31446)) (q (w 0x283c2488a1f11ba 0x163450b81430b46 0x3a412985a7123a 0xe9c4b5409d813a) (w 0x247402d809d175a 0x124450f859f0b4e 0x163450b85a3141e 0x16e4e780e904a6))) (q (q (w 0x1a645aa80951349 0x86c3f140958012 0x126c21d80170a7a 0x3a4129858d0b46) (w 0xa3a00bc05b0d32 0xa0c4d783d5148a 0x287c24389a1012a 0x168c507859f0346)) (q (w 0x3a412985a7123a 0x904326409580b6 0x126c02d86990876 0x3a4129858d0b46) (w 0x25411e89a0813b 0x16c0748253090e 0x25400b8882812b 0x5e23c896b013a)))))) (q (q (q (q (q (w 0x25621685f11425 0xa4c375873f0d15 0x1f6c44a82b90e0a 0x126c471825b0a0a) (w 0x16c2cf85170b1a 0x288c00b8a1b0d92 0x283c02e8a1f0346 0x94c2d3891d0b46)) (q (w 0x367444f405b81d2 0x241ea876504ae 0x283c399805b0f0a 0x167c2d3891d0b46) (w 0x5c50d80e904a6 0x394200bc38f0346 0x94c44182b3023e 0xf8a02dc01701d2))) (q (q (w 0x27616b819d0326 0x50e47f83210275 0x52614480910add 0x2da20b1cb691425) (w 0x5c34e417f8be2 0xdcc64a421b8882 0x94c69d80e71106 0x92c4d7801701d2)) (q (w 0x16a073c1a31446 0x29ac3cf8a1d013a 0x39c12589af0346 0x120c0b1405b8436) (w 0x3a4129805b0076 0x29ac2f8403b802e 0x94c01d84f31426 0x92c4d781a301d2)))) (q (q (q (w 0xec220880a8077 0xaca01dc0e904a6 0x1e7c50e83c10262 0x2542b3405b94d6) (w 0x5c074825300b6 0x26bc535803b0882 0x284a02dc1a30496 0x16c2b7817f085a)) (q (w 0x68c074825314d6 0xec12589af002e 0xee1448560802f 0x288451184090069) (w 0x2442b4405b802e 0xf8204ac5a10512 0x712073c1c105d6 0x2292074c443010a))) (q (q (w 0x2140e04163827a 0x86e1cd89ce8347 0x144c4d78241923a 0x195c38c871d0ce6) (w 0x2dbc49682ed1b32 0x238c39e88ab15be 0x5c51086c91416 0x27b2125ca1b08ca)) (q (w 0xfbc3c242eb813a 0xc963258c928643 0x2afa1c7c11b17e1 0x54c50943a791aa) (w 0x126c2e08580877f 0x21042e643c18f66 0x10a4213803c87ab 0x6422d861488e7))))) (q (q (q (q (w 0x168409680110036 0x402444798bd2 0x121e2b28e5e8093 0x712245c00d1f2d) (w 0x117c14c4491863a 0x196c35a86d68927 0x249224ec7a70cba 0x3162253c1330122)) (q (w 0x124a258c1330122 0x1ccc6c1856b0492 0xda4134838a8927 0x130626e831e84d3) (w 0x27a2265c4910291 0x63c1ef44cf873e 0x139e0328a2289bb 0x9f422d44fb876e))) (q (q (w 0x13ec4e445038a82 0x133c51144fb8762 0x1a9413d89c900ca 0x1414267885e8a0b) (w 0x2ab427d898514b6 0x1944e444fb930a 0x22c09181c48a0b 0x143e34d861a8a13)) (q (w 0xc6410c88970489 0x148406a45138e6e 0x1b7c12c406980d2 0x32d40e242598506) (w 0x296c12c8f630262 0x64c44c8da700d2 0xdb404e8291031e 0x2141a983a1126e)))) (q (q (q (w 0x13b40188304813b 0x28c2018c08309f2 0x20e02e873b0f0e 0x30f212cc6e90a15) (w 0x14aa166c05d059a 0xdcc43f44ed8c02 0xdb44d5437386ea 0x1d6c285c0650d76)) (q (w 0x1941b980cb0a56 0x10fc00082530a16 0x10fc000825300be 0x11f4474405f8a16) (w 0x266c129447d8262 0x17c4d6850b0002 0x142c3ad8065087e 0xd9c1b289cc80bf))) (q (q (w 0x1d6c4f483eb00be 0x2ab2285c05f06ca 0x162c4c6452187d6 0xd941b385448a57) (w 0x412984ed00be 0xdac0e8850b087e 0x17e0ae805f06d2 0x402276c36b19b9)) (q (w 0x341c276450b8f7e 0x7cc027452f8e4e 0x14c620a861a809f 0xf229ac53b19d9) (w 0x62c1ef4543810a 0x3ae44668d028a8b 0x6440e145518eb6 0x49409987a28ac3))))))) (q (q (q (q (q (q (w 0x15462a88aac8acf 0xf8a2b4c7591559 0x1b841788d03117a 0xd9c62f85590ad2) (w 0x1f9c2a883e913fe 0x3c5c3b04569955a 0xfa420889ff07ba 0x32c1c586a71afa)) (q (w 0x24bc3d181f100be 0x2aac21f87e70ad2 0x15445568aa90012 0x32c58a8d0283e3) (w 0x231c0ce4569955a 0x46442b83e913fe 0x7c42b487a30252 0x4a621f8aad0aa2))) (q (q (w 0x1e8a0f8c42b0a89 0x27fa2a2c43f1276 0x100c094455187d6 0x294c4338aa88ad3) (w 0x2455584a70b3a 0xe2c124892f12fa 0x15a421f856706ca 0x27fa2b9c39b0a8a)) (q (w 0x35f420883eb09ba 0x15cc0fd897d1552 0x1f9c1c5827f03a2 0xe6c49785690ace) (w 0x24555843f06ca 0x1a8c72845738252 0x23ec0ba817f0ad6 0x1544006c00d031e)))) (q (q (q (w 0x5942b9812907ca 0x15462a2843f0ace 0x215c09c852113fd 0x10fc2b387e70aa2) (w 0x100c2a281290e9a 0x17c49741298252 0x15a42b383b10716 0x4a621f812904e6)) (q (w 0x15ec55645218802 0x10fc49d87a30a42 0xf2094c12907fe 0x2f44f045218426) (w 0x10b404781c48a8b 0x159e287803c8aa3 0x11322b4c2130406 0x12422b5c03d0426))) (q (q (w 0x129c04880b50b3a 0xd9c06144918266 0x4a41658a1a894f 0xfbc49c8a048253) (w 0x15ce23986328597 0x17e22bbc5eb1075 0x27022bcc00f05be 0x151450d812900ca)) (q (w 0x15161108dc88253 0x16362cf80910c5d 0x2442d082890995 0x39e0c580e68997) (w 0x6a44748ab705f9 0xf841ba81ad0356 0x6a648f82d50186 0xdfa0d6c41907b9))))) (q (q (q (q (w 0x1a6c0ef414d829a 0x10bc218801083bf 0x10ae215803c8b33 0x28822cfc065002d) (w 0x167e2cf85a780ca 0x9ac1da84011441 0x6e22cfc59f0f0a 0x96c3a688330b92)) (q (w 0x167c1088129143e 0x1d1c56c459f92d6 0x1d542d8846b0e8a 0x16ee57a8b6f1bd2) (w 0x167e2cf821b135d 0x7c406185430389 0x129c0f8803c8a87 0x10bc2188cec8b7b))) (q (q (w 0x172e2cf80650b7f 0x175607d818f10fd 0x7140df808b0d76 0x1943a682110b96) (w 0x3ec35d45cb8b3e 0x172c091811710fe 0x48e2cf80650e9a 0xe6c217843113b1)) (q (w 0x23f42de84b68b97 0x172c0e280850116 0x84409181250736 0xf5c4ea41238b3e) (w 0x98a1ebc9ab1e12 0x18f433984c30fa2 0x197432b84170052 0x712014c4651d36)))) (q (q (q (w 0xe6c4b342639602 0x1a340a68f088987 0x167c2008122829b 0x167e00b8a208247) (w 0x9ac2e5c0650f09 0x17b6355862e8bcf 0x1e141da8ad7157d 0x1aac108862e8be7)) (q (w 0x48c03285f28bf3 0x19424645f38b3e 0x13b41c545fd8246 0x17fe1cd89e889db) (w 0x17f40918ad71392 0x180e7d589c88bfb 0x1f2303cad71309 0x1b345bd81290aba))) (q (q (w 0x17cc0918a231576 0x17ce09485fd04ae 0x17ca2fecfab04a5 0x48e091860715ae) (w 0x449a80090b95 0x367c52c45f38b3e 0x92422f833f0cba 0x24d455c8c310b3a)) (q (w 0x244928d83016a 0x94c048859f0266 0x167c2e581290be6 0x361a2f9c12315ae) (w 0x380c24d86b116e6 0xff400a85890b3a 0x138c12986370e3e 0x28447608d410cb2)))))) (q (q (q (q (q (w 0x1f8456f8b6f1c42 0x1d4445a88ab0fea 0x96c177883316f6 0xff609486c90e66) (w 0xf402c830708ed 0x81410a816d1b66 0x10341e5809303ce 0x153c25985750ffa)) (q (w 0x151c7608d35098a 0xbb475888b50f16 0x17442e48b6f1a82 0x1b2439e88ab0b76) (w 0x3ec07485bc80b3 0x310a074c09306ce 0x1a6c383872d0562 0xf1c211861b0dd6))) (q (q (w 0x3a41028215007a 0x1f342dd85c900b2 0x22a445588b115e2 0x238c39985470e7a) (w 0x26bc364891d1416 0x117c124807a80b3 0x1ee09980b51b06 0x26bc02c82530122)) (q (w 0x17cc3998a1f07fa 0x48c48e88e30252 0x3a60d4803c80b3 0x16656b80591445) (w 0x6a6217843102a5 0x394158c12f03a1 0x6a407d81a3038a 0xd9c2de8085042a)))) (q (q (q (w 0x19448b83eb1236 0x151c000823f10be 0x24cc03d891681cb 0x175203dc0650e66) (w 0x8540d181c50262 0x30c0f8803d010a 0x6a604883eb135a 0xe52183c05f00ca)) (q (w 0xa640758423054e 0x92454f803d0386 0x81410a845f063a 0x124405a8d830b3a) (w 0xc1c099892507ca 0x244399807b00be 0x17cc02c80e504a6 0x24da03dc1290246))) (q (q (w 0x9240c34205847e 0x4cc4928d830b3a 0x2443998abb1392 0x1ec032820504a6) (w 0x16407282531f56 0x100402cc1230be6 0x3c043c2407b8b3e 0x2b5c03d8abf00ca)) (q (w 0x2dec2ae407b8b3e 0x10444b87310daa 0x1643b28a1f04ae 0x288a072c12900f6) (w 0x26d2072c0e515ae 0x61e032871310ce 0x95c4338fa70105 0x3eac52d4083866a))))) (q (q (q (q (w 0x61c099898b0106 0x4129809104ae 0x1f40ac82188107 0x4a43898a550d9a) (w 0x1cbc252407d80ca 0x12c47d58abb152e 0x4129808300fa 0x16403d8401040a)) (q (w 0x16607281230252 0xf3439b8ad50835 0x17c0948fab1d8a 0x4cc4c589790e5e) (w 0xf444c188530122 0x48c489806512ca 0x261203dc05912d6 0x214c03d84011f56))) (q (q (w 0x48c02c896b1226 0x1ee20489ae80b3 0x72431783270c65 0x1fd435f8bd280fb) (w 0x96c17788b502be 0x283c2d5807c8107 0x96c2cf810f18fa 0x288c4d785fd0d5a)) (q (w 0x20c2fe40e580f6 0x288c072823f0206 0x3962cf89af00f6 0x1ac253842b0c65) (w 0xfdc0d78a0f13da 0x167c50f88330496 0x1642f1812901ca 0x17d43d9410384a6)))) (q (q (q (w 0x4b44918ad30d5e 0x5661fb89ec8247 0x4a42cf88331c82 0x40c2fa847882bf) (w 0x61e094805901ca 0x287c2a384a51249 0x4b40918a170e5e 0x61c094859f0b42)) (q (w 0x4a402c80e50206 0x48e3648eac8207 0x167c2f18105143e 0xf1c47f83dc830f) (w 0x220c6fa89ed05ae 0x57c090813507ee 0x4a441981af002e 0x61c12980e50b3e))) (q (q (w 0x4a402c8103123a 0x6be47f891e82bf 0x106c09083c71106 0xfdc4f683670272) (w 0x2e8c25288ab16de 0x94c07280170e5e 0x3962cf891d030e 0x18b44aa84af1cd9)) (q (w 0x285c357858913ba 0x287c0af85c901ca 0x40c48e818704a6 0x6f2072c12900b2) (w 0xba2081c62f12aa 0x222c03080970176 0x3f477140618f1e 0x18426287730ba6)))))))) (q (q (q (q (q (q (w 0xbd432e8d41004e 0x2b7c5b787cd057a 0x22d445588b10fc2 0x1cbc39d84cd1d06) (w 0x1f2013c6cd04ae 0x9c50b85950d5a 0x167c50588e302ba 0x9e50f81710eca)) (q (w 0x7bc2628ef10e11 0x1e2c5b787cd0432 0x174c45a88ab1162 0x2ce43978c2f0e76) (w 0x1e0c23586cd1d06 0x40a030c257020a 0x18cc2c286ad03ca 0x18450b84990b22))) (q (q (w 0x8fc59c8e83141e 0x95c2cf8a0b004e 0x287c0b886cd0eca 0x1640728a230bfa) (w 0x108401e40278252 0x724319806b0d36 0x1ae2e5802680c3 0x3b6404bc681033d)) (q (w 0x16403583fb137a 0x1f205dc02704a6 0x100c1fd89c909be 0x9c02c80bb0b2a) (w 0x39620180588177 0xffc13540fd804e 0x40e05d802700b2 0xf7204bc097152d)))) (q (q (q (w 0x37d420881ed05e2 0x1e940088d5f033e 0x19843ac875b0bd6 0xcfc1bc83e9012e) (w 0x23fc4f4409787fe 0x3efa0afca070c66 0x198403e85eb087a 0x16541ff83e902be)) (q (w 0x3f408188a3012e 0x2ec129802700b2 0x4201820480fb 0x9c02c825300fa) (w 0x25e191870680fb 0x2ad41188b890d09 0xed40968abf1246 0x1ae03e80fd00d6))) (q (q (w 0x32f435f82210e0d 0x1cdc45887cd19de 0x1640a68713067e 0x1ae035802700fa) (w 0x3f40358fab0bfd 0x194301406b80fa 0x44412240bb8806 0x10041f241038822)) (q (w 0x53635c86f28223 0x3ac34784970729 0x30c48f804b0e56 0x4ec09c819717f2) (w 0xf920afc36511fe 0x1f403580bb07fe 0x33020b8c02700b2 0x16405d8fab02be))))) (q (q (q (q (w 0x3f4102802700fa 0x9c1ff817100d6 0x194086402780b2 0x9c072896a80d7) (w 0x19841d4875a80fb 0x1f6013807d130a 0x9c4b583ff00b1 0x10e40df402780fa)) (q (w 0xdec37e40598422 0x387c32985490102 0x247408586d3034a 0x27b407d806d00b2) (w 0x22ac56f8b6f07e2 0x26bc17b80810e6e 0x167c36482530e9a 0x1b61578b3e80b3))) (q (q (w 0x283c02c83991092 0x94c01381290496 0x36642f0802880b3 0x119456f8b6f0f36) (w 0x16602c8a1e8053 0x414091407d8812 0x4a41d8891d0177 0x1642f1859f004e)) (q (w 0x287c03e89af04a6 0x1d3410881b880b3 0x220a03ec0590122 0x8f413a88af09ba) (w 0x4c40e240e581f6 0x63c04282151106 0xdb40f883df007a 0x3ec04888bb11fe)))) (q (q (q (w 0x5c1f889ed0786 0x1644d7807d135e 0x1234013832d00f6 0x1b6036877e80b3) (w 0x15d203ec2af0c11 0x1d54236824f0e8a 0x3abc3cd86fb0b62 0x2bd45b78adf0daa)) (q (w 0xe644d740fd85da 0x16401384070247 0x16656b8a23139e 0x23fc4f683ef0245) (w 0x1644e780270c66 0x214292806e80b3 0x7c40618349007a 0x57e06981238422))) (q (q (w 0x235c4d68029136a 0x2dbc61a83eb00ca 0x32ac15787371156 0x7c406440298d92) (w 0xec4014801c8193 0xec428240298806 0xfec1d889c882e3 0x179c0148170830f)) (q (w 0x94a014c253074a 0x2cc48d419f8f7a 0x8140cf800107d6 0xa612980010052) (w 0xfac4da815f1359 0x57e20183b100ca 0x3c242e4890b0e75 0x100c10883b10c5e)))))) (q (q (q (q (q (w 0x94c364815f08ca 0x179c00e83a50b2a 0x61c2fc415f8052 0x164014815f0b2a) (w 0x245a014c129004e 0xe64000815f80ca 0x1641298027033e 0x100402c40298052)) (q (w 0x67e1fc859a830f 0x16401381a58762 0x100410241bd8052 0x6f412980290002) (w 0x194791402980b2 0x1641298001047e 0x8fc1d280270052 0xa402c82530002))) (q (q (w 0x19402c4029804e 0x79609983da837b 0x1943c28009132d 0xabc03f800283db) (w 0x2d1409184ca8007 0x84414480911a76 0xa42d08059004e 0x272203fc0590806)) (q (w 0x1640cf807f037a 0x67e1d8802680ff 0x1fa10ac0650955 0xd84132407f833e) (w 0x245c13984030a8e 0xa401381bd033f 0x100402c807f126e 0x1fe03f893700b2)))) (q (q (q (w 0x6a40dec39903c9 0x1940ae8029004e 0x61c02c807f00be 0x27a203fc0590806) (w 0x1fc4e481878732 0x3eac02c802700ca 0x24e456240278052 0x24d202cc0270053)) (q (w 0x279a03fc00904d6 0x1e120d4c3bb0742 0xa43c2405980b2 0x8c656d8abe8433) (w 0x8f6004839713cd 0x166013823100b2 0x92e01382170b19 0x24401382170bc9))) (q (q (w 0x85c248824b078a 0xeec102424b804e 0x2de02c8027016e 0x93e3c2840700b1) (w 0x3d8c52d85a90bd9 0x85c05b824f130a 0x1e140528785004e 0x24e41d340b780b2)) (q (w 0x16401380b7075e 0x93e1d789e6816f 0x9c10b858d016d 0x16602c8785014a) (w 0x164052c397049d 0x2f44b34059804e 0x93e05e89e8816f 0x2b22105c20b0899))))) (q (q (q (q (w 0x9d6013826b9272 0x38e1bf80e30c5d 0xebc14cc2cb0f09 0x38a153c02700b2) (w 0x9d402c40e38b12 0x44a02cc2a7157e 0x17242dd41138656 0xa9e1fb89ac84eb)) (q (w 0x26aa15ec4251359 0x106420a89cd07e2 0xf5c2d584368597 0x27944ed86c900e2) (w 0xe841a589ab0496 0x4a421f82cb089a 0x9c1d6821d00b2 0x102405e89aa8597))) (q (q (w 0xb2e01382cb075a 0x186c364804116ad 0x113216bc32b1266 0xb5c20482e9842e) (w 0x10541cb891704b6 0x9c09482cb1232 0xe844f442cb80b2 0x2dc165820505af)) (q (w 0xeb44d54205804e 0x9c20382e10597 0xe5c48b42e1840a 0xb84178c919080e) (w 0x9c1278205004e 0x1ccc1bc83c4840b 0x9d4049424f82ba 0x106421f824b0b9a)))) (q (q (w 0x30d40138473043e 0x92e09486c916de 0x357a05dc5e30175 0x92c64542758bd2) (w 0x27341fb824f02ba 0x16410280270832 0x186c67f88b0840b 0x9c174832b0e7a)) (q (w 0x92c49c809e8497 0x1b2402c8027040a 0x22ec105409f8252 0x44c17483f7057a) (w 0xe5c39e88b10f9a 0x9c364809f082a 0x9c56680590252 0x13f))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,76169005118268228827095085),(3,139100503080984),(4,16711589932),(5,12819325103),(6,564565040962502652568456552476),(8,14631403653),(9,487303957835889038578107016753813226061858),(10,11363649242107861999621),(11,16711680064),(12,14631403667),(13,14631403683),(14,1384560),(15,139093858492461),(16,4464648056322553913385),(18,954862085170012225),(19,15302393952),(20,106111261671477),(23,98964100096045),(24,66800715491499987897983020),(25,111225787599524400567001129),(26,76169410730434827995389980),(27,116561655931021),(29,990910129816936476),(30,11678236816),(32,15532721526544901382180),(33,25994340245071138465660932),(35,1612353544697692167),(36,14227611673),(37,729663412841750553),(38,14027391117),(39,4464548966684787187737),(40,968389382096076896),(42,1031440325292630162),(43,968384432145981542),(44,1135032461698203744),(45,9298023757608678498345),(47,12013019161),(48,905324140683903072),(49,9740205152083120300036),(50,532533),(51,4706061302308096830037340319866924),(52,61964864639088881522802821),(53,16711581761),(54,7084310916762522091565),(55,62870636635070971071570060),(56,8154023897059201384501),(57,497705094764506066768378560540),(59,589328677599179778157496287328),(60,900803498022609028),(61,864790092890767389),(62,105564458917952),(63,99513855737880),(64,974901),(65,76469022657601428177362964),(66,79724055724060),(67,1531292598890307604),(68,69288544848914773775552537743010766854),(69,77524495597596),(70,2311212806823547848024998182319740122936186626741255667718),(71,112709404557340),(72,121510329843740),(73,66498742336049359281397801),(74,959382179619274780),(75,1657386792527585328),(76,487303957835889036764718332371164675457054),(78,343036697274968012566139125937337253830684),(79,76170739107692712879816745),(80,8338914712451395379244),(81,614076597166927524316241395756),(82,12953493624),(83,1135006623175213096),(84,4612194980717128228937),(85,13423403111),(86,720660612707876892),(87,1017930625720795268),(88,1031441426146467993),(89,1532087),(90,8117526766917120065580),(91,12953387048),(92,911208497890863509114091372561),(93,37783396483985288355618841),(94,1581239),(95,1031434827734229094),(96,59485244978706374557257207240097808390),(97,102816284008492),(100,842270996517191708),(101,139102516781100),(102,4462664967283018238938338359935072),(103,9335169510564934385729),(104,69219342083116677621710873),(105,810746349486055489),(108,5679287636773818297199455648292880),(111,10330320811310509621267),(112,881516070392514679995069865989),(113,8117535783462290784352),(114,36558090512757170272516197987698180124),(115,544751048161878524514430976028),(116,4320623719316510290869496960090140),(118,70125113921492577663721509),(120,8338892208197959377074),(121,9298154425778942476384),(123,10330568512039062544403),(124,3969702806628675575002344205336100402433671172),(125,102815276302364),(126,69288544881101214612504984153560915974),(128,10330361346456203501573),(129,13577312600537688285225),(132,7564007332422079250460),(134,16711581748),(136,58035154771588932395049025),(138,1031441426817654949),(139,84122639949852),(142,99515802738716),(143,117107988783132),(145,497708419642591937120073777180),(146,99516071190556),(147,95668316930076),(148,1867876),(151,99515802624028),(152,117107988668444),(153,117110136283164),(155,10330604540836215726088),(156,959369537114906668),(157,15973441719),(160,1576312102422495255),(161,102816619577447),(162,1252047977422446610),(163,435803255473469442647319289900),(164,7969952814325564178460),(166,1648379043718217771),(167,14020088513050138386517),(169,119860458881089),(170,819742003801809042),(171,15385039467768931753989),(172,864793391425650717),(173,292183471311629576360560050198),(175,98966247579672),(177,968389382095290391),(178,959382731254562860),(183,69218862436262611849871404),(184,1135000025098584129),(185,2324550983508281131014),(187,1044943977483362406),(191,986407079945338908),(192,9335047913926361808961),(193,1333126515751460900),(194,475423684476616318183826481196),(195,138550613188732),(196,87421577486364),(197,102815008776220),(198,120407194820636),(199,102814740275228),(200,120406926319644),(201,120409073868828),(202,4464621029227231551529),(203,959382731657486380),(205,837756402512576541),(206,119859318120492),(207,527413539459823899288401182744),(208,8154442781860312129565),(209,8117288053044708474908),(210,9298023797197069885485),(211,106395802739652445274873881),(212,12953264248),(213,88521089064988),(214,106115422896298),(215,102816619454508),(216,824242302813659160),(217,9298113875234784026689),(218,1031441424938508390),(219,20771641885505120832108639064814682118),(220,76170444067893169862737973),(221,124259512238235),(222,527420491853436587642875904028),(223,990879889287708700),(224,990879889287643164),(225,990876590350106652),(226,990879888884989980),(228,238),(229,1585320401322631191),(230,1261042532360593416),(231,14228562004),(232,729666712316706881),(233,9335047913926361940008),(234,299612018463058492315960377350),(237,1031444174589943852),(238,954862078995406869),(239,1076448831896076384),(240,117658147291287),(241,136904566841446),(242,527420491890343591536979443740),(244,7859258839084089442332),(246,65975060103208),(247,10330361344806667583505),(248,102816283877404),(251,125906229436460),(254,9335169515515018641504),(255,1139547059529351264),(256,88521357598748),(257,106113677910044),(259,106114550341785),(260,119860458881048),(262,88520954880028),(263,106113677860892),(264,88520954478620),(265,106113677795356),(266,98967389151297),(267,106113677393948),(268,106114952700024),(269,105565264224320),(270,106113677860960),(271,106113677795424),(272,111),(273,125908175724707),(274,99517144956952),(275,12080619585),(277,1783494180170465346),(278,8707894651365021622436),(279,69219341984063878125723757),(280,138551418126456),(281,106115020029976),(282,124825317342716425280978979),(283,70126036357782601903415398),(286,106115019767852),(287,139098422247448),(288,105565263495192),(290,13577312605488040747049),(297,14228652116),(298,10920688689159931633669),(300,76170886956408315099004973),(304,1139527817404776500),(305,940882792350540412583846707228),(306,837753101963763736),(307,1067479020399124524),(308,99517145047188),(309,106111261671453),(310,68916741670850389425299500),(311,125905155678252),(313,99517145063468),(314,8154420259462920798266),(315,125905424130092),(318,1031448572972048517),(319,99516876365868),(320,9187509989582404632672),(321,125905155432492),(323,9335169524311379607596),(324,117108257234972),(325,8412471993069535789101),(326,7707882690307532032794962535882874),(327,732918535865579577511902519321),(328,106115422937242),(330,815242252062228524),(332,106114952658973),(333,1603389780313079909),(334,1324114368627269666),(335,92919941062758),(336,96218610196582),(337,100616656707686),(338,100616522457190),(339,837768495126446109),(340,100067035119783),(341,864791196093849625),(342,1261042532360593428),(344,54709870767270918825189404),(345,117112149655684),(349,732940295017587030204640067600),(350,102266661453853),(354,25390246441303525526994953),(356,614083851607424051560550899808),(357,106115087147060),(358,36574175444392491486617625),(359,1031440325292490898),(360,9298131907780000088117),(361,96218744381484),(362,102816082649132),(363,138551418364028),(364,100059048116248),(365,95668988559405),(366,102266259726381),(369,3969848463933044107413788465882294475675189349),(370,1657386792661942317),(371,16980418604),(372,869299193499090972),(373,58035007116514368512426012),(374,1878069770868924493),(375,25233924149),(376,869278299355193368),(377,130303604662316),(379,76170481051470903827701824),(380,130304007315500),(381,130303202009132),(382,792727003912568876),(383,1062946280492531756),(384,124259243827347),(385,1062942981554798636),(386,1062946280089681964),(391,106389641527143923731406877),(394,71333486316264248367480876),(395,8043699249428670226477),(396,15532703507747539623977),(397,8560320698775344799788),(398,125357748953229),(399,32039855012065095822385156),(400,98964100046877),(402,115459929432166),(404,4464621029227231617069),(406,105565264355392),(407,16979787800),(409,69219120713224584116248620),(411,933478426925484951067360362569),(417,111229993817512309664129132),(418,500914421643760207100079347978242447507462),(419,1071982617677865062),(420,97318121750572),(421,106114751782956),(422,106114751733918),(423,106114751733804),(424,97318121644076),(425,106114751537196),(426,111230510524526194458476585),(431,76472712533407704160846004),(441,842272098378350644),(451,125906229420180),(452,106113140162600),(455,9335038906726570205331),(456,69218862391245859177250918),(467,1135043458022441005),(479,119860459208856),(480,8154433770262743277718),(486,917544),(487,36574359857779036729409561),(488,136901345738792),(490,7221379687043302767852157439213588),(498,7084369478953727098924),(522,12953575607),(523,1603340848153272388),(524,12953575611),(525,59155108469958726908329733367452704812),(526,8117540284864371687520),(527,1121523864859893862),(528,12819292319),(529,12819292335),(530,12482682909),(531,12953575599),(532,12953575583),(534,121510330736668),(535,121510732496924),(536,121509792972828),(537,202317723697232),(538,8117508754716224552988),(541,15369789542),(544,103),(545,7084364964907463475228),(547,136901680930869),(552,1783483732595408962),(553,574464933171080219927644454956),(554,195728371114020),(555,108312768168068),(556,109412279795844),(557,116009349562500),(558,124805442584708),(563,1603389776487817252),(567,11953868503918762827780),(568,125359560605799),(569,12953575568),(571,1765436344710070278),(574,8117526769665764794396),(575,8781695138456392818790),(579,995407681258299541),(580,954875284611965060),(581,8412688192242478907539),(585,294039359974860046269500227937763639222373),(586,179227241021511),(587,131406874599526),(588,118210990497894),(589,14362935495),(590,272409659170618186667932581530144710018379162509901849),(591,1135012669414613016),(596,14228562032),(598,111225787599526601201098800),(602,138550679445549),(603,102266796220481),(604,1769972933713297474),(605,1711436585126076507),(606,1806001730732261442),(608,32039855012067844601454596),(609,99517077856296),(612,124259512262803),(615,138551418495100),(616,112710814679172),(618,869296986556530717),(619,120407396073604),(620,139101106503744),(621,1116992775226851369),(624,1603336998117548068),(627,138551351017525),(628,64380908375745644525223960),(630,9297974254852054745212),(632,131407277744230),(635,138550947881005),(637,9297717515585212448808),(638,262470491963644309505084358662),(640,959366236768223379),(641,69219342069648768820912290),(642,138550545711169),(643,30529029805961730265759748),(644,8117288052494147354652),(645,4464296731016566087685),(646,138551351525421),(647,12752117862),(649,36574359983906767753289769),(652,76171477085565691886043164),(654,7464206541236014892538159475851270),(655,12396716465226405969936),(656,869290396399943708),(657,114912723607648),(659,3006729),(660,7220787909991565470433678442151940),(661,7933059333877948391557),(663,76170886956406666973044860),(664,15973490871),(665,1531274456545337363),(666,959382732798328884),(667,1062975417483051052),(673,66497819962816876515786780),(674,1657386791789469744),(677,13577312604388931788841),(678,9335011884027079729196),(680,7859236301294742634524),(682,1139536613565079654),(683,16980287600),(684,815249399357677612),(685,8560320693827207323812),(686,36574175507458831403032617),(687,544997684097163305),(688,8117553762124323455004),(691,104464209018982),(692,869299192492507164),(693,7121298993149788799004),(697,1581200),(698,262470491963644302907209203716),(699,9335038907825880506464),(700,56221470840213115388338220),(701,16980287516),(702,12544736282975888711705),(703,277330608654923735874344075280),(707,7933045816480721232024),(712,119311441666144),(713,14020088513050473930829),(714,119311441272928),(715,2292174755704602402217194485432326),(716,121504961134620),(717,1135012671293653037),(719,12885884992),(720,119311307055200),(723,136352327729205),(725,119310501748832),(726,8006792250477536354356),(727,36574359983910066019967024),(728,1711436585059000412),(730,9150562459340244189281),(731,9150562458240732561505),(733,567611759402309825258169114685103929655324),(735,995394480138256412),(737,66498041319215767084171292),(738,14610330273066020192322),(741,12080578625),(743,12986944727088997072925),(746,56523923592980962855976988),(750,12987016787980898795549),(756,121510733455456),(757,139103053766752),(760,121510733455388),(762,121510330736736),(763,963886881375977558),(765,139103053652064),(767,138550613057660),(770,12147621973),(772,105563384447016),(776,13577312604388260913200),(777,2150175607069896720337866078683142),(778,65289853518010367826083972),(781,1949886),(790,120960776274016),(791,120960775880800),(792,120960239009888),(793,190),(794,60755016450748669288915046),(799,13577312605488510509097),(801,6899902038216362262556),(803,1071984269831225446),(804,8560320691627378516131),(805,15235047526),(806,1044959371652808806),(815,6896549161611433551316247430733849),(817,484580203275624973057231107908693196324868),(821,8707894634869057962028),(827,106115019702296),(830,959366237305086017),(835,4464621031974601498669),(836,9335119974268372779052),(838,117659824758903),(839,16040444007),(840,1071980969417031782),(841,128108474212454),(842,128106594902118),(843,128108473950310),(844,136904835899494),(845,16040452198),(847,1031442525658071142),(848,477895938183556624260329283628),(849,119861063262405),(850,1031441426146426982),(852,1062975417483559014),(853,121504357154844),(854,1139532214645293120),(859,109413689352324),(861,138550948823105),(862,12080513089),(865,37783396506509885039190101),(866,37783396483985289161383989),(867,968384433085423718),(873,37783396429933294586724377),(877,9335083945472763830368),(878,139104127590444),(879,130307497500716),(880,139104127393836),(884,138554371571757),(890,1648378493627318318),(892,1031427131152957484),(893,107599010176715359255232548),(896,139101106339868),(897,13577312604388260651025),(901,164715443125925008654844600299089851260934),(905,12886376560),(907,864790095776915481),(913,1031439775671165030),(920,13577366650333440639021),(929,933517410503122070791440957486),(932,9150427332657712267416),(946,105556404969513),(948,125908175773859),(952,1139531116542730261),(953,14499438098204019703812),(954,14647012050793696116740),(957,14499519186090680950788),(958,959366237372227628),(962,12080578612),(965,3547417),(968,3252489),(971,1463728159052103746),(974,118211795820646),(975,138551351525429),(976,124258908299445),(978,1139532216121688150),(979,802269773363694759718796132377),(980,954873085051469896),(982,138545981726765),(984,8707700969090300608556),(985,14631403719),(986,3252503),(987,8744788134014546944148),(988,30528955996465789566951449),(989,981896881436475563),(992,115460667629670),(996,102262970908737),(997,5131749246880676309529364523155481),(998,3481969),(999,3514697),(1008,3547433),(1009,70126036357782601903390822),(1010,14631403698),(1011,99516742271020),(1012,106114751643692),(1013,4464526444837889875993),(1015,4464526443736230821908),(1018,3547445),(1019,3383611),(1020,14610379787920023584796),(1022,3350845),(1024,15385147562958698946601),(1025,756693807639068712),(1026,1121526064956604518),(1027,8707894637618642337836),(1031,3187015),(1034,3252549),(1036,855784545454309478),(1040,1062977070777794662),(1042,8781695138458540515430),(1044,1135033010379825176),(1045,3187055),(1048,4612231010613926928420),(1049,4612231016111485452324),(1050,1031441426414854188),(1051,8707894643664815759462),(1052,16980336736),(1058,136353737048184),(1059,139103590645804),(1060,116561118937240),(1061,3383639),(1063,3219821),(1065,954868685393428505),(1066,1031433177661751398),(1071,1135023667216056444),(1074,815240603264761988),(1075,36574175336301700571234329),(1076,3514721),(1079,12987016787981905764384),(1080,3449189),(1081,842266049990410284),(1087,810737003167514676),(1089,864780198695960640),(1090,100066430959748),(1092,1116981777828708472),(1094,729666712316706840),(1100,1134996176338190460),(1101,107602146402471199420227620),(1104,15237560108916392214578),(1105,14228652144),(1106,968389382095683686),(1107,8117526748223207784580),(1111,8117526761969183522948),(1115,119860996178004),(1117,102816619552812),(1119,118761014427744),(1122,1017933926604660917),(1125,94019519832167),(1126,139103053766684),(1127,1135006073418686504),(1129,1031432078149599276),(1130,102262970974253),(1132,1071982616738316390),(1135,616563358389612630462206115942),(1138,9335083936124767092780),(1139,11476983853),(1140,990909029164671124),(1141,139104060285024),(1142,68916889258320926755881160),(1145,10330613559580208341014),(1147,1026913082406707240),(1150,12148170884),(1151,12819325111),(1154,1139541013222342803),(1155,1031432078150107238),(1159,1031433178601300070),(1160,986392784549593116),(1162,12987016787981905698833),(1167,104466155331628),(1168,62870636635070970534658181),(1169,986405426651365472),(1170,8117540287061851013164),(1173,15973490875),(1176,138550545227821),(1180,1581243),(1190,136351723749416),(1194,120960775757920),(1196,990902429678772320),(1201,108205613125040442998374501),(1207,1139538264443166822),(1209,102262634881069),(1210,119860459012136),(1213,8744788135111842758700),(1215,12544222867120810532893),(1216,1135023664531472449),(1220,100617461989524),(1224,1017934476763349170),(1226,136904768659609),(1230,1139531116745236676),(1231,445709193491759224618117136429),(1232,1121522214451314790),(1233,1062975420436734133),(1235,9297974255401676275756),(1236,1139541012483694636),(1241,14647012061241271173124),(1243,616564265600544713496077836390),(1244,1044961021389742124),(1259,381157460913991240447317247857715174440985),(1260,14631403702),(1262,990910129817288800),(1263,1031423832416747564),(1265,102266661511197),(1272,8560320691627646812204),(1278,14462684238689358585862),(1282,12483231802),(1286,120409074065540),(1292,1062975420436652134),(1294,138551350435885),(1301,64684910592001032067924000),(1303,1031423832416788613),(1307,70125667436400930001584260),(1309,97867407704196),(1310,9335083949869669720108),(1311,111225344823623436009480237),(1312,3763523139640452431888),(1316,279807093454622676578401026073),(1318,8338887690852557283460),(1319,810731501515186228),(1320,6863008549520194945173),(1322,25234407476),(1328,29319587441482592480895001),(1329,1657386792527724591),(1333,138551350435869),(1334,3726625146244608368665),(1336,14631403632),(1338,136354073247864),(1339,6899870506421901688876),(1341,139103052759068),(1353,8707894651364685422636),(1357,1139541012483850284),(1358,1031441424804110380),(1359,887308643468460076),(1360,139104864895072),(1361,8707894644215712358444),(1363,102262970974273),(1378,102262970974261),(1387,16979329052),(1391,3416405),(1393,3547457),(1395,64684541936387269961408664),(1398,9335174023512558084198),(1400,3383655),(1401,124259512311955),(1402,3416445),(1413,990910679572750483),(1416,115461003173990),(1418,16980336853),(1419,2072685),(1422,16980410413),(1424,125908175700070),(1426,12986944728738130567197),(1430,14094319715),(1435,13135027644716790095908),(1438,99516070953000),(1439,99516070494248),(1440,837758600931737658),(1441,7859114700806403817619),(1444,1116958681775538200),(1447,544986138285875268),(1450,8560320693827207323829),(1452,4464643537328488874004),(1454,12544222866020157857812),(1458,4464621025928092917792),(1462,36574359911839825651802132),(1463,3416421),(1466,84628386424220445135052825),(1468,69218862391235961693569126),(1469,544994935452770340),(1471,4464643547225368592420),(1478,1139532216055365696),(1489,25233924183),(1494,99136086609449551411879961),(1499,37783433413511580186583125),(1501,111225344864155832655814697),(1504,1657456070417588304),(1513,93091752708836572814188564),(1517,13577312604388260847633),(1520,8449581680390569140357),(1524,8560320698775009304709),(1525,124259244089522),(1528,1139531116543770772),(1529,125908712857797),(1532,104466155479194),(1537,544953148775776276),(1543,10330505466592283009044),(1545,841868446055898504834054791188),(1551,102762421346442267177754649),(1557,4645231397704560354186831107629076),(1559,544986138285875220),(1562,195720318328899),(1579,139102919499930),(1580,990910129817329812),(1583,102816485245076),(1595,12618104424505784590406),(1597,64987511328610068534067346),(1604,12618104419007823659030),(1605,3407993),(1607,1531291499445788740),(1610,864793391425650741),(1624,4464526443736230821913),(1626,121510330073116),(1632,1135009369000779805),(1634,102266796220469),(1637,12987016787982039982112),(1647,16980484301),(1650,1139530564975902900),(1654,119860459110452),(1655,138550545227805),(1657,10920801280799883427865),(1669,12544222866021097381913),(1670,279807093454676733519435530269),(1675,9335119980317432512564),(1678,138550948839547),(1681,693303852728554641983300378632),(1682,7859258841836089974932),(1687,13135027634266732011556),(1689,1531277205727518740),(1690,1603343596932341796),(1691,7822230220408129495172),(1693,990910679572963476),(1696,1603340847750127651),(1698,116561186037844),(1706,9150652539580336504876),(1711,119860459159610),(1713,15384998935372285378580),(1718,186923151433795),(1726,4464621008333893345312),(1729,74960485181075215837495444),(1730,153933775577095),(1731,10920801276951391404057),(1733,7859150744447635071034),(1734,153826074712310752356334116195437035700228),(1735,869296994006310957),(1747,138553096503420),(1752,138551418593404),(1754,12953493616),(1759,84628386370166254490329113),(1761,11806353092076257017881),(1764,13577312605487772540976),(1767,16980254925),(1768,990910679707459780),(1772,8449446546009173213228),(1775,129665264115498200118591513),(1780,114861087508179586625798212),(1781,107599010140683813456879657),(1786,99517815881786),(1793,207996898847158477818741964804),(1795,13134568224770857803817),(1800,139104864895004),(1803,4464643516984772050980),(1808,11363649242107258019859),(1809,114860497212369227316109332),(1811,981896881436541108),(1812,484603965497956821950978144110462424612892),(1813,13909984504411643781168),(1816,9335169524312118607992),(1818,954846687443263509),(1822,7084364974254185283648),(1827,5940396589418304733257),(1838,139103053717532),(1850,8449581680390569533588),(1864,15385147566806989971476),(1865,10330613552982870114321),(1868,104466155479210),(1871,8449599694786998206597),(1875,973123632967559884220785664006),(1879,1531274456545304595),(1881,12544200348022960726041),(1882,93091752708836572814147604),(1883,139103053717686),(1884,2072781),(1888,13134644792563807584292),(1889,8449599696438547783828),(1906,4464548962836026728473),(1908,13577312605488040910893),(1909,138551351492661),(1914,864791196094234745),(1915,9777071615334374490116),(1921,1139547059999383672),(1923,990910679573217413),(1924,12215287927),(1949,119860459274312),(1950,130307430383661),(1958,1117018610058854465),(1961,7896062250293172306071),(1962,1333157856262234119),(1963,9335083946572611223604),(1979,10920765248154238132241),(1982,1116998271979683893),(1987,837761894030155816),(1989,124258908332215),(1998,10920936384940078293000),(2000,9335047913926362038324),(2005,16980287584),(2006,139104865656952),(2010,84626615338611193600483350),(2012,544750141209182828712700510236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e04f80b7004d 0xfd420c84151399 0x225c12286eb0c36 0x2792020c2570082) (w 0x4a43198041082a 0x10604f8059004e 0x9c1fa893912d1 0x2f44f4809f0082)) (q (w 0xfc43c24041804e 0x9c20c8a050756 0x10ca02cc6330082 0x1b8c182409f8a22) (w 0x18c406a84310582 0x22c43e6809f010a 0x4a400e86c90e6e 0xeac784821f069a))) (q (q (w 0x16420a842908e6 0x10646c780270082 0x135202cc0270082 0x106402082af07ee) (w 0x1063198059004e 0xba202cc3ed140d 0x1044f4409f869e 0x3392020c027017a)) (q (w 0x1d6205bc4191072 0x2dc41c8009050e 0x2de0138041163a 0x389a06ac73303fd) (w 0x3542bb8595117e 0x10405b84490832 0x3cf206ac027075a 0x31ea089c6311b9e)))) (q (q (q (w 0x1e94008801908b6 0x30bc79e89a90f66 0x3ae42e48a7b020a 0x20e43ac875b039e) (w 0x1ccc06a823f078a 0x9c2148fab016e 0x9c05e86330082 0x25541648630816f)) (q (w 0xeac1dc81fc81ab 0xee4239844901aa 0x3563198fab076e 0x17ec26a83ef19d9) (w 0xeac1578a7b0bd6 0x7120fec6330832 0xf520ffc1a31a6e 0x22ac56f8b6f07de))) (q (q (w 0x7741908f090e76 0x31c2bc81ff09aa 0x255431886bf0b22 0x109c22481fd0eba) (w 0x18cc20c842908e6 0xeac1578fab01aa 0x2dc1db823f073e 0x135206ac041004e)) (q (w 0x3541578a7b07e6 0x9c20c80b70082 0x2dc089875c816f 0x9c02080d50892) (w 0x16c4b540278c66 0x16e03580168083 0x1ae28c84091445 0x2de013805b00ca))))) (q (q (q (q (w 0x2dc4d781b30f09 0x7646be40b7804e 0xc4427e89fd0c4e 0x8ac25c87910576) (w 0x53c25d89150e0e 0x1f347aa8d6d0b62 0x2b7c57a82ed10d2 0x22ac45988b10fc2)) (q (w 0x1b2403f873d116a 0xcfc2eb84010152 0x273c12989e90153 0x4a401380b712ce) (w 0x26ba05bc0b70952 0x9c1cd801700d6 0x2dc032806b923a 0x2a605484a881ab))) (q (q (w 0x2a4089c39b10bd 0x9c09480d50f0a 0x35605b806b04a6 0x9408980a90049) (w 0x94c013812901aa 0x233a054c0b700d6 0xe6c01240d587a2 0x2a448980d5129a)) (q (w 0x1ae05b806b004e 0x2a637582450951 0x2de032807f0f09 0x1ea06ac20d0191) (w 0x288c48e89cf0736 0x1ee01380170a32 0x33b2089cef50b95 0x3541ef85510326)))) (q (q (q (w 0x1aec144836d11fe 0x57c03289310806 0x44e03d806b0226 0x1df409c83671475) (w 0x7f4201800c83fb 0x62006c12d032e 0x5d42a88b430322 0x5d6250848b02f6)) (q (w 0x34940bf84750031 0x2d040ba89f30b4a 0x1df409681650ab2 0x117c2e488e882eb) (w 0xfa0fec65d0df6 0x5ec0be81c50ac6 0x24942168d5e807f 0x37d4045803f02fe))) (q (q (w 0x10041f581750706 0x5ec0e2403f825a 0x24942b685a5063a 0xfa0bac12d02ca) (w 0x1ac200800d0806 0x444006c11300f6 0x2fe201fc11300f6 0x994088c8ff031e)) (q (w 0x1f9c1c5827f03a2 0x3420084030266 0x1ac089803f06ca 0x2cb4714400d80f6) (w 0x17fc282403f8a8e 0x3603d800d126e 0xbb404381ef0afd 0x1e2c08287b90176)))))) (q (q (q (q (q (w 0x2bd42d88adf116a 0x22cc434862b1156 0x1ae2ef81f30e7a 0xfdc4f680b3078d) (w 0x57401380170a32 0x444553407b801a 0x241f28d83052a 0x1943c2813302ba)) (q (w 0x21e200800104a6 0x176c31d87970f4d 0x1e2c37d865d0cb2 0x2bd425d8b6f116a) (w 0x37a2089c73d1156 0x12ec31585b10982 0xcfc04b8d7c82f7 0x7ec39e88b10f9a))) (q (q (w 0x1b2435e40978d7a 0x119c05a4097812e 0x3640e585c90ea6 0xc2419e85b50ae2) (w 0x361c679826d02d6 0x7ec0ae84a100ba 0x1f843c584010e66 0x21a44558b6f116a)) (q (w 0x924094873d1166 0x1f2206cc05f0716 0x40fd81130d92 0x12fc263852882fb) (w 0x3640be8005089e 0x9fc02580d70222 0x7941c587e70492 0x2dbc6c280970266)))) (q (q (q (w 0x1cf445a88ab0f16 0x4a40ae80870802 0x94c01381fb00be 0x100c006807b0002) (w 0x59444d400580f6 0x2143d8407b8266 0xe540c48423007a 0xcac149813d0a02)) (q (w 0x1746798d8702d6 0x44412481fb00be 0x1cf445a87e10f16 0x54454b4087804e) (w 0x104c3098293072a 0x35f436082b70822 0x1f845218909067e 0x18ac2708627116a))) (q (q (w 0x22ac5b788b310d2 0x213c24e40978e7a 0x147c41f883d102a 0x431584e1012e) (w 0x22d43c581fb00be 0x22cc43488ab16de 0x27240048abf0e7a 0x2cdc05a409780ca)) (q (w 0x59404380970b92 0x1afc4d38111140e 0x1cf44558b6f00f6 0x17c1c58249004e) (w 0x27240048abf0266 0x1f847bb812900ca 0xe2c124873d116a 0x17c00481e5157e))))) (q (q (q (q (w 0x27240ae885f0266 0x370a03dca2300ca 0x21c457188970206 0x15ba043c33510ee) (w 0x296c2d1845f196a 0x95c55d86cd1492 0x25c043865c812f 0xcd403289c90266)) (q (w 0x21e12b8abb0d9a 0x78414585390a55 0x3a641ef83950472 0xf1c2088a5b0526) (w 0xe2c6e18cf3056e 0x22d427b8ae30fc2 0x95c0438abf0e7a 0x4a4099807b066a))) (q (q (w 0x9c02f815d10be 0x3451180651392 0x125c09d407b800a 0x117423880eb072a) (w 0x23fc39583df123e 0x361a043c139032e 0x330204bc05d1a46 0x1944e4805f010e)) (q (w 0x27240ae885f07ca 0x140068a2300ca 0x288c03d83ff00f6 0x29c4b24005800a) (w 0x574002896b00ca 0x3542a14005801a 0x31dc3638a16801b 0x3a9c2ba881b092a)))) (q (q (q (w 0x11ac2a7863b01fe 0x350432e865917a6 0x283c0408a0b16f6 0x212c471825b03aa) (w 0x2b7c45a87f51152 0xbbc455815716de 0x247458b859f135e 0x15ec129407b939e)) (q (w 0x4a410d807b010f 0x1ee48e8005004e 0x35608785d90fdd 0x9c4d7825b09b2) (w 0x1412081290b3e 0x942e5407b80f6 0x23fc48840d98a8e 0x9c06c807a81d7))) (q (q (w 0x4400c886481b3 0x1d6c75c88cd0033 0x36400281250fce 0x40e08e82b081ff) (w 0x36400480ff078d 0x3fc1cd800681ff 0x3bda07fc00501b2 0x5cc15b82bb049a)) (q (w 0x3846b683e903b2 0x14cc1878d7d122a 0x3fc0fa85d9164a 0x2b7c5b788691eaa) (w 0x22d445588b30fc2 0x1fc451873d067e 0x9c094854701b2 0x1b84130407f80f6))))))) (q (q (q (q (q (q (w 0x3e843af40d987f6 0x15ec1fd80d90196 0x1403f825300f6 0x2a7c2b0815280f7) (w 0x2d43af8d8305f6 0x2472e813302ea 0x2c5400c40d98196 0xf9200cc77d0196)) (q (w 0x94c03d8019000e 0x1458e800500fe 0x2fe44738ae68033 0x3eb203dc8ff1d32) (w 0x1943c28b1d0012 0x142cf800104a6 0x2334344407f8032 0x14070c75b0eb2))) (q (q (w 0x72c04c88a481ff 0x13c2968715027a 0x34cc0b38a0f142e 0x1ee477285d91a16) (w 0x3fc0f985dd020a 0x1e2c4548af104a6 0x21a44558adf116a 0x9c094873d1166)) (q (w 0x266505807f0032 0x1fd4703877117a5 0x3fe4558b6f116a 0x4cc05a829b1b05) (w 0x1afc34480ff135e 0x2dbc3998e5d0ebe 0x275c70140ff9156 0x350432c86570492)))) (q (q (q (w 0x141c5c6875f0d7e 0x1e2c39985cf01ee 0x238c4558b6f116a 0x21a42ee850b0a8e) (w 0x7cc0ae873d1166 0x162c6ef849281ef 0x22cc5b28a0f0f3a 0x14e40f9815d0e7a)) (q (w 0x75c1a08a40821f 0x332c0b5870f14c6 0x283c02e8517175a 0x283a02eca170f3a) (w 0x267407a858b181e 0x195c124845f1b06 0x1a2402e863916f6 0x43c2e4875f0d7e))) (q (q (w 0x7cc38b80f7142e 0x1ccc002809901fe 0x22ac5b788b50f16 0x1f3445988690f9e) (w 0x4a40ae873d1162 0x17603f8019004e 0x1c2c67689111359 0x36472e875f0d7e)) (q (w 0x1f847aa805f00ca 0x7ec0658d7d0822 0x9c094873d116a 0x174000825300fe) (w 0x60204cc0050032 0x2f6c28e40f782ba 0xfa407b875f0d7e 0x94c0658099034e))))) (q (q (q (q (w 0x7ec6be833f1eaa 0x21a43e6805d0002 0x22cc458878b0fc2 0x1fc002873d116a) (w 0x2fe202ec019004e 0x23fc0258a710332 0xfa45018139035e 0x1af41f280d90196)) (q (w 0x17450f800104a6 0x12e00c815d000a 0x21a02ec10b0105 0x157c50f800107fe) (w 0x4a400c807f0096 0x1b844ba4019800a 0x19426189648097 0x1fe00c896b1226))) (q (q (w 0xb14251872d0025 0x19f40b682290c96 0x92432b8d8301ea 0x14ec44d8b2d0e56) (w 0x1afc0258bdb0b72 0xf940fd800112da 0x2bc402f815d10a6 0x2dbc45a878b1152)) (q (w 0x1cf445887cd1156 0x25941e88983079a 0x1d7a009c96b00ca 0x21a42ee801303a6) (w 0x32c1e6873d1166 0x140fd812901b2 0x25941e8898310a6 0x25ac013807f00ca)))) (q (q (q (w 0x316403d40138032 0x1a1c1e3851712e2 0x1b3472e813312d2 0x17c0ae83ff07ce) (w 0x25941e8898310a6 0x4c1e6896b00ca 0x4a4002801900fe 0x145c2194005804e)) (q (w 0xabc304891c8027 0x12e19689ae8033 0x1ee2cf81290d8a 0x1fe1348e3d0715) (w 0x14129807b0039 0x1b24009407b804e 0x4a417788b10f9a 0x266013859f135e))) (q (q (w 0x7e40f583450e1d 0xb418f817b0a2a 0x12ec6f486fb0b62 0x5c1e1402d8d92) (w 0xd4431a40d982ba 0x1bac064868f12c6 0x4ec1b688bb01ca 0xb42e480d911fe)) (q (w 0x21a43e68099141e 0x1e7c5788b6f15ea 0x22a445588b31162 0x26bc040840905de) (w 0x1ec2a388e3055e 0x4a451180050032 0x1419680270b3e 0x1fd407c8eb4805b)))))) (q (q (q (q (q (w 0x1ce44558b6f116a 0xb400e407b8102 0x34ec006402d800a 0x2dc01640998512) (w 0x3661d881b2816f 0x1cf445887cd0025 0x17c467640e58d92 0x26b404c842d01ef)) (q (w 0xec44da83eb0b4a 0x19406c80e50806 0x36411281b281b3 0x3e60d8891881cb) (w 0x3640728065033d 0x9c0028129016e 0x2de002801d005a 0x1405b8171126d))) (q (q (w 0x100c0de40b7805a 0x17c032815d0f0a 0x3b206cc00104a6 0x26d408982a30d2a) (w 0xaac09d80130d1e 0x7c406480c30692 0x22c43e683eb135a 0x100c0de8a551362)) (q (w 0x57400286c901b2 0x94c0fd805f00ca 0x9c09480b70002 0x2de002801d005a) (w 0x1944e481870009 0x12016c0b7005a 0x94402140198032 0x32c475781cb08da)))) (q (q (q (w 0x17644bf88f316ba 0x1e2c56f88690e02 0x42c45a88ab1166 0x12c2cf8a0b05de) (w 0x9c01680050032 0x16d447640198252 0x2de171856c8087 0x66016801909b1)) (q (w 0x340e1808b1419 0x6340df40c38326 0x23341df40d98402 0x22ba072ceb90eb6) (w 0xa24061800d0022 0x10c2c38c56801b 0x392021c0270156 0x23a43f240ab877a))) (q (q (w 0xec410a40c397e2 0x3b62bd80ce81cb 0xb64424805f0379 0x39407683790732) (w 0xb400282af0156 0xabc0f640ab8032 0x13c424b806681db 0xefc0dd813b0286)) (q (w 0x23fc48f88bb07be 0x57c02f80cb13c6 0x39403289ab004a 0xb1432b406781da) (w 0x1d7c25086bf0172 0x3adc021816d0bba 0x1e2c5b788690f9a 0x22c400d8b2d0f82))))) (q (q (q (q (w 0x153445a88ab1166 0xe2c39e80f50cfa 0x2124065800100be 0x19c1cc82731232) (w 0x7d4076873301ca 0xabc01381290156 0x7400c802d000a 0x167c4988019800a)) (q (w 0x141578b3c805b 0x640028003005a 0x217a001c02d0b3e 0x2c16d402d8802) (w 0x1b4511400b87c6 0x10e00c8005034a 0x94c2eb80fd1915 0x19e50588e30252))) (q (q (w 0x92413c82b31a5d 0x14341b3838b04d2 0x4cc39e88ab16de 0x247420389af00ce) (w 0x6436680051446 0x10c0018129004e 0x9e4159803e80cf 0xe2c1348b6f0492)) (q (w 0x17c099873d1156 0x24c420089371302 0x64002804300ce 0x26aa001c1290006) (w 0xc00e403f80ca 0xbc00c4003800a 0xecc5a4401d8b3e 0x21a017c379055e)))) (q (q (q (w 0x167c00e802f0002 0x1a8a00ec003000a 0x15bc14485a502fe 0x1f3451f89b50b4a) (w 0xf341fc87371162 0x3974144803b0d1a 0x141578129004a 0x7401380030032)) (q (w 0x12017c0050762 0x232017c02f00fa 0x18a021c8b50f16 0xb1401187430a4e) (w 0xc4c02181cd055a 0x1e2c3e684451dd2 0x145c28d851515c6 0x295434388b51162))) (q (q (w 0xcec48b88d703f6 0x151c1e686cd07f2 0x6400282af004a 0x74013802f0252) (w 0x94c000832e8047 0x2dbc05b89d48087 0x22ac28b8b7b0566 0x92413c82c3057e)) (q (w 0x17c1c5873d0d0e 0x4cc1cc826905b2 0xf3436680431cba 0xabc013802306f2) (w 0x740018019000a 0x1f2a011c02f0252 0x20412f8a1f0d9a 0x247400180190252)))))))) (q (q (q (q (q (q (q (w 0xe00e802f0046 0xc4d7832d0009 0xffc00c40038046 0x2b7c2be401d8006) (w 0x285c455813d114a 0x167c772873d1806 0x12a011c10503e6 0xc00c8005080a)) (q (w 0x161db8003803a 0x6600183a113c9 0x1b340d48329133d 0x1400181290032) (w 0x141d68002800b 0x6621f8b3e800b 0x761db83bb1305 0xbe0ca88311575))) (q (q (w 0xc3c2893912e5 0x12e19483cc8087 0x18e4b2839f1355 0xc02181290096) (w 0xca400289328097 0x17400f40678252 0x271202ec12900ce 0x4a4025805d032a)) (q (w 0xca43d6404b8086 0x20c412b806280bb 0x10c025805d1392 0x294025c0030252) (w 0xebc55f405d8006 0x1b61d580a680cf 0xc002804b163a 0x1412b802e800b)))) (q (q (q (w 0x160948b1d00ba 0x25a420c83431255 0x12e2678984805f 0x17658e8003080e) (w 0x17420385131575 0x2040948043000a 0x80c290405d963a 0x1cc4195844d00fb)) (q (w 0x1064495850f0dd6 0x1bec3118112810f 0x23639e88ab16de 0x29602e80630005) (w 0xc6444b855d0c7d 0x272405289c50daa 0x10c0028129163a 0xedc4b2404380ba))) (q (q (w 0xc1d5804280bb 0xc00c8042814b 0x10c58e80a5014e 0x10c6da80028033) (w 0xc58e8066814b 0x24ac46a40678086 0x175c40088950152 0x640218003039e)) (q (w 0x2a601380670252 0x197425d85db063d 0x2bd440082551a6a 0x227c44a87e116de) (w 0x2ae19c86cd04ae 0x914375892b074d 0x1d341d789350156 0x2962055c5470942))))) (q (q (q (q (w 0x2ac1d789351492 0x10c00180a9075a 0x6419c86cd04ae 0x29403380270252) (w 0x1401085128087 0x29402181290032 0x23341d18a9a800b 0xc3ac875b1c22)) (q (w 0x233454d4019800a 0x6411840218eb6 0x843ac40198006 0x860018005017a) (w 0x11b41ad89b30ff1 0x12c12d8a6d079e 0x242421f82d7126e 0x2a244e480811486))) (q (q (w 0xc09480190042 0xc14c8019800a 0x94406083cc8043 0x24e421240438aa6) (w 0xe844d5800300cf 0x2db2052c0030032 0x11c71a8d630086 0x35b431c88a915e2)) (q (w 0x3c2439d88ab15be 0x58a021c9ab0bb2 0x59c4de89b50a5a 0x7cc3f58c1f1a16) (w 0xaf41f7891703ba 0x1e2c56f86330832 0x10c39d88b51156 0x176400181291e12)))) (q (q (q (w 0x10e00180bd004e 0xc02180bd13b5 0x26ac71a80828087 0xc05e81290086) (w 0x11e0108019014a 0x36fc38f835d0cc5 0x38845e983810202 0x22ac3fa878b16de)) (q (w 0xbbc12d81f3116a 0x26ec49488f11c6a 0x2940108043008e 0x8600c80270252) (w 0xa021c25b01a9 0x12c00140478462 0x272454480470086 0x9c09480190042))) (q (q (w 0x33b4033857a8033 0x140018b150196 0x10e00c80470043 0x6401082d70005) (w 0x64010804a808f 0x232c3a4404b8006 0xd641ad8395140e 0x5847ce40839392)) (q (w 0x20c00a83811c06 0x96c1578909027a 0x20e4e489371c42 0x5a41ae80531c05) (w 0x1bfc0a640538702 0x385c33d82350616 0x380c40882971056 0x14c083837d08de)))))) (q (q (q (q (q (w 0x2bc439989090106 0x38843f0878b1152 0x139431c88b50fea 0x24dc5bd808116fe) (w 0x7a2029c9c904b6 0x25c607872901ea 0x33cc195844d03ce 0x1f843c5854700a6)) (q (w 0x2dfc22f8415116a 0x272449b825b0102 0x324109809c80a7 0x20e1ac835b140e) (w 0x20439a805313d1 0x11f444c40539392 0xae4149839506e2 0x27609e81611032))) (q (q (w 0x1a8c6d3808f09fd 0x144435f85c50b72 0xcc40c1870d0e0e 0x15aa052ccb51486) (w 0x11dc70b81c70656 0x1dd43ea80a5053a 0x29652189090ee6 0x2a5c24a815b081d)) (q (w 0x205c2c5880f0ffa 0xc7c237856f1022 0x350432d86cb08be 0x34d428780a50c7a) (w 0x296c04e8e931576 0x1f843c58547087e 0x1f344558b6f116a 0x32d407a87351162)))) (q (q (q (w 0x113204ec9e9082a 0x274679832b0ad2 0x105439a88b50fc2 0x541c0805313d2) (w 0x1fd471089e90106 0x12c12d8735116a 0xc0138047126e 0x844e48081000a)) (q (w 0x10e02181290032 0x8402180671391 0xcba00cc0030032 0x1411e4021875a) (w 0x8400140438006 0x11e46689d88043 0x12e3ad8eb9072e 0x2b7c3da8eaf0289))) (q (q (w 0x5040eb88ab10b6 0x16e40278c030e7a 0x73c0d081051dca 0x12c75b81f30b92) (w 0x1d6c75c80430042 0x36c40018027072e 0x24d200cc0030032 0x7600e89130772)) (q (w 0x1b142e140218006 0x83c0a3807107e2 0xf32021c43f0712 0x8402189170d8a) (w 0x640028003004e 0xfc401740218252 0x22c43e683cd11ee 0xe2410780810e6e))))) (q (q (q (q (w 0xbe00c8003076e 0x3a2021c3f109d1 0x12e20c82030426 0x13e1ef81930411) (w 0x22c05683d905f9 0xdd40fe888d0492 0x1b240258551009e 0x246c20c80fb079a)) (q (w 0x22ac5b7804307e2 0x244c040834f0e6e 0x4a40178929122e 0xc0028021003a) (w 0x102448b401d8032 0xc204805c8043 0x6400e80210032 0x640148002803b))) (q (q (w 0x280a014c7850043 0xc1f8802f9272 0x1bd438240438032 0x11bc2d785170662) (w 0xe0444588150056 0x176c38f84b908a2 0x34d422a86590976 0x1b2476088331bd6)) (q (w 0x1fd412d80430d8a 0x22ac57a8b6f116a 0x3c2439b88b10f9a 0xa401380030742) (w 0x26ac0948019003a 0xd0a015c0030742 0x1064287892b040e 0x46c095887e8087)))) (q (q (q (w 0x24a427481c480a7 0x84c26881470062 0x13c0c78353010a 0x3ec1b682910192) (w 0x102420a83f11236 0x10fc0158917078a 0x1ccc15780050006 0x7600e80290032)) (q (w 0x1542014c1310159 0xe7c46d402b8262 0xdb4064403191a2 0x1132027c3531406) (w 0x2a1202ec04f082a 0x13c02e8a030096 0x96c1e283f10da6 0x1ccc0ae83cd055e))) (q (q (w 0x276c0458028809f 0xa607d818b110a 0x29dc17f808f0dc5 0x924014803d05aa) (w 0xd641ba801500f6 0x22d43fa874d0192 0x2bd436484bb0d8a 0xd3c04087391156)) (q (w 0x9c0018019198a 0x1ea00ac0050252 0x22d43fa8eb5020e 0x22ac57a86c90976) (w 0x422014c0810e72 0x13e427781c11242 0x5404283050dc6 0xf141a78cc501f6))))))) (q (q (q (q (q (q (w 0x924399815d0e9a 0x1402780310052 0x6400e80210006 0x200a00ac129004e) (w 0x3ac0c789750056 0x25dc07d836d0522 0xfc400a839f12d2 0x74010804f0d8a)) (q (w 0x640948003000a 0x6ac1f04015804e 0xf146628a7705aa 0xa4124873302ba) (w 0x25a402589768057 0x112c01e802b073e 0x5410182130892 0x13c36283f10062))) (q (q (w 0xc002801d0042 0x5601380190252 0x176c18f80451b0d 0x20cc69a8029020e) (w 0x5412d8e0717a6 0x13c36486c50976 0x1fd409480050006 0x2bd45b788b50fc2)) (q (w 0x8404087391156 0x10240138019003a 0x298c27e40158032 0x44c0468d3503f2) (w 0x12ec45887cd16de 0x1b2439e88ab15ea 0xc00a80628043 0x57408683c48053)))) (q (q (q (w 0x1dec20b402b855e 0x298c018c4fd08ee 0x37a022c1f90c46 0xc4c1b183d301b6) (w 0x152c3838575061a 0x97402280310662 0x1e2c45487f70042 0x2dbc6a08089116a)) (q (w 0x22c43e687030976 0x1b243a387550b26 0x8639e88ab15ea 0x1c3c31482b5026d) (w 0x3ed43a1403183d6 0x15d418f888b027e 0x350445a878b0972 0x97404d88ab16de))) (q (q (w 0x22842c5868c808b 0x300c07a80dd0ade 0x117c7018363027e 0x974022863b082e) (w 0x172401081eb0226 0x22a43a385930eaa 0x12ec5b78d410112 0x1b2439e88ab15ea)) (q (w 0x21410980688043 0x32467685d506a6 0x26b41b680eb0522 0x2244dd89b50042) (w 0x26c4364873d1156 0xac3c289c511ae 0x1c942da8f068043 0x5dc323887f0ae2))))) (q (q (q (q (w 0x363437680d71482 0x26c446b810d0b2e 0x7f2022c6eb091e 0xc4607809701ea) (w 0x1f843c586c903d6 0x21a44558b6f116a 0x1cf445887cd1166 0x17242d840318a2e)) (q (w 0x1c140188597008a 0x118c358846914c6 0xb3428b84ad175a 0x105438180210942) (w 0x350425d89bb0056 0x2bd404487cf0f9a 0x22ac45988b116de 0x1b2401482af0e7a))) (q (q (w 0x4a40028003138a 0x5744d888d7021a 0x6400a8785003a 0x2d940bd4021804e) (w 0x2bd443489c50d92 0x1cf445588b316de 0x7cc014850b00d6 0x1e144d880210bbe)) (q (w 0x64013801d002a 0x30d42dd40158252 0xeb4119401d96de 0x1b2010c0150006) (w 0xc00a80190e9a 0x52014c02102ba 0xae0018005047a 0x4cc21684830169)))) (q (q (q (w 0x1161a582de8063 0x12e0018db50029 0x106a00ec5d70039 0x2dbc41981fd0b92) (w 0x13e364873d1156 0x1b2400e81331a89 0x10fc1bc873d1156 0x11f400989d480bb)) (q (w 0x347447e87550b92 0x13c1248c5f0716 0x7402e839713b6 0x1d3421f804b0d92) (w 0xc002801506f2 0x22c43e688ab15ea 0xac09480190e7a 0xfdc0174005804e))) (q (q (w 0x2ec437817a802b 0x7cc28580150d92 0x2bd443480050bbe 0x1cf445588b316de) (w 0x6401080290056 0xe09480270006 0x562002c67d1105 0x39c3f440198806)) (q (w 0x1d6c4668ce4803b 0x273c16589188043 0xa62f8856c804f 0xae4b383ab1355) (w 0x2722017c5f11abd 0x193c001404b875a 0x234c28b8336809f 0xc4b289b50a6e)))))) (q (q (q (q (q (w 0x18e49c89ac80bb 0x120412c406787ee 0x10ec34b827b0cda 0x2a4c43f40698006) (w 0x136a035c97b0a7a 0xc4017406d82ba 0x2a741c38b411d3e 0xc09989df0df2)) (q (w 0x17241178754805f 0x1d1c14688a708ae 0x7dc54e89df005e 0xbe0018133070e) (w 0xd9c1c581150e55 0xfd44e680318006 0x1cf44558af5005e 0xc099843b13ca))) (q (q (w 0x7dc35289d480f7 0x177c00a8b650816 0x9d200ac00303e6 0x37d45518e9f0dbe) (w 0x20e1fb800313be 0x5bc6c58df50f81 0xfdc00181f7026a 0x5449c840b0106)) (q (w 0x279c015806d00f6 0x21fc41a83be802b 0x1cac29e853b01a2 0x10ec4d7859b00be) (w 0x360a036c00302ba 0x1ee00181f70266 0x9ec03f805f0715 0xc21d869717d2)))) (q (q (q (w 0xd6200803480ff 0x4cc0ae807f00f5 0x1a4200896a80f7 0xabc1e3407b80f6) (w 0x283a03dc15d00f6 0x100c0f985df16ca 0x1324111845680ff 0x234c4f883bf0a76)) (q (w 0x7dc21d869717d2 0x1fc50f40838006 0x20c1e3407f8806 0x1b403d840b02ba) (w 0x1b7c0794015802a 0x277c44c8aa31d3e 0x1b60018a9d0fce 0x1ee2f4853b1321))) (q (q (w 0x33200ac01513d1 0x8742d082890122 0x9bc02987b68107 0xc50c86a50b4a) (w 0x14ec00d82b280a7 0x1544395853b0022 0xc21d8289041e 0x247c29d806a8113)) (q (w 0xfdc4d684190e56 0x1ae001843b0112 0x64417f824310fd 0x23a40df87e9066e) (w 0xa242f880d91d3e 0x15446768003041e 0x14c4da8289041e 0x2f0430d4089938a))))) (q (q (q (q (w 0x26b41b984191526 0x6fa046c00307ee 0xa0c43f80ef01ee 0x83c044855104de) (w 0x145c035808d0512 0x271439b88b10f9a 0x26d43c28f090876 0x8b2035c00300a6)) (q (w 0x2ba044c0030876 0x25ec549808904de 0x1ee001843b00f6 0x1ca45f08373054d) (w 0x1ac2d0808300f6 0x10a035c00300a6 0xfd445889ad0f9a 0x1ac4e286d10e6e))) (q (q (w 0x1c4a021c7851e12 0x17652a82af00ba 0x259438982211775 0x295445887cd00ba) (w 0x166c02989b5135e 0x100c048809880a7 0x14c2d083eb135a 0x245c02189af0b36)) (q (w 0x65c3954043802a 0xfdc017405386ce 0x246c39b88ab15ea 0x3e421d80530cee) (w 0xeb449a82f10006 0x992017c043002a 0xc48e843b00a6 0x273a029c91d0802)))) (q (q (q (w 0x14c09686f9096e 0xc0218015005e 0xc0968b7880bb 0xfd401889ec80d7) (w 0x4b420080030876 0x16845f9814880f7 0x236001812d1246 0xbc029807b00b9)) (q (w 0x13b2017c0150086 0xc09681f71526 0xf9c0188a068087 0x1f3430886bf0086) (w 0x2afc096873d1162 0xc65118abb067e 0x2341ff812d00d9 0x296c0258a230062))) (q (q (w 0x24dc1d8806b130a 0x10ec00a802f1392 0x14ec7c540158006 0xc605e8014805f) (w 0x2a4c43f883519d9 0xbc395897b0a7a 0x1aec001843b06da 0x100400a8031135e)) (q (w 0x10e4e48031135e 0xa025c47b0005 0x19bc001405384f6 0x1ae333800280bb) (w 0xa036c4810005 0x1214001407b8dbe 0x23e1388002811b 0xa04bc2850005))))))))) (q (q (q (q (q (q (q (q (w 0x19b400140998cca 0x2765f480028137 0xa052cd170005 0x376400140a99826) (w 0x2b671880028157 0xa057cc2b0005 0x26e400140b5906a 0x2e637c8002816f)) (q (w 0xa05dcbf30005 0x156c00140c197c2 0x3367ab80028197 0xa068c3330005) (w 0x3d3400140d59052 0x36e1c8800281af 0xa06ec2670005 0x2684001405580aa))) (q (q (w 0x396483800281bf 0xa073c6990005 0x201400140e983b6 0x3ce34f800281db) (w 0xa07bcec30005 0x1a4c00140f98d4a 0x3fe42a800281fb 0xa080c96f0005)) (q (w 0x10ec00141079042 0x43e35480028213 0xa088c90f0005 0x1a5c001411391b2) (w 0x4a646f8002822b 0xa098c5550005 0x9f40014137945e 0x4fe57680028273)))) (q (q (q (w 0xa0a0cb550005 0xb9c0014143900e 0x52641b8002828b 0xa0a6c3470005) (w 0x286400141519346 0x566590800282af 0xa0adc2cf0005 0x2414001415d8ed2)) (q (w 0x5860f1800282bf 0xa05fc0bf0005 0x234c00141638502 0x59e73a800282cb) (w 0xa0b4c8470005 0x9bc001416b845e 0x5be18d800282db 0xa0b8ca930005))) (q (q (w 0x19ac00141738a6e 0x5de6aa800282eb 0xa0bdc1f70005 0x2394001417d8dba) (w 0x6061aa800282ff 0xa0c1c9df0005 0xa0c001418784ee 0x63651e80028313)) (q (w 0xa0c9c2230005 0x6d400140b18162 0x65e54e8002832b 0xa0ccc3870005) (w 0x1924001419f866e 0x1de03b8002834b 0xa0d3ce9f0005 0x1c8c00141a98db6))))) (q (q (q (q (w 0x13e02784fa8357 0xa0d7c5030005 0xacc0d540038a5e 0x29a0d9c0bf0363) (w 0x6940d940a78732 0x48400241b381fa 0x360c29e8054800b 0x48608481330f42)) (q (w 0x2ec1df807b00b9 0x29c03f80348267 0xe6409040358366 0x1609a800480ff) (w 0x144c480970361 0x29e06b8a20800b 0x2062090c1091189 0x1a6c16e88ff1ea6))) (q (q (w 0x2ec2fa89dd00ee 0x23c12381210036 0xd41b282a50212 0x424090808f0266) (w 0xd4200891c806b 0x424090808f0266 0x161cd8005014e 0xd61cd817b0265)) (q (w 0x48401a83ff00fd 0x141cd81091446 0x1600a80430062 0x1ba200ac19308ad) (w 0x2406f80ed00da 0x4240048069136e 0x14086839d01ce 0xf415082c6800b)))) (q (q (q (w 0x6fc101821300f2 0x42404e85f10322 0x59408a80bb069e 0x22c0e24031823e) (w 0xa629d8028806b 0x10e087819f0135 0x20a034c0bb0135 0x1684144809101ee)) (q (w 0x25404880d080db 0x2ec03540778b42 0x42411b845901ba 0x1e60c4816d030e) (w 0x59203fc1870789 0x145c1e28173033e 0x279c39c837913ca 0x20e07c89d50102))) (q (q (w 0x63c1ba841907bd 0x6241f88885139a 0x273c203808302da 0x141bc803f0812) (w 0x193414f8456807f 0x45404e81650062 0x24407183c50936 0xde420480f90212)) (q (w 0x141bc803f0786 0x1fa018c005080e 0xc6018800506f2 0xc201fc00900b5) (w 0xc63a68005080e 0x271203fc4070009 0x259448b89b5059a 0x115c2b287e68107)))))) (q (q (q (q (q (w 0x23e0be81970ebe 0x10e08a81090085 0x281a048c03113d1 0x23c0c640959272) (w 0x2942047c17d02e2 0x56401c823b06e6 0x12c052853b17e2 0x36a01cc0f902ae)) (q (w 0xacc11b815906d6 0xe405f81a500a6 0xe608480fd01f2 0x2ec29d84c90029) (w 0x45404e805301ca 0x4c79d40158212 0x1d6475c8b150d7e 0xe439e88b10f9a))) (q (q (w 0x151c0a2801f0aae 0x135c0778c568027 0x2440098faa814b 0x702009c031108a) (w 0xc612381bb05e6 0xacc43f837102b1 0x4240be8171011e 0x2d429a8b108123)) (q (w 0x23e084808f0122 0x6aa048c24900b9 0x17c4d740a782a2 0xefc29d88c502b2) (w 0xacc05a801a80bf 0x2f400940b58a76 0x3df40ca801281a3 0x169a068c00501a2)))) (q (q (q (w 0x55c4da40db817a 0x22c43e68dc90302 0x14c419c86eb0e7a 0x6541cb855712ca) (w 0x244433408f811e 0x25944d789c508be 0x55c05389b50106 0x1c04781950212)) (q (w 0x17a041c01301a2 0x424047808319be 0x17e00980d1000e 0x29a041ccdf0fc9) (w 0x17c3c288c5015a 0x4c06881091f56 0x7c5c6816880bf 0x17c03280bd0a8e))) (q (q (w 0xc92009c01301a2 0x8dc3f1864d0196 0xee41d18741083e 0x17e00980e70212) (w 0x107c0a081930fc5 0x16c00a839d0e82 0x42400980e700be 0x5603280408027)) (q (w 0x59a02fc3b70025 0x62429d84590236 0x3e403c823702da 0x4c08485a501fa) (w 0x23e08487e280f3 0x4c00685f113b1 0x4c144820f0aa2 0x2ac16982fe801b))))) (q (q (q (q (w 0x2143f4803d06ee 0x171c0e280d90322 0x357c29d85f10e56 0xa2410785510212) (w 0xa46af403d8026 0xf40098289033e 0x3450189f30a2e 0x1024144820f0aa2)) (q (w 0xde4009873707e2 0x3602f80790102 0x1b2014c5e90c5d 0x36009800d0812) (w 0x21cc0348af308ad 0x45404e818702ca 0x3400a803d8212 0x56002800d0f3e))) (q (q (w 0x2bcc0ae80c109ad 0x1684168405f8a76 0x14009800d002a 0x11cc2b3400d93d2) (w 0x17c406c81c5010a 0x1024009820f0512 0x5c45268888802b 0x106448f801502ee)) (q (w 0x35c02040158212 0x2afc002803d002a 0x2afc0028ac5001a 0x102403b4015801a) (w 0x140068abf002a 0x364f4807f0026 0x3200ac2a10225 0x1ec008403d817a)))) (q (q (q (w 0xbc39580b502e2 0x143cf810906da 0x32017c03d001a 0x101c02c400d8166) (w 0x160178005001a 0x3e1c4b5400d828a 0x22c43e68544805f 0xedc4b2873d0672)) (q (w 0x342ab8039136a 0x7c0098005075a 0xe60068547000a 0x3e4098899d062d) (w 0x14009804b0b4a 0xc94047403d801a 0xa40d440418c9a 0x4c01c85a1043a))) (q (q (w 0x52c0cd4029800a 0xec5858c570b02 0x14e42c785ef00be 0x151c00f83728073) (w 0xd7c05d8dd08077 0x3045f5800d0076 0x42401c858f0a72 0x185201cc013000a)) (q (w 0xe409683010326 0x4242c785390182 0x2c401e40398026 0x2940ac403d8026) (w 0x126c07f829f0566 0x45404e8039007a 0x389a025c0050212 0x2ec0838cdf0076))))))) (q (q (q (q (q (q (w 0xa7c15981590096 0x42408a809d01fe 0xf401c849b001a 0x4ac0d3404b800a) (w 0x106084804080bf 0x1bac0c0802f12c9 0xe3c26b83250d22 0xec020875f0132)) (q (w 0x1cf445887cd00be 0x42429d85ef02b2 0xe424d800d0026 0x1402580290e26) (w 0x7c066402f807a 0x1400680398a8e 0xec3f2403d805e 0xf43008e270022))) (q (q (w 0xbe0068005005e 0x5640c981a709ad 0x42429d85ef0992 0x22201dc013025a) (w 0x30c29e805519be 0xec05d812d0ada 0xffc5c6403b8026 0x14017803b1cba)) (q (w 0x135a014c029001a 0x2c440ac837100be 0xbe009853b0bde 0xf65a083ed10fd) (w 0x34002802f0071 0xbc3f240398052 0xf2020c0050c02 0xdbc1b8836d0022)))) (q (q (q (w 0x3401c86010082 0xe60028029005e 0xbc1b28083014d 0xa60148039000a) (w 0x342a3801f0009 0xea006c0290f0a 0x3401480051e06 0x140738994800b)) (q (w 0xdc18240058026 0xc0c0078044801b 0x134c01b8489060a 0x3e002810900ba) (w 0x61c1a7800d02e9 0x14c087400d800a 0x102403e86a08027 0x5634d8014803f))) (q (q (w 0xb92014c2af009d 0x101c00f402f8a2e 0x544ed89e91356 0x740a3401f800a) (w 0x42c20c8919041e 0x27941f881b7139a 0x259c03884070812 0x236c4e889e91356)) (q (w 0x10fc002801f13b6 0x101449c8020803b 0x6c047401f828a 0x3f43ad88cd0f66) (w 0x26aa00dc4050262 0xeac00ec01d003e 0x106441280f0803f 0x323c5db40218dd6))))) (q (q (q (q (w 0x14b45ac40398bae 0xc0c180f50e56 0x26c35f845f0072 0x3f4084817b0286) (w 0xe39c88ab15be 0x3c22b808d0021 0x5ec08486bf02d6 0x1fec23084bc801f)) (q (w 0xe43a3840d13e6 0xdac00784bb176e 0x3d405c81830332 0x175c05786c31ada) (w 0x5ec1bc843f0212 0x1cd44558af515be 0x53a01cc0050952 0x50c00186bf0e22))) (q (q (w 0x18fc01089cc8007 0x23f400186d107ea 0x2bd408480fd017e 0x1cf445887cd1156) (w 0xe00289db13d2 0x117c388816b029d 0x275401982cd0072 0x22c457a87cd0006)) (q (w 0x9c4f2873d1156 0x4244ed89e90056 0x741bc843f000a 0x1400184a88043) (w 0x2dd41d689188007 0x275439e88b50f16 0x259c00289db0006 0xe00e801f0042)))) (q (q (q (w 0x160c0f98ee51455 0x55419785b70782 0x135c21480bf075a 0x13242e081930c66) (w 0x3ae42e480470342 0x7400181cf0eb6 0x27b2001c0050212 0x944e7401d87da)) (q (w 0x212200fc003000a 0xc1d88021800a 0x406a4027803e 0x27a432184b68057) (w 0xc28c801f02f6 0x2c0784033804e 0x6640ad8541031e 0x146425a80328017))) (q (q (w 0x273a013c0270006 0xc01389e90806 0x1f9c05c8314804f 0x52427984870606) (w 0x5ec0c6817f02d2 0xce002810902fa 0x28ec264815f0eb1 0x6640848367026e)) (q (w 0xe41f389cc8073 0xcc42489cf024a 0x9c00f80050006 0xcc1ff89ce8073) (w 0x9c00f80030072 0x3c415480f28007 0x140848419035a 0x14092800a803f)))))) (q (q (q (q (q (w 0x562005c1090e56 0x23343ad40278a7e 0xe00189e68067 0xd3c04f807308e5) (w 0x128401489391b1e 0xa60018015024e 0x26b4091813906e5 0x2724000891707d6)) (q (w 0x94c08489af0b36 0x6bc0284039800a 0x28da01dc1090932 0x3ec09183750272) (w 0x8450e80750b56 0x1e7c01c81150212 0x8600180290072 0x70401b82f902e9))) (q (q (w 0x140a383490316 0x1eec21781fe8053 0x1ec04282fd0af2 0x28c006842908e6) (w 0x49c002834f030e 0x360018939002a 0xde4e483f500c5 0xdc02c89391b1d)) (q (w 0xedc49c8021001a 0xde52789ae801b 0x19401cc2f70051 0xdc42f8015024e) (w 0xdc3cf800504a6 0xdc50e800504a6 0x3412980210006 0x1444021403d800a)))) (q (q (q (w 0x3241a4808500de 0x26b445180d303e2 0x26d40c3873907d6 0x3c244d7859b1392) (w 0x1060028015024e 0xe6002803904a5 0x10400a812700ca 0x10427380410f3e)) (q (w 0x3401e8041143a 0x10d2006c0030042 0x18bc318802182f2 0x85c1e285bf12b2) (w 0x45c43f403d8006 0x16fc07d8fb90a12 0xdc10883eb135a 0x272401e89af0b36))) (q (q (w 0x3400180051376 0x10610b862e807b 0x10c43558071116d 0x16ac0104043885e) (w 0xf1402180410c62 0xc10b843f000a 0x6e2006c03d001a 0x34775402185ee)) (q (w 0x100c4d7400d807a 0xf64e4800d00ce 0xfec1f780951445 0x3601e800d0812) (w 0x3d408280b91235 0xda414f8030807b 0xc600980530212 0xc426b812f0069))))) (q (q (q (q (w 0x13d41df842f0992 0x45408480530136 0x1ba400a81270026 0x424029809b09ea) (w 0xc61d58013022a 0x14fc39583670031 0x2d3c2fb83bf0212 0x13d422f80310bc6)) (q (w 0x45408480530136 0x341d582530026 0x341d880050006 0x115c26487b28027) (w 0x5ec04d80bf011e 0x50c03d80fd0212 0x10bc0d185728063 0xc41b4816f0376))) (q (q (w 0xc607e82170212 0xfd46fa801f1399 0x60a00fc0bf0062 0x98a018c36b023a) (w 0x200c3a3812f0116 0x357a01ac03112d2 0x10bc21887550e8e 0x3c01a80930b92)) (q (w 0x24e410b80050952 0x13ac4ba400f8062 0x1340e081bb01d2 0x3a201ac2170c62) (w 0x1062178431090e 0x1f9c02080930069 0x42449c800f06d2 0x1cf44558af5042e)))) (q (q (q (w 0x21c4e6400f800a 0x22c43e6800f07ea 0x14254801f0e7a 0x4140548e22801f) (w 0x2b7c57a83f71236 0x5ec49c873d1156 0x140e785e30212 0x110a007c00f0816)) (q (w 0x3c1e3401f8206 0x3e009800d0006 0x4e6fa83eb1105 0x4c10885990a11) (w 0x49401881830fce 0xc620089ec8027 0xc2005c3670015 0x3c1d6801307ea))) (q (q (w 0x4c005800d0006 0xc006800f075a 0x116c050819c8017 0x317c39585590232) (w 0x42400c817b06ce 0x3400783ad0016 0x2e4f4800b0816 0x23aa006c0570075)) (q (w 0xffc4d7400f99be 0xfcc6af4013880a 0x2b5c41c800f1272 0x13240af4019828a) (w 0x18bc0ef81c88063 0xffc56b40358bd6 0x2c00c89cf028a 0x10c453a400b8006)))))))) (q (q (q (q (q (w 0x11cc2918a748033 0x18c4001800b0c66 0x10600582188077 0xea021c42f0c5d) (w 0x10455f403b8006 0xe140dd40418016 0x11cc06381c1038a 0x85c21786330c62)) (q (w 0x11410b803a808b 0x11400c81090006 0x2c00180410212 0x2c1358abe8033) (w 0x35c55f40198032 0x2a8400580191442 0x2f4001c0030016 0x42434d847e8017))) (q (q (w 0x2b7c079865e8033 0x146448e88ab0546 0x217c00180250e72 0x1412980370102) (w 0x4e435b403b8016 0xe5421084528083 0x101c09e81870082 0x2e8c454884b1912)) (q (w 0x444006848f0bee 0x20412981090546 0x3600280fd0032 0x42020c8531225) (w 0xdb40ff80eb016e 0x51c0498357018a 0x104203801905ee 0x14129803710be)))) (q (q (q (w 0xec093800d00ca 0x217c00180fd0032 0x140058253006e 0xa472388a2801b) (w 0x146417b84070f3e 0xdc42f80250bae 0x2c00687a904a6 0xe464a4011800a)) (q (w 0x127c0028049080e 0xdc42f8015024e 0x441e4800504a6 0xdc204800b001a) (w 0x14005825310be 0x272411389ae801b 0x5601285188023 0x84403280050041))) (q (q (w 0x140058011002a 0x36001800d074a 0x345358cef135d 0x614175400d8016) (w 0xd940bd8d83003e 0xc1cc800504a6 0x1bac09d89ec8023 0x443b2873107ea)) (q (w 0x12a439e88b10f9a 0xc1cc80050082 0xe5c129885f0056 0xe6c0068003000a) (w 0x3a42008c003001a 0xf456f85e30152 0x22ac1fb840b02f6 0x42405e82530e7a))))) (q (q (q (q (w 0xc0068011000a 0x441cb885e8023 0xe6c001800d000a 0x3ca006c003001a) (w 0x23fc07883dd11ce 0x74002810906da 0x3400181450023 0x22c43e6802e802b)) (q (w 0xe3401387b28033 0x126c00c8633001e 0x25ac0a681110dd6 0x22d43f080e1051e) (w 0x543d488a30e6a 0xc0068007000a 0x10140b440158102 0x5642968eb30b92))) (q (q (w 0x22ac4f68adf06da 0x20400a873507de 0x1c0058253135e 0x140068003019e) (w 0x660a2800c802b 0x84453d80430199 0x764d780250b5a 0x6400180250021)) (q (w 0x3400a800b003a 0xc00a8061000a 0x16b401a8cec8023 0x4c400289af004a) (w 0x540068011080a 0x2b5a008c0190016 0x38aa00ec9af004a 0x25ac50787350eca)))) (q (q (w 0x228c0408019004a 0x4400680050016 0x2b5c0018015074a 0x2c002800d003a) (w 0x4600580190026 0x4e00380490e01 0xc0068011072e 0xc008839b000a)) (w 0x2b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,5704785945),(1,16644489318),(2,1744998),(3,139100503080984),(4,16711589932),(5,16644579430),(6,138555109089382),(7,16980222048),(8,136351522431078),(9,9335007369983434096668),(10,136347562852380),(11,16711680064),(13,76471974501490424543617069),(17,497709927995637059643976687641),(19,120410953105510),(22,9298113881833933905965),(24,1139541013020713107),(25,16980336668),(31,16711680044),(32,954868685394346024),(36,14227611673),(42,116010624786578),(45,16711680180),(53,129757943185604),(65,139104127500466),(75,12148056197),(77,127558517031076),(95,110513066385510),(109,136351723749429),(115,16712015974),(118,136905036693606),(121,118210990227558),(126,15638012006),(128,139103791849574),(132,1859686),(134,16711581748),(148,75263454591326708315783270),(159,1139547609150726246),(162,2072620),(169,119860458881089),(176,16711360614),(177,1121512867595337824),(201,14094344355),(213,115461003321446),(232,729666712316706881),(297,14228652116),(526,8117540284864371687520),(544,103),(547,136901680930869),(588,118210990497894),(612,124259512262803),(712,119311441666144),(763,963886881375977558),(770,12147621973),(790,120960776274016),(793,190),(854,1139532214645293120),(962,12080578612),(980,954873085051469896),(985,14631403719),(1180,1581243),(1328,29319587441482592480895001),(1452,4464643537328488874004),(1670,279807093454676733519435530269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2478455 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x94c00380490045 0xc1cd8005072e 0x6600a8011001a 0x1ac04d803100a9) (w 0x16441c98584803b 0x17dc07984990c66 0x1c0828b590e5e 0x117c1cd800504a6)) (q (w 0x3f400a8019003a 0x6ac29683970212 0x560018011001a 0x141cb839b0025) (w 0x10453087a88027 0x4c1cd8253000e 0x6ac2968399002a 0xc0068011072e))) (q (q (w 0x10743164013800a 0x1d5c04180270b66 0xc00a800f06ca 0x4c0068011000a) (w 0xe5c00380490d5a 0x440068013000a 0xc008839b0006 0x1c06d8784800f)) (q (w 0xe6c49a400d8006 0x2a1c0058a210002 0xc0068005000e 0x449c84468003) (w 0x402d810d13d2 0x1e1d780008007 0x24003802d002d 0x58400080050006)))) (q (q (q (w 0xe8c02d40038002 0xc1ce80030002 0x140b140038002 0x6a003c00100b6) (w 0x4340a283b90746 0x260008003075e 0xee409480330f65 0x40400280090746)) (q (w 0x1014001800101ce 0xc1d78145021a 0x17043ad40098002 0x5c02d81530326) (w 0x240808005027e 0x2e001800101ce 0x1ea435f8d0d0065 0x74404b80bf01da))) (q (w 0xcec0a984c90016 0x94c00386050202 0x2400b805b007e 0x40738003027e) (w 0x2208109000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h28 h30 h44 h52 h58 h63 h64 h92 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,Z4060,Z785,Z785⟩,(R u30 Z1515 30),Z2372⟩,⟨⟨Z284,Z3810,Z284,Z284⟩,⟨Z908,Z4133,Z908,Z908⟩,Z1755,Z2621⟩,⟨⟨Z451,Z3930,Z451,Z451⟩,(R Z1126 u94 94),Z1958,Z2869⟩,⟨⟨Z599,(R Z3995 u120 120),Z599,Z599⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2219 u111 111) u123 123),Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z805,Z4076,Z805,Z805⟩,Z1583,Z2444⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3833,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z950,Z4150,Z950,Z950⟩,Z1818,Z2681⟩,⟨⟨Z476,Z3947,Z476,Z476⟩,(R u71 Z1171 71),Z2050,(R u57 Z2928 57)⟩,⟨⟨Z652,Z4012,Z652,Z652⟩,(R u92 Z1426 92),Z2262,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),Z4098,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u30 Z1609 30),(R u57 Z2503 57)⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,⟨(R u92 Z1010 92),(R Z4166 u63 63),(R u92 Z1010 92),(R u92 Z1010 92)⟩,(R u37 Z1875 37),Z2754⟩,⟨⟨Z497,(R Z3963 u27 27),Z497,Z497⟩,Z1201,(R u121 Z2106 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z702 u94 94),Z4028,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u92 Z1442 92),(R u101 Z2307 101),Z3439⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,⟨Z884,Z4115,Z884,Z884⟩,Z1723,Z2573⟩,⟨⟨Z410,Z3908,Z410,Z410⟩,Z1076,(R u37 Z1908 37),Z2799⟩,⟨⟨Z548,(R Z3979 u63 63),Z548,Z548⟩,(R u57 Z1253 57),Z2152,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4044 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1497 u94 94) u125 125),Z2346,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3617,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,(R Z4064 u63 63),Z791,Z791⟩,(R u30 Z1519 30),Z2376⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z912,Z4138,Z912,Z912⟩,Z1760,Z2632⟩,⟨⟨Z455,Z3935,Z455,Z455⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R Z2882 u52 52)⟩,⟨⟨Z626,Z3999,Z626,Z626⟩,(R u92 Z1328 92),Z2250,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,Z4081,Z811,Z811⟩,Z1588,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z327 71),Z3858,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z964,(R Z4154 u120 120),Z964,Z964⟩,(R (R Z1842 u44 44) u52 52),Z2688⟩,⟨⟨Z480,Z3951,Z480,Z480⟩,Z1177,(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨⟨Z679,(R Z4016 u63 63),Z679,Z679⟩,(R u92 Z1430 92),Z2266,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4102 u63 63),Z864,Z864⟩,(R u92 Z1638 92),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z365 71),Z3895,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u37 Z1883 37),Z2764⟩,⟨⟨Z522,Z3967,Z522,Z522⟩,Z1209,Z2122,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z707 7),Z4032,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u92 Z1446 92),Z2329,Z3470⟩⟩,⟨⟨⟨Z180,Z3762,Z180,Z180⟩,⟨Z892,Z4120,Z892,Z892⟩,Z1728,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3916,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1103,(R u37 Z1913 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3983,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1270 121),(R Z2166 u122 122),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z764,(R Z4048 u27 27),Z764,Z764⟩,(R u30 Z1503 30),Z2356,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z4068,Z797,Z797⟩,Z1553,Z2381⟩,⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z916,Z4142,Z916,Z916⟩,Z1773,(R Z2641 u123 123)⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R u7 Z1148 7),Z2011,(R u57 Z2919 57)⟩,⟨⟨Z632,Z4004,Z632,Z632⟩,(R u92 Z1373 92),Z2254,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),Z4088,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1592,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3862,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z971,(R Z4158 u120 120),Z971,Z971⟩,Z1846,(R Z2699 u120 120)⟩,⟨⟨Z484,Z3955,Z484,Z484⟩,Z1189,(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨⟨Z685,Z4020,Z685,Z685⟩,(R u92 Z1434 92),Z2271,Z3420⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z873,Z4107,Z873,Z873⟩,(R u37 (R u1 Z1672 1) 37),Z2547⟩,⟨⟨(R u71 Z369 71),Z3899,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),(R u101 Z1890 101),Z2768⟩,⟨⟨Z535,Z3971,Z535,Z535⟩,Z1220,(R (R Z2138 u44 44) u58 58),(R u30 Z3168 30)⟩,⟨⟨(R u7 Z716 7),(R Z4036 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1451 30),Z2335,Z3488⟩⟩,⟨⟨⟨Z185,Z3778,Z185,Z185⟩,⟨Z899,(R Z4125 u120 120),Z899,Z899⟩,Z1735,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1109,(R u101 Z1935 101),Z2813⟩,⟨⟨(R u92 Z575 92),Z3987,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u121 Z1277 121),Z2170,Z3318⟩,⟨⟨Z770,Z4052,Z770,Z770⟩,(R u30 Z1507 30),Z2362,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z801,Z4072,Z801,Z801⟩,(R (R Z1579 u27 27) u63 63),(R Z2408 u63 63)⟩,⟨⟨(R u7 Z306 7),Z3829,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z924,(R Z4146 u63 63),Z924,Z924⟩,Z1799,(R Z2646 u123 123)⟩,⟨⟨Z469,(R Z3943 u27 27),Z469,Z469⟩,(R u71 Z1163 71),Z2029,(R u57 Z2923 57)⟩,⟨⟨Z644,Z4008,Z644,Z644⟩,(R u92 Z1422 92),Z2258,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z4092,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1598,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4162 u120 120),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z1868,(R u37 Z2716 37)⟩,⟨⟨Z490,(R Z3959 u63 63),Z490,Z490⟩,Z1195,(R u121 Z2093 121),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z693,Z4024,Z693,Z693⟩,(R u92 Z1438 92),Z2276,Z3433⟩⟩,⟨⟨⟨Z158,Z3752,Z158,Z158⟩,⟨Z878,Z4111,Z878,Z878⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z389 1),Z3904,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1060,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2778⟩,⟨⟨Z544,Z3975,Z544,Z544⟩,Z1235,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z4040 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2342,Z3506⟩⟩,⟨⟨⟨Z189,Z3784,Z189,Z189⟩,⟨Z904,Z4129,Z904,Z904⟩,Z1751,(R Z2615 u52 52)⟩,⟨⟨Z443,Z3925,Z443,Z443⟩,Z1118,(R u101 Z1939 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u92 Z588 92),Z3991,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1288,(R Z2194 u44 44),Z3323⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,(R u30 Z1511 30),Z2368,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R Z4061 u120 120),Z787,Z787⟩,(R u30 Z1516 30),Z2373⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z909,Z4134,Z909,Z909⟩,Z1756,Z2624⟩,⟨⟨Z452,(R Z3931 u120 120),Z452,Z452⟩,(R Z1127 u94 94),(R u37 (R u7 Z1962 7) 37),Z2875⟩,⟨⟨Z615,Z3996,Z615,Z615⟩,(R u92 Z1316 92),(R Z2220 u123 123),Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,Z4077,Z807,Z807⟩,Z1584,Z2450⟩,⟨⟨(R u71 Z319 71),Z3835,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z952,Z4151,Z952,Z952⟩,Z1822,Z2682⟩,⟨⟨Z477,Z3948,Z477,Z477⟩,(R u71 Z1172 71),Z2052,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u30 Z664 30),(R Z4013 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u92 Z1427 92),Z2263,Z3397⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4099,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u30 Z1620 30),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1011 92),(R Z4167 u63 63),(R u92 Z1011 92),(R u92 Z1011 92)⟩,(R u37 Z1879 37),Z2755⟩,⟨⟨Z500,Z3964,Z500,Z500⟩,Z1202,(R u121 Z2109 121),(R u57 Z3110 57)⟩,⟨⟨(R Z703 u94 94),Z4029,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u92 Z1443 92),(R u101 Z2311 101),Z3443⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z885,Z4116,Z885,Z885⟩,Z1724,Z2577⟩,⟨⟨(R u65 Z415 65),Z3909,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 Z1087 30),(R u37 Z1910 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,(R u57 Z1254 57),Z2154,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),(R Z4045 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1498 u94 94) u125 125),Z2348,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4065,Z794,Z794⟩,(R u30 Z1520 30),Z2377⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨Z913,(R Z4139 u63 63),Z913,Z913⟩,Z1761,Z2633⟩,⟨⟨Z456,Z3936,Z456,Z456⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R Z2883 u64 64)⟩,⟨⟨Z628,(R Z4000 u27 27),Z628,Z628⟩,(R (R Z1339 u94 94) u122 122),Z2251,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),Z4083,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1589,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z966,Z4155,Z966,Z966⟩,(R (R Z1843 u44 44) u52 52),Z2689⟩,⟨⟨Z481,Z3952,Z481,Z481⟩,Z1182,(R Z2061 u120 120),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z680,(R Z4017 u27 27),Z680,Z680⟩,(R u92 Z1431 92),Z2267,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z4103,Z866,Z866⟩,(R u92 Z1649 92),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z366 71),Z3896,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1034,(R u37 Z1885 37),Z2765⟩,⟨⟨Z526,Z3968,Z526,Z526⟩,Z1210,Z2124,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z710 7),(R Z4033 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2330,Z3477⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,⟨Z894,Z4121,Z894,Z894⟩,Z1729,Z2590⟩,⟨⟨(R u65 Z424 65),Z3917,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R u101 Z1932 101),Z2806⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3984,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z765,(R (R Z4049 u27 27) u63 63),Z765,Z765⟩,(R u30 Z1504 30),Z2358,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z4069,Z798,Z798⟩,Z1555,Z2383⟩,⟨⟨(R u7 Z303 7),Z3826,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z917,(R Z4143 u120 120),Z917,Z917⟩,Z1787,(R Z2642 u123 123)⟩,⟨⟨Z461,Z3940,Z461,Z461⟩,(R u7 Z1149 7),Z2022,(R u57 Z2920 57)⟩,⟨⟨Z635,Z4005,Z635,Z635⟩,Z1384,Z2255,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z830 1),Z4089,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1594,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z976,Z4159,Z976,Z976⟩,Z1865,(R u37 Z2703 37)⟩,⟨⟨Z485,(R Z3956 u120 120),Z485,Z485⟩,Z1191,(R u57 Z2074 57),Z3052⟩,⟨⟨Z687,Z4021,Z687,Z687⟩,(R u92 Z1435 92),Z2273,Z3424⟩⟩,⟨⟨⟨Z155,Z3743,Z155,Z155⟩,⟨Z875,Z4108,Z875,Z875⟩,(R u37 (R u1 Z1677 1) 37),Z2551⟩,⟨⟨(R u71 Z370 71),Z3900,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,(R u101 Z1891 101),Z2770⟩,⟨⟨Z538,Z3972,Z538,Z538⟩,Z1222,(R (R Z2140 u44 44) u58 58),(R u30 Z3178 30)⟩,⟨⟨(R u7 Z720 7),(R Z4037 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1473,Z2336,Z3495⟩⟩,⟨⟨⟨Z186,Z3780,Z186,Z186⟩,⟨Z901,Z4126,Z901,Z901⟩,Z1737,Z2594⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,Z1112,(R u101 Z1936 101),(R Z2830 u63 63)⟩,⟨⟨(R u92 Z578 92),Z3988,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u121 Z1279 121),Z2188,Z3319⟩,⟨⟨Z771,Z4053,Z771,Z771⟩,(R u30 Z1508 30),Z2365,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,Z4073,Z802,Z802⟩,Z1580,Z2435⟩,⟨⟨(R u7 Z314 7),Z3830,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z938 u27 27),Z4147,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1813,Z2675⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,(R u71 Z1165 71),Z2031,(R u57 Z2924 57)⟩,⟨⟨(R Z646 u69 69),Z4009,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 Z1423 92),Z2259,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),Z4094,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1603,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4163 u120 120),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,Z1869,(R u37 Z2719 37)⟩,⟨⟨Z491,Z3960,Z491,Z491⟩,Z1197,(R u121 Z2096 121),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58)⟩,⟨⟨Z696,Z4025,Z696,Z696⟩,(R u92 Z1439 92),(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨Z159,Z3753,Z159,Z159⟩,⟨Z879,Z4112,Z879,Z879⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z392 1),(R Z3905 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1072 u69 69) u117 117),Z1905,Z2796⟩,⟨⟨Z545,(R Z3976 u120 120),Z545,Z545⟩,(R u57 Z1242 57),Z2145,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z733 71),(R Z4041 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1494 u94 94),Z2343,Z3509⟩⟩,⟨⟨⟨Z191,Z3791,Z191,Z191⟩,⟨Z905,(R Z4130 u63 63),Z905,Z905⟩,Z1752,(R Z2616 u52 52)⟩,⟨⟨Z444,Z3926,Z444,Z444⟩,Z1121,(R u101 Z1940 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u92 Z591 92),Z3992,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1293 30),(R Z2195 u44 44),Z3324⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,(R u30 Z1512 30),Z2369,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,Z4062,Z788,Z788⟩,(R u30 Z1517 30),Z2374⟩,⟨⟨Z287,Z3814,Z287,Z287⟩,⟨Z910,(R Z4136 u120 120),Z910,Z910⟩,Z1757,Z2626⟩,⟨⟨Z453,(R Z3932 u120 120),Z453,Z453⟩,(R Z1128 u94 94),(R u37 (R u7 Z1971 7) 37),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,(R u92 Z1317 92),(R (R Z2221 u111 111) u123 123),Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z809,(R Z4078 u63 63),Z809,Z809⟩,Z1585,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z958,(R Z4152 u63 63),Z958,Z958⟩,Z1831,Z2683⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R u71 Z1174 71),Z2055,(R u121 Z2942 121)⟩,⟨⟨(R u30 Z668 30),Z4014,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u92 Z1428 92),Z2264,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4100,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1631 u28 28) u64 64),Z2511⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 Z1014 92),(R u37 Z1880 37),Z2758⟩,⟨⟨(R Z519 u27 27),Z3965,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1203,Z2112,(R u57 Z3111 57)⟩,⟨⟨(R Z704 u94 94),(R Z4030 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u92 Z1444 92),(R u101 Z2320 101),Z3446⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,⟨Z889,Z4117,Z889,Z889⟩,Z1726,Z2579⟩,⟨⟨(R u65 Z418 65),Z3910,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1091 30),(R u37 Z1911 37),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,(R u121 Z1265 121),Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z748 71),(R (R Z4046 u27 27) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1501 30),Z2353,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,Z4066,Z795,Z795⟩,(R u30 Z1521 30),Z2378⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z914,Z4140,Z914,Z914⟩,Z1763,Z2636⟩,⟨⟨Z458,(R Z3937 u63 63),Z458,Z458⟩,(R u7 Z1145 7),(R u101 (R u71 Z1997 71) 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z629,Z4001,Z629,Z629⟩,(R u92 Z1368 92),Z2252,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z4086,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1590,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z968,Z4156,Z968,Z968⟩,(R (R Z1844 u44 44) u52 52),Z2693⟩,⟨⟨Z482,Z3953,Z482,Z482⟩,Z1186,Z2064,(R u57 Z3001 57)⟩,⟨⟨Z682,Z4018,Z682,Z682⟩,(R u92 Z1432 92),Z2268,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,Z4105,Z868,Z868⟩,(R (R Z1656 u94 94) u128 128),(R Z2537 u117 117)⟩,⟨⟨(R u71 Z367 71),Z3897,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),Z2766⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,Z1213,Z2126,Z3158⟩,⟨⟨(R u7 Z713 7),(R Z4034 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1448 30),Z2332,Z3479⟩⟩,⟨⟨⟨Z183,Z3769,Z183,Z183⟩,⟨Z895,Z4122,Z895,Z895⟩,Z1732,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1106,(R u101 Z1933 101),Z2807⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3985,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,(R u30 Z1505 30),Z2359,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,Z4070,Z799,Z799⟩,Z1556,Z2386⟩,⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z918,Z4144,Z918,Z918⟩,Z1788,(R Z2644 u123 123)⟩,⟨⟨Z465,Z3941,Z465,Z465⟩,(R u71 Z1158 71),Z2025,(R u57 Z2921 57)⟩,⟨⟨Z637,Z4006,Z637,Z637⟩,(R Z1393 u123 123),Z2256,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z833,Z4090,Z833,Z833⟩,Z1595,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z982,Z4160,Z982,Z982⟩,Z1866,(R u37 Z2706 37)⟩,⟨⟨Z486,Z3957,Z486,Z486⟩,Z1193,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z689,Z4022,Z689,Z689⟩,(R u92 Z1436 92),Z2274,Z3425⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,⟨Z876,Z4109,Z876,Z876⟩,(R u37 (R u1 Z1678 1) 37),Z2560⟩,⟨⟨Z386,Z3902,Z386,Z386⟩,Z1051,(R u101 Z1895 101),Z2771⟩,⟨⟨Z540,Z3973,Z540,Z540⟩,Z1225,(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z722 7),(R Z4038 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1485,Z2340,Z3500⟩⟩,⟨⟨⟨Z187,Z3782,Z187,Z187⟩,⟨Z902,Z4127,Z902,Z902⟩,Z1749,Z2607⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,Z1114,(R u101 Z1937 101),(R Z2832 u63 63)⟩,⟨⟨(R u92 Z582 92),Z3989,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u121 Z1280 121),(R Z2191 u44 44),Z3321⟩,⟨⟨Z774,Z4054,Z774,Z774⟩,(R u30 Z1509 30),Z2366,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z803,Z4074,Z803,Z803⟩,Z1581,Z2437⟩,⟨⟨(R u7 Z315 7),Z3831,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z943 u27 27),Z4148,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1814,Z2676⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,(R u71 Z1167 71),Z2033,(R u57 Z2926 57)⟩,⟨⟨(R Z647 u69 69),Z4010,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1424 92),Z2260,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z4095 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1604,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4164 u63 63) u120 120),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u37 Z1873 37),Z2722⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,Z1199,(R u121 Z2100 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z699 u94 94),Z4026,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u92 Z1440 92),(R u37 Z2290 37),Z3436⟩⟩,⟨⟨⟨Z161,Z3754,Z161,Z161⟩,⟨Z880,(R Z4113 u63 63),Z880,Z880⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z396 1),(R Z3906 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1906 37),Z2797⟩,⟨⟨Z546,Z3977,Z546,Z546⟩,(R u57 Z1244 57),Z2147,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4042 u27 27),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1495 u94 94) u125 125),Z2344,Z3510⟩⟩,⟨⟨⟨Z247,Z3801,Z247,Z247⟩,⟨Z906,(R Z4131 u63 63),Z906,Z906⟩,Z1753,(R Z2618 u52 52)⟩,⟨⟨Z447,Z3927,Z447,Z447⟩,(R Z1123 u94 94),(R u101 Z1941 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u92 Z592 92),Z3993,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u30 Z1294 30),Z2200,Z3325⟩,⟨⟨Z778,Z4058,Z778,Z778⟩,(R u30 Z1513 30),Z2370,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z4063,Z790,Z790⟩,(R u30 Z1518 30),Z2375⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,⟨Z911,Z4137,Z911,Z911⟩,Z1758,Z2627⟩,⟨⟨Z454,Z3934,Z454,Z454⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z3998 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1322,(R (R Z2222 u111 111) u123 123),Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,Z4080,Z810,Z810⟩,Z1586,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z961,Z4153,Z961,Z961⟩,(R (R Z1839 u44 44) u52 52),Z2687⟩,⟨⟨Z479,Z3950,Z479,Z479⟩,(R u71 Z1175 71),(R Z2058 u120 120),(R u121 Z2943 121)⟩,⟨⟨(R u30 Z671 30),Z4015,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u92 Z1429 92),Z2265,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R Z4101 u63 63),Z859,Z859⟩,(R u92 Z1637 92),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1019,(R u37 Z1882 37),Z2760⟩,⟨⟨Z520,Z3966,Z520,Z520⟩,Z1206,Z2117,(R u57 Z3112 57)⟩,⟨⟨Z705,Z4031,Z705,Z705⟩,(R u92 Z1445 92),(R (R Z2325 u111 111) u125 125),Z3469⟩⟩,⟨⟨⟨Z179,Z3761,Z179,Z179⟩,⟨Z891,Z4118,Z891,Z891⟩,Z1727,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z421 65),Z3914,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1099,(R u37 Z1912 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z3982 u27 27),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1268 121),(R Z2164 u122 122),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z758,(R Z4047 u27 27),Z758,Z758⟩,(R u30 Z1502 30),Z2354,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4067,Z796,Z796⟩,(R u30 Z1524 30),Z2380⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨Z915,Z4141,Z915,Z915⟩,Z1765,Z2639⟩,⟨⟨Z459,(R Z3938 u63 63),Z459,Z459⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z631,Z4002,Z631,Z631⟩,(R u92 Z1372 92),Z2253,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z821 1),Z4087,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1591,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z970,(R Z4157 u63 63),Z970,Z970⟩,Z1845,(R Z2696 u120 120)⟩,⟨⟨Z483,Z3954,Z483,Z483⟩,Z1187,(R u57 Z2067 57),(R u57 Z3002 57)⟩,⟨⟨Z683,Z4019,Z683,Z683⟩,(R u92 Z1433 92),Z2269,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,Z4106,Z871,Z871⟩,(R u37 (R u1 Z1666 1) 37),Z2541⟩,⟨⟨(R u71 Z368 71),Z3898,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1044 u5 5),(R u101 Z1889 101),Z2767⟩,⟨⟨Z531,Z3970,Z531,Z531⟩,Z1219,Z2135,(R u30 Z3167 30)⟩,⟨⟨(R u7 Z714 7),(R Z4035 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1449 30),Z2333,Z3483⟩⟩,⟨⟨⟨Z184,Z3776,Z184,Z184⟩,⟨Z897,(R Z4124 u120 120),Z897,Z897⟩,Z1734,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1108,(R u101 Z1934 101),Z2810⟩,⟨⟨Z573,Z3986,Z573,Z573⟩,(R u121 Z1276 121),(R Z2169 u122 122),Z3317⟩,⟨⟨Z769,Z4051,Z769,Z769⟩,(R u30 Z1506 30),Z2361,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z4071,Z800,Z800⟩,(R (R Z1578 u27 27) u63 63),Z2389⟩,⟨⟨(R u7 Z305 7),Z3828,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z921,Z4145,Z921,Z921⟩,Z1791,(R Z2645 u123 123)⟩,⟨⟨Z467,Z3942,Z467,Z467⟩,(R u71 Z1161 71),Z2028,(R u57 Z2922 57)⟩,⟨⟨Z641,Z4007,Z641,Z641⟩,(R u92 Z1421 92),Z2257,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z4091,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1597,Z2488⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4161 u63 63),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z1867,(R u37 Z2712 37)⟩,⟨⟨Z487,Z3958,Z487,Z487⟩,Z1194,(R u57 Z2080 57),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z691,Z4023,Z691,Z691⟩,(R u92 Z1437 92),Z2275,Z3427⟩⟩,⟨⟨⟨Z157,Z3750,Z157,Z157⟩,⟨Z877,(R Z4110 u120 120),Z877,Z877⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z387,Z3903,Z387,Z387⟩,Z1054,(R u101 Z1898 101),Z2777⟩,⟨⟨Z541,Z3974,Z541,Z541⟩,(R Z1233 u120 120),(R Z2142 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4039 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1487,Z2341,Z3501⟩⟩,⟨⟨⟨Z188,Z3783,Z188,Z188⟩,⟨Z903,Z4128,Z903,Z903⟩,Z1750,Z2614⟩,⟨⟨Z441,Z3924,Z441,Z441⟩,Z1115,(R u101 Z1938 101),Z2850⟩,⟨⟨(R u92 Z586 92),Z3990,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1282,(R Z2193 u44 44),Z3322⟩,⟨⟨Z775,Z4055,Z775,Z775⟩,(R u30 Z1510 30),Z2367,Z3589⟩⟩⟩,⟨⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z804,(R Z4075 u120 120),Z804,Z804⟩,Z1582,Z2439⟩,⟨⟨(R u7 Z316 7),Z3832,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z947,(R Z4149 u120 120),Z947,Z947⟩,Z1817,Z2677⟩,⟨⟨Z473,Z3946,Z473,Z473⟩,(R u71 Z1169 71),Z2034,(R u57 Z2927 57)⟩,⟨⟨(R Z651 u69 69),Z4011,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1425 92),Z2261,Z3388⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨(R u65 Z849 65),(R Z4096 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1606,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 Z998 92),Z4165,(R u92 Z998 92),(R u92 Z998 92)⟩,(R u37 Z1874 37),Z2753⟩,⟨⟨Z494,Z3962,Z494,Z494⟩,Z1200,(R u121 Z2102 121),(R u92 Z3098 92)⟩,⟨⟨(R Z701 u94 94),Z4027,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u92 Z1441 92),Z2299,Z3437⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z882,Z4114,Z882,Z882⟩,Z1712,Z2568⟩,⟨⟨(R u1 Z398 1),Z3907,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1075 u69 69) u117 117),(R u37 Z1907 37),Z2798⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,(R u57 Z1245 57),Z2150,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z739 71),(R Z4043 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1496 u94 94) u125 125),Z2345,Z3512⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3806,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z907,Z4132,Z907,Z907⟩,Z1754,(R Z2619 u52 52)⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,(R Z1124 u94 94),Z1957,Z2863⟩,⟨⟨Z594,Z3994,Z594,Z594⟩,(R u30 Z1305 30),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨⟨Z782,Z4059,Z782,Z782⟩,(R u30 Z1514 30),Z2371,Z3610⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
