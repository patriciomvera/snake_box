import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139652339056726) (lf 286725) (lf 286725)) (lf 101166412513416) (lf 1925339) (lf 132507124990160)) (node (lf 1220629) (lf 62125695639569) (lf 103367511432038939215151174) (lf 1148555360443678942)) (node (lf 50031738724379) (lf 3825655833) (lf 1008927827197264028) (lf 3522857)) (node (lf 123705863954589) (lf 105015911309471) (lf 1108016365720617126) (lf 3424613))) (node (node (lf 1677860873) (lf 1053944579064430763) (lf 15906480269) (lf 811091)) (node (lf 14295441557) (lf 8855234388183685070992) (lf 729175) (lf 3326211)) (node (lf 51131384569877) (lf 1531963) (lf 140202699612375) (lf 3408193)) (node (lf 2617548835) (lf 4362575929) (lf 860201) (lf 3408241))) (node (node (lf 112161729937549) (lf 1062952877965025450) (lf 6107603027) (lf 974951)) (node (lf 118208171548823) (lf 12685090995) (lf 123709622493337) (lf 3244303)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 1013431976714764496) (lf 3195211)) (node (lf 56627600613411) (lf 869298094524989600) (lf 62129722662957) (lf 3416479))) (node (node (lf 10805715081) (lf 12819226795) (lf 102762089264516544363790356) (lf 8523833403)) (node (lf 84628054252200188107194376) (lf 93696104730989123407757334) (lf 16846119067) (lf 3391773)) (node (lf 12819095703) (lf 35738356211743) (lf 15839568068) (lf 3359063)) (node (lf 127005875364007) (lf 179227241136199) (lf 132507192090799) (lf 125355600674856)))) (node (node (node (node (lf 872488965) (lf 139653278580836) (lf 872488965) (lf 872488965)) (lf 32438613270563) (lf 7315529805) (lf 132506990543024)) (node (lf 15944596496389) (lf 106114751783081) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (lf 120409073885339) (lf 3825541145) (lf 53332690001951) (lf 3359031)) (node (lf 88521223381137) (lf 140200551833775) (lf 7584161895) (lf 3359079))) (node (node (lf 92919001391241) (lf 24741897609229) (lf 7583965261) (lf 2056439)) (node (lf 30238247673875) (lf 3691405331) (lf 6510288981) (lf 3482023)) (node (lf 85837127663780156267462668) (lf 94905178124558541550600218) (lf 1144037465621479582) (lf 3227973)) (node (lf 12013854883) (lf 106115691421881) (lf 7449960547) (lf 3391859))) (node (node (lf 1433745) (lf 3288719403) (lf 12470404365078758055954) (lf 8523800631)) (node (lf 118209782210711) (lf 12617924756) (lf 1794139) (lf 3490065)) (node (lf 6375612447) (lf 12685107373) (lf 1013430876934635680) (lf 3440973)) (node (lf 56628003266595) (lf 6778691653) (lf 130307900350637) (lf 3441023))) (node (node (lf 14027071633) (lf 16040583343) (lf 121510330785941) (lf 17114816731)) (node (lf 101715631349911) (lf 7010591510958326464662) (lf 53332555816989) (lf 3359011)) (node (lf 1318945) (lf 69823216705591) (lf 15839568068) (lf 3539287)) (node (lf 1035927981531652258) (lf 4765294601) (lf 140203773485287) (lf 105565330604086)))) (node (node (node (lf 4630683653) (lf 102815948431523) (lf 100344827939109294114897932) (lf 958547)) (node (lf 86321931657363) (lf 132503030833321) (lf 9076798002144061472918) (lf 1040449)) (node (lf 981886983952629915) (lf 106115288719529) (lf 12913153249393756520478) (lf 3506487)) (node (lf 123705863938193) (lf 9371810785588751548574) (lf 7047274537) (lf 3539303))) (node (node (lf 24740957921293) (lf 59926403915789) (lf 12396716473473078755344) (lf 2056371)) (node (lf 47832447000599) (lf 1532083) (lf 5973385241) (lf 3178761)) (node (lf 121506572230805) (lf 9224227824150620029098) (lf 123710025212121) (lf 3227975)) (node (lf 55528357404707) (lf 106115557171377) (lf 16040960235) (lf 3408249))) (node (node (lf 1140957193) (lf 4228243495) (lf 14698602707) (lf 17114783975)) (node (lf 963870386419851410) (lf 34638307680279) (lf 6107586587) (lf 3227927)) (node (lf 6375858207) (lf 12953559197) (lf 7181492323) (lf 3244369)) (node (lf 100616656707747) (lf 55531042021381) (lf 130307497500845) (lf 116558433779736))) (node (node (lf 1812111379) (lf 35737416622121) (lf 121510330671253) (lf 2089087)) (node (lf 6789122479188201341064) (lf 9076653869361651826838) (lf 53332555702301) (lf 3227943)) (node (lf 35736342732825) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3244383)) (node (lf 89464347826477860678582308) (lf 12101532535098593296452) (lf 1974385) (lf 1523770)))) (node (node (node (lf 22541666164741) (lf 129205167055019) (lf 14832738501) (lf 974899)) (node (lf 117108525670547) (lf 106114751733905) (lf 5973401685) (lf 3162371)) (node (lf 15944730714125) (lf 12953526425) (lf 123710025195679) (lf 3506491)) (node (lf 123708011454617) (lf 4362592313) (lf 7047258153) (lf 3244399))) (node (node (lf 95118293082253) (lf 90673421238057828838834188) (lf 123159329734800) (lf 958549)) (node (lf 87421443301523) (lf 12282388643) (lf 729113) (lf 3326217)) (node (lf 8117288054694580748428) (lf 1548349) (lf 123710025179297) (lf 3424585)) (node (lf 55528357404677) (lf 869299194305118384) (lf 16846250155) (lf 3506553))) (node (node (lf 5436088337) (lf 11879702695) (lf 1744981) (lf 16577781943)) (node (lf 18143619768329) (lf 93694038668630720082395158) (lf 16846135515) (lf 3424537)) (node (lf 14966595743) (lf 35738356244535) (lf 107598678076773038304280612) (lf 3391829)) (node (lf 127005875314855) (lf 15302492357) (lf 69826438291503) (lf 100066027552796))) (node (node (lf 10403094675) (lf 62125695672361) (lf 990909030104334484) (lf 140204578824383)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 123709890928845) (lf 3408169)) (node (lf 53328528744465) (lf 140200686117047) (lf 135255904018630) (lf 3490145)) (node (lf 97318121824393) (lf 12101532535098593280008) (lf 132507192107217) (lf 131955623329876))))) (node (node (node (node (node (lf 141839281831940) (lf 1835104) (lf 141839281831940) (lf 141839281831940)) (lf 828759099802173576) (lf 15705260236) (lf 132507124990128)) (node (lf 15944596496403) (lf 91882494649641645491191824) (lf 103367511432038939215151126) (lf 1148555360443678910)) (node (lf 87421711769747) (lf 35737953443865) (lf 995415378645057692) (lf 3522861)) (node (lf 106113677910169) (lf 140200551866551) (lf 7047274597) (lf 3457381))) (node (node (lf 2751602697) (lf 1053944579064422562) (lf 8707854109071898083468) (lf 811059)) (node (lf 14295474325) (lf 1466419) (lf 5973401625) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 94902964506261946789871642) (lf 140202699579551) (lf 3440961)) (node (lf 2886000675) (lf 4362575905) (lf 1925227) (lf 3457393))) (node (node (lf 112161730035853) (lf 1062952877763674252) (lf 5704933395) (lf 974935)) (node (lf 118209782161559) (lf 12617973938) (lf 123159866687700) (lf 3260687)) (node (lf 1302559) (lf 12953559227) (lf 1013431976714764448) (lf 3244363)) (node (lf 30239724216359) (lf 1613893) (lf 59930162339885) (lf 3359103))) (node (node (lf 11879456905) (lf 16040452267) (lf 102762974726248130400632852) (lf 8255266875)) (node (lf 88520954929301) (lf 93696104730988573316399126) (lf 9224371956933029675162) (lf 3522845)) (node (lf 14966579351) (lf 69823350956087) (lf 1933541) (lf 3408215)) (node (lf 819750800968704162) (lf 1753287) (lf 140203907735783) (lf 126455112319016)))) (node (node (node (node (lf 1409359877) (lf 1884262) (lf 1409359877) (lf 1409359877)) (lf 58827831877675) (lf 6241755205) (lf 974965)) (node (lf 46731190542357) (lf 132503030849705) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 120407194820755) (lf 12953526455) (lf 69825364451415) (lf 3408183)) (node (lf 106113677893785) (lf 140200551833759) (lf 7584161895) (lf 3408231))) (node (node (lf 10201727113) (lf 59926403964965) (lf 7584096337) (lf 2023635)) (node (lf 47830433718291) (lf 3959840803) (lf 53332287332377) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 94905178115550791936065562) (lf 1144036915530088606) (lf 3293509)) (node (lf 97867944738979) (lf 106115691421873) (lf 8255299691) (lf 3506547))) (node (node (lf 1433759) (lf 3288719399) (lf 14430150867) (lf 7986798679)) (node (lf 819742003801809042) (lf 12617973908) (lf 6376104027) (lf 3358995)) (node (lf 2080595991) (lf 12685107357) (lf 6913040483) (lf 3457357)) (node (lf 56628540137507) (lf 5704818693) (lf 132507057823949) (lf 92369177608216))) (node (node (lf 14027202705) (lf 1450033) (lf 117112149942421) (lf 17114816699)) (node (lf 119307280507017) (lf 9076653869361651925158) (lf 51133398294557) (lf 3522851)) (node (lf 18144022470681) (lf 69823216705583) (lf 1892455) (lf 3359067)) (node (lf 1384489) (lf 5973270537) (lf 140203773452463) (lf 117659958689846)))) (node (node (node (lf 4630814725) (lf 129204227498147) (lf 14832771277) (lf 958515)) (node (lf 10268876947) (lf 106114751766673) (lf 9076798001593970114710) (lf 925793)) (node (lf 981886983952621714) (lf 106115288719513) (lf 12913288357932669026334) (lf 3522871)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 7584161893) (lf 3359083))) (node (node (lf 24740957888517) (lf 90671650296583557193433100) (lf 132506252353741) (lf 1728691)) (node (lf 47832446984211) (lf 1466531) (lf 794713) (lf 3211529)) (node (lf 121508719730843) (lf 9224227824150620029082) (lf 123710025212113) (lf 3342663)) (node (lf 24741763391493) (lf 106115557171361) (lf 16846266603) (lf 3424633))) (node (node (lf 3288473609) (lf 7449468967) (lf 14430134419) (lf 17114783959)) (node (lf 1253401) (lf 30239992635415) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 10805829787) (lf 12684992669) (lf 6913024035) (lf 3342673)) (node (lf 127004935774371) (lf 11953940565911115702276) (lf 1080994218401956012) (lf 117657945423896))) (node (node (lf 1812127763) (lf 62125695688745) (lf 990910679573217476) (lf 8523735135)) (node (lf 7969714099905612644488) (lf 9076653868811560468630) (lf 51132995575837) (lf 3309863)) (node (lf 53328528777241) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3277151)) (node (lf 89464347826474012186542088) (lf 12101460473105837752328) (lf 62129856946257) (lf 117660629778496)))) (node (node (node (lf 1677795333) (lf 129205167022243) (lf 15906480325) (lf 1007715)) (node (lf 14295408787) (lf 132504104607913) (lf 48934106603545) (lf 3195139)) (node (lf 18143888187405) (lf 12416524441) (lf 140202833862871) (lf 3522875)) (node (lf 123708011454609) (lf 35738356162593) (lf 7047258153) (lf 3285391))) (node (node (lf 112710479126669) (lf 90673421238059478307602444) (lf 131955422757008) (lf 7852564565)) (node (lf 100615582834835) (lf 12282388627) (lf 123709622509781) (lf 3244301)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 123710025113761) (lf 3457353)) (node (lf 10773348923200854310916) (lf 869299194305118368) (lf 1126030764565946538) (lf 3539321))) (node (node (lf 82209907429036952849055752) (lf 12819243183) (lf 46734814781461) (lf 16577650871)) (node (lf 84628054252200188107210772) (lf 93696104730989123407855654) (lf 14832853147) (lf 3473689)) (node (lf 10671579287) (lf 35738356244527) (lf 107598382910851810972958756) (lf 3473749)) (node (lf 100617059360931) (lf 125358554316997) (lf 13503584177088541573166) (lf 1277980))) (node (node (lf 10403111059) (lf 35737416605713) (lf 990910679573102740) (lf 140204578693311)) (node (lf 7969822190145161560200) (lf 4362543159) (lf 123709890928797) (lf 3424553)) (node (lf 87046201075363972919820304) (lf 140200686117039) (lf 135255904018598) (lf 3514795)) (node (lf 101716168335497) (lf 181426532859980) (lf 132507192107185) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 101166882300040) (lf 1679437) (lf 1085498367919390896)) (node (lf 46730922074131) (lf 106114751783085) (lf 103367511405016791359471638) (lf 1148555360443547838)) (node (lf 102815008792731) (lf 4362543145) (lf 1826911) (lf 3522863)) (node (lf 123705863954585) (lf 140200551866543) (lf 7047274597) (lf 3506533))) (node (node (lf 2751668233) (lf 1417261) (lf 1712209) (lf 679987)) (node (lf 954848893111279762) (lf 3959873587) (lf 5973401625) (lf 3391749)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 1144037465621479638) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 4362543153) (lf 7449976939) (lf 3482023))) (node (node (lf 148437157003280) (lf 1062952877965025420) (lf 6107619411) (lf 974903)) (node (lf 100615985488019) (lf 103366442500244) (lf 119311374647448) (lf 3293455)) (node (lf 2214846487) (lf 106115557187757) (lf 1013431976714698912) (lf 3342667)) (node (lf 56628003282983) (lf 5704884293) (lf 132507057873125) (lf 3383707))) (node (node (lf 14026940553) (lf 12819226791) (lf 102762974708232082422267924) (lf 8255135803)) (node (lf 84122774184073) (lf 105015777091751) (lf 1810525) (lf 3178785)) (node (lf 14966841503) (lf 34638576148527) (lf 15839568068) (lf 3473751)) (node (lf 1035923583082487970) (lf 1884359) (lf 132507192058031) (lf 1376296)))) (node (node (node (node (lf 2483101701) (lf 1966192) (lf 2483101701) (lf 2483101701)) (lf 58827831894059) (lf 7315497029) (lf 1007733)) (node (lf 46730922074117) (lf 132504104607919) (lf 9076798002144061571222) (lf 1040497)) (node (lf 837756402579759250) (lf 12416639145) (lf 52232909938719) (lf 3424567)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 860263) (lf 3457383))) (node (node (lf 11275468937) (lf 59926672416805) (lf 6510223377) (lf 2023603)) (node (lf 30238650343447) (lf 3959840787) (lf 729173) (lf 3522821)) (node (lf 88521223397525) (lf 105015911211163) (lf 1843297) (lf 3342661)) (node (lf 24741763391523) (lf 106115691421857) (lf 7449960491) (lf 3252619))) (node (node (lf 11678236816) (lf 4228259887) (lf 14698586323) (lf 7986798647)) (node (lf 963857191877664914) (lf 1499191) (lf 6376087635) (lf 3522835)) (node (lf 4228112407) (lf 103916399599773) (lf 7181475939) (lf 3178833)) (node (lf 56628540203047) (lf 6778560517) (lf 132507057823917) (lf 100065759117336))) (node (node (lf 7674638256168252833928) (lf 26941189365801) (lf 121510599237781) (lf 16846250171)) (node (lf 88520954912905) (lf 9076653869361651925142) (lf 53332555767885) (lf 3178789)) (node (lf 35736342749209) (lf 106115691405495) (lf 57731273252903) (lf 3440987)) (node (lf 31339370061861) (lf 7047012361) (lf 1080995317913796782) (lf 125356540198966)))) (node (node (node (lf 78582687194285503361908741) (lf 129205167038635) (lf 15906513101) (lf 974947)) (node (lf 117108257235091) (lf 132504104607917) (lf 1777753) (lf 925761)) (node (lf 1286173) (lf 101717107875993) (lf 123710025195735) (lf 3359035)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 7584161893) (lf 3162479))) (node (node (lf 42334217805837) (lf 90673421238059478307651620) (lf 132505178579089) (lf 137455463973042)) (node (lf 47832447049751) (lf 1466515) (lf 6510288921) (lf 3227913)) (node (lf 121508719730837) (lf 9224227824150619963546) (lf 123710025212065) (lf 3375433)) (node (lf 55528357437477) (lf 106115557105825) (lf 15906726059) (lf 3449251))) (node (node (lf 5435957257) (lf 7449600047) (lf 14698569875) (lf 17114783927)) (node (lf 18143619768341) (lf 34638307581975) (lf 14967087323) (lf 3375385)) (node (lf 10805829783) (lf 864795044787617948) (lf 1876069) (lf 3342675)) (node (lf 100617059377319) (lf 125908377247941) (lf 1067481769849749676) (lf 1245208))) (node (node (lf 82814444134824463330082835) (lf 35737416605737) (lf 990910679573217428) (lf 115457101795695841518534718)) (node (lf 7969822190145161576596) (lf 1515577) (lf 123709890978005) (lf 3326247)) (node (lf 53328528777233) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3318163)) (node (lf 89464347826477860678582280) (lf 12101532535097922191368) (lf 7584211025) (lf 1572928)))) (node (node (node (lf 2751537157) (lf 837765199746654370) (lf 13758931085) (lf 1007699)) (node (lf 10537345173) (lf 132503030800529) (lf 6510288983) (lf 3227907)) (node (lf 51129505521685) (lf 106115288604825) (lf 123710025162911) (lf 3350935)) (node (lf 7084274890716363292816) (lf 4362592305) (lf 925801) (lf 3309935))) (node (node (lf 112711552966797) (lf 103915728511147) (lf 1728595) (lf 2023543)) (node (lf 118207768879251) (lf 12550824099) (lf 119311441764505) (lf 3162383)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 123709890961617) (lf 3490121)) (node (lf 1368103) (lf 869299194305052832) (lf 1941613) (lf 3187075))) (node (node (lf 10805715085) (lf 16040468655) (lf 51132995510293) (lf 13872483031964266987576)) (node (lf 84628054252196339615170568) (lf 93696104730989123407855638) (lf 14967070875) (lf 3490073)) (node (lf 12819095707) (lf 35738356244511) (lf 107598678058756990325784612) (lf 3490133)) (node (lf 127005338427555) (lf 1630279) (lf 132507192090855) (lf 105564391079976))) (node (node (lf 14161240211) (lf 62126769446957) (lf 1761367) (lf 140204310388927)) (node (lf 32437673631771) (lf 31339772715033) (lf 123709890863261) (lf 3457321)) (node (lf 87046201075363972919787536) (lf 140200686117023) (lf 130857387475110) (lf 3375461)) (node (lf 828759099802173576) (lf 1794253) (lf 132507191877809) (lf 131955757547606))))) (node (node (node (node (node (lf 1327250) (lf 1867876) (lf 1327250) (lf 1327250)) (lf 32438747504683) (lf 5436448837) (lf 132507124760752)) (node (lf 46731190509587) (lf 132503030849709) (lf 103367511432038939215052822) (lf 1148555359906676926)) (node (lf 102814874558611) (lf 4362543129) (lf 53332690034775) (lf 3309873)) (node (lf 123708011454623) (lf 140200551866527) (lf 57731273498665) (lf 3539301))) (node (node (lf 9740061028098951421956) (lf 26941055131685) (lf 6510223437) (lf 111830139851395718072385586)) (node (lf 1237015) (lf 3691405347) (lf 6510288981) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 94905178124558541550665754) (lf 1008928926708973726) (lf 3547567)) (node (lf 11476983971) (lf 96716463925156082222497824) (lf 7315742763) (lf 3359091))) (node (node (lf 1302673) (lf 1433647) (lf 5839151123) (lf 8523800679)) (node (lf 118209782145171) (lf 12349489300) (lf 123159866687640) (lf 3326223)) (node (lf 4228128799) (lf 106115557187741) (lf 1013431976446263456) (lf 3391821)) (node (lf 56628540153895) (lf 6778626117) (lf 132507057873069) (lf 3408255))) (node (node (lf 11879587985) (lf 16040452263) (lf 102762974726248130400518164) (lf 17114816747)) (node (lf 88520954929289) (lf 105015642742935) (lf 53332555817045) (lf 3277089)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 1876164) (lf 3490135)) (node (lf 1035927981531660455) (lf 7047012421) (lf 140203907735727) (lf 1409068)))) (node (node (node (node (lf 2483200005) (lf 2080894) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 5167947789) (lf 958563)) (node (lf 46731190509573) (lf 106114751766697) (lf 9076770979996205891734) (lf 1040481)) (node (lf 981871590655615122) (lf 12416639129) (lf 69825364418591) (lf 3473719)) (node (lf 106113677893777) (lf 9371810785588751548590) (lf 7047274537) (lf 3506535))) (node (node (lf 11275534473) (lf 59927477723173) (lf 7583965201) (lf 2056403)) (node (lf 47830836387863) (lf 1499315) (lf 5973385241) (lf 3547567)) (node (lf 88521223397517) (lf 7010609527555859234970) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 55528088969251) (lf 106115691389089) (lf 109412288176133265261609002) (lf 3375481))) (node (node (lf 1187857) (lf 7449485359) (lf 14295916691) (lf 7986667575)) (node (lf 963870386419859607) (lf 31339772698647) (lf 8255168603) (lf 3211543)) (node (lf 6375596055) (lf 12953559213) (lf 6778806307) (lf 3211601)) (node (lf 10846928735012546469922) (lf 55531042086981) (lf 132507057627309) (lf 105563317338136))) (node (node (lf 1543675923) (lf 35737416622125) (lf 119311307415701) (lf 16846119099)) (node (lf 119307280490633) (lf 9076626847213796245654) (lf 53332555767837) (lf 3211559)) (node (lf 18143888220177) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 26940786647049) (lf 7046995977) (lf 1144045712696983726) (lf 1490998)))) (node (node (node (lf 1122313) (lf 102816082649251) (lf 14027432077) (lf 974931)) (node (lf 10537312403) (lf 132503030833297) (lf 5973401685) (lf 794689)) (node (lf 18143888236565) (lf 12953526441) (lf 140202833862875) (lf 3391803)) (node (lf 123705863905425) (lf 1581121) (lf 860261) (lf 3211631))) (node (node (lf 9887797121270329483268) (lf 90673421238059478307651596) (lf 132506252353681) (lf 958565)) (node (lf 10256777044239291965458) (lf 12550856883) (lf 6510288921) (lf 3293449)) (node (lf 6936696433977169445004) (lf 9224218816401005428890) (lf 123710025179345) (lf 3408201)) (node (lf 55528088969221) (lf 106115288670369) (lf 16040943787) (lf 3473785))) (node (node (lf 3288604689) (lf 91277957943850287122169894) (lf 981902380739747986) (lf 16577781975)) (node (lf 13745439023113) (lf 65424633159703) (lf 14832853203) (lf 3408153)) (node (lf 12819112095) (lf 1564735) (lf 107598678076773038304280644) (lf 3375445)) (node (lf 127005338443943) (lf 14228750533) (lf 1957999) (lf 94568469331996))) (node (node (lf 10134659219) (lf 26941055115281) (lf 972894631594852500) (lf 140204578824415)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 123709890977949) (lf 3375401)) (node (lf 35736342700049) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3342687)) (node (lf 89464347826477860678565896) (lf 12101532535098593296392) (lf 111225344864161882050265136) (lf 125358553464916)))) (node (node (node (lf 22541666230281) (lf 1053937981860438178) (lf 15906611405) (lf 1007667)) (node (lf 117108525703317) (lf 132504104607889) (lf 53332287348761) (lf 3252619)) (node (lf 51129237020685) (lf 864792845495894168) (lf 140202833862815) (lf 3375425)) (node (lf 1335331) (lf 4362592289) (lf 7584161833) (lf 3342703))) (node (node (lf 112160656195725) (lf 846773498580123788) (lf 5839167571) (lf 1040503)) (node (lf 100615985504407) (lf 12550824083) (lf 123709622509721) (lf 3211535)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 123709890896033) (lf 3539273)) (node (lf 30239321546787) (lf 869299194036617376) (lf 59930565189677) (lf 3219847))) (node (node (lf 14026940557) (lf 11745452199) (lf 102762974726248130400632900) (lf 2056315)) (node (lf 84628054252200188107210760) (lf 93696104703966975552176150) (lf 14698569883) (lf 3522841)) (node (lf 14966579355) (lf 35738356211759) (lf 107598678076773038304034852) (lf 3539285)) (node (lf 127005875298467) (lf 6912925767) (lf 140203907735787) (lf 117659019165736))) (node (node (lf 7748434236364146507923) (lf 35737416572945) (lf 52232641470487) (lf 140203773386943)) (node (lf 32437539397651) (lf 3825655849) (lf 1008927827197329612) (lf 3506473)) (node (lf 106113677910173) (lf 105015911309487) (lf 135255433986214) (lf 3391845)) (node (lf 101166882300070) (lf 1925325) (lf 132507057660081) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2046241862505b9 0x1186230861108cd 0x132233c3c908bd 0x100a409c1910302) (w 0xb0a40ac6670cd2 0x1f043d84817869e 0xc35186a09033 0x10dc14e86068d43)) (q (w 0x1a743d687429037 0xb2240ec00307f6 0x1f043ac481f8102 0x1c9635787249043) (w 0x1a72411c7a50f05 0x1aec34ec0030d3e 0x4ac092803701fe 0x1a6c3df86be806f))) (q (q (w 0x3f434fc003008a 0x49401986bb81fe 0xc3c16348258256 0x20a63e28708904f) (w 0x8123c4c7c50f11 0xc5c1dc482b8052 0x20be41487ae905b 0xc3c418c0a1058d)) (q (w 0x10dc2a24833855e 0x20de1358608906b 0x158a355c6ab0eb9 0x13dc2a2475d8b9a) (w 0x20ee0d381e89073 0x1a8e02286a30d8d 0x188c16f46c78e66 0xb2241ec64d0ae2)))) (q (q (q (w 0x5c06f483f8146 0x17ec2b1484182d2 0x21163d386269087 0x15c2423c44b0911) (w 0x183c3058849838e 0x21360ec857e9097 0x32a386c7b50e19 0x1eba427c15b00f6)) (q (w 0x26c16448518f12 0x1ece3da87b290a7 0x1f0a42ac2af0585 0x1abc38947c38f8a) (w 0xad404d82c48e27 0x2166225848e90af 0xb1a3bcc77b0ef1 0x158a42dc09b056a))) (q (q (w 0x584066485d8b92 0x1d0242fc2eb05de 0x1141fd86bf0f7e 0x1c243e286d490c3) (w 0x218e15982c28e13 0x1bda432c15f021d 0xacc16448679052 0xc6418d87dc90d3)) (q (w 0x21b614d860290d7 0x1fa3c0c7b50f01 0x18ec313486f889e 0x20843d84871887e) (w 0x197243ac46510e7 0xc5c0fe48778f62 0x24c1624879851e 0x21f6329848c90f7))))) (q (q (q (q (w 0x126443fc43f08c9 0x220e22684749103 0xcca442c33f0fe1 0x1f043bf488786e6) (w 0x222e144804c9113 0x1b8a40cc8190efd 0x75410146e38d5e 0xdd4174488d8512)) (q (w 0x22460ab804c911f 0x18b4178425b84b6 0x75444783751127 0x1e0c3d2875a911f) (w 0x22561b8804c8f07 0x225e2a585830ab9 0x22660e882b905dd 0xbb444dc6290665))) (q (q (w 0x20c618d8830913b 0x81244fc6a90f6d 0x1f0437048a18522 0x228e130804c8dc3) (w 0x132452c2110481 0xdb417648a783aa 0x22ae14d82049153 0x22b61bd837d0099)) (q (w 0x228a457c38305d9 0xccc19b88a382ae 0x22561b788949163 0xcda459c66b101d) (w 0x194c34248b58422 0xe1c02648b78a36 0xcec3f848b9870a 0xdfe1bf83308677)))) (q (q (q (w 0xfea45dc3490665 0x196c17647418e82 0xdfe107837e917b 0xe0608283810665) (w 0xb721bfc37f009a 0xc9245fc64906d2 0x1541f848c18cc2 0x10fc241405587ea)) (q (w 0x16942d485569187 0x23163df869a8b4b 0x231e31b854b0ab1 0x232614f828d0099) (w 0x132145c28b0099 0x17742bc48cb817e 0x233e28d8680919b 0xefa468c3d508e5))) (q (q (w 0x234e0ca8299063a 0x235603c84db021d 0x7ca3b0c7c50ec1 0x7c246bc1c70b22) (w 0xf5a46cc587038e 0x71c16d48db88d6 0x30c17748dd8c9a 0x1b763bd86dc91bf)) (q (w 0x88a470c15b0225 0xb6a111c25f034e 0x912471c1c306ca 0x6cc0fb48e5807a) (w 0x23a60e882ea91cf 0x1822073c0e703f9 0x163432e48eb8536 0x23be32084ad11db)))))) (q (q (q (q (q (w 0x12bc478c02501c1 0x23d60b988f091e7 0x118247bc0c305d9 0xf2443f48f98792) (w 0x14be282852e91f7 0x119247cc4a711f1 0x23e247ec55d0c42 0x1ec47048ff89de)) (q (w 0xf242ca855e91c3 0x240e061848e9203 0x21c43ab87c50f4d 0x152c21f864b08ca) (w 0x21c62a585568f4f 0x1b6a37cc8890df1 0x23f2482c6fd0f4a 0x1d6631d87590efe))) (q (q (w 0xbba3a1c74307f5 0x1e0c232477f818e 0x197430a86170aba 0x18ec3ac86a70f62) (w 0x1d6643381f48d4f 0x15a2483c08b11e9 0xc5c1614909883a 0x1bee3da86fa9217)) (q (w 0x10fc32e887308c5 0x764175490d8c86 0x2446417865c921f 0x1bf2489c0bd00fd) (w 0x227c37e46a98d52 0x227e31882c68dfb 0x11248ac54b0add 0x1abc36f46bf8d7e)))) (q (q (q (w 0x1b663da86d88d5f 0x159a25ac4b511e9 0xa1402646df88de 0xf7c2b948f58526) (w 0x2c432782dc922f 0x246e0e8885e9233 0x21c248ec3530585 0x6f417748718792)) (q (w 0x2b4054869e923f 0x248e30e84629243 0x24962a885531039 0x11da493c62905d5) (w 0xb22494c2c70c66 0x994448492b8c66 0xfda448c2ef05da 0x1be42ac492d885a))) (q (q (w 0x24be2a5858711b2 0x24c615883490591 0xb2a1fdc74507f5 0x3b40154745862e) (w 0xc4444740ed80c2 0x19442f18578911f 0x21ce439845e9267 0x37235ac7ad0d69)) (q (w 0x29c24249358152 0x24e605880dc926f 0x1202394c7ad0e51 0x1a64001493b8c42) (w 0x141c24046998f7a 0x8440d54507888a 0x87e2db821e927b 0x12122dbc5e30af5))))) (q (q (q (q (w 0x18a4343493f887e 0x1d843d746878d12 0xe241c5804c8d13 0x222e14c888a9283) (w 0x1f8e2d0858d0fc5 0x1324a1c35711b9 0x12224a2c37706ea 0xbaa4a3c4d709aa)) (q (w 0x2fc453494983aa 0x1232453c2ed05d6 0x116c2ae494b817a 0xf0c2b2445b8c42) (w 0x253e05382de929b 0x18124a8c31d0781 0x140a4a9c5df0b8e 0x5a41de4503822a))) (q (q (w 0x255e2f1860692ab 0x1faa4acc5cf0c09 0xcca4adc6430c8a 0xcba4aec4d909b6) (w 0x1b0a197c3350c62 0x18ac24843358f36 0x11c1ca448b8916 0x1ef437244918092)) (q (w 0x80a361c0450d7a 0x116c22f4203837a 0x143c28588608dcb 0x1e6e08783328a1f) (w 0x19720d4c1a90c69 0x107c302495f8b2e 0x85419849618826 0x18bc2dd49638cda)))) (q (q (q (w 0x259e061848a92cb 0x25a632d80c905d9 0xe3e1c8804b071d 0xe4605c845500fd) (w 0xcc24b5c66d0661 0xa1c026496d8422 0x1f144224287852e 0x25be2d0865c908b)) (q (w 0x1c5212dc06704b5 0x1c9c38d47158f8a 0x1edc411855e8e37 0x84e109824092e3) (w 0xfd24b9c1c703e5 0x1a6c00149758792 0xc46286ce8d37 0xcd619a80448007))) (q (q (w 0x1b3e21f80b10905 0x2352462c54b0ae1 0x98c10f48d58262 0x98e12f883a843f) (w 0x223241dc637112d 0xa9445f488d8622 0x220631c8880912f 0x231a45fc63911dd)) (q (w 0xadc44e48c78b06 0x23be31d8900913b 0x1b3a22dc61108b5 0x126448646cf8936) (w 0x129e25389069203 0x23f21bfc2b706fd 0x18ec3d348fd8c76 0x229e18a88a68f4f))))))) (q (q (q (q (q (q (w 0x52412c33f1049 0x1ab400a46a58d4a 0x1ab63608044802b 0x11235ec6bd0089) (w 0x1b2402d40458d8a 0x1b06365807480b7 0x69203ac6cd00e9 0x1bac0d246c58dd2)) (q (w 0x95e3828256834b 0x1042364c7470821 0x1d2420846cb8e96 0x11263aa84488823) (w 0x134a366c76b09a5 0x1e4c2d744d38eda 0x1ba63d486268b5f 0x1b02313c7ab0c4d))) (q (q (w 0x1f1436246c18f8a 0x1b363e286cc8d8b 0x1cea2d7c7c50b5d 0x1e943c646eb8f4a) (w 0x1cee3d287a28e0b 0x1cf2365c7a50d95 0x1dec3b3473d8ef6 0x16e3bd805a8e8f)) (q (w 0x1a9238bc7c10e2d 0x1f0436446a58f82 0x1ba63e086e88d93 0x1c0a39cc7b50e71) (w 0x1c9c38047038e4e 0x5639380148e03 0x69203ac72700e9 0x1c9c12b41a58e4e)))) (q (q (q (w 0x1c9e3de879484af 0x1a6a35ec7bd0d79 0x1efc3a0469b8f7e 0x1cc63d687308e83) (w 0x1bc2368c7ad0da1 0x1dd435b46f18f5a 0x1cae3ba872a8d6f 0x1ae2022c7750089)) (q (w 0x1c7437a46b98e3a 0x1b3e32786ce8deb 0xdfa38ec6391201 0x1964426437f869a) (w 0x3c425e80d08e93 0xaf419b474b81f6 0x1d9e316889a8eab 0xcc23b5c66b110d))) (q (q (w 0xadc1c1876d8cd6 0x25604a89128eeb 0x1dee15f82bd000d 0x122c246865707c9) (w 0x128425c87d28f1b 0xafc4b184028f27 0x8444b584028f2b 0x3cc0fd80f48f47)) (q (w 0x7ee21b854881e7 0x3423d2c62f08e9 0xb6a3d4c15b00f6 0x6d40fb47ab8c92) (w 0xc4216805a8f5b 0x1ed602382a080b7 0x159c2b1841b07ad 0x1b1e36383e08f7b))))) (q (q (q (q (w 0x1efe0df81ad03e5 0x24840e1826d03e9 0x1f163a384848f83 0xf2c23047d38e22) (w 0x3743848896909b 0x226e0df8920910f 0x226a480c2070d3d 0x6cc352489b8386)) (q (w 0x23c01983cb003a 0x225c44d82da920f 0xda432482a505fa 0x258e1598634921b) (w 0x50409e80970225 0x4f62cd89748227 0x25d615a80970589 0x201a4bbc2b3000d))) (q (q (w 0x170447749798ace 0x25ee31882c891df 0x8ea4bec44308c5 0x1b02018c2770062) (w 0x1b12360c4430152 0x24824bfc2090aa6 0xbf407080db003e 0x7c0bc80e09303)) (q (w 0x166c1e488fc9307 0x261e2a58572930b 0x79212ec25d0bd9 0x1d8436a498984ca) (w 0x263603b80cc9317 0x263e17582ef02c2 0x3724c8c5b10bd9 0xb1c1778081014e)))) (q (q (q (w 0x264e15781f5037a 0x264a2acc1b50ab1 0x23e24c9c7010d5e 0x15724cac6d71042) (w 0x222439b49978f0e 0x266e1fa855d1333 0x22c2778995094d 0x10c43508752894f)) (q (w 0x26762578984932b 0x6f44cfc0a705e5 0x268e07f832a9343 0x23224d2c30b0585) (w 0xf4434d49a786ee 0x1b0c0bd49a988ca 0x110c00180b682f7 0x132c2314003887e))) (q (q (w 0xabc4d244cb8882 0x13ac26586cc8d87 0x1192265c4410202 0xc7a205c4630816) (w 0x1b3616482cb055e 0x2696157830b0589 0x7d24d5c02503e5 0x230a006c1f1001a)) (q (w 0x5bc07049ad8c86 0x10cc2a249af803e 0x26ce13b81f69363 0x26d61618655063d) (w 0x25da4dbc36705b9 0xa9419349b9856a 0x7dc0d081f49377 0x640db81f6937b)))))) (q (q (q (q (q (w 0x27060bb86ac937f 0xb720ddc6ed0375 0x7c2376c2db1136 0x239a4e1c1ad037e) (w 0x269c1dd48e78032 0x271618589a78782 0x1f5a4e3c94d08bd 0xa0a4e4c351069e)) (q (w 0xa9446e42838e0e 0xf440db88fc8e0f 0x15ea4e5c8891042 0x7d24e6c65903be) (w 0x153c34e49cf85aa 0x199c34049d18e86 0x1a640dd49d38bbe 0x1a6631085728377))) (q (q (w 0x26de15280ad136d 0x155a471c2a511c5 0x51406e49d58a9a 0x276604b800693af) (w 0xeec1e082931159 0x22b62f086048527 0x18d24edc54d0ab1 0x1ab222ac455056a)) (q (w 0x4924eec36706ca 0x21120b5c0fd02d6 0xabc16345a98b52 0xd4c04b82c893bf) (w 0x21fe24d887e93c3 0xa4a3e9c7d305bd 0x5c44794293869e 0x117a181c3030116)))) (q (q (q (w 0xf024f1c5570c42 0x24824f2c295069e 0x7d40d989e784ee 0x71c46b87bf05be) (w 0x27a601285910c9a 0x7d24f5c5d70add 0xbf44f449ed838e 0xa5c21a895893d3)) (q (w 0x120c308865c886b 0x1c4441487470f5e 0x256605884a505c2 0xa9e15382a90d35) (w 0x6d413c85c1125d 0x2bc055869e925f 0x1d0c28686ac93df 0x27ce10d81aa93e3))) (q (q (w 0x27d622284471039 0x27de157830f05dd 0x232a4edc5bf13b5 0x251417582ed03c2) (w 0x22407049f98626 0xf6423940198032 0x27f6382870e93f7 0x27fe0e388dd0aea)) (q (w 0x201a500c1550195 0xadc4544a03894e 0xa2e14e828a9153 0xa7615f81070665) (w 0xb1a4b6c2bd12d9 0xf7c3e94a059372 0x184c308860b038e 0x1f4e4f586808c17))))) (q (q (q (q (w 0x27ae23a841907b1 0x1e3a482c90501bd 0x5cc06d4a078e8e 0xacc186891a9413) (w 0x120c4c580da9417 0x1eec35784b49317 0x28363c1845e896b 0x1aac3884a0f8aae)) (q (w 0x120441087629423 0x372509c43f08c6 0xf0250ac2df0e12 0xf7c2b74a178532) (w 0x286e3c4856e9433 0x122a50ec6210add 0x112c2394a1f814e 0x288e21f84809443))) (q (q (w 0xf6a151c2a3123d 0x1dc06543db8832 0x19442f185808833 0x1b0e1a786c2923f) (w 0x11d2494c0a11251 0x14143e94a258102 0x289e382875a8fa7 0x7fa514c62b08ed)) (q (w 0x26641f84a2b837a 0x20c34e49998aae 0x1c044e780de945b 0x1a6a4e7c2fd0d5e) (w 0x24ca517c085011a 0xf7c49f4a3187ba 0x1212519c64d0162 0x188c2b94a358c4a)))) (q (q (q (w 0x1d94389870505be 0x15ca51bc64d0ed2 0x189431082df13fa 0x128c1ef8a37090a) (w 0x123a51bc64d0162 0xb7c2b980a707ba 0x32a51cc8290f12 0x6fc34f40cb82c6)) (q (w 0x1dbc28941c38386 0x28ee1ef84868edf 0x180a51ec0490055 0x21442ba4a3f8522) (w 0x290e40c865c9483 0x188c2b84a45918e 0x1202523c8dd038e 0x5fc0264a498d32))) (q (q (w 0x293614888e49497 0x293e14d831703fd 0x15c2525c18f1495 0x3e2528c24f0496) (w 0x1a9a529c315017e 0x27e252ac3c9095a 0x1bf432e49f98cb2 0x2fc1784a5783e2)) (q (w 0xa641448945009a 0x15344e842f1863a 0x1194310855693a3 0xb1c1a7831e94b3) (w 0xcfc1934a5b8592 0xad418c887a94bb 0x1086210890890f7 0x242613082650355)))))))) (q (q (q (q (q (q (q (w 0xba252fc66f0805 0xac445d42e99126 0x1dfe15d877e9127 0x22ee0ff80630401) (w 0x3e2530c2b9000d 0x17742c0402d805a 0x145c334868494c7 0x1d0c10686ac94cb)) (q (w 0x1d0e0ad80cc841b 0x251402680c505d9 0xdb41dc4a678576 0x29ae04d800694d3) (w 0xd444d24a6d88ea 0x29be4bb82c2934b 0x1ec3a1497592ea 0xbbe0ec82ee80f7))) (q (q (w 0x23a234cc6990909 0xae448d47438572 0x246e503848491d3 0x281e0ea838905d5) (w 0x15ba23bc9eb08ed 0x1df44cc87890bea 0xf2431d854b10e2 0x21c631d88708beb)) (q (w 0x18d24ccc4f709c5 0x1d1c31349eb88ae 0x1941024a71890a 0x29d61eb856694e7) (w 0x207253bc02b0401 0x15ca53cc3c7079a 0x10b41fc42cf859e 0x16142a5891694f7)))) (q (q (q (w 0xd34083813e922f 0x114c0638492827f 0x22ee45d8a7694fb 0x23a22d7c20b0b5d) (w 0x16144c348e9800a 0x29de0e9857a930f 0x13253fc08b11fd 0x2232540c94512d2)) (q (w 0x1ea446c0490056 0xadc1754a838cb6 0xf242324a8586da 0x1e2450e8484950f) (w 0x28762c583df0ec2 0x2a260e38591146d 0xfc2545c0a108ed 0x2822215c42b0b16))) (q (q (w 0x158a24fc0b1093e 0x16fc2ed4a098b8a 0x2a3e10a8336951b 0xf242b98a2708c9) (w 0x18ec21f83df092e 0x9a42dd4a278a96 0x297a548c62904c2 0x196c53e4a5f8cda)) (q (w 0x1dfe32d877e94fb 0x26b204ac4530129 0xad44f049ad8932 0x27ce15e89f293c3) (w 0x233a481c65b1205 0x195450348cf8ca6 0x21c62c28870940f 0x84a544c2fd1511))))) (q (q (q (q (w 0xaa436042138b92 0x25fe155897e8d83 0x28ca526c5cf1499 0xaf43d14a33892e) (w 0x16e0ba805a8f47 0x132a0bac0051415 0x19344ff44cb8cca 0x2566327895893ff)) (q (w 0x2042505c64d148d 0x18ec52c48118c9e 0x17d62c585f4948f 0x1b02376c2fd0dd9) (w 0xc044ac46c1810a 0x173c2e3840292b3 0x1eb62cd87ac94b3 0xb7249ec2bd1279))) (q (q (w 0xc4c17647098e12 0x152c52185589527 0x17142014a958c6e 0x1b4c05b4a978b96) (w 0x114c4a546d3866a 0x25ae2da896a9297 0x2a6633781090665 0x1d5254dc20f047d)) (q (w 0x86419847558cda 0x1e7210cc66d06de 0x7c06f4a9d808a 0x291a0bcc179153f) (w 0x165c523c3c9095a 0x2a8e10d87549543 0x1b2552c7b30cb9 0x124a553c039005e)))) (q (q (q (w 0x2aa6317862907ca 0x2aae30384150c05 0x1db2197c36f065d 0x2144be436f86e6) (w 0x25f604689ca8edb 0x424337877b1169 0xda43d54109869a 0x1eae011892c8ef7)) (q (w 0xe4a45ac5d10805 0x19b40ae837f1212 0x100c44a88b90eaa 0xd3415e803d0072) (w 0x22d21bfc2110212 0x206441d43938b92 0x1d560e9893c8b93 0xd3401e837f0f45))) (q (q (w 0xdbc407437f8212 0xdbe34a868d0fea 0x4241a68a590485 0x2032084c37f0422) (w 0xd3415e810906de 0x185416d41098422 0x186416c42438c46 0x219c46c42bd85c2)) (q (w 0xb8618f82c285b3 0xb7a1b7c2f503fd 0x2152154c2a90152 0x196c423437f861a) (w 0x215644488708f47 0x12b41e489710cb9 0x242605189a4916b 0xaf23bdc2a50ef5)))))) (q (q (q (q (q (w 0x2354164492d838e 0x23de32d88f691ab 0x209a49ec1c503e9 0x11c42b24827855e) (w 0x26960d381e292e3 0x272e1758a8305d1 0xb2a541c1c305bd 0xf7c2404aad8632)) (q (w 0x2ac605382e8955f 0x10aa559c3011231 0x1b4405b442b87be 0x1f9c2e6880c816f) (w 0x1be637c855c8da3 0x12222dcc5b90355 0x192c3ff40cb8196 0x2ade3338402956b))) (q (q (w 0x150a0a6c14d01bd 0x179c0264ab99026 0x1a1434185231577 0xadc31a4abd9282) (w 0xadc4574abf8cd6 0x2b062f188ce915f 0x17461ea85d10ac9 0x267a561c3d50805)) (q (w 0xaec530499f83c2 0x2b16561856694c3 0x2b1e2ce85971009 0x802564c5e90b01) (w 0x2504453420183a2 0x1344a08968914f 0x304014804c92d3 0xfe2565c0f501f6)))) (q (q (q (w 0x60c0264acd884a 0x7641784acf832a 0xc540ec82e885e3 0x2b4e34a880c95a3) (w 0x50256ac6971005 0x1540134ad78076 0x3942474ad987ea 0x1b9447c40e583fa)) (q (w 0x1b961e488891042 0xf6247cc1bd14ad 0x24c003441d883a 0xcc412f81e495b7) (w 0x28342ae4add85e6 0x27da506c54b0792 0x62407849899312 0x18dc40341898052))) (q (q (w 0xabc18a82c695bf 0x1bbc0e74ae18142 0x1bc24246ef8d36 0x1e5c2ed406f888e) (w 0x3d4030889095c7 0x224632d80c301ee 0x115a572c3490fcd 0x2ec07b445789be)) (q (w 0x18ec47d40f78126 0x18e431b87f691f7 0x2b9e37587b68fef 0xf2441d4ae987ea) (w 0x22fc1e485c895d7 0xc1417f87e88b93 0x2bbe12982da95db 0x2312578c1c70ef5))))) (q (q (q (q (w 0xf7450f48c5838e 0x71c2c78575107a 0x41c5478402943f 0x3042454a8f857e) (w 0x156c307855e95e7 0x16441ef8a488ab7 0x1aac313455f893a 0x24562c189148c4f)) (q (w 0x1122524c3d91441 0x165c2d244498d42 0xad404982c695eb 0x29c43c582ce95ef) (w 0xf7c2c2854b0dd2 0xb6616c88dc859f 0x1d4a374c6a10eed 0x9442b846b98d72))) (q (q (w 0x1b962cd86e484a3 0xf823a9c60d1245 0xfce1f983f90b1a 0x1dde157830d0589) (w 0x248e01285a103ed 0x1a372c63b0dc9 0x1f524f0c10913c2 0xc343f24a71860e)) (q (w 0x2b943f84af98fde 0x243e32c890e95f7 0x2bf621f849908c5 0x1e6e200866d0f35) (w 0x2aba513c585144d 0x117a57fc43f092e 0x21121e7c4f3079e 0x1e242a589870546)))) (q (q (q (w 0x261e17d87ee8547 0xc94438822b0ab9 0xf242a587171112 0x2c0e0e881fe9603) (w 0x316062810300fd 0x6e400d8015132d 0x19b420140158066 0x13dc27e8103951e)) (q (w 0x22c43378102932f 0x7d2081c03d0072 0x265c09d466f804a 0x27643ed413b820e) (w 0x27060b689c09163 0x9d40da86f911b1 0x125c47d46f98a96 0x1d8449b82a291b3))) (q (q (w 0x18ec47d875707be 0x196c46f42a3887e 0x2b7403d889291bf 0x268406f48fb855e) (w 0x5c404580da926f 0x276615382dc9343 0x2692547c0c90099 0x1944564425f84be)) (q (w 0x22be32a88ae934b 0x2afa4bac35112e9 0xd244524abf8caa 0x3de18780f6914b) (w 0xe0248bc64b122d 0x192c57f42b7856e 0x2b2631c8afc8703 0x265a062c2bb0189))))))) (q (q (q (q (q (q (w 0x192c5134997869a 0x16de32985b6944f 0x2312178c65905e1 0x18dc57a48c58b0e) (w 0x4ee1a6813a95bb 0x2af250ec64b1439 0x161c54a4abd8caa 0x22d631b88b4952b)) (q (w 0x157a506c63b1419 0xf3400a455f8c96 0x287e17f8a1e802b 0x2c02167c64b059d) (w 0x19544534af58b0a 0x231632688c4914f 0x22d254ac6411529 0x161450648b58b2e))) (q (q (w 0x560448014941b 0x2bd2044c64d143d 0x1f422b4a1f8c76 0x4aa22bc63500fb) (w 0x2682207c461081e 0x22f217cc2f90e12 0x19641774709861a 0xc3448742ef861a)) (q (w 0x52c03986d2917b 0x19640ec82f280e7 0x1ffc06187d48297 0x1bd637a879e95eb) (w 0xb1c57ec63308ed 0x20c2580c0a115ff 0x99c0f3483195fa 0x2bf610d89f30b76)))) (q (q (q (w 0xfd2582c1db05d1 0x2640034b07879a 0x28d651a89188133 0x36a42bc857000d) (w 0x26423a4b098daa 0x20a43b08a348133 0x172c2b04a358162 0x1b7e36f82c68ac3)) (q (w 0x1af635e874d0861 0x2462585c4c91585 0x2bc06f4b0d854a 0x2c462da8336961f) (w 0xd261a583490fad 0xb740e681cb1241 0x286c3d747d785b6 0xabc18788f69437))) (q (q (w 0x2c5605d80069627 0x4ea58bc33b0fcd 0xac404b813f0206 0x4ee3368b108207) (w 0x4fe15582091181 0x27aa336c9d10ab9 0xa763358a99053a 0x13f456b4b118696)) (q (w 0x86c2018813009a 0x1374432421b842e 0x13f401d811290cb 0x79400289ea8077) (w 0x44e17982ed061a 0x1a14341851f1575 0x20de21b88369577 0x2aa256bc4c503f5))))) (q (q (q (q (w 0x13f441a4aa98a36 0x179c4094b199026 0x2aaa58dc6870a8a 0x13142a4881304b2) (w 0x2c6a58ec4fd0866 0x146c58dc43309fa 0x2c861438604963f 0x2ae2591c4c50a81)) (q (w 0x19dc5904ab9898a 0xfb42b84b258a3e 0x1f455f45778aee 0x2afe33587f080fb) (w 0xd5c593c8b71005 0x200a594c6970ffe 0x22fa595c7db09fa 0x29c4d086dd0f72))) (q (q (w 0x1f6c2f18aa91016 0x2b5428d8b1f0d0e 0x199c2018357101a 0x1ffc59486950cd2) (w 0x6b40e0897e9653 0x7062588b28835b 0x1abc4d08b110fb5 0x1a1428286cf0ed2)) (q (w 0x126c23e835708b2 0x1fc41588abf0162 0x141458d46cf86b2 0x22c44c589f30806) (w 0x2a6408a82c90102 0x98c1cf834b0562 0x10fc1ab834b0662 0x2afc05886430936)))) (q (q (q (w 0x19441ac87f10562 0x25e2131c7ef0d9e 0x21fc32e83c30b06 0x1b5c36e88210f72) (w 0x98c3ed808b1342 0x126c36786511016 0x1fbc05886430c72 0x98e56a8695101a)) (q (w 0x100c367c4fd15ad 0x6443418a650bbe 0x195423e84591576 0x34c56a8979901a) (w 0x44a4f9c26306ae 0x14142f1898b014e 0x124342868314ca 0xabc32a847d1576))) (q (q (w 0x5c40458ad50227 0xd5c22c89f30fb6 0x98c321849b087e 0x2c7417949f3901a) (w 0x16644034b11855e 0xa2c58eca970fca 0x1ebc32e8aab0c02 0x2c4405388c30ec2)) (q (w 0x2c6c28286770a3e 0x18e423e84590866 0x100c40686550c86 0x2b5433bc6670cd2) (w 0x98c24d835701a6 0x1ee44b749f393e6 0xbb457c83030dba 0x18e424d8357014e)))))) (q (q (q (q (q (w 0xc0e15782cd0c86 0x24fc43f83e70cb9 0x1b743b088210f72 0xc0c4d086d50dae) (w 0x126c4f987db0116 0x98c32a86430c72 0x5d445882c684c7 0x70434a82628607)) (q (w 0x98e1ac87ee8383 0xcca1f3ca9913d5 0x202a03ec2af00fa 0xe640e046d79466) (w 0xe6645b8ad48383 0x494095805100e5 0x5c435786e31342 0x206452340518116))) (q (q (w 0x1ce31c85970cba 0x7044f5c691101d 0x1abc02880e08383 0xe643ff40518116) (w 0x2c642ef840293e7 0x28ce409883509ee 0x100c4d8c4fd1361 0x28ca588c6810bbe)) (q (w 0x1ffc46788b90a36 0xe1456a8ad30fb6 0x107c2a249f393e6 0x2afc4f987f09467) (w 0x2666228899893e7 0x26c4219825b0c09 0x10cc12d86069653 0x2c7c55b4b2d9362)))) (q (q (q (w 0x299632988b714ca 0x5744d889990805 0x9a42ef838d1026 0x299428d86530d02) (w 0x19e45968402871b 0x29941c686690cce 0x1ffc56a8ad30a36 0x27cc19083970fb6)) (q (w 0x266626285428643 0x181a4f9c4c50a8d 0x2b5c0264b1f8cfe 0x22c4098812d042e) (w 0xccc19881050592 0x180256bc2b10fb6 0x1ebc32e881b163a 0x145c33f84830ec2))) (q (q (w 0x27cc40dc4370a0a 0xe1445c8813086e 0x10fc22c88b315ae 0x18e423e895b0fb6) (w 0xf7449986d693e7 0x1c443a3893f0daf 0x27cc3f882a51566 0x256c0588ad515a6)) (q (w 0xc8423e849b0fde 0xc860e0869101a6 0x2c9224dc6671621 0xea499c4330b9e) (w 0x2be4161403b87fa 0x13dc24d84028587 0x25044098b19106a 0x146c5698a650712))))) (q (q (q (q (w 0x25e224dcad50caa 0x2a9c3f346778cee 0x10dc0f5826b04ea 0x27bc0e2880a92f3) (w 0x21fc1728013134a 0x264c0fa89bd03ee 0x100c06c80d507ba 0x141428b881b0902)) (q (w 0x2504027843f0caa 0x1eec38087af0ec2 0x12c432e87b11042 0x20d206cc6390c86) (w 0xe9a172cb1109ee 0x1eec172872501b2 0x19540e085a10cba 0x1ffc32186390962))) (q (q (w 0xe2440989410936 0xec4bc80d9902a 0xe241c189411026 0x2b4c34a86770716) (w 0x126c3ff84b101a6 0x2b5415782cd0586 0x1ec2161c3210fb6 0x16dc32e880b143e)) (q (w 0x204c40382650b2e 0x100c59489b1152e 0x197c33486670cf2 0x18e41c68a650a36) (w 0x1fbc3f882a50c8a 0x191436b84848643 0x1c443a380b1087e 0xc843ff82a51232)))) (q (q (q (w 0x1fbc3f88ad515a6 0xe5c0e087db0962 0x1f6c1a583530fce 0xb9427b8ab68643) (w 0x204c28d88351362 0x1ffc4b4865515aa 0x26a2240cad3140e 0x11f418145b7945e)) (q (w 0x195406987db0902 0x1f9415782cd15f2 0x1b3a181c2c30642 0xe244a080d91026) (w 0x116406985f10cee 0x126c3ff82750962 0x1f9c1818ad515a6 0xb0c19087db06a6))) (q (q (w 0x22e440982e481b3 0x19ac34086850bce 0x41c4cb81028587 0x8400d87d68207) (w 0xb9628283808037 0xc0e157830d058d 0x17d2190c64f1469 0xc1c06c448187be)) (q (w 0x6e00d80e081b3 0x1a1c300825b1465 0x126e21985e31556 0x1eec41486af0035) (w 0x191425888bf0f5e 0x22c0b881c10037 0x15c416989a08beb 0x1ebc3dd87890d5e))))))))) (q (q (q (q (q (q (q (q (w 0x191425888bf0b1a 0x233c2eb85f50c46 0x17d63358ac11016 0x202a33bc7ef01b2) (w 0x1fc41528ac10036 0x100c24d83e48037 0x6c31786690926 0x1fc415282f9014e)) (q (w 0x22c0b881c10c8a 0x194c28d89d30962 0x203406c86770fde 0x15b448f880a8037) (w 0xaf41ee865d037a 0x1b7441483210f72 0x1fbc05889a10daa 0x12c40e087ff15a6))) (q (q (w 0x6c15ec95b0c72 0x83200dc69501b2 0x118c3b68441016e 0xc940b589a11042) (w 0x1c8c38a86e10db2 0xda05bc71f0e42 0x384095826f0012 0x1abc3718051074e)) (q (w 0xaac231875f0e4a 0x29f408640378c4a 0x2b0428d84e307ca 0x924192410d88a2) (w 0x124a0b5c71500a2 0x268423280a7087a 0x1ec41e186af1042 0x17445f84230f76)))) (q (q (q (w 0x12c4045883507ca 0x10dc405851b0c72 0x1ebc0b587ba841b 0x20dc05b83a682d7) (w 0x12c404581710382 0xda05bc04f0c72 0x12c404581710382 0x92c2bb40378c72)) (q (w 0x1abc02883a701c2 0x1d5c3af87890e4a 0xdc05b861b0ea6 0x5c40e0820d09ca) (w 0x13c23e84b10116 0xde202880b0c82 0xf242ab878300e5 0x172c403854b0b06))) (q (q (w 0x12c404580370b7a 0xde40586410c72 0x1c843708821081d 0x70405b8837074e) (w 0x146258808b02e2 0x1d7c3928837074d 0x7043128463016f 0x18e4258808b02e2)) (q (w 0x14405b87528493 0x22c0b881c10492 0x7040b540518962 0x22fc40540b782e2) (w 0x18943a980b682d7 0x1c9441083a708c6 0x13940b587bb0f62 0x1fc401b8403021a))))) (q (q (q (q (w 0x274c1c583830bae 0x22dc4678ac1157a 0x4540e0847d0a36 0x1954166808b02e2) (w 0xde06c86390962 0x2de32a89411575 0x22c0b884590225 0x1ffc321843f0962)) (q (w 0x43606c880d006e 0x1f9439185a11549 0x44e135828b074e 0x10dc22c80d31645) (w 0x11c08984e5163e 0x7040b886390c86 0x92625887ff086e 0x434124858d0e39))) (q (q (w 0x1ffc05b808b1016 0x36400d880d006e 0x11c21b811312ae 0xdc3ff8643016e) (w 0x12c400d81710382 0xde06c880d0c72 0x2aa434385e7151d 0x832086c51b1282)) (q (w 0x14623e805109ca 0x160c32e881910e1 0x16f454b8113900e 0x202c320810d00a2) (w 0x18e42588655059a 0x19a43338403157e 0x199c201851b0936 0xb942a040518cd2)))) (q (q (q (w 0x1ebc38e84e50ec2 0x34c26288bf0b1a 0x1ffc219808b08b2 0x262c4cf804c821b) (w 0x250434385050a3e 0x28c4511420d8caa 0x9d41d3871f0ec2 0x262c053814b0fca)) (q (w 0x5c40e086870a0a 0x190c21f84b10116 0x19ec24d414b8bc6 0x83421a87e70296) (w 0x190c086880b0bc6 0x100c02887ff087e 0xdc31886690cce 0x6c0458171101a))) (q (q (w 0x2b5434a80d90962 0x280c3f2401b860e 0x146428865c806f 0x26f40fa81c513dd) (w 0x22041f7865c81b3 0x1abc41087af01ba 0x120c3b487630ec2 0x436058843f0962)) (q (w 0x6e348801b101d 0xb0a0a5c81f01c1 0x7ec45c420d8a36 0xce414e83851026) (w 0x424081800683f7 0xac422c81fa8207 0x4ea084c01b041a 0xa2c302413b88ae)))))) (q (q (q (q (q (w 0x177c28f85330276 0x13f427b840313a6 0x1314084413b8672 0x1164069820d0276) (w 0x144a084c2b10036 0x424569413b8dd2 0x1d9c09689988213 0xe1455c412d8ca6)) (q (w 0x4342828653025a 0xce422c80d30102 0x194c3ff863d0c72 0xac419c82c90036) (w 0x43600d86550fde 0x4c44588aa30805 0x13dc16481150672 0xce4084810d09fa))) (q (q (w 0xb82084c2b10036 0x34c45b810d8706 0x6c1588339072e 0x4b408683e6825b) (w 0x11641cb80d3012e 0x25e00d82b10672 0x87c345851b00f9 0x1dd415b8a990436)) (q (w 0xe5c162831f0706 0x34c04b82b10672 0x34c4da801b08b2 0xac400d8339072e) (w 0x6c19c81090206 0xe4c2b4407d95aa 0x40e1c6880c812f 0x37c49f83ed0cb9)))) (q (q (q (w 0x20a436e87470f5e 0x1ffc0588ab30e22 0x70434a83a30206 0xa9432286390962) (w 0x6c1cb87f10fde 0x20bc559410380fa 0x40c56a41098cba 0x139c22e866c8207)) (q (w 0x145c41c410d89da 0x10dc01d89530806 0x2dc0238191052e 0x2c5c0818ad515a6) (w 0xee00d833900fa 0x22dc34185e311f5 0x1f61c1896d0caa 0x1f6c05885f50ffd))) (q (q (w 0x5aa05bc03b101a 0x1b743dc82bd1582 0x12c440680b71342 0x1a5401d87ef0fb6) (w 0xe6403d40b795aa 0x224c069830d115e 0x1d7401b407b8706 0x203403e88030fb6)) (q (w 0x1f9c05b807b0d2a 0xce406987db0682 0x1f6a01bc01b0076 0xec01b87f1067a) (w 0x293456940378036 0xce41cb80d3063e 0x6c19e87db123a 0x2b544998b1a8077))))) (q (q (q (q (w 0x173c47282870716 0x199c2018695101a 0xcf43ed803b0cd2 0x199c58b87f10806) (w 0xdc318866b0cd2 0x2aca00dc01b0672 0xc1c00d4037854a 0x2b0c2b0401b93d6)) (q (w 0x1ee00d87fa8077 0x245a03eca9d0bb5 0x1284320863700a2 0x40e0a3814c816f) (w 0x4b6157830b05d5 0x190c1ef858d0ae5 0xc1c18287ca829b 0x1f7418487ce82d7))) (q (q (w 0x554066416b82d6 0x7ee22780068383 0x1972106c3590e0d 0x26c498421b8d12) (w 0xff420085d48493 0xade25c895e853b 0xcba15ec4b70cb9 0xb0e1a68a4b041e)) (q (w 0x19ba170c89512d5 0x23442642e58b22 0x2614042810c85f3 0x18ec44488210dca) (w 0x2a0a086c59b12fa 0x28ea197c2a5136e 0x9842dd434d8a0a 0xa0614081f4871b)))) (q (q (q (w 0x38e07180771401 0x24021c9c1950781 0xc9c46080fd01fe 0x65444a43998cc2) (w 0xfda0cac3c10772 0x1afc213869b003a 0x95405987ab10c2 0x154c2a8824305be)) (q (w 0x141c2ba85090c46 0x71c1ef855f029a 0x1f021d1c5a10c86 0x5c1fc43e78f7e) (w 0xaec0c488a687db 0xbb21f7c3150176 0xabc00280bb1312 0x11ac04b4405861e))) (q (q (w 0xc2c4ef4097889a 0xeec1bb888a881f 0x82436244238782 0xc9a228c54f037e) (w 0x18dc15b445781fa 0x1176158890a856f 0xefa125c24b0d8d 0x5bc54f44659086)) (q (w 0x126e07f86c082df 0x139e31b85990579 0x2252233c43f08cd 0xeec1e084ed853e) (w 0x141e00b81fc89fb 0x7ca284c92b08e9 0xc0449188d70496 0x944b9424b804a))))))) (q (q (q (q (q (q (w 0x157e0508aac8a27 0x1daa2b0c8450f5d 0xf922b6c2b10686 0x15ac2f743e58ad6) (w 0x166e2f1880a8aef 0x202a2bcc5791015 0x15ec405457f8afe 0x15f62be880a8af7)) (q (w 0x7a22c0c5811015 0x15ac2f641e98ad6 0x7962b581e48bc7 0x202a0f3c56b03cd) (w 0x195c40545ed8cb2 0x17d6328880a8bdf 0x202a0ecc1d91015 0x17a440545dd8bba))) (q (q (w 0x17ae2f5880a8bd3 0x202a2f2c5e51015 0x74c40541df83be 0x75e0eb880a83a7) (w 0x202a0f0c1e11015 0x15ac3f141dd83ba 0x19464e6880a8c7b 0x202a32bc9f91015)) (q (w 0x1d54405465994c6 0x19be568880a8cd7 0x202a178c2f11015 0x243c40546778e92) (w 0x19ee45e880a8cf3 0x202a177c2ef1015 0x15ac57e468b94ee 0x1b16466880a8d83)))) (q (q (q (w 0x1012367c56b1321 0x15ac12e44058ad6 0x179c1bd868684bb 0x1b5e28286748ad7) (w 0x15f2065c0cb091d 0xf9c06e46e183a6 0x1c0435789af004a 0x18e4258865c87cf)) (q (w 0xbfc0da88b48dcb 0xe6619f83988dd3 0x78a383c4a111d9 0x17bc31a472184b2) (w 0x19c02647498896 0x19e1dd825902aa 0x1a663b087890d31 0x1323a9c0ab01b9))) (q (q (w 0x10bc3634755809e 0x1dae05f82e88d8f 0x269a3bac1bd0b01 0x25141df47838626) (w 0xee41ba8ace8f83 0x225419947e38f06 0x204e1f1857e9017 0x7fa1ccc13f0731)) (q (w 0x166c340481583b2 0x18e443a865c9033 0x60e0c188c89037 0x6d447747e38fc6) (w 0x20de17e8af0906b 0x119241cc0bf0059 0x11962b58687159e 0xb222b5c3430329))))) (q (q (q (q (w 0xb1a421c2c70752 0x2146159884d862e 0xbaa43ac1d3149d 0xd0c22e487f83ca) (w 0x22de05d88ae88bb 0x54e0aa81531139 0x20b6147834f1059 0x2b3c0ea80e7111d)) (q (w 0x292c47a8a9a81cf 0x2aba44ec34502fe 0x12e447648b98942 0x22e43448706917b) (w 0x15d44fe82de8d13 0xfdc573865c919b 0x233e2d084b9004a 0x200a0c9c1931005))) (q (q (w 0x14c440144c18982 0x6460c888028a63 0x200a0c6c18d1005 0x13e440144fb89f6) (w 0x10ce219880289f3 0x200a28dc51b1005 0x146440145178a2e 0x147e28f88028a33)) (q (w 0x200a28ec51d1005 0x14d440145338a66 0x14ee29d88028a6b 0x200a21bc4371005) (w 0x14fc401453d8a7a 0x14de29b88028a7f 0x200a25fc4bf1005 0x14e440144bb8976)))) (q (q (q (w 0x6660cc88028a73 0x200a27ac4f51005 0x145440144f789ee 0x61e0c388028a2b) (w 0x200a0c2c1851005 0x66c40141818302 0x65e0cb88028337 0x200a2a4c5491005)) (q (w 0x150c40145418a82 0x15162a288028a87 0x14922a3c5471005 0x14b429345258a5a) (w 0x14a629685288a4f 0x131a21cc52d0871 0x14b427f44c78a5a 0x1406296850089ff))) (q (q (w 0x108a261c52d0985 0x55c0a944238622 0x2de2c280b682a7 0x2aba0abc64b0e0d) (w 0xc4c3f1452d8c96 0x39e18e80e68e0f 0x114201dc3fd0075 0x164428944518362)) (q (w 0x1a2632586888a27 0xa8a37cc2f70df1 0x19343eb42a38c96 0xcbe17e832e8faf) (w 0x181a1ccc33f0731 0x1f8e02688c90bca 0x15042a481590336 0x150c03485409007)))))) (q (q (q (q (q (w 0x10cc27c854080d3 0x28431584768a83 0x239618488f091af 0x7fa467c309119d) (w 0x242c33d81d90756 0x1a4c406467b855e 0x137c270863491db 0xf041bb88f489bf)) (q (w 0xb4c0a644e18776 0xb4c2b948ef8c46 0x1c1c3c142d38c46 0xc2425a86e48e0f) (w 0x12c3da44b58116 0x1ed617f8af08f07 0x23c631f82ff1222 0x251247dc1bd0259))) (q (q (w 0xc0438e49018336 0x243e21985489217 0x100a48ec4ad0cb9 0x24ae27c891f89ea) (w 0xef240cc5f51031 0x18d2499c19b053e 0x4924a0c2af0bda 0x2b12092c0ff0106)) (q (w 0x255e27a89539412 0x1f8e0cd81870fc5 0x3d2294c4dd0a51 0x20e24afc0a10632) (w 0x13043de4839808e 0x25ce145860692d3 0xbf4289886705b5 0x1812433c1c7054a)))) (q (q (q (w 0x1b5c2464979886e 0x279a36bc0a705aa 0xb943df81b304da 0x26160e380250a26) (w 0x21924c4c4370a8d 0x1e64f0893100f2 0x21960c3819b0099 0x902076c0ed0781)) (q (w 0x228e122805d1146 0x12224c5c4370c11 0xa440ff49918a36 0x15e24cbc30d03b2) (w 0x61c445499987c6 0x267e18b83b90776 0x268607f81011039 0x108a21dc4130875))) (q (q (w 0x20924d2c9450336 0xb8a412c2c70102 0xeac07c80a70406 0x1e72101c357075a) (w 0x71c05b42e38e56 0x2cc242472b85fe 0x6e41e6855c934f 0x150c20985469353)) (q (w 0x61c28e85469363 0x23e647c8658936b 0xa2c4e6c82b0099 0x206628b881893a7) (w 0xcc24efc4370c0d 0x54c46449e1912a 0xc2c1a189c514d2 0x279e272854482a7))))) (q (q (q (q (w 0x286a0c8c1910099 0x27ae2c6815707be 0x1324f7c31b15ed 0x2ec0488189018a) (w 0x3164bb82c68123 0x27420c4c4c108ed 0x25de2ab808f010e 0x2746410888913c5)) (q (w 0x116c4f1c1b11039 0x11842208443011e 0x18ec410888908be 0x6c44d0812693e7) (w 0x13cc1fd41278462 0x21c22f86a109d6 0x2754310854f001e 0x18ec2ab8a470ab6))) (q (q (w 0xfee25685970792 0x13ce2e185bf13c5 0x94c2d285f300f9 0x21c402a83f1029e) (w 0xe0449f89170ade 0x1d843c488890e7a 0x18ec3d787b10f72 0x16961ef854b0792)) (q (w 0x196c4a289491501 0x18cc15a80ca8be7 0xa0600f82809293 0x4be161812f1139) (w 0x1a6a161c06d0099 0x276416d80a9037e 0x10cc1eb42a7854e 0x1f664ba87d88d37)))) (q (q (q (w 0xc4414d89a50771 0x25d613f89ec913b 0x120a4d2c199077d 0x2b3a168c62505a2) (w 0x2cc24142898512 0x61402649d5888e 0x194c4c849e3832e 0x1f024c8c4bb0896)) (q (w 0xc540fe80e70052 0x2026346880893db 0x195a4fcc68d101d 0xbc40fe8029055e) (w 0x234a0ecc31503b2 0xbc615788a706f2 0x203a073c28901cd 0x2806347828985e2))) (q (q (w 0x2fc17388d30099 0x222c1d5876a85cf 0x39c211831513da 0x27b40ea82e693db) (w 0xa40fc87c085cf 0x1f064f680e7062a 0x1fe63fc8a271009 0x1fe44048a270ff5)) (q (w 0x6f41df829b0f7a 0xeac10247f98102 0x76450084c10ff2 0x3e44f6842305e2) (w 0xb9c18a87c101e2 0x1f0445541d981ce 0x1a3c25f42f1862a 0xb9c18a87c101f2)))))))) (q (q (q (q (q (q (q (w 0x1ff2073c28901ce 0xbc40ec80e70d1a 0xddc3b540e78512 0xa2621b854883b3) (w 0x39c3f986911001 0xa418a820085cf 0x442100c2e7114e 0x65c261886f09be)) (q (w 0x3dc04983ef01e2 0xc5400380bb116e 0x229c02380290caa 0x3c6530820105ce) (w 0x442036c43700d9 0x57426e8529115e 0x114c048807f14fa 0xc5444884bf0186))) (q (q (w 0x2b6c0ea83e5000e 0xabc17789f70e12 0xc5432d80c31132 0xf944b3409181e2) (w 0x3de15782ee81e3 0x806191861f0651 0xb9e311861b064d 0xbbe08080fd10c1)) (q (w 0x1602178c7410edd 0xa2c0ff432387c6 0xfbe3bf88128653 0x138a211c4df09c5) (w 0x16e431a415b82b6 0x137e43283be8987 0xb1c05088e914d5 0x112c31582af061a)))) (q (q (q (w 0x15cc12981ce8a53 0x12ec51045b98ade 0x1c2643285448c3f 0x1036206840907f1) (w 0x23223b5c88d09bd 0x19c1dc476f830e 0xeec3b783b880cf 0x168418489aa8edf)) (q (w 0x19142c788488eff 0x19142c780510f83 0x2c00781f280a3 0x1fce2828688801f) (w 0x20ea3fcc84f0f19 0xb723fec5831486 0xd7c577480186c2 0x16a62d585a886bf))) (q (q (w 0x16ae22584bb08e9 0x57e26e815f0a4d 0xb7a26ec0191301 0x2564414876105a2) (w 0x20160508a0485a3 0x184c4ff48098632 0x184448d856e9027 0x6040c8484f8c1e)) (q (w 0x8c44d081288303 0x21c40dc81b10b86 0x1d6c371882315d6 0xf2425684610ebe) (w 0x1104275845e8323 0x22462c788f090df 0x16fc2cb83c913e5 0x1adc37948998b86))))) (q (q (q (q (w 0x94235bc5b915b2 0x53c45c425184aa 0x111c0228255890a 0x94c2dc86ef0de6) (w 0x1bce32083df0ade 0x229e31b85971351 0x1d062df85c30e81 0x62622580a10311)) (q (w 0x1692423c4bb108d 0x16fc46348ab8d22 0x27ac3d885db1112 0x1c9c34883a50cba) (w 0x165c1e384310e9a 0x1a5c2a586410c6e 0x1d36137827d0942 0x190431b83a50ff9))) (q (q (w 0x111429648af8942 0x1acc35a874113e2 0x2182359c5bf078e 0x14b42438445015e) (w 0x14343a048b787be 0x1f40138797116e 0xfdc2df86b30bb6 0x1d84444873d118e)) (q (w 0x27ac3d787b10f72 0x1d3434883a50cba 0x165c45783c7079a 0x12842a586410c6e) (w 0x9bc13e827507be 0xc1c10d84848a1b 0x1ad434e80270156 0x27c41d28688804f)))) (q (q (q (w 0x18dc2cb89f5004e 0xf1c1ef84a10c82 0x86e1d28156804f 0xe9634e80b50d59) (w 0x190445c8487088e 0x1ab2359c3df0942 0x11fc34e82dd06c2 0x121223fc625088e)) (q (w 0x1acc23f85a911de 0x19042b78829004e 0x245c37982fb07be 0x86c3d787610f12) (w 0x165c2a584a10c6e 0x53c4ec874e804f 0x1af4359843102a2 0x1bcc17d802707ee))) (q (q (w 0x20a41ef84a1078e 0x245c3dc873d0ec2 0x18dc10d87af0f12 0x155c2a585970c82) (w 0x8b410d87b11112 0x9bc28681b90362 0x18dc2cb827504fa 0x1af2013c6970a96)) (q (w 0x2b742e189f504aa 0x1cf42b7855707e2 0x1ee43b087891112 0x18dc2cb87af0f62) (w 0xf7c250854b0c82 0x86e25086f282a3 0x54444485c10aad 0x86c17d865d0f62)))))) (q (q (q (q (q (w 0x6d425086970c6e 0x152c2b782530362 0x245c1ef85970c82 0x176c37a85b882a3) (w 0x55c34a869105f6 0x1cf444487b915ba 0x94c0a880550e6e 0x18dc2cb89170ade)) (q (w 0xf7c250854b0c82 0x2b620a8c1b1036a 0x170c18384310d72 0xfc402a81570d2a) (w 0x222439e87af0aae 0x165c3c5878f0f12 0x128434b854b0c6e 0xc1c35b405587be))) (q (q (w 0x1bac3d7815705f6 0x1540a887650ec2 0x18dc2cb81b50362 0xf7c250854b0c82) (w 0x8d43938a8c80ab 0x1ac40e486910742 0x245c2b786950346 0x1c0c39e86b715b2)) (q (w 0xbec18283070f12 0x1ff43be87870f0a 0x165c02a88af0aba 0x12842a586410c6e) (w 0x169c2ed405587be 0xe843cc82330476 0x1a5437882530d22 0x1c0c2dc89170ade)))) (q (q (q (w 0x7400482fb0f12 0x266c3fe877d0f0e 0x40dc88a7115e 0x190431b859700aa) (w 0x61ef84a10a96 0x111442284cf0a59 0x16406f40098ec2 0x1eec357802107ee)) (q (w 0x1fc200ec7b90e7a 0xd143f34055868a 0x4f436383f880b3 0x5460128595095e) (w 0x24820d1c2950fcd 0x1e24424883d0aa6 0x7260e3864d1052 0x1d843c487d30701))) (q (q (w 0x230210dc64b07be 0x2042116c2a506d2 0x100a0a2c149028a 0x29cc21c41499656) (w 0x28e2119c6071556 0x1d743f342358c9a 0x9560fd8a6c8477 0x18242a285191191)) (q (w 0x1f1c33a426f8fc6 0x13542a3427d8e2e 0x52627b81488743 0xa5614a83450779) (w 0x5f619a86e702f9 0x1f9a1a2c6411229 0x196c42343f18b9a 0x10d621a87e688ff))))) (q (q (q (q (w 0x2112267c59d1239 0x1a443e7450d854a 0x14617f80508a33 0x2482296c4ad0fa1) (w 0x35400789cf049a 0x197206ac70101ae 0x2c425282df0c26 0x1ebc3c887130c8a)) (q (w 0x231440340d78f12 0x2b7c32e45958f12 0x12e42c782ff0c8a 0x169e2ca87af0faa) (w 0x1e243db884b0cb9 0xbfc32286f70d52 0x13ac43045b98b1e 0x22c4d784630816))) (q (q (w 0x64c1a883bc8b9b 0x9ac12685cd0fb6 0x20f41ab80ad05ca 0x208431085511416) (w 0x14441487890d5e 0x1fd43d787bb0f62 0x1fec00d86e50c72 0x12e42dc82ff0c8a)) (q (w 0x1462c781c70faa 0xf5456187950f35 0x15a402a8295025e 0x123c3f386d10c5a) (w 0x261428e85150fea 0x2241ab8363014e 0x20a43c48a0b107a 0x197444887af0fe2)))) (q (q (q (w 0x169c0e3858f0c8a 0x203417f85b90faa 0x264440784bb0896 0x1e4449405587ca) (w 0x123c3c687e70c52 0xd5c05389850fe2 0x1c4c46e82df0ef6 0x154309884b0f22)) (q (w 0x112c4c884bb101e 0x16e417f86450ffe 0x163c0e387d50972 0x1fea028c05107ca) (w 0x2c2c43040558dca 0x10a43de856710ba 0x724398801307e6 0x261413986ad0fce))) (q (q (w 0xb942898551015a 0x1cf43e0883d004a 0x1ebc3dc88290f12 0x71c2dc82810b4e) (w 0x4e17f858f0faa 0x1e4443e8713129d 0x212c22584bb0a36 0x197402a89f90c26)) (q (w 0xbfc32287ff0026 0x1443ea81c70b1e 0xa0a009c7d50972 0x3c0dd4051808a) (w 0x2392007c05711ca 0x3c06a80510736 0x163c17f8513130a 0x2b438086af038e))))))) (q (q (q (q (q (q (w 0x71c38082e5049a 0x212c488400f85fe 0x2c425280d7107a 0x71c2c782ff0c8a) (w 0x1554349800e80af 0x1f042a98a0b0b4e 0x4c25b87bb0552 0x20f43ea864500ae)) (q (w 0x1e240e3858f1052 0x29ea007c2ff0f5e 0x943688051129a 0x71c172824d130a) (w 0x1cf446e82df015a 0x1a4c3c8878f0e26 0xaf4309884b0d2e 0x4c25b85b9001e))) (q (q (w 0x19143ea85a700ae 0x3e0e3858f05fe 0x12f432983e510b1 0x119428288b88027) (w 0x203c18c80130ffe 0x184440687f50ff6 0x29c40386450c72 0x1d1c46e82df06ae)) (q (w 0x1a3c3c8878f0e26 0x18dc42586970d26 0xbfc322865d0c26 0x14600781c70b1e) (w 0x15e02885950f5d 0x3c18c887b14dd 0x13bc4e340798fea 0x3561d187fe8113)))) (q (q (q (w 0x2a5c17f84650a42 0x1d840078693101a 0x282c1ab87b90e7a 0x20a417f858f0f12) (w 0x35e02b80510f5e 0x2243fd801301a9 0x1fc4448880f01ae 0xc641a883430fb6)) (q (w 0x20843b0800f0fea 0x212c3dc873d0f62 0x163c0e3883d014e 0x1f04310882905fe) (w 0x15c02887af0f12 0x4e259869700f2 0x1461ef8a4102ad 0x179c20189e3121d))) (q (q (w 0x220c31586830bbe 0x180202bc4c108ea 0x29645904079952e 0x2b7c40386f90fce) (w 0x147c29983c300f2 0x177c34186871452 0x15c27a84f90806 0xd8c1ac880f157e)) (q (w 0x4c260858f06ae 0x1f9a02bc00f0142 0x204c02840799262 0xbfc322805707be) (w 0x15e3ff81c70b1e 0x1fec028c63900a1 0xbfc32280570113 0x15e3ff81c70b1e))))) (q (q (q (q (w 0x191402888050ff5 0x1ffc0e3858f05fe 0x15c3fa800f0632 0x27943f34051901a) (w 0x3560cc831900af 0xa4a06bc34f0fcd 0x203c0cc812f8632 0x3c13c87e70fea)) (q (w 0x14434686950026 0x1a34097880e8377 0x14434a87f50332 0x137a097c00f0026) (w 0x726025837d0f06 0x16e2044c4c10111 0x5c3fd81f50932 0x6ec07a80f90142))) (q (q (w 0x1a543fa83190332 0x4c3ff808900a2 0xbfc2c781c7001e 0x1d6416f40f98c8a) (w 0x1fc407d82a5002e 0x1ea4068856d0126 0x72404480f9014e 0x203c0cc812f0632)) (q (w 0x191416687ff0fea 0x71c2c782ff03d6 0x1a542f88013001e 0x5e0dd80510d1a) (w 0x124449680a70059 0xb344d2856b06ae 0x14618c819903d6 0xa7c46480c10059)))) (q (q (q (w 0x66425f81eb00a2 0x27e440640518632 0x4c00782ff00a2 0xfac0fa4051802e) (w 0x9dc006408984d6 0x1dc43b9869d066a 0x144433a880e81f3 0x3fc07e820701f2)) (q (w 0x1fc417383250202 0xd3c1a887e70fb6 0xf042b583570672 0x186c2a98089077e) (w 0x1f042ba865d0c46 0x1c143d787c91096 0x20a438687170d52 0xc64028870b0e1e))) (q (q (w 0x163c17f86450332 0x4c00b847d038e 0x1a443fa4051801e 0x146028880f0113) (w 0x122405383dd1199 0x122a07cc65310fa 0x146c49680a707ca 0x264425687fa8203)) (q (w 0x212c2ba865d07ba 0x1c3c41487050f5e 0x71c2c782ff0c8a 0x4be009801700a2) (w 0x2afc59383570202 0x14400784bf05fe 0x250a080c013002e 0x3e43178b27025e)))))) (q (q (q (q (q (w 0xbfc3228101054a 0x3c25f81c70b1e 0x4c00b80510a36 0x9e413b807c801f) (w 0x5e11f87e68027 0x150a028c20f0fcd 0x3e62a3807d8876 0x111c03a87690909)) (q (w 0x1d615680ff0106 0x242a07fc2410fcd 0x9a42f141018116 0x6ee25f8542825f) (w 0x24d20e4c8a50fcd 0x40c356420f810a 0x24b413b826d0d3a 0x261417287bf0366))) (q (q (w 0x40e0e380250a26 0x1eec38086af0962 0x1b943d788290552 0xc2432281c70b1e) (w 0x90640b87e6847f 0x1562126c01f1365 0x208444484630c42 0x22a41a1806684e7)) (q (w 0x1f9a140c36d150a 0xa443f3428386a6 0xa4e2e787e68523 0xd52154c5c70fcd) (w 0x9143f342bd844a 0xf601e87e6848b 0x872110c2250441 0x894150421d844a)))) (q (q (q (w 0x10611280408543 0x1f9a147c28f0fcd 0x8942ea42118422 0xd3e11285d2866b) (w 0x10a10ac2150fcd 0xa143f34043844a 0xa5e14b87e6850b 0x1f9a11ec23d0fcd)) (q (w 0x21e43f340398072 0xd5645087e686a7 0x87a143c2870fcd 0x23d43f3421f844a) (w 0xe8e36187e68737 0x1f9a1f5c5d10fcd 0x84c3f343f392da 0x10ee52c87e68427))) (q (q (w 0xa72124c2490fcd 0x28fc3f3429d844a 0x124633587e688cb 0x1f9a04bc0970fcd) (w 0x13843f34511905a 0x154652d87e689c3 0x1f9a112c2250f05 0x265c3f345539146)) (q (w 0x15b659087e68ad7 0x11ca14ac2950fcd 0x54220dc41b083e 0x2c444341518792) (w 0x2a243ff447385fa 0x23f22bac7ef0faa 0xb2a046c3d1011a 0xc0408443d181ae))))) (q (q (q (q (w 0x11c41ed41098c8a 0x1415d887e87b7 0x169e2c88a188b2b 0x65203dc07b0fa9) (w 0x6522dcc3bb0306 0x6561a185b909da 0x289a05ac0b51001 0x66c27e44ed9456)) (q (w 0x154c1dc44fd912a 0x15d43f245b98782 0x173602880fe8b8f 0x173e055808301b5) (w 0x2b322e8c2b510a5 0x12ec30f85490786 0x175604187528ba7 0x9417e820f0205))) (q (q (w 0x19ae138893c8207 0x15b233ac3110cf5 0x1244535467b8866 0x5d4535449180f2) (w 0x13f627e876e82eb 0x1fc2358c39710d5 0x1ace3ea87ff161a 0x29aa0c9c1930fb5)) (q (w 0xb2418f86b590c6 0xf0c24e842a863f 0x3d401488ca8857 0x1f6a35bc9e301f6) (w 0x7ec04c44fb89f6 0x27c3ed40998fb6 0x6360c687da813f 0x1d5a0fdc819101d)))) (q (q (q (w 0xa8c46c865f0436 0x160c24c880f0caa 0x22641fd421b8a96 0x1ae646489a48547) (w 0x1f6a361c3df0d31 0x28c3ed46c7907e 0x52608a81488147 0x160c32086371489)) (q (w 0x1bae01284728dcf 0xbba358c6b11349 0xbbe1928a5d040e 0x8b2265c08b0995) (w 0x6644a846f38e2a 0x219429f88ac8deb 0xe362f0838c8df3 0x17222b0c5610cb9))) (q (q (w 0x12fc56545c9836a 0x6e427945e193c6 0x1b842f783e289e7 0x2224151468b8d16) (w 0x33a151c4ad1042 0x33e0aa80e30b56 0x556104820b1039 0x23c043811f0472)) (q (w 0x1aac44083cf08be 0x156c3c387850e06 0x10fc31b83c9095a 0xde1b48036823f) (w 0xeea0ddc5150375 0x1fd2104c3190686 0x13e446846e180f6 0x17ce18885f28e1b)))))))))) (q (q (q (q (q (q (w 0x1c9e28a87f909c5 0xd4c1478223002d 0xd4e1a184fc8447 0x103a0a4c1490fb5) (w 0x2a5c40647318142 0x1d360cd806c8e8f 0x2bda3a9c9090fb5 0x24043b747598632)) (q (w 0x262a3aec30b138a 0x16ba3b7c9450756 0x9942be45af8b7e 0xc640ca47718bca) (w 0x5060a087da832b 0x1dce1e484970f4d 0x113426084f508e9 0x82c15689a28f07))) (q (q (w 0x82e35688610d3a 0xab606b828f002d 0x1bd23c7c631124d 0x146c40746f58536) (w 0x101c204855a8a37 0x52e0f7814a8813 0x29ea1a5c34b0fb5 0xffc01d405380a6)) (q (w 0x22c0b9812a8077 0x4b403382ec8257 0xf8a033c30b055e 0x147424647958e92) (w 0x203a064c65b0192 0xd6c1d345178a2e 0xd7422b427184e2 0x6060c087da86b7)))) (q (q (q (w 0xb421aec02312e9 0x27ea168c4a50162 0x115e31585330a6e 0x1f923cbc3010fd1) (w 0xc1c3cb479b860a 0x76618981d88f2f 0xbe23d3c0e71119 0x96c2a942f9895e)) (q (w 0x83617b820c84b7 0xa022a9c64f13a9 0xc2449142818616 0x114615584508f53) (w 0x144a273c30909cd 0x190445e451385fa 0x1f0632188b88f7f 0x2a1a169c61905a5))) (q (q (w 0x18b44a446198c76 0x157e06b855e8f8f 0x1ada1e7c63b079d 0x193c05a46b7862a) (w 0x169e32585a6816b 0x4aa2d7c6630b5d 0xcf41ad412b89de 0x198e32286e886b7)) (q (w 0x219a25ac5a10969 0x192c4f546e98c9a 0x1a6632586988f93 0x9a3e8c6370ff9) (w 0x93c009402784f6 0x1d605580748027 0x1b0a055c1470289 0x129408441458c96))))) (q (q (q (q (w 0x51e17b835c8213 0x432039c4ad00e5 0x192c004410d8956 0x93e31d8a0e8013) (w 0x169213dc64f05a1 0x16444c242d18c96 0xd7632588aa85ef 0x16da139c63b04e5)) (q (w 0x168412544ab8c76 0xb5e16b86d68497 0xf9a0a5c1ed0295 0xea410141ed85fa) (w 0xbbe19f82ee8407 0x40a0c8c33f0321 0x19544074103895e 0x1696329880e87cf))) (q (q (w 0x203a2dbc667101d 0x17d4407464b8cd2 0xe0e1c1880e8beb 0x203a327c67f101d) (w 0x166c40746538cfa 0x177e2ef880e8b37 0x203a2f3c5e7101d 0xdcc407437986f2)) (q (w 0x17ae2f5880e86e7 0x203a291c523101d 0xe2c40745218a42 0xe261c4880e8717) (w 0x203a1bdc37b101d 0xe1c407437d86fa 0xe161c2880e870f 0x203a2f4c5e9101d)))) (q (q (q (w 0x1a1c407451f8a3e 0x199e341880e8cab 0x203a334c685101d 0x19c4295467d8d02) (w 0xe3e338838e8a57 0x14922bbc6710aed 0x19c41ca45258ce2 0x41e08387da872b)) (q (w 0x1f6a082c1050fb5 0xf43ed41338266 0x27604e87da807b 0x1f6a1a8c3510fb5) (w 0x62c3ed4347868e 0x63e0c787da8317 0x1f6a09ac1350fb5 0xe43ed41318262))) (q (q (w 0x5fe0bf87da8073 0x1f6a27bc4f70fb5 0x4e43ed42838506 0x4de09b87da8273) (w 0x43a088c1150221 0x45401f410f822a 0x10e08a8042807f 0x672052c1150149)) (q (w 0x454280419d822a 0x45608a82bc8a03 0x175c2cd854b0f91 0x14de29b8608857b) (w 0x15b2338c5e70ccd 0x4bc334467f8552 0x146c1f1412f8cfa 0x1a062f4867d0b02)))))) (q (q (q (q (w 0x12bc01289d711e5 0x112c20d8a48895f 0x1a0e25189388837 0x27e04f84fb08f5) (w 0xfd2342c3830ccd 0x1e321fac3df0946 0x1a1e22584bb0a36 0x1b2a02fc05f0871)) (q (w 0x170c2788035078e 0x8c13b805a89e3 0x100c08583908047 0x42e0b1815a80b7) (w 0x56e1e481b50d4d 0xacc0d484691085 0x15e429183e28723 0x17d4464837d0caa))) (q (q (w 0x16dc20145238b36 0xe4427f46c38c96 0xdec26a853303c6 0x181c36186670cfa) (w 0x17d42cd852312c2 0x13fc3a485248723 0x1b1a291c2b30a66 0x149628084ff06a2)) (q (w 0x165c25683c91035 0x10f40408649100e 0x57417a878d026e 0x1fbc1de83c102c2) (w 0x1d243fd850306a2 0x14f41f1804d0082 0x148c292853f086e 0x100c2bc85c50552)))) (q (q (q (w 0x180c1c881dd0566 0x14fc1de40418c0e 0x77628184ff06a2 0x181c1de84390a7d) (w 0x100c3ca86c48567 0x140429f83bf0582 0x9940ee82b306a2 0x181c02081e30092)) (q (w 0x78c02484388083 0x10426b86070352 0x584246899883bb 0x78e44a8265072a) (w 0xef41df82c10c69 0x14fc21b853d03c6 0x10426a84d703ba 0x1ffa020c6070722))) (w 0x1e4c3ea87f10dd6 0x3bb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3800484190579851796525),(1,25692736069540179337207812),(4,1022573535098963613294078386226),(6,89464347826477860678582277),(7,60480052191273),(9,38085258972453684080091166),(10,287233524912201884528908902405),(11,846773498378551340),(12,693273020434064477219677478917),(13,5704785945),(14,933438224939428947367282524177),(17,15827743289148413550609),(19,3800484190579650338861),(22,65288783417701809146478736),(24,742796666782169733297973993489),(27,11437553330685313736729),(28,79724055724060),(29,132506520821965),(30,112709404557340),(31,112159850864669),(32,2787928027713199229877432215684237130609254502),(33,112159648751645),(34,222654191878160),(40,102816082649132),(41,99135754568064470843006993),(42,13872906371428751179801),(43,1085473625417711660),(44,106115557187628),(45,70729687520766035332595859),(47,114912656466017),(51,1107991623957446839),(52,999920078052008032),(54,72844274606351017906864224),(55,103367511405016790553763859),(57,102763048585289166102134804),(58,292180448849430019954954149907),(60,12550570028),(61,14228324417),(62,72543740504138906739015776),(68,1572991),(70,7221379649562506678158899602989061),(72,100616656592982),(74,7933059316282608001171),(75,1031441426817392684),(76,990910679572824092),(78,10268876828),(79,7969952814325564178460),(81,14295408668),(82,954846693886672925),(85,846844681869239042722519851039),(90,93694961046367352297766943),(91,463926292795293734),(98,12349243538),(100,7969961829223414095968),(101,609131789255712101706524459154),(103,66498779211523657947078752),(106,1085473623336812588),(107,12953559084),(108,3300651863962746489378189649695631449555795972),(113,100066363891861),(114,334873742567327700226755282837327702073493),(115,106115154387097),(118,7121289990348714713225),(120,8191327264456335106151),(121,65288230010875998232559764),(123,100616656568422),(124,8855437073255855423584),(127,1062952877965000748),(128,31435465902749821616496665),(129,51513589123186028841003061666380062745),(130,102815008776220),(131,102814740275228),(132,35062686083438833786306585),(133,9224362949183414722711),(134,126034243374023876643422233),(135,981871590588432413),(136,981886983952621597),(137,564536325505943107405781573688),(138,864795044786577437),(143,147019264522536845595688454529593163153437),(146,703177749821822151431014260755),(147,25942869597533353661171181106715396557194116964356),(149,85837312243827926678839308),(150,1107991623957405862),(151,75566940604991156847100007),(152,121506437963804),(153,121508719714332),(154,121508719665180),(155,6936696432327499284508),(156,8117288053044910587932),(157,311989907624873297039761489924),(158,99135643847065982806073352),(159,94905362591999278646140963),(160,8117414157133011845148),(162,124825428261896939844714518),(163,89464348038156389953380369),(164,128657692295196),(165,5679540208277684842195487799115801),(166,1612345298024849446),(168,54500639992037059992199652914860638233),(169,132504104689847),(170,27203635112165480195047428),(171,1693417238478643256),(173,257522056795314160296232558612),(175,122609909063777),(181,105564391800889),(183,693273020434064475570141577233),(186,74356834072130579219021973),(188,693275741697817789794676293649),(189,29016581061176261829951504),(190,29016581061176261829918736),(191,106113677910044),(192,95668316930076),(193,1085473624947957913),(194,88521357598816),(195,106113677910112),(196,1026938926835900512),(197,106113677860892),(198,88520954478620),(199,106113677795356),(200,2150190464163941382292394014384148),(201,106113677393948),(202,132504104689817),(203,88520954880096),(204,106113677860960),(205,106113677795424),(206,7084274890716094791709),(209,132504104607788),(210,130869835760325128897200163),(212,1126035160867070115),(214,15237474508084322050083),(221,8117553798958835507296),(224,963858841145106578),(225,16624242828372074685399044),(228,1062952328209129516),(233,92919941062758),(235,96218610196582),(236,869295344537821337),(238,64684394222795046839984148),(239,100616522457190),(240,100617059360870),(242,783718705347706983),(243,819750800968704103),(244,819750800901554279),(246,71946574860351422699280907348383793156),(253,9224457524769951891552),(256,11584834534455803985946),(257,421986028052827891150912988506511146147890),(260,869299194237812889),(261,28683330100590361112347419116522316636333254246404),(262,11437445232199628939305),(263,693273021504043200133357264904),(264,102815814148140),(265,8671001142324062609452),(266,129205167022124),(268,8670839012738215592111),(269,455617247462310743315223060500),(270,837765199679471661),(271,131403116462125),(272,1053944579064422445),(273,579414275993167908674080931884),(274,1080961228623568941),(278,11585127268431583174698),(281,8892402601406200356961),(282,4605438757239141006398939833099897351342276646),(285,16175112236),(286,103915728494636),(287,3800412115392084123673),(288,106115221569580),(289,11437427216151650689062),(290,1062952877964754988),(292,117110538919980),(293,6003806189828114155570822876700688),(294,732891937394493123879929847825),(295,2190757759251544686370865824809028),(296,108203214755541699262930991),(298,120960776315042),(299,130870278536229392593797158),(301,1062954528037675052),(302,1080995317913362535),(303,100067035119783),(305,100059920719931),(311,596758433676464350735444525152),(312,792301272401087145672169562144),(313,69288200038047991198418368947961536532),(317,1022569907989413817240212783129),(318,95207594317150802842206270),(320,135252883759287),(321,12683935772),(322,106114751782956),(323,132503030710316),(324,8892321554204019794016),(325,132503030800542),(327,106114751733804),(328,132503030800428),(329,132507057627180),(330,8892199942722241691692),(331,132503030603820),(334,130307430506541),(336,8855234388183416438829),(337,15385039471619369967645),(339,7971754532725062739510226304835588),(340,132507057872940),(342,869288197913411628),(347,1693418337855799321),(350,72846598742965972443521080),(353,62870636657588969543925896),(359,20273079950280167372304656790570065970),(360,933444874621881281717392302165),(361,108202698242185890940477463),(363,519992334797597210414073269576043617116183),(364,2089338271804474187570574700912676),(368,71637525651179516816933008),(369,3006789),(370,89464310932989713259479065),(371,11585001168741595570202),(372,855785096552431766),(375,52174673550995853722001449922404261904),(376,38085074460002242498494494),(379,732891635163083258418268676119),(380,1531274456545304581),(385,12282306708),(399,64382384290980105471459480),(400,1022565072027804383796517068825),(401,1108016364579504230),(404,1085468676608802974),(407,51509978307092269850572739081467461636),(410,1067481769849749549),(413,102258943959085),(418,1612349146651205702),(419,106115557187612),(420,103916398542876),(421,12685107228),(422,103371385356389055682240534),(423,1080994218401955885),(424,12953559068),(425,1085473625619234912),(426,1085468676608557100),(429,94905178138068790072827933),(430,933438225492970898763364868161),(431,767558491764084351127427366959),(439,96768366002233),(441,106115691405438),(444,106115691372670),(445,106115691307134),(446,106115691176062),(447,12617965737),(448,1540287703718486101),(449,105015911309438),(450,105015911243902),(451,105015911112830),(452,105015642808446),(453,105015642677374),(454,9224457534123116322991),(455,864796144299327615),(457,7121289990348714746001),(458,7047494005754975993983),(460,6368991071057130144741433542836228),(461,106114751643692),(464,8154447287659231707232),(465,12953509932),(466,215418191262929458797800980484),(487,102762421305909871135793181),(488,106115221323820),(493,125359158239381),(498,1630311),(499,16577388670),(501,125908377247788),(502,12101681162682926497860),(503,9076626847212990783590),(504,132507057823788),(505,9224227824150619906092),(506,99135754595085518851219464),(509,13135613063734913310749),(514,9076622335366153789543),(516,13134550210373220933668),(517,102762974708232082422341652),(518,12101555061893360099336),(519,12953510036),(520,126941195970631135958433804),(524,819742003801809045),(525,8744783632614144270549),(526,15302434957),(528,15369609357),(529,75566940523918666772398258),(533,12101951383609377824855),(537,132505178579040),(538,1085498365838499884),(539,132505178087520),(541,132507057733676),(548,27204004159657835187290116),(552,124825317383255969222696995),(554,137455464046739),(555,74659582080920792013045856),(557,107598235323379625314517013),(558,12953542825),(560,12544200349672429617172),(562,1085498367919071276),(563,102762974766782726271590485),(569,2576083923406989910909086607769608),(571,1026939476592181396),(575,8191322759758202986592),(576,292188005410714504364504571989),(581,999917878962077846),(584,959369536309346348),(589,124824727087445609443172371),(591,693275741660924309344107044884),(595,30528955996456443718115353),(597,7971828803990444490275611287429138),(599,84627943571740694054903828),(602,4353868497291305000985),(605,119311441764448),(607,119311441272928),(608,119311307055200),(609,9076856545638199115939),(611,119311374155873),(613,8377477000597060416286307802914841),(615,13872483031964870942776),(617,126941712488478997090025498),(622,381130873595355838266556149494789611659284),(623,7121298997547969658976),(624,7121289990349184565292),(627,13872483023717459632153),(630,455615133428546408053188763668),(632,128452095013250388629757981),(633,4021845121112090124306),(634,121510733455456),(635,121510732496924),(636,121510330736736),(637,121510329843740),(638,8892199941622730260576),(641,995415378645057565),(643,828759099802173449),(644,990910679573037204),(646,1022575349041176426090307477559),(647,38387305910397901178519568),(648,106115624149036),(649,10920936392636995239961),(650,122610245099616),(651,122610244370528),(652,105563317854232),(653,122609975935072),(654,122609976205408),(655,122606217838688),(656,122610245099646),(659,1004422578033639521),(660,117112149827753),(661,1004422578033639551),(662,116558433820696),(663,106393699810843989130215456),(664,122610379333728),(665,122610379268192),(666,122610378874976),(667,8892393615650173878368),(668,122610110439520),(669,122609573568608),(670,121510599204960),(671,121510061940832),(672,8892330561406831796320),(673,999920078052130912),(674,999920077515260000),(675,999917878492004448),(676,990910679237263456),(680,6715416575933127229484),(681,12617996333166656675859),(684,881448370804924729788666847273),(685,13134568226422339960868),(687,117110941622316),(688,2474746160557461274459166000742450),(693,1085468126852464684),(694,8892402629995650072620),(698,963870386016804905),(699,1076488965479981159),(700,135255903748198),(701,135255903486054),(702,130855172620390),(703,135253219131494),(704,1108016363505762406),(714,609123930094064863661878567015),(717,132507191197798),(722,16577650814),(723,13208364209366475923497),(724,124825944829290444594233394),(725,990910129816895584),(727,124825649640847370432765997),(731,16846250110),(732,8707732500885433352236),(739,963870387090948199),(740,3800484189479534698537),(742,8707709982337003806764),(743,693273021577830163784080236563),(744,14295728275),(745,6653175108602655304270493873012744),(746,693273021577830162134544310280),(750,132507192090726),(751,132507192090750),(752,64986551989824697419333728),(753,1080995317913337959),(754,132507191599206),(755,132507191599230),(756,131407411134566),(757,131403384602726),(758,16577388646),(759,16577650790),(761,7932969247040450404496),(762,16576921702),(773,289709102279652861958122971158),(780,12544240882069076066324),(783,990910129817288800),(787,103065427659189656555765810),(798,11275149415),(805,16846119038),(807,131406606360702),(808,130854165962854),(809,135805726613630),(810,130856783429758),(811,7121267469050499432550),(812,9076883580981200863334),(817,3984951630216563105833),(819,1126035162746306686),(820,1126035161672564862),(821,732891939128577147048250646536),(822,59152998829464836807049202854514540548),(823,7010586999660439847014),(824,9224480054867012214910),(826,106115154387046),(827,108863933456486),(828,7010591510958326489190),(829,72846562344922716127887404),(830,1126035162746568830),(831,8892402629445894258732),(832,75566940582435768872255584),(833,84628017358724685071810568),(834,9224480053217543512190),(835,968391027940376672),(836,4280108547545120784440),(837,130853226438758),(844,1022569908321459731210048946198),(845,1085484072456200288),(846,218255339962372),(847,1697253593662491852804),(848,224852409729028),(849,224853215133712),(850,126033025614159698469126149),(851,257522056795314166894040481812),(852,3481897),(853,3514709),(854,217706389553168),(855,3547417),(856,7121298993148379004968),(857,93699647064350406463651895),(858,117110606332053),(859,65288746551240207293907040),(860,72844901930778954537574496),(861,17833353092908893666934788),(862,33853465088905123471802384),(863,215507366297616),(864,619041354936859388411511070823),(865,16845996158),(866,1108018015256494182),(867,117110606282780),(868,126034501605920164077404172),(870,864794493823680660),(871,1080995318114664551),(872,130307496738860),(873,25993897577256564964868112),(876,3449113),(878,3514649),(879,1031443625975152818),(880,14228652184),(881,3547421),(882,13872483025365921890329),(883,3984960646214125551652),(884,31132127517084458569465881),(886,6287839149721668752245907385352196),(887,16322195845417702990692356),(888,3252519),(889,15237582595026074394666),(890,8892199941621522047072),(892,596758434229875671898508238944),(893,3449129),(894,3088681),(896,3547433),(897,3547437),(898,3481959),(899,1085473625686335641),(900,8191345275007225151584),(902,8449581680390569566304),(905,3547447),(906,3383611),(907,3416379),(909,3547451),(910,3837337146331765342228),(912,819752450236145826),(914,3547457),(915,5071147160726861759037939098255456),(916,3252549),(917,463926292795285545),(920,117110941868185),(924,3449161),(925,3481969),(926,3514697),(928,1769974583719051309),(929,9076653869361651851427),(930,106115489931412),(931,130307497607280),(932,1126018118638256230),(933,4320608862524291282464005604655240),(934,72844901867707118069547104),(937,117110941868060),(938,11678236689),(940,12953264275),(942,1085473625686335584),(944,3383639),(947,1112493574183149722),(949,477902285929814555622150176864),(950,102762974726248130400165907),(951,72846488364283942812442720),(952,1085476374666666086),(953,36876037982436770821062676),(954,1108016363505238055),(955,103366375317652),(956,3514721),(957,11437553315291949621286),(959,1333088032240467993),(960,3449189),(961,986405426651365472),(964,3383655),(966,999917878962176150),(967,1130507972424163494),(969,14362542169),(970,1126017018187104358),(971,105565330546713),(973,11274821689),(977,8191327264458348740791),(978,1130524467246309524),(979,106115154436265),(980,1333091880732491801),(981,99135754568064470977159185),(982,89464237146013418689732616),(985,3449209),(986,11437553339481406758953),(990,1876180),(991,1693417238478389273),(992,1540287703718486098),(993,3383679),(994,129661647981634975909330966),(995,7969961822626277384344),(996,4280140077691052941368),(1000,35667112162822690261368868),(1003,6287802011520527106848753769906180),(1004,869295895366516764),(1017,8227770331061922971704),(1019,15302557813),(1025,72845898172065721652920416),(1026,14295695513),(1028,14295769241),(1029,75564985015906321535549584),(1032,6937351635686232000508412083757078),(1034,828762948562657382),(1037,292185284589669533260483854356),(1038,3911115109376611991556),(1039,12617924629),(1040,3416405),(1041,3481957),(1042,386591344676585855810049329489305986637840),(1043,12282175636),(1044,3383607),(1045,828759099802067089),(1047,3088695),(1048,8412688192240398573716),(1049,14295687321),(1050,13134590742770135441449),(1051,93696436957031684169343001),(1052,65288783485260202073383065),(1053,1603338098971279396),(1056,84630747841657307924733974),(1058,124826092412252981700476978),(1059,9076798001594171441248),(1062,106114818842772),(1063,2393614044449387315098881907802134),(1064,106114214813844),(1066,1878060425154437205),(1067,117110606332066),(1069,14295695507),(1071,609131183648982553635815882898),(1072,3911115109377417396240),(1073,12617973923),(1074,106114550341728),(1076,12617801876),(1078,1085498367919268009),(1079,102762974721744530773147677),(1080,1603340847884836949),(1081,113945538557683450266665028),(1082,1085473624411103334),(1083,15348222557861031116856),(1088,1531271707766587412),(1090,102258675392541),(1092,3416421),(1093,106114751733918),(1095,869295345141883030),(1096,38387674881308721003552809),(1098,106115691405456),(1099,11437553315291949621270),(1101,16624242828369326241873924),(1102,8892199941622461702240),(1103,16845832340),(1112,10872856604),(1113,16845856894),(1114,4353918045686252109860),(1117,101166412513432),(1119,206715098931256),(1121,103367511432038939215175702),(1124,132504104607902),(1127,4353954062937392226329),(1129,869299193029795985),(1130,995398883688562843),(1131,1112514466783338649),(1132,1531279404482338836),(1133,116012168552597),(1135,7932928714643804045465),(1136,119859250946199),(1137,93696104717478324525719593),(1139,732891937394506636878170759173),(1141,1085497266528592041),(1142,1966177),(1143,13208332675370105331735),(1147,7932955736791659724953),(1148,22473275233657380999659608436337366133879785988132),(1149,1107991623957405735),(1151,12544240887016877957140),(1152,869299743725199456),(1153,7969961829224420925593),(1154,89765988985562362099712008),(1155,15384967388183855865861),(1158,767561209928672056132652630020),(1159,8892321554207039815776),(1161,64987511238522682488291475),(1164,93694961032856553415655449),(1167,1053963823135424608),(1168,16624427273292065200537604),(1170,3800475185030400983044),(1172,972894630655230105),(1173,128657693253728),(1175,287236245069096510587331256361),(1177,8892199942722308677728),(1179,381157128566432429790713034152267753922568),(1181,103367511454560235954036806),(1183,103367511405016791560798230),(1184,137453047832678),(1186,106115691372688),(1187,9076793500193768792262),(1189,9076798002144061104275),(1193,132506520862933),(1194,869299194305052705),(1195,1085493419110473824),(1196,31435539689713472071057433),(1197,14362787959),(1198,8154447273364238590130),(1199,7969952812676766965910),(1201,137455463973027),(1202,1071986469458567338),(1204,125908645257312),(1205,8744815141316982169778),(1207,13872483031963192983593),(1208,1062975420973621397),(1209,1085498366040023198),(1211,484581366492113012503252053119102867447829),(1212,8892402629993502482528),(1213,16845865108),(1214,1032473428561955796012945842181),(1215,124825391170226766032961571),(1217,693275741697817789794676277265),(1219,12214345785),(1220,8892330561403274535008),(1222,963857191877664917),(1223,609131183648982553635815882901),(1225,589409937000352289443260608491135065858056),(1226,277327586008310764883130056708),(1230,881516070392483130608086884372),(1231,869299194304995424),(1232,32039338390617948640468996),(1234,7121298997547969486944),(1235,846786653429897554816791928851),(1238,1540282755446382614),(1239,693273020434064475570141560849),(1240,999917878290677856),(1242,7969961828124573556832),(1243,93696104717478324525588505),(1244,179),(1245,94905178124558541550706714),(1246,89464347826477860678557704),(1247,732891939054749633958316810245),(1248,1783461189653897241),(1249,732891937394538163725098360867),(1250,1085473625686335648),(1252,106115556016156),(1253,57430765657770610398552216),(1254,6789194548328386511001),(1256,8458052039456695282286245492465732),(1257,8892159401528294359193),(1261,107598678072269438676475945),(1262,1783460091014864912),(1263,1085498363892342880),(1264,75564985015906321535680656),(1265,95668317397088),(1267,999913477223743581),(1268,6288279868767143998676470635765785),(1271,11342651539),(1278,2941239),(1284,16175161573),(1286,31133566511759140512743460),(1288,2793783),(1289,2393611563733162676467502080901140),(1290,19607897928538539447156311339269521416),(1291,7121289990348245041297),(1294,124825760334823710412955670),(1296,990910679707459780),(1298,990910679573217301),(1299,3800484190580992426004),(1302,14646867932857311076356),(1307,31435871731103500308103193),(1310,11745296521),(1316,8412706208291262996684),(1319,132504104542374),(1320,108203214755541699262816303),(1321,65288746528717261757423752),(1322,3837377677626953728020),(1323,2393611566755329507414853835604004),(1326,777463219196379063835288641562),(1327,16845996219),(1328,1499315),(1331,74356059178275094559613072),(1333,14295515285),(1334,990910679573217442),(1336,10201079865),(1337,941353489002733713),(1338,15369666764),(1340,3911164656671443402770),(1341,99135754568064470842744840),(1342,999917328065290387),(1343,12544240887016877957145),(1344,64986884076261718724296848),(1348,463918594066292761),(1349,1026939476592181401),(1352,1112518866104737967),(1353,74356059205296692592320662),(1354,32644797613786116519206953),(1355,132507057823962),(1360,13135613063734913310740),(1365,132507124736176),(1368,855785096552431639),(1369,11437373172956055093273),(1370,14362271847),(1377,1053968221517553861),(1379,16107995241),(1380,1531274456680013844),(1383,106114550341785),(1385,1966145),(1389,10872889493),(1391,1867893),(1392,117110270664857),(1393,14462814868921438257198),(1394,12685107244),(1396,13909313454321458249736),(1397,1603338098971418660),(1398,105565330546729),(1401,8191327264457341788313),(1402,100615448084504),(1403,12349284499),(1404,12415582248),(1405,12684050476),(1407,1026939476591968404),(1408,1026939476591968409),(1409,828762948562657443),(1410,7010591510958125113494),(1411,99135754586078869486370821),(1412,124522606299482950872514580),(1415,693273021577830163784214454280),(1417,118210252169369),(1418,100616186830999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278419b804711a9 0x13142a341e38686 0x202c1d782b3886e 0x136426d84f512ba) (w 0x654158840309aa 0xb0620f834309fa 0x24ca19bc3190989 0xe460248047072a)) (q (w 0x166401b882f0dc9 0x1f543f287f10ffe 0x100c2e28649100e 0xebe20f84f70fde) (w 0x22c01b8a111591 0x1f543f787f10ffe 0xbd427283af0873 0x13f618c83170616))) (q (q (w 0x10dc29583370a8d 0x25ac170886506e2 0xac416084010432 0x8663fd84fd0686) (w 0x1f2a160c09d0595 0xb041d782ff0602 0x1fbc0c983c10536 0x8643ae83530ff6)) (q (w 0xcde3de829c85c3 0x1f541d7c3090fc9 0x13fe1a8875c89fb 0x14061f383790cd1) (w 0xeac21b85770c0d 0x140a291c94506ea 0x1304099852589b6 0xb02365c54702ce)))) (q (q (q (w 0x62406842c186a2 0x258c202800681a3 0xf9c26c84d703f6 0x1b5e3cd87f4880b) (w 0x1bae0cc81670d71 0x1baa291c5230e0d 0x250429186b9017e 0x100426c84db080a)) (q (w 0x101620f82c10a06 0x30c35c852b06f1 0x140c09a80f502c6 0x107c20284d50a62) (w 0x1a09ac7070332 0x2541f2852383be 0x14ac530890311be 0xdb421b81110a8e))) (q (q (w 0x6641bc894506ee 0x20e435c40958982 0x13ec260809506db 0x2560cc813509ea) (w 0x18cc35c80bf1525 0xeac4ef41358c56 0x100c2d88135128a 0x1c1c20f809509ae)) (q (w 0x4d60508502812b 0x1b5c17f80950fdd 0x2563f282f509fa 0x147c30385b10aed) (w 0x4d227ec04b0a66 0x13f40b3413589b6 0x1adc52981f9026a 0xba40c2804b083e))))) (q (q (q (q (w 0x25417a80bf0cde 0x13042928166826b 0x61420f81350a62 0x4c41654135817e) (w 0x1ada098c2f50266 0x14142988a130102 0x1fec31c813102ce 0xf7c250813509f6)) (q (w 0x12c0c280bf0cde 0x254048864309ca 0x75417a83290263 0xa2c17a89cd012a) (w 0x19f2098c0950262 0xe2c4e9413387ce 0x39c17a80890712 0x1952098c131012a))) (q (q (w 0xefc26f85350bce 0xa6c3b5413586f2 0x7e614d836e82cf 0x7e60fc81d1000d) (w 0x29f4262846d0605 0x10dc2a383e503f2 0x4c40b383ad128a 0xca604a889d05ea)) (q (w 0x7e40638453091d 0x1354298852b0cb6 0xddc40a83e50652 0xbd414d813502ce) (w 0x1fd2063c131012a 0x4c406381f994e2 0x81421b802a818f 0x13d453a402b8c0e)))) (q (q (q (w 0x4c62e2841f0806 0xca636181fb0805 0x2241b7c86500ad 0xa4417a81ff03ae) (w 0x254098841f066a 0x25ca098c41f0652 0x19f4333853302ca 0xa6c044448f8bea)) (q (w 0x75c2be44c58c0e 0x2e405e804d07c6 0x1c17a809301ea 0x2e634587970a32) (w 0x1c1a8885b0a05 0x14f434580b90782 0x13142ff853f086e 0x31c17a841f091e))) (q (q (w 0x4c42d98401012a 0x61429f89728173 0x1f3c17d87cc817b 0x261c3fa41318f2e) (w 0x140a0ebc0c7030b 0x14f4262c3511602 0x75c14d86f50c0e 0x171420082f5083e)) (q (w 0xdec02641d7812a 0x130428144db86fa 0x131637a8351098a 0x4c414d82f50055) (w 0x25406381d709fb 0x64c1a883c083af 0x169443282b28a33 0x195433e837b09b6)))))) (q (q (q (q (q (w 0xdee14d802a8567 0x13f606384fd0129 0x2f627e80bd0129 0xbec3f584ed0fd9) (w 0x2043fd87bd0fea 0x100c07a848b09ea 0x14f4132804d02c2 0x181c0ff8533086e)) (q (w 0xbd41f280bd018e 0x13f404a841f03ae 0x25a42a340b98172 0xa2c2ff833502ca) (w 0x75c27e80b90522 0x2e605e841f012a 0xcd42b3880507ad 0xa2e26a8402817b))) (q (q (w 0x75c05c80890caa 0x20243de40b9883e 0x13f405c80d5066a 0x1ef205cc41f03ae) (w 0x24ac3de41d7900a 0x7a432989628523 0x224075859b0d96 0x135426c84d70a8e)) (q (w 0x24ac16582830a06 0x4c4014804d13c6 0x17e4148833506de 0x7fc1338205018e) (w 0x17ec04a841f0b62 0x140a17dc0b905ea 0x3be04e80ef0742 0x4c449589e305f6)))) (q (q (q (w 0x99c148833506de 0x17ec2fc81ff040a 0x25406380b90b62 0x3ba04ac41f05ea) (w 0x90c3f640b98142 0x20a43c485710a96 0x166c2c6865d0f5e 0x3ac3658357071e)) (q (w 0x25420f8547092a 0x31e56f85f90bae 0x31c298816301e5 0xb2c2f08ae512b6) (w 0xd54014804d0172 0x3541f885f9083e 0x166a05cc1bd13c6 0x35405c81e70112))) (q (q (w 0x1f9400787ee8173 0x1f8416887de818f 0x3c43887ec81d7 0x19743d8888901d6) (w 0x256c044859b0c7a 0x125426084bf0ff6 0x166a075cadf0bae 0xa2c2a340ef8d22)) (q (w 0x25420f85bd01d6 0x3541f885f90b62 0x17ec4f180b903fe 0x17940ff80c68173) (w 0x17ec2eb80b904ce 0x175c06385e48173 0x100c27a86e081d7 0x3ac098c36f01e7))))) (q (q (q (q (w 0x3ae05c85b1083e 0x3ac0ff82670261 0x17ec2d8841f0172 0x16c420f80f28173) (w 0x1904256811281d7 0x16f43fd86910b36 0x1fd41f88adf012a 0x3ce05c80eb1066)) (q (w 0x3cc089c0d70eb9 0x16c405e80b98172 0x255c19a40bd883e 0x2e62d8841f0172) (w 0x31a079c0a50189 0x179c2cd81e9149e 0x4c62fd85d7026a 0x99c52782e9018d))) (q (q (w 0x79e2eb857704d2 0x250422a85ef0871 0xb1c03b813103ce 0x135c26c87fb09ca) (w 0x2f405c840309ee 0x141a9841f0b62 0x100c27b80f3056a 0x16c420f80bd0172)) (q (w 0x1605e80b90dc2 0xc6c3fa80c701dd 0x142eb80eb061e 0x201c0f683f08173) (w 0x1ec4410807305f2 0x18e42d0896f0f76 0x19143fd84ad0116 0x1fbc3f284f509ee)))) (q (q (q (w 0x16f427287d50806 0xc2c2d88095083e 0x1405c8319062e 0x2e620f891e800b) (w 0xabc4a08469058d 0x2f605c85b30616 0x102075c6c50171 0x6a400340ef8e42)) (q (w 0x3ac2bd83e30896 0x3ae05c85b3000a 0x78c3f781dd0fc9 0x18b423b8a8b0102) (w 0xec416340f38c56 0x14f423686070592 0x16cc2e2800501e6 0x18b405e80b90b6a))) (q (q (w 0x3ac05ec5f50bde 0x3ac43a800681d7 0x113c05e863481d7 0x2e42d980eb056a) (w 0x3ac15a809b109a 0xcd40eb802a8173 0x140c29f840100ae 0xc5c14d85190c0e)) (q (w 0x2f605c8005083e 0x146402b83370a05 0x2e420f85ff0a7e 0x3ce05c87bc81d7) (w 0x4c63f28663100d 0xd443ae81dd8fde 0x68c079829d0a06 0x107c2de80eb0c0e))))))) (q (q (q (q (q (q (w 0x2f405c87fb000a 0x3ac18581dc81d7 0x2e43fd80bd0346 0x17d433340f38b7a) (w 0x17bc020857a83bb 0x140c159835105c2 0x107c19a829d0b66 0xc6418580bd0172)) (q (w 0x3cc303853301d6 0xf744a34041800a 0x1f543f288cf0806 0x8643f785ef0c92) (w 0xaa406b83bd09b6 0x14fc21b853d0082 0x1fdc0798607084a 0x2f405c8005083e))) (q (q (w 0x10607583190616 0x136426b81a901dd 0x8642f7857b0806 0xc2c02085c50652) (w 0x2e4002841f01d6 0x20840394041817a 0x201c02a808b0f62 0x215440340b98faa)) (q (w 0x2542de865d0f62 0x1fdc25680410c8e 0x2f6020858d08b2 0x102075c31706f5) (w 0x29444c940ef8b1a 0x1fbc369830b0cb6 0x40c25789af01ba 0x1ffc31087e5004a)))) (q (q (q (w 0x1db4045871d08c6 0x1abc380882109ee 0x1f543a388290f12 0x19743d787bb0f62) (w 0x3ac32384e50c72 0x12b405e83f101de 0x10400280950be2 0x10ec25c8a94817b)) (q (w 0x17c43ea8747100e 0x8a410040eb8b7a 0x59c04083570252 0xd4c44284e50606) (w 0xda44dd40ef862e 0xf1c4d080ef0fde 0x1fc444285570cc2 0xd4c38a86e31112))) (q (q (w 0x6c43d787bb0f62 0xadc00a85a3062e 0x2b7c2c6854b0dce 0x100c3f2843b0972) (w 0x17c43ea8747100e 0x3ac323841f0b7a 0x2f43fd84f509f6 0xa7205ec0950082)) (q (w 0x171448f40eb83ae 0x14640758503098a 0x35418c841f0536 0x3be25087fe81d7) (w 0x1d1c4038189152a 0x107c2de85f10a06 0x1f9406a8041012a 0x2f418c80eb0582))))) (q (q (q (q (w 0x1fbc256889081e7 0x10143fd86390fe2 0x3cc26a84d709ea 0xc640ca80eb0fca) (w 0x422020c041017a 0x12c444840bd854a 0x3ae3ea87ef0fe2 0x211a079c3e70d09)) (q (w 0x269a081c51b0b4a 0x1bc434e81cf088e 0x176c0dc87610f32 0x1b9c0d087af04a6) (w 0x2dc0ab83df0f92 0x190408187ff0942 0x1f9424783e50a96 0x2b7c04a85bd0be2))) (q (q (w 0xcd42d885b30b46 0x13d421d8807083e 0x146c2d2867c816f 0x156c1f4893a8253) (w 0x222428281f30ab2 0x19f40de87610e02 0x1a043d787bb0f62 0x128454a865d0bea)) (q (w 0x6d409487ff0c86 0x10ec40385b30b62 0x13d405b85a10806 0x2b7c04a841f0b7a) (w 0x10fc439865c816f 0x185c12741678c86 0x27443d8865d0c2a 0x1fec2cb84ad0792)))) (q (q (q (w 0x2540d0cadf100e 0x2de05b84e50b7a 0x17c43a384f50ff5 0x16a417841a9816e) (w 0x24fc3e4814f11de 0xf143b08789124a 0x1ebc00880870d12 0x1c7421f816707be)) (q (w 0x1ffc45f84ad0b1a 0x4a432086390fde 0x136427b81fb0266 0x25427284c909aa) (w 0x107c20181a9000a 0x1fd2002c0b70b8a 0x4600286910082 0xf8a04ac1890ffd))) (q (q (w 0x130446b86590312 0x7c40de87a90faa 0x2de0da85990aaa 0x233c2258a8b0fa9) (w 0x18dc2aa83dd07c6 0xf3405581c28353 0x1dfc1fc85d501be 0x1f543c980b1004a)) (q (w 0x17bc46b87ef0ffe 0x6d42cc85550bda 0x1dec0ca87f0839f 0xc4c4a289a483c7) (w 0x1f920f1c1e30fde 0x73c2c041e790da 0x1814212853d0352 0x9343bf826b037a)))))) (q (q (q (q (q (w 0x1abc380873d016e 0x1eec3dc88290ec2 0x165c0da82b70f5e 0x100c31f80110bba) (w 0x73e27d84f909ea 0x6a42c081bd03c5 0x9ac3028425086e 0x1c4c38088d7016e)) (q (w 0x13042aa863f0bba 0x19742508094816f 0x73c3ea80b70f76 0x1fd431f86370aaa) (w 0x13d420185970d22 0x1fd40f3801109f2 0x100c2ee80110d22 0x87204ac4f909ea))) (q (q (w 0xe3412f81a701e6 0x123c33386810b76 0x177404a85f50b6e 0x4427c84f50806) (w 0x100c2098600812b 0x1ffc094864b0b6e 0x165c25683c902ce 0x1fec31b801109ca)) (q (w 0x13cc22d40b7812a 0x117c23084410886 0x19743d888211112 0x6842cb84ad0792) (w 0x155427280b70c7e 0x2de04a87fb0c6e 0x165c25682a310ed 0x18fc0a480f38c6e)))) (q (q (q (w 0x1fec05b859b0bba 0x144a04ac4e5012a 0x1fbc25c896f0dfa 0x19043f281b50c6e) (w 0x2de3ea83af012a 0xc2c37c876f077d 0x100c0fb826b0eba 0x13e427a80b70e02)) (q (w 0x25bc01287fb0f76 0x18dc00884b90b92 0x19043f281b50b32 0x2de3ea83af012a) (w 0x14cc46480c10f19 0x1ffc30086030896 0x1fbc063872b0bae 0x69e26087e50022))) (q (q (w 0xc4c0d4c76f06d9 0x1fec26081a70e0e 0x1f9400880950b92 0x6a20d3c0b70332) (w 0xbba0d4c1990022 0xd5c33086230b86 0x4d42ae89db0ab6 0xa7c38a88230d72)) (q (w 0x1d5c3ad804f008e 0x10fc506845f0cae 0x12fc3fd87ff0792 0x13940d484950982) (w 0xabc0da85990c6e 0xb0417f87ef0eba 0x69c0ca87f105ea 0x1ffa05bc0b70fca))))) (q (q (q (q (w 0x1fec3c688750ee6 0x24a404984d7000e 0x198404083db098a 0x1fc407a8433054a) (w 0xdf41b881610a8e 0x39c3f7855502ca 0x2dc14d831d077e 0x9a430141358332)) (q (w 0xefc0d3c437009a 0x6a646480110332 0x181426a852b0c9d 0x6a40e7c0110a8e) (w 0x6a60cc88c9077e 0x78e46480110c11 0xa6c1df8011034e 0x3520d3c199063a))) (q (q (w 0x201c0d381e7826a 0x6a60f381a8834f 0x12fc3fd84670ffd 0x20840d384950982) (w 0x69e4038adf09ca 0x79e008853d11d5 0x201c0f3831d0351 0x7c61f682028353)) (q (w 0x78c15283c9084a 0x62409a87f10ff6 0xefc37a80d5032a 0x19140cc831d0536) (w 0x1c2c2cb80e70fde 0x6a440381e70e6e 0x12b40c487fa826b 0x4d60d381a9026a)))) (q (q (q (w 0x3d44b8869b0ac9 0x2254134839502c2 0x10dc29e886d09b6 0xc741df813511d6) (w 0x664008829b01ce 0x4d623883d681eb 0xe5c0c28ae10f35 0x69e1a582c88313)) (q (w 0x29aa0d4c0790fe1 0x13ec28441e387e6 0x1e20f3c0a30506 0x41c40541e383c6) (w 0x22541f98007057e 0x215a01cc9c90072 0x144198410790c6 0xde458987fe83ef))) (q (q (w 0x148a0ffc63f0c86 0x6f405380bb028a 0x2c4c0968a930ffe 0x2ee1f382af06f2) (w 0x21bc08f42198eae 0x18e42e081b50792 0x8763de8806823f 0xd4457a8219023e)) (q (w 0xbb43f8833901ae 0xde4157828100ce 0x1a343ea87ef07ce 0x1fd417a830905fe) (w 0x11642ce86950cba 0x1a3405d411f8c72 0x7fc08f87af0b3a 0xefa05dc0e70fca)))))))) (q (q (q (q (q (q (q (w 0x166c333411f86f2 0xefc2f582a083ff 0xefa10cc1ff0cce 0x77c58a4229853e) (w 0x17b4157812d1526 0x1bf43d6424386f2 0x94e0128309056e 0x1acc3f883590fe9)) (q (w 0x98e13187f084bf 0x2772145c51b0cd1 0x93426e86ed145a 0x20a40da88e308a2) (w 0x1eec38086af0f5e 0x26843328a5c8523 0x109c27842a1903a 0xace1f087aa8553))) (q (q (w 0x22442eb84db0ccd 0x18c439982b3018e 0x154435087f10c5a 0xb340da81af00f2) (w 0xafe02787e50b32 0x71c153872f0565 0x1fd2159c0b105aa 0x7cc0fa82bf04fe)) (q (w 0x7c05880a90566 0x20a42cc80d302f2 0x1eec38086af0f5e 0x1f9427387b90e7a) (w 0x92c58381c282f3 0x2b4058830103e6 0x28a056c0250152 0x2bec2a8814b02e6)))) (q (q (q (w 0x24840fa88e31372 0x6d40db81af1136 0x1c0439e8025015a 0x1eec3dc88290d5e) (w 0xb3406984e70f5e 0x52e3f283010c8a 0x70e4598ae503c5 0x110c41084f300e5)) (q (w 0x1a9c32e881b0f62 0x3cc1e4859709d6 0x2040eb8807095a 0x2843fd8639013a) (w 0x12fc28f8af280e7 0x191404887ee83af 0xc6c03941e38c86 0x16840ad407383c6))) (q (q (w 0x1f94040821d02b7 0x2843fd84a900e6 0x136c36181fe83c7 0xf9c333421d8bea) (w 0x9b412b424b86f2 0x81c0e2836b0bb2 0xd240828332840f 0x22cc1c281f684af)) (q (w 0x22cc1c3825683ef 0xd5c1b181c284af 0x2c0c11e81aa8567 0xdfc1818a6b03a2) (w 0xbaa11ec2af061a 0x28441842bf8712 0xb860cd8a1685a3 0xee41dd828510c9))))) (q (q (q (q (w 0xbc60c7804c850b 0xbe61bc83e700cd 0x5a41d68ab101bd 0x2aac21b821c85f7) (w 0xb7a194c59b0c0e 0x1294058865d105e 0x13219ac3010c8a 0x57a082c80b020a)) (q (w 0x22cc32a86670b4a 0x1340c783bc82bf 0xac40fb82570736 0xac40fb433786a2) (w 0x175c007859a83ef 0xef429d86048693 0x195428f86b886ab 0xd8e327854486b3))) (q (q (w 0xeec1e0837d1191 0x62e18c83510316 0x2bfa0e7c1cf0a91 0xe4a1b5c0a10982) (w 0x2404142436d9192 0x145c280428589c2 0xdc61b9866686df 0xe6a1bdc1cb12fd)) (q (w 0xdfe1e083bb06fa 0x18c42db825d0cf1 0x140428d80cc84bb 0x223c175878f0576) (w 0xf9c0c3886503aa 0x3361bc831101ce 0xaee45983850ce1 0xf621c2c64b03f5)))) (q (q (q (w 0x95c0264387921e 0x181a12bc28303ee 0xac412b8437052e 0x79e26081e684af) (w 0xa5e2fa85b70d01 0x1ffa1c6cad30fe9 0x5240b385b70252 0x1a04201414989ca)) (q (w 0xf42fa81fb037a 0x20a410682a505b6 0x1ebc3f882630282 0xd244b782570292) (w 0xb2c18787ef0c8a 0x6341e484ad12f6 0x27440385990c6e 0x79c3fd838d0506))) (q (q (w 0x23e20a0c7e50fea 0x1ffc1f184030c86 0x150c487851b0a2e 0x1dd452b41498bea) (w 0x12fc3ff83e30c86 0x2542fa859b0292 0x166431b85c9095a 0xe1c04f4149836a)) (q (w 0x5243fd84fb0982 0x201c1c687f504ea 0x27e3f28141031a 0x50605182830591) (w 0x1320c6c0a30d99 0x10dc28f84570576 0x79e48785490a86 0x63212bc4590dc1)))))) (q (q (q (q (q (w 0x27c12b87fb0506 0x1ffc3218252831b 0x13ec05185ab04af 0x9d43ea801b0ff6) (w 0x27c403818d0fea 0x209c576409f8fca 0x27604f816b013a 0x27c04e879b0fb9)) (q (w 0x27e3178128813b 0x5ae2b682930805 0x145c143843b0a6d 0xe2c0b5418d8a3e) (w 0x4cc32a864b0b6e 0xa4e31b82bc82d7 0xaf633f84350805 0xb2e2db85df0251))) (q (q (w 0x42c2a180690339 0xb2c201864b09ea 0x1a1c22584bb0a82 0x4840b340698a36) (w 0x1ec441083c911b2 0x18ec24c86430cba 0x22cc41382628217 0xfe2090c3570cce)) (q (w 0xe9c13f81ef0862 0x6bc34e87510242 0x23c2fa811d0cda 0x59c4378081010e) (w 0xf2446c835d0526 0x1cf444487bb0e4a 0x1ec441083cf0f72 0x10fc31d86430cba)))) (q (q (q (w 0x1ffc2cc810b0932 0xe0c063410b900e 0x4a433485d70b36 0x48628d85a51166) (w 0x10ec20180c10cf5 0x4a4317864b091a 0xb2c25f851b0b4a 0x166c07880c68183)) (q (w 0x3c625f851b0bae 0x30c07180e90589 0x9d40a48115091a 0x4a406086310c5e) (w 0x146c25f812101e2 0x1a54406810b0b4a 0x1fec3fa809d100e 0x6c3ea87f5060a))) (q (q (w 0x1fba061c7f50ff6 0x3a605080e3904e 0x100c39585f50d89 0xa1c28f854107c6) (w 0x10ec06087ff0c06 0x2843c184c1100e 0x1cac3ff40f18692 0xaec4f181e68217)) (q (w 0x201c08585f5012a 0x254284410b8982 0x45413182a505b2 0x284260810b0fe2) (w 0x6d434a880d059a 0x100a085c275100e 0x42c28d82cb0a82 0x1e0c260880d01e2))))) (q (q (q (q (w 0x30c3cd86950142 0x30c074809d0fea 0xac4572831e81e3 0x4862d685da8217) (w 0x94251893705c9 0xaf428b816a8293 0xe241c5804d086e 0x243c21a819c82cf)) (q (w 0x1b0c28f818d09f2 0x30c04e86670caa 0x2b4a0b3c16701e2 0xa9408487ff00d2) (w 0xc7c57d87ef04c6 0x42e3ea89b90216 0x9d43f7864504a5 0x30c08588070faa))) (q (q (w 0x18dc04e87f501e2 0x59a085c8070b32 0x42c34a880d07ce 0x1a43ff82930fea) (w 0xc1404e8695101a 0x201c07887f50186 0x203403482568217 0x1a5413a88070faa)) (q (w 0x1fd406180f10216 0x4a204ec7e5013a 0x178416385e70c62 0x3c60ea82be8187) (w 0x1ec4410888907f5 0x100a085c637099e 0x17d42cd86c51556 0x5ae256848082cf)))) (q (q (q (w 0x10ea078c3e701e1 0xa4c1ae8465070a 0x20342cb865d0932 0x6143ff84990d2a) (w 0x209a0c6c63b12b6 0x20342b5821b0102 0x63418a80910d2a 0x262203dc07b0ff6)) (q (w 0xf940eb418d832e 0x6342f3859b009a 0x146c34a880d0182 0x2743fa807b097e) (w 0x1fec00d87d5100e 0xa4c2bc407b8fea 0x42fa8695101a 0x6143ff83c907c6))) (q (q (w 0xf8c00086768183 0x2743ff80c10792 0x2032060c8070fea 0xc6c03986950186) (w 0x30423e8091030a 0x1ec3fd87f5013a 0x1fd43fd801b0faa 0x21bc1e789768037)) (q (w 0x18ec410888911b2 0x1ce24b83c9087e 0x6c04e84c105a1 0x2041908b0880f7) (w 0x1244159807907be 0x1b1a048c4a30162 0x7ec0b340c18696 0x1334223813a8187))))))) (q (q (q (q (q (q (w 0x1f5209dc485090e 0x28c23a407b80f6 0x1ad43bb416789f6 0x24412f4185861a) (w 0x20a456980690ffe 0x191418382b70f5e 0x34c4dc814102e2 0x1ec00d809d100e)) (q (w 0x69c12f41418fea 0x191415b87af1052 0xc1c27d80a30b56 0x6c03d80d31372) (w 0x30a0cbc8070fea 0x17d2013c26b004e 0xd5c3338655069a 0x97c4598027074e))) (q (q (w 0x1eec41487610e4a 0xf8c15b82930f5e 0xc1c3228ad301a6 0x1a43ff80b1094a) (w 0x65c1a0817115a6 0x34c403801b0282 0xc0a013c7f500f6 0x3da034c3e702ea)) (q (w 0x409c83fd11c2 0x1ffc1e1841d07b2 0xd2c0c085ab08f2 0x201c27d80a30506) (w 0x18d2000c1850a52 0x411e81151166 0xf9c294818501e2 0x26e401387ef15f2)))) (q (q (q (w 0x6c3fa809d03d6 0x6e1b983368003 0x150a013c3730411 0x1ee28d8687019e) (w 0x1e9204ec0d705f1 0x28426085b71256 0x17d426d82188187 0x257c02380d0819f)) (q (w 0x43a068c1990982 0xccc28f8517089e 0x22cc15886690c6a 0x146c0e740f18686) (w 0xdf426d8437031a 0x13e448740f78332 0x66418c837e821f 0x17a4333411581ae))) (q (q (w 0x3ba09cc5f50b6e 0x24ac2a140ef8a36 0x4543ea40ef81de 0x232407b41418002) (w 0x1d6406840f786fa 0xd2418c835882eb 0x201c2e081308303 0x5d43fd41858282)) (q (w 0x136c3ea82cd030a 0x16f433141758002 0x10dc26086050ff6 0x20341a480f71192) (w 0x201c1be84db02ea 0x1f543f281410002 0x170409887fa81ef 0x33a0bac8070282))))) (q (q (q (q (w 0xc64061875901a2 0xb3431b892f02ea 0x66440387e505fe 0x30e0a087d50002) (w 0x3dc06181811019 0x30e00087e50faa 0xef2067c1150001 0x1f3207bc1931392)) (q (w 0x30c00080cf013a 0x79415c8a92819f 0xeea08ac0bf03b2 0x17f42a2414186a2) (w 0x5d635c83590a3e 0x12644d682730ec5 0x139404080a10ff6 0x3ee2cc854901f6))) (q (q (w 0x125426080bb0ff5 0x151c28280fa8177 0x13403580630176 0x2a4c12c87ff014e) (w 0x894157812d1626 0xf9c3f285f10b82 0xde41898199077e 0x203405b817480c7)) (q (w 0xde418983bf00c6 0x33c3ea87ef0332 0x18e00088070186 0x7da035c0d70779) (w 0x166035886500b2 0xcba05dc5830651 0x5bc0b487f10032 0xd5c07b806b00b2)))) (q (q (q (w 0x1d8435788110aa6 0x19743d787bb1052 0xe6c3ff84a50162 0xc24282851f0a36) (w 0x1663f786450fca 0x23405386870ff5 0x222437682dd036e 0x1ec43ff88291042)) (q (w 0xa9432e81090f5e 0x136c3f8804f0972 0x166431b835706e6 0x1fea046c6450612) (w 0x30e24a84b101de 0x151425d84e50341 0x33e2fb84250a8e 0x1ffc25d81510ff5))) (q (q (w 0x4ec1ee857e81df 0x2c419a81bd037e 0x1d842fa880d01de 0x19743dc873d0f5e) (w 0x1f942cc80630612 0xd2440386370c8a 0x1c0447189bf1362 0x19743d787bb1052)) (q (w 0xe6c15281430186 0x1ac3f8840304d6 0x19a443288b30c96 0x31c2fa81390bd6) (w 0x16404686550bae 0x18dc00087ef0c8a 0x1f9418488070b32 0x166000809d00c6)))))) (q (q (q (q (q (w 0x18842228a790ab9 0x154c13d8483037e 0x1ebc3b081b50162 0x19743d8888913b6) (w 0x18dc3218309094a 0x9e4129406b8b32 0x1fea063c6430187 0x29c29c88c304aa)) (q (w 0xbb426f83bf03b6 0x2324157830b025a 0xde4063880d016e 0x1d8403587ef07ce) (w 0x1294321865d0f5e 0x141428f851b0ffe 0x201c2cc86370002 0x16403187e50612))) (q (q (w 0xd24061880c818f 0x1fbc322808d0caa 0x222441a408d8fca 0x33c25d87a10ff6) (w 0x201c2e082790b32 0x190c47d8a568187 0x21944d880c30ffe 0x9e42e086e70bd6)) (q (w 0x6d418485990c6e 0x19542eb83e70fca 0x16dc25c840306f2 0x16404685010c96) (w 0x403180c7100e 0x179c21987088187 0x100c061880d016e 0x140432a864b0b6e)))) (q (q (q (w 0x164063808d06f2 0x166000880700c6 0x18e1be888b0a31 0x234c25f807d1369) (w 0xc740cc83bf0536 0x418b805880fb 0x30e0c98140811b 0x1ee25d84f900f5)) (q (w 0x2032063ca1d0271 0x169414540bb8176 0x2ee2c980ba819f 0x1ffc084882b0fa9) (w 0x1fc415283570c6e 0x222c05d87ef06e6 0x1fea077c4db06fa 0x34438584e50546))) (q (q (w 0x12fc4a582030a86 0x1fbc32288070052 0x2952014c0d70336 0x22c40380b909e6) (w 0x132c068c7d50ff6 0x29c05486870ff6 0x1ec4414882105ba 0xc0425c865d0f5e)) (q (w 0x169428d80290faa 0x2ec03180d701de 0x1fc444582e1054a 0xd5c1b9837d09b6) (w 0x1643f786450c6e 0xa604688070002 0xa4000851100b1 0xd940be882480c7))))) (q (q (q (q (w 0x153c38a86e305de 0x93c3ab875f0a9a 0x197c2a284e508be 0x109421784290c62) (w 0x1e842fa85f70cd2 0x10fc03983c902d6 0x3e425084c10ff6 0x164c06986450c6e)) (q (w 0xa9432a85d70b82 0x1f43ff80270fe2 0x222c40681430a3e 0x234c1df826b0536) (w 0x30c3f783970332 0x1fec21e8a24804f 0x1abc461848301b6 0x19743d787bb0ec2))) (q (q (w 0x2ec0b485350a72 0x141428f888b077e 0x100a039c4a50c6e 0x1fec27c84f5018e) (w 0x10942a284e50202 0x1ebc3db873b0bee 0x20342c985c10cba 0x18dc1df826b0536)) (q (w 0x1cc32a85d7094a 0x1f632283010162 0x1eec357850701bd 0xed413380bb0cba) (w 0x195403e816910ca 0x18dc25280b100e6 0x1ce4cf83010c8a 0x203456385c10171)))) (q (q (q (w 0x1fec40383bf0536 0x20342e0810a80fb 0x1fec03e88650bce 0x192c2db840300f6) (w 0x169428d86690caa 0x1f5418080730ffe 0xa403180c3004e 0x1643f78645011a)) (q (w 0x1402013c8070002 0x222c28f865504ba 0xc44066811f0536 0x402c802706f2) (w 0x9e2f581dc8003 0xa600086970fe9 0x166401280ad01bd 0x9449b877e80b3))) (q (q (w 0x1ce27484d280c7 0xcaa03ecaf7000d 0x1042046c2390232 0x82a01ac035084e) (w 0x9440d8823700a6 0xc94046811901fa 0x23c01a81550656 0x1c5438186ab11fe)) (q (w 0x1e0430e84410886 0x93c3be87870f0a 0xf24277854b10e2 0x21bc3328626806b) (w 0x8bc09540538882 0x208c57585570462 0xf243af875b0dc6 0x132046c54b14fe))))))))) (q (q (q (q (q (q (q (q (w 0xf9c5678229022a 0x179c05dc31306f2 0xdf41b684da8187 0x3362258234818f) (w 0x12c077c64b0a4d 0x6943c340f98caa 0x20740aa8aeb0396 0x644043808f09e6)) (q (w 0x1cdc01a85c30b7e 0xf2415180530f16 0x160c31b854b09de 0xa9419f84b30c82) (w 0xee40c183ba806b 0x7345714053818e 0x240a683450e82 0xf7c31b854b0f12))) (q (q (w 0x214403e40098b7e 0x1fc401a87fb0142 0x40c581950fde 0xa407388070632) (w 0x1f63f2800111da 0x30c3338b1301f1 0x31e1f383790176 0x1ebc2d284bd0199)) (q (w 0xa944b787ff0ff6 0xbfc0e3872b006a 0x6543f880c70fde 0x12cc349880d0316) (w 0x7ac2c386370c82 0x152c014800100fa 0x5641784035900e 0xd1c15d83bd0cd2)))) (q (q (q (w 0x87a03ec8b306e6 0xcc40af8105042e 0xef43168767031e 0xdcc459834700fa) (w 0xf040c784da80fb 0x37a063c3510772 0x15bc15083e905aa 0x19342a585af0ae2)) (q (w 0x16143c48715054a 0xa944ee87d6819b 0x3ee297865481f3 0xeea07ec69d01f1) (w 0xa6444584db02fe 0x1f941a88317018e 0x1ec44108a7e818f 0x18dc25b85830cba))) (q (q (w 0x3ea080c3010c82 0x3e4027842d09b6 0x494066869d0bae 0x336414833f02e6) (w 0x2884040849f0ffd 0x8407e40f988f6 0x20406d80e10152 0x3e4263844b08f2)) (q (w 0xf0c15480cd09ca 0x1b9c2ab81b10372 0x20a43db81730a96 0x1eec37186af0f5e) (w 0x1ee43bc87b11112 0x19042c183010cba 0x332070c637096e 0x1abc3d787d106f6))))) (q (q (q (q (w 0x1ee43bc87bb0dc6 0x12dc32083010cba 0x160c31b854b002a 0x1b8c19f8173024e) (w 0x1904180865d0f76 0x542df85c3096e 0x3362c186370a96 0x1c054819f14f1)) (q (w 0x11e4040809b01b6 0x20c09140f98786 0x6c411884f31342 0x139427480f91076) (w 0x543ff844b019a 0x3842e185bf0012 0x1b8c44481010ff6 0x1ebc3dd87b10d5e))) (q (q (w 0x152c18082a50cba 0x12dc0b985f10c6e 0xcfc32085830faa 0x216c0034009818e) (w 0xde43a1808d0ff6 0xc5c2c1863707ce 0x2422e87f0811b 0x1f543f2808d0fde)) (q (w 0xa401a88ed018e 0x1fc2004c001100e 0x20a4009807d136e 0x295c3d785bf04d6) (w 0x1f5425b84e7152a 0x6d432085830c6e 0x1fbc0e3800f05fe 0x4e476835105f2)))) (q (q (q (w 0x18a03ec2a50521 0x1fbc1f38379055e 0x1c040da858300fa 0x139c3dd86af0032) (w 0xc240b984b70c82 0x1fbc1a4815e80c7 0x54c1a182b10666 0x18c3f888b306e6)) (q (w 0x2447680130faa 0xa40008807006a 0x192c47b85268013 0x22cc1b840138c62) (w 0x181c539821c806b 0x242cd829b1556 0x44768029062e 0x141403940638fca))) (q (q (w 0xd5c1b3865510c2 0x186c31089a105de 0x156c4ed8559079a 0x222415488e30062) (w 0x20a438a84510e06 0x1eec3d887b70f66 0x6d4259896f0f5e 0x221440385990c6e)) (q (w 0x18c17f86450316 0x412187ef054a 0x17d42cd80350fe2 0x3ca018c0090052) (w 0x194302407389de 0x136c1d683ab0e96 0x7fa032c05306fa 0x1fec57b8065113e)))))) (q (q (q (q (q (w 0xc42de81e300e6 0x90c3f7864505fe 0x440383190316 0xa42cd80630bea) (w 0x19143f740318012 0xd443d882f909ce 0x6d400084a7021a 0xc43ea8309100e)) (q (w 0x2552032c0630052 0x1dfa039c05906ae 0xbb40de80a7120a 0xde4157830b025a) (w 0x1cc16e408d8fde 0x1abc380873d0296 0x1ee413582771052 0xadc12987af0f76))) (q (q (w 0xbe43f78645054a 0x12dc2cc81b503d6 0x1abc00c40738612 0x191415b87bb00fa) (w 0x5cc04683090b32 0x1fec012807306a2 0x1f5425b830900ca 0x166c01a87f10062)) (q (w 0x242fa80290002 0x20344038063036a 0x1d0a004c0010d26 0x16d4111403186f2) (w 0x96c02e8061055a 0x14441e0837309b6 0x1f94147831701ae 0x23b202ec0090052)))) (q (q (q (w 0x1f5418c80d700a6 0x14e00480290002 0x83c53d8921065d 0xf240868025035e) (w 0x12dc2cc897d11c6 0x1ebc41487b10612 0x1ee439e87bb0d5e 0x1542030c64509ce)) (q (w 0x34c0f58007056a 0x35c3fd80a310d2 0x1fbc00d87f100c2 0x5e40a5832e8037) (w 0x12dc2cc81eb0c6e 0x139c3d788290612 0xc2c00d40618c8a 0x19632284b480c7))) (q (q (w 0x7ac4c1814b01b5 0x1abc18484b70b32 0x1ce32284e70f76 0x20404180610351) (w 0x6403287fb00e6 0x1eec357806302e6 0xc2c3f7864509ce 0x6a030c309096e)) (q (w 0x2041e8401b859a 0x5cc03287fb00e6 0x1fba00dc0610036 0x174029801b013a) (w 0x240148001100e 0x92c00986548003 0x2605d80c30096 0x2009c3170fc9))))) (q (q (q (q (w 0x1984286401b8d1e 0x259407282c68053 0x9a443885bd1522 0x7c2029c26504c2) (w 0x1df43c288290e7a 0x14744dc804d00a6 0x150c21284370806 0x12fc0dd8549121e)) (q (w 0x1ac437a83190332 0x1fbc15281eb0536 0x165c0ca87f101ce 0x3d41f283c9095a) (w 0x10fc1678560809b 0x18dc2a5804d0ffe 0x1fc407387ef054a 0x1362568597032a))) (q (q (w 0x44404984531225 0x150c28e89b9000e 0x1b12029c4bf0376 0x1c02d807f0c56) (w 0x15142198adb1372 0xe540b2816102ba 0x21d402983e30ee2 0x39c1a886b1009a)) (q (w 0x7ac37a80f50536 0x19840cc863f100e 0x13600081950fe2 0x2bd425f82890059) (w 0x169a016c7d50ffe 0x1e2401683810ce6 0x2bac3f7877d0ec2 0x431b854b1122)))) (q (q (q (w 0x14e25688070fca 0x21c27588890cd9 0x3cc2e187b1011e 0xbfc098865d0d4e) (w 0x6d4000863f0c6e 0xf2425687e50b32 0xa74137405b900e 0x10dc23e85450a56)) (q (w 0xabc32b802d008e 0x6d4029805b0fde 0x13405b87e50582 0x1fc418c8199100e) (w 0x1a443fa87d5032a 0x1fea016c0010036 0x1f5418c802d06d6 0x6c00086910fea))) (q (q (w 0x211422080d0805b 0xa9437287af0936 0x34c31f86370602 0x152c22c80010cc2) (w 0x802023c8070b06 0x18044d085d704fa 0x170c2df81b10456 0x18dc2ab883b0b7a)) (q (w 0x152c00086610c7e 0x1862026c8070b06 0x1c5435583990c4a 0x4403877d0f0a) (w 0x14144f3819080a7 0x14c2ab804d0b7e 0x66c21b84df06ae 0x152c31b804f0092))))))) (q (q (q (q (q (q (w 0x12640383c90b06 0x91c03a82ab0ddd 0x137c1ef8773144e 0x1242f989450ffe) (w 0x11c3f782af002a 0x201c31b854b0b06 0x198444281eb0c7e 0x22c25883530fe2)) (q (w 0xc5c14d8519005a 0x6c00086910fea 0x1ebc11586f2808f 0xc0437286a70172) (w 0x116406980010c7e 0xf242cb808b0962 0x20543f74049900e 0xb40238049009b))) (q (q (w 0xa6c28c88850fe2 0x1a443fa831706a6 0x1122023c01b0002 0x4fc52e84d10152) (w 0x20a438a8029112e 0xda432e81090f5e 0x198431f8301054a 0x74426184028053)) (q (w 0x14540cd8007021e 0x196c42385f310b6 0x14a415783170976 0xa742bb86008093) (w 0x1dba027c0010802 0x13c29585450082 0x25141bb8375086e 0xc5c14d8001077e)))) (q (q (q (w 0x2192027c01b0eba 0x1fbc024804f0f4e 0x160c1f280150052 0x1fc440386370a96) (w 0xd4c14d8519110a 0x1fec01684b9062e 0x434887f5008e 0x112c53640158036)) (q (w 0x25408487ff0976 0x18dc18082a506d2 0xc5c1a987f1005a 0x201c02387fb0b2e) (w 0x1a443fa801510ea 0x54026801b0002 0x1a443fa83170536 0x12ac3a740158002))) (q (q (w 0x116c2e184310a9e 0x22d41fc855d010a 0x93401283c902b6 0x1c0441088890e7a) (w 0x1b943dd87b10f72 0x431f86370962 0x16640da802d075e 0x201c00d80150fca)) (q (w 0x175c3e487fe8053 0xf0c13586030c3e 0x1b9c3e882530b7a 0x18fc31b854b0972) (w 0x6d401683af016e 0x1fec40380150fca 0x434887f50052 0x102436440478036))))) (q (q (q (q (w 0x46c08e8741078e 0x1afc0bd850b0a1e 0x174c3ff80ab00d6 0x164056816901ba) (w 0x9b401281b50d22 0x1d84414825304ee 0x1eec38086af0f5e 0x22244ed87b90e7a)) (q (w 0x431f865d0f62 0x12640385990c6e 0xbec2e9898f081d 0xabc185875d0bda) (w 0x7cc0de80490fde 0x1ee435787010e7a 0x12e432e80250f76 0x166401487fb008e))) (q (q (w 0x2dc3f283af036a 0x1fd401680d3002a 0x201c31b801b0d22 0x5640680010c7e) (w 0x6e18b829b0a31 0x10cc0c388c90c11 0x12ec20d8a49121e 0x434680148053)) (q (w 0x35c18b8106802b 0x1a443fa87e5002a 0x9a42b6402d8002 0x40b28533072a) (w 0x297c01c4047802a 0x12634680008073 0x92402081c9000d 0x9434187ff0052)))) (q (q (q (w 0xc244b787bb0d5e 0x12e44038637005a 0xe8c3f780010c7e 0x203440f80150346) (w 0x13600a80d70562 0x1042eb804706a9 0x112c01482d7091a 0x1ffc2f780a70976)) (q (w 0xdc3da88970ef6 0x20343f881a30cc2 0x20a41d180d70fde 0xc244b787af0f86) (w 0x12e44038637005a 0x12402680010c7e 0xe92014c7d5002a 0xbfc3e6402d8166))) (q (q (w 0x45c06f40378612 0x1c4438b86dd064e 0x2c423989190e16 0xa9417e80250946) (w 0x225414a404186d2 0x542af8028808f 0x13604480008053 0x1a3440640298052)) (q (w 0x5400080d5009f 0x15a02cc04d00a7 0x144418b85bd04b6 0x165c40687e50172) (w 0x18fc01488070092 0x13400a80d70002 0x44c3f7405780b2 0x15c180868d101a)))))) (q (q (q (q (q (w 0x1f540008015009a 0x110c4ca405780b2 0xfe420681af0092 0x944ce8aa10c32) (w 0x1cf44be88890792 0x1eec35789af0f72 0xc2402a87b11042 0x166401480010c7e)) (q (w 0x22c258880700ae 0xa43fd80590faa 0x1f9400d804e80af 0x1a443fa80570002) (w 0xf401c401b8002 0x7c1f0813c8073 0xa9c48680bd0e5e 0x27141ab87ef01d6))) (q (q (w 0x1fc440681a301ee 0x64c00a89c90c6e 0x1ebc414804900ae 0x1ee439e87b112fa) (w 0xa4000863f00aa 0x6c2cc87d50962 0x22c409b401f900e 0x3dc00b8211065a)) (q (w 0x203400f81a30072 0x15c0c980151392 0x1f6200bc0530092 0x272417a82ff050a) (w 0x6c00b801500ae 0x5601487fb009a 0x251454081db0259 0x5200bc65b055e)))) (q (q (q (w 0x17a000c0010d1e 0x15540004015882e 0x7e1b980f08037 0x19f41f1852112a5) (w 0x17d42cd86c30af2 0x882014c0010076 0xe619181ab0bd6 0xf542cd85e9069d)) (q (w 0x17d42b185670af2 0x1e542bc403d8002 0x1262cd803b0d86 0x28c026c869000d) (w 0x8ec02740538ba2 0x174402640558002 0x18d41f586c2809b 0x17d402680971372))) (q (q (w 0x13600080d700aa 0x29b202ac35100a5 0x1b7c0e9846b026a 0x26e445d83d5058e) (w 0x15e00083170ace 0xd0c3f886610081 0x26e43ff82c90672 0x282400040418b56)) (q (w 0x13e4201804f00b3 0x1f943f7804109ea 0x1a92020c0d300ae 0x1cdc0f681b30066) (w 0x200c21283f90e7e 0x159c00883c308de 0x404080250ac6 0x1543f78041009e))))) (q (q (q (q (w 0x1a3c25c87e50b42 0x108a019c0d300ae 0x192c28b84f5089a 0x9c28f82c28083) (w 0x10543178545005e 0x108427c856908f2 0xecc09c84031586 0xb2416383b10752)) (q (w 0x17d402080d300ae 0x14144ac40278002 0x6f433e83570ffe 0xa5c2f481390e92) (w 0xe202dc5f50b6e 0x1ffc0588a15037a 0x1c02d840300f6 0x10401380810136))) (q (q (w 0x20342cf83010c8a 0x1f9401284b90052 0x1fc415280d300ae 0x26e43f785f5003e) (w 0xcc014880d0d26 0x2b4a00fc04d00aa 0x9e00087f50476 0xf8c1ea86c30e91)) (q (w 0xce000803d0ace 0xe600085f50091 0x26e401380890065 0x158c000401f803e) (w 0x2843c18952804f 0x1a3c01440338002 0x20243fa8ad30066 0xdba00fc01f0faa)))) (q (q (q (w 0x179411040298c96 0xf61f880008067 0x2020c5650001 0x6c1e940498b96) (w 0x1362b380008037 0x202bc4210001 0x2a5c000405b8426 0x17e368800080bb)) (q (w 0x2030cac30001 0x254c00040638f7a 0x1ae36f800080cb 0x2039c7470001) (w 0xec000407b8e1a 0xee2f683ee8003 0x2194533829f00d9 0xbc021803b03c2))) (q (q (w 0xca01dc5ed000e 0x77c32881ab00b2 0x19d434783530076 0x1cc4157830b0482) (w 0x602787530002 0x4b40ef8a6b081d 0x7c00085ed06f2 0xabc01c8ad28003)) (q (w 0x7c00087f50112 0x16840128ae88003 0x12ec393401f92de 0x40314033889a) (w 0xe61e180408003 0x258a01dc3d70081 0x99c2bb407d8c96 0x21941db85cc80ff)))))))) (q (q (q (q (w 0xc4c07380088103 0x1c9a004c00106f2 0x145442387a30c52 0x1ec04c805b0806) (w 0xf9425d844b09f6 0x12e4296405b8002 0x181c00283628107 0xa6c26d843711d6)) (q (w 0x1e4c0818082800b 0x1812041c00107ca 0x1cb400d40858092 0x1952043c9bd0d42) (w 0x5341ab86210fe6 0x20a43c482d305b6 0xf7c25087af0d32 0x42c6864102ae))) (q (q (w 0x12fc04f84888113 0x2243ff851b0b4a 0x40e3800f0bae 0x450e87fe8113) (w 0x23e0778654811b 0x24e18c880500c5 0x1aa4116822705c9 0x1c2c38786e90e2e)) (q (w 0x204ac83706d2 0x15dc4bc407f80fe 0x2040288215008e 0xf40d180ff0b72) (w 0xca01ec00101ae 0x104360806108e2 0x26c25d80cb0c52 0x112c1a182b10592)))) (q (q (q (w 0xaa019c00107ca 0x293c14d807f0d1e 0x1f94015c31700b2 0xfc02d4047901a) (w 0x10cc44886390ff6 0xf430287f10722 0x20342e381a3048a 0x17c34787d50972)) (q (w 0x3c2eb81eb01ae 0x17201ec001008e 0x1c01980110e4e 0xd0c52f82c90136) (w 0x12ec03d83e50f8e 0x252008c0010896 0x40e387f1110a 0x12ec22581670022))) (q (w 0xdc0f5823f0ff6 0x1ffc40680010faa 0xf434787d51512 0x24c3f78001008e) (w 0x118d1a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102),(1,25692736069540179337207812),(2,72844901935274307961733216),(4,8892199938871669014625),(6,89464347826477860678582277),(7,60480052191273),(8,12953501823),(9,12953526312),(10,14026907745),(11,7932969247590541713552),(12,693273020434064477219677478917),(13,1459212463857246212),(14,933438224939428947367282524177),(15,292188911367060815456210591769),(17,15827743289148413550609),(19,236),(20,986394433548173408),(21,1085473624411013247),(22,26296165925650568700887044),(24,74356059178275094224199806),(26,1108016363170390142),(27,100065759141929),(28,1933381),(29,15839428812),(32,1933508),(33,112159648751645),(34,222654191878160),(36,16175177933),(38,196),(39,1966207),(41,14295728156),(42,14295769116),(43,1679501),(46,16175177946),(47,15905718316),(49,212),(50,16175022293),(51,1107991623957446839),(52,7896165830884974592126),(53,119311307309234),(54,72844274606351017906864224),(55,103367511405016790553763859),(57,15906586736),(58,292180448849430019954954149907),(60,12550570028),(61,972894631594926176),(62,1108005918950580350),(65,83571340214361),(66,1085498366040318128),(67,402911604102246939095731617988283025391620),(68,490270501618712825337884368937),(70,15237974437334136586262),(71,75868876794871850925539425),(72,35394488616819297791797253617305780249),(73,1581209),(81,14295408668),(82,954846693886672925),(90,93694961046367352297766943),(94,35062686083438834054783001),(96,117110539173916),(98,12349243538),(100,7969961829223414095968),(103,1126018117094326368),(107,12953559084),(108,3300651863962746489378189649695631449555795972),(113,10268868662),(115,106115154387097),(116,14295441462),(118,7121289990348714713225),(129,968391031161602144),(143,7121271975400449507454),(144,13503584177088541081643),(148,1126030763155767392),(150,1107991623957405862),(151,75566940604991156847100007),(153,1126030763625996414),(162,124825428261896939844714518),(163,89464348038156389953380369),(164,27040902729818920201233019461042609498495115329561),(166,1612345298024849446),(171,1693417238478643256),(196,117108256546873),(209,132504104607788),(214,15237474508084322050083),(224,963858841145106578),(225,959371186784944172),(244,819750800901554279),(252,12886147129),(256,11584834534455803985946),(259,130870905910181530754719785),(261,28683330100590361112347419116522316636333254246404),(262,11437445232199628939305),(274,1080961228623568941),(281,8892402601406200356961),(287,3800412115392084123673),(288,106115221569580),(290,1062952877964754988),(293,1126030761679839358),(305,102266795728959),(312,792301272401087145672169562144),(320,135252883759287),(321,12683935772),(369,3006789),(370,89464310932989713259479065),(371,11585001168741595570202),(372,855785096552431766),(379,732891635163083258418268676119),(380,106115490046078),(385,12282306708),(400,1022565072027804383796517068825),(413,102258943959085),(424,12953559068),(425,1085473625619234912),(429,94905178138068790072827933),(431,767558491764084351127427366959),(444,106115691372670),(446,106115691176062),(449,105015911309438),(452,105015642808446),(453,105015642677374),(471,11274756121),(498,1630311),(499,16577388670),(506,99135754595085518851219464),(517,102762974708232082422341652),(519,12953510036),(524,819742003801809045),(533,12101951383609377824855),(558,12953542825),(575,8191322759758202986592),(599,84627943571740694054903828),(605,119311441764448),(613,8377477000597060416286307802914841),(623,7121298997547969658976),(634,121510733455456),(637,121510329843740),(639,1085473625350078492),(653,122609975935072),(655,122606217838688),(666,122610378874976),(669,122609573568608),(673,999920078052130912),(698,963870386016804905),(714,609123930094064863661878567015),(722,16577650814),(725,990910129816895584),(731,16846250110),(739,963870387090948199),(743,693273021577830163784080236563),(753,1080995317913337959),(755,132507191599230),(773,289709102279652861958122971158),(798,11275149415),(810,130856783429758),(819,1126035162746306686),(821,732891939128577147048250646536),(846,218255339962372),(847,1697253593662491852804),(849,224853215133712),(852,3481897),(854,217706389553168),(855,3547417),(861,17833353092908893666934788),(862,33853465088905123471802384),(871,1080995318114664551),(876,3449113),(878,3514649),(893,3449129),(896,3547433),(898,3481959),(905,3547447),(906,3383611),(909,3547451),(914,3547457),(916,3252549),(924,3449161),(930,106115489931412),(934,72844901867707118069547104),(937,117110941868060),(938,11678236689),(942,1085473625686335584),(959,1333088032240467993),(964,3383655),(967,1130507972424163494),(985,3449209),(991,1693417238478389273),(992,1540287703718486098),(994,129661647981634975909330966),(1040,3416405),(1049,14295687321),(1056,84630747841657307924733974),(1063,2393614044449387315098881907802134),(1064,106114214813844),(1071,609131183648982553635815882898),(1088,1531271707766587412),(1093,106114751733918),(1124,132504104607902),(1127,4353954062937392226329),(1133,116012168552597),(1137,93696104717478324525719593),(1139,732891937394506636878170759173),(1155,15384967388183855865861),(1168,16624427273292065200537604),(1170,3800475185030400983044),(1183,103367511405016791560798230),(1186,106115691372688),(1207,13872483031963192983593),(1222,963857191877664917),(1239,693273020434064475570141560849),(1244,179),(1246,89464347826477860678557704),(1248,1783461189653897241),(1249,732891937394538163725098360867),(1253,57430765657770610398552216),(1268,6288279868767143998676470635765785),(1271,11342651539),(1278,2941239),(1307,31435871731103500308103193),(1310,11745296521),(1319,132504104542374),(1333,14295515285),(1334,990910679573217442),(1348,463918594066292761),(1369,11437373172956055093273),(1370,14362271847),(1380,1531274456680013844),(1410,7010591510958125113494),(1415,693273021577830163784214454280),(1417,118210252169369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xce18b80ed0e89 0x81401983ad0009 0x137a002c29b062e 0xa6c1028005147a) (w 0x40c0314005862e 0xe601c83f48067 0x17402488db00f9 0x1694013804d10a2)) (q (w 0x28dc2f387ff03d2 0x293c14d81bd0466 0x1f543f280130602 0x4008880d0b1a) (w 0x5430240138d26 0x35c02f81a3048a 0x1b7417b80de802b 0x9438787110d52))) (q (q (w 0x6449040278002 0x1bfc0d686dd0046 0x238c16f89e90dee 0x1fec02a8173004e) (w 0x1fc41528015047e 0x19043ff85a5006a 0x3c2eb81c70966 0x20343ea80011512)) (q (w 0x4400980370d26 0x203400287e48027 0xefc3578840802b 0x121c445876903fa) (w 0xc5c32a85050a3e 0x1c4430887c48047 0xa943208ab3017a 0x55a013c0010162)))) (q (q (q (w 0x175c04687af109e 0x6f401383570046 0x1ffc1ef80b1146e 0x1fc42c483010c82) (w 0x124a011c00108ba 0x18bc1be82c70832 0xf9409486550c62 0x400885a50a36)) (q (w 0x178c0258418806b 0x18bc2db82c70926 0x442d283e50c62 0x16c401d40378002) (w 0xd401b812f07fe 0x8c081851b0b4a 0x20c1f287e5062e 0x4c00a85f10faa))) (q (q (w 0x15d200ac0010022 0x4400983e50066 0x24c3f78001002a 0x4e27a84e28023) (w 0x10a00ac08f0ccd 0xd4417c402380ae 0x1aec19540338022 0x9b413b860d0c26)) (q (w 0x7d44b781b3044e 0x6b435487b90efe 0x1b5436d86dd0e2a 0x1904012830901be) (w 0x1a01ac0010b1a 0x1f94181803100ee 0x1f543f88173006a 0x12cc14082f90672))))) (q (q (q (q (w 0x29c09681bd0482 0xabc185837905da 0x1a3c019801107ce 0x1b3c2158040806b) (w 0x1cd400a8267101a 0x16443ff849d028a 0x2458980bf0fca 0x6f4053803501ce)) (q (w 0xde41f3812d05da 0x44157830b0d1e 0x10c3a640098002 0x32403d80171192) (w 0x90422584bb14da 0x2400882af0616 0xeac1d6806c802b 0x24008875d128a))) (q (q (w 0xc2c0358542802f 0xd60048011055e 0x4201bc4710081 0x704582403b881e) (w 0x90201ec4df077e 0x44157830b0046 0x4401480648047 0x214201403f8012)) (q (w 0x92c32a85b70a76 0xa414685e7023e 0x4418583790012 0x1654052840e8053) (w 0xc2c002803f0052 0xf9c1bc806706a2 0x1600080090022 0x26340e08225023d)))) (q (q (q (w 0xbb4120803b0136 0xf9c157830b06f2 0xf9408180050022 0x178a014c0010012) (w 0x33c32a85b704ce 0xefa01fc0010a36 0xbc00a80170a6a 0x32403d88c90086)) (q (w 0xf94225847f0976 0x1d4c157830b0482 0x5600080090022 0x24008830b0079) (w 0xd40398036807b 0x272c31581630026 0xc2c42f878f05d2 0x2400885f1055e))) (q (q (w 0x183c4b740138136 0x1aa43c487b70ae6 0x4c0de82e50dee 0xf413588c9076a) (w 0x26c0038023002e 0x1d4c323802f0076 0xebc3ae858d0972 0xf7c3f287d50022)) (q (w 0x2401580150ffe 0x82a003c04f0002 0x132c001840b040e 0x241c25780dd135e) (w 0x1c540d686af1042 0x19743d787bb0f62 0x18e41d78661004a 0x1f9431e84ad0116)))))) (q (q (q (q (q (w 0xac3fd83390fe2 0xb3427f875d06a6 0x44157830b0482 0x1c32380090faa) (w 0x29aa001c04f0002 0xc2c01483030062 0x1e001801107ce 0x13ac49287050299)) (q (w 0x2b2420587650796 0x10fc49f88810c72 0x1d5c00387fb0116 0xf7c251814500ea) (w 0x20343ff87f10b16 0x29c0de803f156a 0xcc17682eb0502 0xc1bc83e7000a))) (q (q (w 0x44157830b0faa 0xe04980010012 0x26e406040058fea 0x263488004800f) (w 0x12008c28300a5 0x98c01340138d2e 0x6a00ac7f10fde 0x5e1fa83f7080e)) (q (w 0x1c041d383570291 0x44dc87250d5e 0x175c28281328047 0x11e42b787c10c5e) (w 0x25bc1e1860f0c22 0x1da43c887bb07ea 0x1f9401286410e7e 0x16341ef80150606)))) (q (q (q (w 0x13ec00385ab0ffe 0x28c00980090106 0x15ba013c001000a 0xb9c38280298242) (w 0x1bc03887650402 0x36434e879f01ba 0x5b41cf89c10d46 0x239c33589bd02ee)) (q (w 0x1abc38d87010046 0x9d40128695004e 0x541f383030fca 0x1fc43ff858d07be) (w 0x1c2d580830676 0x2405184fb0022 0x400280130c82 0x4600481c2800f))) (q (q (w 0x1a43f780910029 0x20c002800702e2 0x40c3ff83df0b1a 0x4009800907ca) (w 0x241c18010802b 0x1abc58786bc8023 0x7c46787bb080e 0x941ef86410f7e)) (q (w 0xa419240278002 0xa600087150f12 0x1b5439a8019002d 0x114394879d0052) (w 0x401283df0d5a 0x37c36e8718802f 0x184c00b80af06b6 0x9fc013860d0c1e))))) (q (q (q (q (w 0x1ffc22c8641074e 0x20c34a80250b1a 0x443f8833d04e2 0x241f281030b8e) (w 0x5c400a87e50026 0x5e0008005000e 0xe74011873f0071 0x17c1f380250b1a)) (q (w 0x443f8833d0d2a 0x1ffc00a87e50b8e 0x5c400483e50206 0x40028013000e) (w 0x6c1718028804f 0x101c306860f0c26 0x19ac1fa83f712de 0x1bec39c87b30032))) (q (q (w 0x5c38f87230db2 0x1fc419e8695004e 0x1f942e380250022 0x1ffc2c683df002a) (w 0x241f280830206 0x5c400984590c82 0x460008005000e 0x173c005c00b0d3d)) (q (w 0x740e581cd06c2 0xc8435780df01b6 0x1ebc3dd80b1146e 0x16343df83df0fde) (w 0x5600081710ffe 0x36c05a80210015 0x1abc38985cf01be 0x12140e581cd0ed2)))) (q (q (q (w 0xf7c3f780b1146e 0x184430987ff0b1a 0xf940818069002a 0x5c400986410012) (w 0x2e0008005000e 0x1c0400c85cf010d 0x197420387bb0d5e 0x163c320801f119e)) (q (w 0x5600083df004a 0x1d5200bc5750001 0xbcc35e83890716 0x53c05381bd038a) (w 0x1f04242814d080e 0x1da43c883f507ee 0x5c1f380230e7e 0xf7c00a860f0c22))) (q (q (w 0xf9408180250ffe 0x2c3f2858f04ea 0x116432080090d2a 0xd040b889b90026) (w 0x400280070022 0x7e403187d50972 0xc6c06240078006 0x2843f2800713de)) (q (w 0x224074400b800e 0x14182801307ca 0x400380090016 0x8344fe814c800b) (w 0x1e43f787f1038e 0x430780a11066 0x340164011800e 0x1c041af81471386))))))) (q (q (w 0x182c0a687910e26 0x163c320800f038e 0x9d425086130c1e 0x1ffc00880e30002) (w 0x6241f280090206 0x28400980050fea 0xc00080070016 0xc6)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h62 h64 h66 h82 h90 h100 h113 h116 h122 h126
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u36 := (R (R (R Z4112 u62 62) u100 100) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4146,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1901 101),(R (R Z2906 u116 116) u128 128)⟩,⟨Z440,Z1201,Z2191,(R Z3258 u128 128)⟩,⟨Z609,(R u60 Z1404 60),(R Z2379 u126 126),Z3515⟩,⟨Z788,Z1591,(R Z2646 u113 113),Z3778⟩⟩,⟨⟨(R u36 Z159 36),(R Z1073 u69 69),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨(R u90 Z482 90),Z1231,(R u60 (R u36 Z2231 36) 60),Z3327⟩,⟨Z671,Z1447,Z2420,Z3615⟩,⟨(R u1 Z814 1),(R u64 Z1619 64),(R u60 (R u36 Z2667 36) 60),Z3827⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1124 u82 82),(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z526,(R u90 Z1315 90),Z2262,Z3385⟩,⟨Z704,Z1514,(R Z2482 u128 128),Z3663⟩,⟨Z921,(R Z1658 u128 128),Z2766,Z3875⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1169 71),Z2139,(R u57 Z3118 57)⟩,⟨Z572,Z1366,(R u101 Z2322 101),Z3452⟩,⟨(R u71 Z748 71),Z1559,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3716⟩,⟨Z961,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2836,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1028,(R u37 Z1908 37),(R (R Z2911 u116 116) u128 128)⟩,⟨Z451,Z1213,Z2217,(R Z3262 u128 128)⟩,⟨Z635,(R u60 Z1414 60),Z2389,Z3572⟩,⟨Z795,Z1597,(R u60 Z2652 60),Z3784⟩⟩,⟨⟨Z184,Z1082,(R u36 Z2023 36),(R u121 Z2935 121)⟩,⟨Z496,(R u57 Z1251 57),(R u60 Z2235 60),Z3335⟩,⟨Z677,Z1471,(R Z2432 u103 103),Z3635⟩,⟨(R u65 Z851 65),Z1633,(R u37 Z2712 37),Z3835⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1132 7),(R Z2086 u33 33),(R u57 Z3012 57)⟩,⟨Z538,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2276,Z3397⟩,⟨(R u7 Z714 7),(R u90 Z1531 90),(R Z2487 u128 128),Z3674⟩,⟨Z930,(R u36 Z1726 36),Z2786,Z3883⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1175 71),Z2150,(R u121 Z3143 121)⟩,⟨Z578,Z1388,Z2333,Z3477⟩,⟨Z758,Z1566,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3724⟩,⟨(R Z969 u67 67),(R u36 Z1822 36),Z2843,Z4035⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1054,Z1931,(R u57 Z2917 57)⟩,⟨Z467,Z1221,Z2221,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R Z649 u69 69),Z1425,(R Z2404 u39 39),Z3578⟩,⟨Z799,Z1602,(R u36 Z2657 36),Z3792⟩⟩,⟨⟨Z261,Z1095,(R Z2035 u39 39),(R u121 Z2941 121)⟩,⟨Z503,(R u121 (R u90 Z1268 90) 121),(R u60 Z2239 60),Z3351⟩,⟨Z685,Z1495,Z2462,Z3645⟩,⟨Z871,Z1643,(R u101 Z2729 101),Z3859⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1146 7),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨(R Z545 u67 67),Z1353,(R u37 Z2294 37),Z3425⟩,⟨(R u7 Z725 7),(R u90 Z1538 90),(R u57 Z2499 57),Z3691⟩,⟨Z945,Z1732,Z2798,Z3951⟩⟩,⟨⟨(R u1 Z392 1),Z1187,Z2161,Z3211⟩,⟨Z593,Z1392,Z2344,Z3501⟩,⟨Z770,Z1582,Z2616,Z3753⟩,⟨Z992,(R u36 Z1839 36),Z2859,(R (R Z4063 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z155,Z1064,(R u101 Z1936 101),(R u57 Z2922 57)⟩,⟨Z473,Z1225,(R u60 Z2226 60),Z3317⟩,⟨Z657,(R u90 Z1432 90),Z2412,Z3595⟩,⟨Z803,(R u64 Z1613 64),(R u60 Z2662 60),Z3821⟩⟩,⟨⟨Z287,Z1101,(R (R Z2059 u100 100) u103 103),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z520,(R u121 Z1276 121),(R u60 (R u36 Z2243 36) 60),Z3359⟩,⟨Z700,Z1500,Z2468,Z3654⟩,⟨Z883,(R Z1654 u128 128),(R u101 Z2746 101),Z3863⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1161 71),Z2117,(R u121 Z3040 121)⟩,⟨Z551,Z1362,(R u101 Z2310 101),Z3434⟩,⟨(R u71 Z740 71),Z1554,Z2563,Z3708⟩,⟨Z952,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2824,Z3963⟩⟩,⟨⟨(R u65 Z418 65),Z1195,(R Z2168 u122 122),Z3252⟩,⟨Z597,Z1400,Z2366,Z3509⟩,⟨Z776,Z1586,(R (R Z2641 u113 113) u116 116),Z3762⟩,⟨Z1002,(R u36 Z1844 36),Z2888,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4151 u62 62) u126 126),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z1021 u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2907 u116 116) u128 128)⟩,⟨Z441,Z1206,Z2193,(R Z3259 u128 128)⟩,⟨Z626,Z1411,(R Z2380 u126 126),Z3534⟩,⟨Z790,Z1592,(R u60 Z2649 60),Z3780⟩⟩,⟨⟨(R u36 Z160 36),(R Z1075 u69 69),Z1957,(R u57 Z2927 57)⟩,⟨(R u90 Z485 90),Z1235,(R u36 Z2232 36),Z3328⟩,⟨Z673,Z1468,Z2427,Z3616⟩,⟨(R u1 Z823 1),(R u64 Z1622 64),Z2700,Z3829⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1127 u82 82),(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z529,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R Z2270 u100 100) u124 124),Z3386⟩,⟨Z705,(R u90 Z1527 90),(R Z2484 u128 128),Z3665⟩,⟨Z922,Z1712,Z2772,Z3880⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1171 71),Z2140,(R u57 Z3123 57)⟩,⟨Z573,Z1367,Z2325,Z3458⟩,⟨(R u71 Z749 71),Z1560,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3718⟩,⟨(R Z964 u67 67),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2837,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4160 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u37 Z1910 37),(R u57 Z2914 57)⟩,⟨Z453,Z1215,Z2218,Z3263⟩,⟨Z638,(R u90 Z1421 90),Z2394,Z3574⟩,⟨Z796,Z1598,(R u36 Z2653 36),Z3786⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1083,(R u36 Z2028 36),(R u121 Z2937 121)⟩,⟨Z497,(R u57 Z1253 57),Z2236,Z3337⟩,⟨Z678,Z1472,(R Z2434 u103 103),Z3639⟩,⟨(R (R Z859 u82 82) u113 113),Z1634,(R u37 Z2714 37),Z3840⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1135 7),(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨(R Z540 u67 67),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R u37 Z2278 37),Z3401⟩,⟨(R u7 Z716 7),(R u90 Z1532 90),(R u57 Z2490 57),Z3675⟩,⟨Z932,(R u36 Z1727 36),Z2791,Z3940⟩⟩,⟨⟨(R u71 Z370 71),Z1182,Z2152,(R u121 Z3144 121)⟩,⟨Z581,Z1389,Z2336,Z3486⟩,⟨Z759,Z1568,Z2594,Z3733⟩,⟨Z970,(R u36 Z1827 36),Z2850,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1056,(R u101 Z1933 101),(R u57 Z2918 57)⟩,⟨(R u90 Z469 90),Z1222,Z2222,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R Z651 u69 69),Z1426,(R Z2406 u39 39),Z3579⟩,⟨Z800,Z1604,(R u60 Z2658 60),Z3801⟩⟩,⟨⟨Z264,Z1097,Z2051,(R u121 Z2944 121)⟩,⟨Z509,(R u121 (R u90 Z1270 90) 121),(R u60 (R u36 Z2240 36) 60),Z3352⟩,⟨Z688,Z1496,Z2463,Z3651⟩,⟨Z876,Z1644,(R u101 Z2734 101),Z3860⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1148 7),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨Z546,Z1355,Z2299,Z3427⟩,⟨(R u71 Z733 71),(R u90 Z1543 90),(R u57 Z2503 57),Z3696⟩,⟨Z947,(R Z1737 u33 33),(R Z2803 u126 126),Z3952⟩⟩,⟨⟨(R u1 Z398 1),Z1189,(R Z2164 u122 122),(R u64 Z3219 64)⟩,⟨Z594,Z1393,Z2347,Z3505⟩,⟨Z771,Z1583,Z2618,Z3754⟩,⟨Z994,(R u36 Z1840 36),Z2862,Z4071⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1067,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨(R u90 Z476 90),Z1226,Z2227,Z3319⟩,⟨Z663,(R u90 Z1434 90),Z2414,Z3596⟩,⟨Z804,Z1614,(R u36 Z2663 36),Z3823⟩⟩,⟨⟨Z288,Z1102,(R (R Z2060 u100 100) u103 103),(R u57 Z2954 57)⟩,⟨Z522,(R u121 Z1277 121),Z2250,Z3375⟩,⟨Z701,Z1502,Z2470,Z3656⟩,⟨(R Z889 u26 26),(R Z1655 u128 128),(R Z2748 u113 113),Z3864⟩⟩,⟨⟨Z360,(R u71 Z1163 71),Z2126,(R u121 Z3041 121)⟩,⟨Z569,Z1363,(R u101 Z2311 101),Z3436⟩,⟨(R u71 Z742 71),Z1555,Z2564,Z3712⟩,⟨Z954,(R (R Z1763 u66 66) u97 97),(R Z2830 u39 39),(R (R Z3978 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z424 65),Z1196,(R Z2169 u122 122),Z3253⟩,⟨Z598,(R u60 Z1401 60),Z2368,Z3510⟩,⟨Z782,Z1588,(R (R Z2642 u113 113) u116 116),Z3763⟩,⟨Z1004,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2889,(R (R Z4138 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1022 u82 82) u116 116),Z1905,(R Z2909 u128 128)⟩,⟨Z444,Z1210,Z2194,(R Z3260 u128 128)⟩,⟨Z628,(R u60 Z1412 60),Z2382,Z3543⟩,⟨Z791,Z1594,(R u36 Z2650 36),Z3782⟩⟩,⟨⟨(R u36 Z161 36),Z1076,Z2011,(R u57 Z2928 57)⟩,⟨(R Z488 u66 66),(R u57 Z1248 57),(R u60 Z2233 60),Z3330⟩,⟨Z675,Z1469,(R Z2429 u103 103),Z3619⟩,⟨Z833,(R u64 Z1624 64),(R u37 Z2703 37),Z3830⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1128 u82 82),(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z531,(R (R u90 Z1337 90) u122 122),(R (R Z2273 u100 100) u124 124),Z3388⟩,⟨(R u7 Z710 7),Z1528,(R Z2485 u128 128),Z3670⟩,⟨Z924,(R u36 Z1723 36),Z2780,Z3881⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1172 71),Z2141,(R u57 Z3124 57)⟩,⟨Z574,Z1372,Z2329,Z3469⟩,⟨(R u71 Z751 71),Z1564,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3721⟩,⟨(R Z966 u67 67),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2839,(R (R Z3997 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4163 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u37 Z1911 37),(R u57 Z2915 57)⟩,⟨Z455,Z1217,Z2219,(R u64 (R u60 Z3269 60) 64)⟩,⟨(R Z646 u69 69),(R u90 Z1422 90),Z2395,Z3575⟩,⟨Z797,Z1600,(R u60 (R u36 Z2655 36) 60),Z3789⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1089,(R u36 Z2029 36),(R u121 Z2938 121)⟩,⟨Z499,(R u57 Z1254 57),(R u60 (R u36 Z2237 36) 60),Z3338⟩,⟨Z679,Z1487,Z2435,Z3641⟩,⟨Z865,Z1635,(R u37 Z2716 37),Z3854⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1137 7),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨(R Z541 u67 67),Z1341,(R u37 Z2287 37),Z3410⟩,⟨(R u7 Z722 7),Z1534,(R u57 Z2493 57),Z3689⟩,⟨Z935,(R u36 Z1728 36),Z2792,Z3943⟩⟩,⟨⟨Z386,Z1183,Z2156,(R u121 Z3149 121)⟩,⟨Z583,Z1390,Z2340,Z3488⟩,⟨Z764,Z1580,Z2604,Z3737⟩,⟨Z981,(R u36 Z1828 36),(R Z2855 u103 103),Z4044⟩⟩⟩,⟨⟨⟨Z61,Z1058,(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨Z470,Z1223,Z2223,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z652,Z1428,Z2409,Z3589⟩,⟨Z801,Z1605,(R u36 Z2659 36),Z3818⟩⟩,⟨⟨Z267,Z1098,Z2053,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨Z512,(R u121 (R u90 Z1271 90) 121),(R u36 Z2241 36),Z3353⟩,⟨Z697,Z1497,Z2465,Z3652⟩,⟨Z877,Z1646,(R u101 Z2736 101),Z3861⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1149 7),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨Z547,Z1358,(R u101 Z2304 101),Z3432⟩,⟨(R u71 Z736 71),(R Z1550 u126 126),Z2541,Z3706⟩,⟨Z948,Z1755,(R Z2804 u126 126),(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨Z410,Z1193,(R Z2166 u122 122),Z3237⟩,⟨Z595,Z1394,Z2356,Z3506⟩,⟨Z773,Z1584,Z2619,Z3756⟩,⟨Z995,(R u36 Z1842 36),(R u64 Z2867 64),(R (R Z4077 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z1070 u69 69),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨(R u90 Z478 90),Z1227,(R u36 Z2228 36),Z3321⟩,⟨Z665,Z1437,Z2415,Z3613⟩,⟨Z805,(R u64 Z1615 64),(R u60 (R u36 Z2664 36) 60),Z3824⟩⟩,⟨⟨Z293,Z1104,Z2064,Z2999⟩,⟨Z523,(R u121 Z1279 121),Z2253,Z3382⟩,⟨Z702,Z1503,Z2472,Z3658⟩,⟨Z917,(R Z1656 u128 128),Z2753,Z3866⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1165 71),Z2135,(R u60 Z3076 60)⟩,⟨Z570,Z1364,(R u101 Z2317 101),Z3437⟩,⟨(R u71 Z745 71),Z1556,Z2565,Z3713⟩,⟨Z956,Z1765,Z2833,Z3984⟩⟩,⟨⟨(R u65 Z431 65),Z1197,Z2170,Z3255⟩,⟨Z602,Z1402,Z2370,Z3512⟩,⟨Z783,Z1589,(R (R Z2643 u113 113) u116 116),Z3775⟩,⟨(R Z1017 u82 82),(R u101 Z1891 101),Z2895,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z4156 u62 62) u126 126),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1025,(R u37 Z1906 37),(R (R Z2910 u116 116) u128 128)⟩,⟨Z447,Z1212,Z2195,(R Z3261 u128 128)⟩,⟨Z631,(R u60 Z1413 60),Z2383,Z3550⟩,⟨Z794,Z1595,Z2651,Z3783⟩⟩,⟨⟨(R Z162 u3 3),Z1077,(R u36 Z2022 36),(R u57 Z2929 57)⟩,⟨Z493,(R u57 Z1250 57),(R u36 Z2234 36),Z3331⟩,⟨Z676,Z1470,(R Z2430 u103 103),Z3620⟩,⟨(R u65 Z849 65),Z1627,(R u37 Z2710 37),Z3833⟩⟩,⟨⟨(R u71 Z320 71),Z1129,(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨Z535,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z2274 u100 100) u124 124),Z3390⟩,⟨(R u7 Z713 7),Z1529,(R Z2486 u128 128),Z3672⟩,⟨Z926,(R u36 Z1724 36),Z2783,Z3882⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1174 71),Z2143,(R u121 Z3142 121)⟩,⟨Z577,Z1384,Z2330,Z3472⟩,⟨Z754,Z1565,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3722⟩,⟨(R Z968 u67 67),(R u36 Z1821 36),Z2841,(R (R Z4015 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4167 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u37 Z1912 37),(R u57 Z2916 57)⟩,⟨Z458,Z1219,Z2220,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R Z647 u69 69),(R u90 Z1423 90),Z2401,Z3577⟩,⟨Z798,Z1601,(R u60 Z2656 60),Z3791⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1094,(R u36 Z2030 36),(R u121 Z2940 121)⟩,⟨Z500,(R u121 (R u90 Z1265 90) 121),(R u36 Z2238 36),Z3339⟩,⟨Z680,Z1494,Z2457,Z3644⟩,⟨Z868,Z1638,Z2722,Z3858⟩⟩,⟨⟨Z334,(R u7 Z1139 7),(R u121 Z2100 121),(R u57 Z3015 57)⟩,⟨(R Z544 u67 67),Z1349,(R u37 Z2290 37),Z3424⟩,⟨(R u7 Z723 7),(R u90 Z1537 90),(R u57 Z2497 57),Z3690⟩,⟨(R Z938 u3 3),Z1729,Z2795,Z3945⟩⟩,⟨⟨(R u1 Z389 1),Z1184,Z2158,(R u121 Z3150 121)⟩,⟨Z587,Z1391,Z2342,Z3500⟩,⟨Z769,Z1581,Z2615,Z3752⟩,⟨Z982,(R u36 Z1834 36),(R Z2858 u103 103),(R (R Z4048 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z1060,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨(R u90 Z472 90),Z1224,(R u36 Z2225 36),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z653,(R u90 Z1431 90),Z2411,Z3591⟩,⟨Z802,Z1606,(R u60 (R u36 Z2661 36) 60),Z3820⟩⟩,⟨⟨(R Z270 u5 5),Z1100,Z2057,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z519 u3 3),(R u121 Z1274 121),(R u60 Z2242 60),Z3357⟩,⟨Z699,Z1498,Z2466,Z3653⟩,⟨Z880,Z1649,(R u101 Z2742 101),Z3862⟩⟩,⟨⟨(R u7 Z342 7),Z1151,(R Z2112 u97 97),(R u121 Z3039 121)⟩,⟨Z548,Z1361,(R u101 Z2307 101),Z3433⟩,⟨(R u71 Z739 71),Z1553,Z2562,Z3707⟩,⟨Z950,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2806,Z3961⟩⟩,⟨⟨(R u65 Z415 65),Z1194,(R Z2167 u122 122),Z3251⟩,⟨Z596,Z1399,Z2359,Z3508⟩,⟨Z775,Z1585,Z2620,Z3757⟩,⟨Z996,(R u36 Z1843 36),Z2882,Z4134⟩⟩⟩,⟨⟨⟨Z158,(R Z1072 u69 69),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨Z479,Z1228,Z2230,Z3322⟩,⟨Z670,(R Z1445 u124 124),Z2418,Z3614⟩,⟨Z811,(R u64 Z1616 64),(R u60 Z2665 60),Z3825⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1123 u82 82),(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z525,(R u121 Z1280 121),Z2256,Z3384⟩,⟨Z703,Z1508,Z2476,Z3660⟩,⟨Z919,(R Z1657 u128 128),Z2760,Z3868⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z1167 71),Z2138,Z3105⟩,⟨Z571,Z1365,(R u101 Z2320 101),Z3439⟩,⟨(R u71 Z746 71),Z1558,Z2567,Z3715⟩,⟨Z958,(R u36 Z1773 36),Z2834,Z3991⟩⟩,⟨⟨Z436,Z1199,Z2183,Z3257⟩,⟨Z605,(R u60 Z1403 60),(R Z2376 u126 126),Z3514⟩,⟨Z787,Z1590,(R (R Z2644 u113 113) u116 116),Z3776⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1892 101),Z2901,(R (R Z4145 u62 62) u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
