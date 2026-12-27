import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (lf 286725) (lf 59926672416805) (lf 139103053766869) (lf 141304224555201)) (node (lf 10134659219) (lf 32988906012692) (lf 486445941139210276) (lf 3187075)) (node (lf 2214846487) (lf 1153027620231119008) (lf 139104127639781) (lf 109964048269376)) (node (lf 99517413499043) (lf 15101206673) (lf 974935) (lf 99517413499043))) (node (node (lf 11074117765) (lf 7449468967) (lf 69825498701911) (lf 3260687)) (node (lf 14295408787) (lf 9076653869361651925142) (lf 9076870068535266394310) (lf 98967321215016)) (node (lf 53330676293663) (lf 125908377247941) (lf 69826438291503) (lf 123159530176596)) (node (lf 8412526040113556504708) (lf 117112082825364) (lf 8523833451) (lf 8412526040113556504708))) (node (node (lf 110512261177481) (lf 35737416605713) (lf 6510338141) (lf 3178813)) (node (lf 47832446984211) (lf 833265998702641304) (lf 7047028777) (lf 117659287601196)) (node (lf 15101075617) (lf 114912455614661) (lf 16040927409) (lf 138553901154406)) (node (lf 100617059360931) (lf 712729) (lf 141304224768221) (lf 100617059360931))) (node (node (lf 2214731785) (lf 12953460881) (lf 6778806307) (lf 3260747)) (node (lf 88520954929289) (lf 140200686117047) (lf 15906726115) (lf 116560447045686)) (node (lf 55528088969251) (lf 7315628109) (lf 811059) (lf 55528088969251)) (node (lf 6789194545579406164104) (lf 14832853147) (lf 140204310257855) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 3984766962290204639244) (lf 139103322218709) (lf 3195139)) (node (lf 7748434236364146507923) (lf 101167217918100) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 6375596055) (lf 1613893) (lf 15906676941) (lf 125357211287616)) (node (lf 95119098552453) (lf 12470404365078758055954) (lf 8523800631) (lf 95119098552453))) (node (node (lf 13221798021) (lf 12819243183) (lf 12913153249393756520478) (lf 3326229)) (node (lf 14295441557) (lf 106115288719541) (lf 9076870068535266164902) (lf 109962437656616)) (node (lf 10625756950164884619280) (lf 954875284611965060) (lf 17114718443) (lf 139652204838996)) (node (lf 30239724216359) (lf 52232641470487) (lf 16980599003) (lf 30239724216359))) (node (node (lf 900812294115631236) (lf 11879702701) (lf 141302345490653) (lf 3309885)) (node (lf 100615985504407) (lf 68723839311917) (lf 15638257865) (lf 139649520484396)) (node (lf 123708011454609) (lf 936859236700815496) (lf 1153052362330144976) (lf 123708011454609)) (node (lf 1035923583082487970) (lf 696393) (lf 139105000063196) (lf 1035923583082487970))) (node (node (lf 9731940489) (lf 3557187603) (lf 15772459235) (lf 3162463)) (node (lf 828746454143238280) (lf 140200551833759) (lf 9224444023324234498218) (lf 126456051843126)) (node (lf 24741763391493) (lf 14832738501) (lf 2023635) (lf 24741763391493)) (node (lf 8560118009301034123400) (lf 14698569883) (lf 9445881521099733975230) (lf 8560118009301034123400)))) (node (node (node (lf 2483101701) (lf 1062946280693907596) (lf 16980386013) (lf 3285391)) (node (lf 29138736029701) (lf 1499191) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 14966595743) (lf 55531042021381) (lf 15906480301) (lf 116561655005256)) (node (lf 125905424130181) (lf 14698602707) (lf 17114783927) (lf 125905424130181))) (node (node (lf 40134926016521) (lf 12819226791) (lf 140202833862871) (lf 3326231)) (node (lf 12147925125) (lf 106115288719513) (lf 57731273498697) (lf 126455112319016)) (node (lf 106113677910169) (lf 56630687899719) (lf 17114718383) (lf 138552827412566)) (node (lf 10846928735012546469922) (lf 999917328870719638) (lf 2072701) (lf 10846928735012546469922))) (node (node (lf 385041) (lf 106114751766697) (lf 1013431976714698912) (lf 3227973)) (node (lf 118209782145171) (lf 35738356211759) (lf 15638241449) (lf 109963242962996)) (node (lf 11476967587) (lf 181426532859980) (lf 1153052362061512880) (lf 11476967587)) (node (lf 468400752277372964) (lf 794649) (lf 572024230805094494) (lf 468400752277372964))) (node (node (lf 11879587985) (lf 12148170915) (lf 15772442787) (lf 3342687)) (node (lf 14698111123) (lf 35738289143840) (lf 68726792478765) (lf 1638472)) (node (lf 55528088969221) (lf 123709085556937) (lf 2056371) (lf 55528088969221)) (node (lf 129204227498147) (lf 68725718605909) (lf 17249067261) (lf 129204227498147)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 16980353229) (lf 3227913)) (node (lf 10268876947) (lf 531454995955236886) (lf 4353927054535982596134) (lf 125354526933016)) (node (lf 14966579351) (lf 112713432342661) (lf 139104127393965) (lf 126457259802696)) (node (lf 125906229436549) (lf 46734814781461) (lf 2056315) (lf 125906229436549))) (node (node (lf 110511187370117) (lf 35737416622125) (lf 140202699579551) (lf 3227943)) (node (lf 1237015) (lf 101716973658265) (lf 57731273269289) (lf 100067101294636)) (node (lf 12953329817) (lf 15436677319) (lf 16040960209) (lf 138553498501216)) (node (lf 127004935774371) (lf 5839167561) (lf 68727664902236) (lf 127004935774371))) (node (node (lf 1433759) (lf 11879686289) (lf 1153045214430625952) (lf 3342663)) (node (lf 963870386419851410) (lf 69823350956063) (lf 7449976939) (lf 138550545711156)) (node (lf 8338730055520019054755) (lf 15705260236) (lf 974899) (lf 8338730055520019054755)) (node (lf 92919941079177) (lf 6241869907) (lf 572022031244836926) (lf 92919941079177))) (node (node (lf 1204243) (lf 819754100241744018) (lf 59930162274341) (lf 3260783)) (node (lf 120957017735316) (lf 141300197744825) (lf 13429720636300764741676) (lf 1867876)) (node (lf 55528894275589) (lf 14027432081) (lf 1126035161941164210) (lf 55528894275589)) (node (lf 128654538801323) (lf 12839366271999406669900) (lf 17249067201) (lf 128654538801323))))) (node (node (node (node (lf 141839281831940) (lf 59927477755949) (lf 14832853205) (lf 17248821441)) (node (lf 10403094675) (lf 29140413874196) (lf 130307766132901) (lf 3219847)) (node (lf 4228128799) (lf 1153027620231053472) (lf 130307900350637) (lf 116561118134336)) (node (lf 125905692565667) (lf 1008921229187940496) (lf 974903) (lf 125905692565667))) (node (node (lf 13221601413) (lf 7449600047) (lf 69825498701855) (lf 3293455)) (node (lf 117110136283283) (lf 9076626847213796245654) (lf 9076870068535266394278) (lf 100066832859176)) (node (lf 35736342700049) (lf 117111747289221) (lf 1648378493627318318) (lf 125358553464916)) (node (lf 1368103) (lf 990909030104334484) (lf 8523833435) (lf 1368103))) (node (node (lf 110512261243017) (lf 35737416572945) (lf 53332690051105) (lf 3195197)) (node (lf 10256777031044749778962) (lf 864792845495894168) (lf 15638257893) (lf 125355869110316)) (node (lf 106113677861009) (lf 110514274869385) (lf 15906709681) (lf 139653412798566)) (node (lf 127005875298467) (lf 6510256201) (lf 1153060609606910172) (lf 127005875298467))) (node (node (lf 3288473609) (lf 1466419) (lf 7181492323) (lf 3342667)) (node (lf 6789122479188201341064) (lf 140200686117039) (lf 16846266603) (lf 117659958689846)) (node (lf 29140078338083) (lf 14027432133) (lf 549504032302579762) (lf 29140078338083)) (node (lf 8560118009301034123428) (lf 14967070931) (lf 140203773386943) (lf 8560118009301034123428)))) (node (node (node (lf 10872832132) (lf 792728653582860428) (lf 15101305045) (lf 3227907)) (node (lf 1220629) (lf 828761849185206420) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 6375858207) (lf 55531042054213) (lf 15906676909) (lf 126456722931776)) (node (lf 125905692598437) (lf 14430150867) (lf 7986798647) (lf 125905692598437))) (node (node (lf 1122313) (lf 11745452199) (lf 123710025195735) (lf 3211543)) (node (lf 99516071190661) (lf 101717107974313) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 10805829785) (lf 1026932878649892996) (lf 16040943791) (lf 123159664394326)) (node (lf 56628003282983) (lf 52232641372183) (lf 17114816747) (lf 56628003282983))) (node (node (lf 11611021453) (lf 106114751783081) (lf 123710025212065) (lf 3277119)) (node (lf 118208171548823) (lf 68723570810925) (lf 15638257833) (lf 100067638165556)) (node (lf 2617548835) (lf 1044945627757707400) (lf 1153052362330144944) (lf 2617548835)) (node (lf 1035927981531652258) (lf 5704851481) (lf 140754468831452) (lf 1035927981531652258))) (node (node (lf 10805715081) (lf 3691405347) (lf 15369789603) (lf 3211615)) (node (lf 828750302635278472) (lf 1581121) (lf 1941613) (lf 138550679928886)) (node (lf 55528357437477) (lf 15906480325) (lf 2023603) (lf 55528357437477)) (node (lf 8560118009301034107016) (lf 16846119067) (lf 9445881521099197104318) (lf 8560118009301034107016)))) (node (node (node (lf 2483200005) (lf 1062944631225090188) (lf 139103053717709) (lf 3293443)) (node (lf 46732801155093) (lf 279253416822489110) (lf 1892455) (lf 116558433779736)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 139104127590605) (lf 117661166649416)) (node (lf 99517413499013) (lf 14430134419) (lf 16577781975) (lf 99517413499013))) (node (node (lf 40134926082057) (lf 16040452263) (lf 123710025162911) (lf 3178785)) (node (lf 14295408773) (lf 101717107875993) (lf 57731273498665) (lf 138549740404776)) (node (lf 123705863954585) (lf 179226167279687) (lf 140203773485287) (lf 139652339056726)) (node (lf 10847144907794660253730) (lf 1108007568553951382) (lf 68727732019293) (lf 10847144907794660253730))) (node (node (lf 148437157003280) (lf 11879686313) (lf 1153045214564941984) (lf 3342661)) (node (lf 118209782210711) (lf 35738356211743) (lf 128108474212521) (lf 116560312827956)) (node (lf 12013838499) (lf 1794253) (lf 1153051262549885104) (lf 12013838499)) (node (lf 468396903785332744) (lf 598041) (lf 572024230805094462) (lf 468396903785332744))) (node (node (lf 14027071633) (lf 12148170899) (lf 1876069) (lf 3178861)) (node (lf 119857371898002) (lf 35738289045536) (lf 68726792429645) (lf 1736788)) (node (lf 29140078338053) (lf 14027432137) (lf 1859795) (lf 29140078338053)) (node (lf 129204361715875) (lf 68725987057749) (lf 141304359002337) (lf 129204361715875)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 9298167940976811344076) (lf 3162383)) (node (lf 99516071190675) (lf 531458844581478422) (lf 4353900032388126785574) (lf 138548666662936)) (node (lf 14966841503) (lf 125908377215173) (lf 1957999) (lf 138551887888456)) (node (lf 6641602578041397330052) (lf 51132995510293) (lf 8523849851) (lf 6641602578041397330052))) (node (node (lf 110512261111941) (lf 35737416622121) (lf 1144037465621479582) (lf 3326251)) (node (lf 30238247673875) (lf 106115288604825) (lf 7047258185) (lf 1409068)) (node (lf 15100813465) (lf 15436792007) (lf 16040960177) (lf 139653010145376)) (node (lf 100617059377319) (lf 712789) (lf 68727664902204) (lf 100617059377319))) (node (node (lf 11678236816) (lf 106114751733905) (lf 1859683) (lf 3162443)) (node (lf 1253401) (lf 11732696719070564040734) (lf 7315742763) (lf 1490998)) (node (lf 1351717) (lf 1679437) (lf 1007715) (lf 1351717)) (node (lf 128104447402149) (lf 14967087323) (lf 141304358985951) (lf 128104447402149))) (node (node (lf 1543675923) (lf 1482805) (lf 486445941139456068) (lf 3285391)) (node (lf 120957017735308) (lf 141300197744817) (lf 15906726117) (lf 1884262)) (node (lf 95119098552483) (lf 15101206729) (lf 2023543) (lf 95119098552483)) (node (lf 128654538793122) (lf 123709890978005) (lf 141304358772929) (lf 128654538793122))))) (node (node (node (node (lf 1204357) (lf 59927477723173) (lf 16980353243) (lf 1157564759124213952)) (node (lf 10403111059) (lf 32988905898004) (lf 128108474179749) (lf 92369177608216)) (node (lf 6375612447) (lf 9445602264933327044768) (lf 139104127639725) (lf 117660629778496)) (node (lf 125906229436579) (lf 1728595) (lf 8523800679) (lf 125906229436579))) (node (node (lf 11074183301) (lf 11879702699) (lf 69825364451415) (lf 3326223)) (node (lf 10268876933) (lf 9076653869361651826838) (lf 8781695141208057757862) (lf 1376296)) (node (lf 53330676293657) (lf 125907840311429) (lf 1648386740300103726) (lf 126458065109076)) (node (lf 30239321546787) (lf 120960574849172) (lf 17114833147) (lf 30239321546787))) (node (node (lf 756688309946753156) (lf 11215841098488869093392) (lf 436900847076114464) (lf 3244349)) (node (lf 100615582834835) (lf 35738221977645) (lf 128108608659657) (lf 126455380754476)) (node (lf 123705863905425) (lf 114912455598217) (lf 17248886961) (lf 139654889193596)) (node (lf 127005875364007) (lf 794709) (lf 140754468946156) (lf 127005875364007))) (node (node (lf 5435957257) (lf 3691421747) (lf 6913024035) (lf 3227987)) (node (lf 720660063086346376) (lf 140200686117023) (lf 15906726059) (lf 123157516910646)) (node (lf 55528894275619) (lf 14832771277) (lf 2056439) (lf 55528894275619)) (node (lf 8560081976655523119240) (lf 16846151899) (lf 9445881521099734106334) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 1062946280693907620) (lf 139103322218701) (lf 3252619)) (node (lf 29138736029715) (lf 99517749035156) (lf 1044961022799544484) (lf 1245208)) (node (lf 10805829783) (lf 55530236715013) (lf 16980484301) (lf 138551351017536)) (node (lf 99517145063557) (lf 14698586323) (lf 17114783975) (lf 99517145063557))) (node (node (lf 22541666164741) (lf 12819226795) (lf 140202833862875) (lf 3227927)) (node (lf 117108257235077) (lf 101717107974297) (lf 1908841) (lf 117659019165736)) (node (lf 12953329823) (lf 1026937276964839556) (lf 17114718439) (lf 125358687682646)) (node (lf 56628540153895) (lf 122609976533143) (lf 17114816731) (lf 56628540153895))) (node (node (lf 11610988677) (lf 11879702697) (lf 141302345474257) (lf 3350935)) (node (lf 118209782161559) (lf 1423205656064065580) (lf 128108608430249) (lf 1474612)) (node (lf 3615787041520735256611) (lf 1044949476249747592) (lf 1071986469257216176) (lf 3615787041520735256611)) (node (lf 1384489) (lf 696345) (lf 2089087) (lf 1384489))) (node (node (lf 11879456905) (lf 3691405331) (lf 15772475619) (lf 3277151)) (node (lf 828750302635262088) (lf 35738356260913) (lf 68726792478821) (lf 139650191573046)) (node (lf 29139809902597) (lf 13758931085) (lf 2056419) (lf 29139809902597)) (node (lf 1342130966160039970) (lf 1810525) (lf 9445881518900173848766) (lf 1342130966160039970)))) (node (node (node (lf 4630683653) (lf 1062946280693858444) (lf 14832804045) (lf 3326211)) (node (lf 46732801122309) (lf 531458844581576742) (lf 61029808365607) (lf 117657945423896)) (node (lf 14966579355) (lf 117111747322053) (lf 139104127590573) (lf 123158724870216)) (node (lf 125906229502117) (lf 1744981) (lf 16577781943) (lf 125906229502117))) (node (node (lf 9740205143287027277828) (lf 16040583343) (lf 140202833862815) (lf 3277089)) (node (lf 14295670933) (lf 106115288703145) (lf 7047274569) (lf 139649252048936)) (node (lf 123708011454623) (lf 127008023060679) (lf 131407411994799) (lf 125359358771296)) (node (lf 96218610196643) (lf 1108003719927611542) (lf 68727732019261) (lf 96218610196643))) (node (node (lf 1302673) (lf 106114751766673) (lf 9445746397716005126304) (lf 3211591)) (node (lf 819742003801809042) (lf 69823350956087) (lf 15638012073) (lf 117659824472116)) (node (lf 11476983971) (lf 1925325) (lf 1007735) (lf 11476983971)) (node (lf 468400752277372936) (lf 1794139) (lf 572024230804963390) (lf 468400752277372936))) (node (node (lf 14027202705) (lf 12282388643) (lf 59930162520101) (lf 3211631)) (node (lf 87971266199692) (lf 35738154827808) (lf 68726792429613) (lf 1753174)) (node (lf 55528894341157) (lf 15101206733) (lf 1859763) (lf 55528894341157)) (node (lf 95669055742114) (lf 68725987057741) (lf 141304359002305) (lf 95669055742114)))) (node (node (node (lf 11074084997) (lf 7449468971) (lf 1826911) (lf 3211535)) (node (lf 117108257235091) (lf 7010591510958326464662) (lf 4353927054535982366758) (lf 139648178307096)) (node (lf 1318945) (lf 117111478853765) (lf 69826438324327) (lf 139651399532616)) (node (lf 8412490009117514285188) (lf 120960574963908) (lf 8389615723) (lf 8412490009117514285188))) (node (node (lf 92919001391241) (lf 35737416605737) (lf 1144036915530088606) (lf 3178801)) (node (lf 30238650343447) (lf 864792845495992488) (lf 7047258153) (lf 105564659515436)) (node (lf 12953329809) (lf 1646665) (lf 17248936169) (lf 138553766936676)) (node (lf 127005338443943) (lf 794711) (lf 68727664771132) (lf 127005338443943))) (node (node (lf 1187857) (lf 12953460905) (lf 6913040483) (lf 3195211)) (node (lf 2214797335) (lf 106115691372719) (lf 7449960547) (lf 105565330604086)) (node (lf 24741763391523) (lf 6241755205) (lf 1007667) (lf 24741763391523)) (node (lf 97318121808009) (lf 14832853203) (lf 140204578824415) (lf 97318121808009))) (node (node (lf 5570207763) (lf 33538661720085) (lf 486445941139456036) (lf 3309935)) (node (lf 120956615032972) (lf 869299194036617376) (lf 16980484331) (lf 2064508)) (node (lf 99517145063587) (lf 123709085524113) (lf 1040503) (lf 99517145063587)) (node (lf 1417261) (lf 139103322218715) (lf 17249050849) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 2213825486369090469900) (lf 123709890928845) (lf 3162371)) (node (lf 12013723795) (lf 101167217918116) (lf 130307497435301) (lf 94568200896536)) (node (lf 4228112407) (lf 1153027619828400288) (lf 16980484325) (lf 123158187999296)) (node (lf 99517413531813) (lf 5839167571) (lf 8523800663) (lf 99517413531813))) (node (node (lf 13221666949) (lf 11879702695) (lf 69825364418591) (lf 3178773)) (node (lf 12147957909) (lf 9076653868811560468630) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 53330676293649) (lf 125908377182341) (lf 16040943847) (lf 138552693194836)) (node (lf 56627600613411) (lf 1761367) (lf 16980599019) (lf 56627600613411))) (node (node (lf 900803498022609028) (lf 106114751783085) (lf 123710025212113) (lf 3277117)) (node (lf 118207768879251) (lf 68723839311925) (lf 128108608659625) (lf 138550008840236)) (node (lf 123708011454617) (lf 1044949476249747652) (lf 15638077617) (lf 123708011454617)) (node (lf 819750800968704162) (lf 6510256153) (lf 140754468946140) (lf 819750800968704162))) (node (node (lf 3288604689) (lf 3557187619) (lf 15504023779) (lf 3277149)) (node (lf 828750302635278484) (lf 140200551833775) (lf 16040943787) (lf 125356540198966)) (node (lf 29140078370853) (lf 15906513101) (lf 2023651) (lf 29140078370853)) (node (lf 8560118005452542083208) (lf 14967070875) (lf 9445881521099734106302) (lf 8560118005452542083208)))) (node (node (node (lf 1409359877) (lf 8707655931444491223180) (lf 15101305037) (lf 3260675)) (node (lf 46732801122323) (lf 101167217803412) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 12819112095) (lf 55531042086981) (lf 16980484269) (lf 139650862661696)) (node (lf 125906229469349) (lf 14295916691) (lf 17114783959) (lf 125906229469349))) (node (node (lf 22541666230281) (lf 16040452267) (lf 123710025195679) (lf 3277079)) (node (lf 117110136316053) (lf 106115288719529) (lf 7047274597) (lf 125355600674856)) (node (lf 15100813471) (lf 1630279) (lf 16040911023) (lf 126458199326806)) (node (lf 56628540203047) (lf 1108007568553951430) (lf 1144052860663447770) (lf 56628540203047))) (node (node (lf 13758734477) (lf 12953460911) (lf 1153045214564942032) (lf 3178821)) (node (lf 100615985488019) (lf 1564735) (lf 15638241481) (lf 105565196386356)) (node (lf 11208532131) (lf 1044949476249731208) (lf 1153052362329948336) (lf 11208532131)) (node (lf 26940786663461) (lf 794697) (lf 69827243663455) (lf 26940786663461))) (node (node (lf 14026940553) (lf 12282405043) (lf 15504007331) (lf 3318163)) (node (lf 10671579283) (lf 35738289143856) (lf 59930565189677) (lf 1572928)) (node (lf 55528894308389) (lf 15906611405) (lf 2056403) (lf 55528894308389)) (node (lf 96218878664867) (lf 68725987057755) (lf 9408965512754617893054) (lf 96218878664867)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 16980353237) (lf 3350935)) (node (lf 10182981044251920580612) (lf 531458844581576726) (lf 4353927054535982596166) (lf 123155503644696)) (node (lf 12819095703) (lf 125907840344261) (lf 130307497500845) (lf 125357748158536)) (node (lf 125905692565637) (lf 5704933397) (lf 16577650871) (lf 125905692565637))) (node (node (lf 92919001325701) (lf 1450033) (lf 140202699612375) (lf 3211559)) (node (lf 117110136283269) (lf 106115288703129) (lf 7047274537) (lf 98967589650476)) (node (lf 10805780625) (lf 14362935495) (lf 140203773452463) (lf 126458870415456)) (node (lf 100616656707747) (lf 1108007568553853078) (lf 68726792364093) (lf 100616656707747))) (node (node (lf 1433745) (lf 12953460909) (lf 1153045214564843680) (lf 3227975)) (node (lf 963857191877664914) (lf 69823350956079) (lf 1925227) (lf 125356405981236)) (node (lf 12013854883) (lf 1925339) (lf 974947) (lf 12013854883)) (node (lf 468400752277356552) (lf 6376104027) (lf 572024230268092478) (lf 468400752277356552))) (node (node (lf 7674638256168252833928) (lf 12282388627) (lf 59930430971941) (lf 3244399)) (node (lf 990879889287708812) (lf 106115691389105) (lf 68726792233005) (lf 1835104)) (node (lf 55528357404677) (lf 123709085556881) (lf 1728691) (lf 55528357404677)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 17249067233) (lf 1053937981860438178)))) (node (node (node (lf 13221568645) (lf 4228243495) (lf 69825498701915) (lf 3244303)) (node (lf 12147925139) (lf 9076653869361651925158) (lf 131407277777063) (lf 94569274638376)) (node (lf 35736342749209) (lf 125907571875973) (lf 69826438324271) (lf 117661971955796)) (node (lf 8412526037914533249156) (lf 120960574963860) (lf 8389615707) (lf 8412526037914533249156))) (node (node (lf 110511187435657) (lf 26941055115281) (lf 1843297) (lf 3260721)) (node (lf 47832447000599) (lf 864792845495992472) (lf 57731139051561) (lf 109962706092076)) (node (lf 15100813457) (lf 40136939708425) (lf 16040927441) (lf 139653278580836)) (node (lf 127005875314855) (lf 712777) (lf 68726725247036) (lf 127005875314855))) (node (node (lf 2214731789) (lf 11879653521) (lf 7181475939) (lf 3244363)) (node (lf 2214797333) (lf 106115691372703) (lf 16040960235) (lf 109963377180726)) (node (lf 29139809902627) (lf 7315497029) (lf 811091) (lf 29139809902627)) (node (lf 101716168319113) (lf 16846135515) (lf 140204578693311) (lf 101716168319113))) (node (node (lf 5570224147) (lf 32988906012708) (lf 468429893160960036) (lf 3252619)) (node (lf 120957017686156) (lf 1153027620231119024) (lf 15906726061) (lf 2080894)) (node (lf 125905424130211) (lf 14027399313) (lf 974951) (lf 125905424130211)) (node (lf 33538393350181) (lf 15101305051) (lf 17249050817) (lf 33538393350181))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1e37183bd0dc9 0x1a523a4c31b0739 0xd623a5c3bd07a2 0xa523a6c4050832) (w 0x1d3e0d684990ac2 0x1d4626581bf03d1 0x5f43a9c18d0015 0x1d5e0a083028eab)) (q (w 0x1d662d585ad06b1 0x18f23adc187050d 0x14c122861b0d02 0xaec183475d80ce) (w 0xc30b86148ebf 0xe0412f85508ec3 0x1d9627585ba8ec7 0x197a3b3c4090b85))) (q (q (w 0xc1a8860b0cfe 0x10341ac4769861e 0x2e414b476b87fa 0x100420983588edb) (w 0x1dc613282808edf 0x182e001860d0c15 0x14c30486830c39 0x5ac23e460d8006)) (q (w 0x8523bac45d0ee7 0x11523bbc25f0096 0x49417847798702 0x8440a881fa8ef7) (w 0x5bc13f4151842a 0x1d3e2c5874e8efb 0x1dfe28581950915 0x16a3c0c1ad0529)))) (q (q (q (w 0xc0a3c1c1350292 0x4f402d478584ae 0x1e260aa81ca8f0f 0x1e2e165817504fd) (w 0x18923c6c16704fd 0x16e230bc0530c2e 0xfb42df462587da 0x12642b082988f1f)) (q (w 0x2d414647918b16 0x7440ad848a8f27 0x14ee11b85410a76 0x16a38cc4b70e31) (w 0xe3c1cf4795828a 0xe2c1d74797813a 0x1e6e1e087128f33 0x103c3cec3ff06b1))) (q (q (w 0x1e860d684988f3f 0xeca3d1c4170b91 0x9dc00547a58716 0x1ea6138800a8f4f) (w 0x28c14447ab84e6 0xe2c1da47ad84e6 0x1ec616a82ee8f5f 0x171a3d9c409073d)) (q (w 0x1a0c32e47b5882e 0x1ede02983510c3a 0x1a9a3dcc25d0aa1 0x1cd23ddc2b70572) (w 0x22239ac709028e 0x27400547bd871e 0x1f061bd84588f7f 0x3a23e1c5710b91))))) (q (q (q (q (w 0x26c14447c5813a 0x28c3de47c784e6 0x1f2e2c783b28f93 0x15cc23587bf0741) (w 0x1f3e1c6839e8f9b 0xa1a3e8c50f0b89 0x5f414347d384e2 0x7a40a781a08fab)) (q (w 0x92c02d41a183d6 0x92c0dd81e88faf 0x1f6e16e829c8fb3 0x8a43eec10f00b5) (w 0x1f862b582a48fbf 0x1f6e0dd87db05ba 0x179a3f1c2650505 0x11fa3f2c2e10b22))) (q (q (w 0xa8a3f3c45d095e 0x12323f4c1b704ea 0x13d42dd47eb8636 0x164c1da47ed8b36) (w 0x14b42f347ef866a 0x1fce2d285c28fe3 0x1fd61b583690b85 0x1fde0c3825303d5)) (q (w 0xa323fcc2d50ba5 0x119c24447fb8302 0x1ffe09d80ea8ffb 0x2006129818b03d5) (w 0x200e16282c70d8d 0x16a402c2c70d35 0x53c0f548078376 0xb9402d480983d2)))) (q (q (q (w 0xb1435d480b85c6 0x104409d87c0901b 0x20462d48358901f 0xdc422c48138b4e) (w 0xa1c04f875486e3 0x27c14448158512 0x20662b9839e902f 0x81c10484db03d9)) (q (w 0xb2427a85be83db 0x82621085d4840f 0xe7a26dc13b01c9 0x2a420b881b8716) (w 0x1e9e13a87a6903b 0x207e218858f0bd1 0xd42410c37b08a1 0x11ac24548238cba))) (q (q (w 0x205615a8814904b 0x62c413c50b0921 0x20ae18d84889053 0x16f2416c43300b5) (w 0x4ec383482f8aba 0x9342a848318272 0x15742ea48338a62 0x15542eb48358ab2)) (q (w 0x1a402345d78bb2 0x78c0f282b30032 0x4541f3843a8033 0x136426e847a80d3) (w 0x13f4286881089bb 0x20462e585c70bb3 0x11f241bc59b0b75 0xdfc02d483988ba)))))) (q (q (q (q (q (w 0x984127805a9077 0x1fc62d287f0907b 0x128441fc56d0bcd 0xe418e834a9083) (w 0x210e05683a08073 0x211627d84690911 0x16a423c24d00b5 0xe441d748498192)) (q (w 0x1282426c42b1097 0x1522427c52708da 0x141c2e1485189fa 0xb9421a85ec8b87) (w 0x14b42c68551107a 0x215606583b290a7 0x215e0c883270919 0x119c18d84c50919))) (q (q (w 0x216e1c683a290b3 0x21760cb81830015 0x25c30386810c4d 0x1c402d46278006) (w 0x79a430c11110bf 0x19ec32548638322 0xb6e02982db0c42 0x50c12d82bb0609)) (q (w 0xfbc27883508c97 0x21962de85bb06c2 0x216a433c2cb04fd 0xda4409485b8802) (w 0x74a434c8110b8a 0x742435c1ad0972 0x16ea436c4b3035a 0x78a437c47d0ab6)))) (q (q (q (w 0x162c3c04871898e 0x21ce06682a28f03 0x39c075801b0f4d 0x1e5243ac0cd0546) (w 0x7c19447958266 0x79c245848d06d6 0x3ca43bc8570322 0x17f439d48798226)) (q (w 0x21f6027821490f7 0x198243fc1a30935 0x199c308c3510c22 0x5a60b481d68cc3) (w 0x782333c321091d 0x17642e5488181c2 0xa0a2ecc5a70e9a 0x17fc40848838126))) (q (q (w 0x221e263848a910b 0x1d0a444c5a50dfd 0x21443c47438afe 0x222e22e847a90f3) (w 0x1bb232fc65f06a1 0x344151488d8b06 0x2246261848a911f 0x1222449c1950519)) (q (w 0xa7a44ac317099e 0x4540794897837e 0x11641b1839c822b 0x8f417a48998ade) (w 0x227622e84969137 0x16a30ec61d00a5 0x1cfa12ac255048e 0xc2c445489f82de))))) (q (q (q (q (w 0x22860b787e29117 0xd62451c26510cd 0xcd442684a108da 0x229e021834a914b) (w 0x22a614585770741 0x22ae1d085770519 0xa8c15082310fb9 0x22b620b839e8fbb)) (q (w 0x1542457c4eb0b7d 0x198c1a848b189be 0x22d6163870e9167 0x1f6a45bc2b5051d) (w 0x14b425047db855e 0x19fc30c48b98b1a 0x22ee02181e88c33 0x194245ec2170529))) (q (q (w 0x181c00146518cfe 0x16741a846078d02 0x166c2ea48bf8b3e 0x230e41782809183) (w 0x7da020c04103d1 0x97418241f789ce 0x22e623388b8918b 0xeca463c52d0bc9)) (q (w 0x166c2de48c98172 0x23362ac82809197 0xc1a431c03b10c5 0x20bc13f48cf84b6) (w 0x6f429b84a291a3 0x16fc27b88be91a7 0x1854326866310ca 0x25404781630006)))) (q (q (q (w 0xfb416588c311a2 0x11a424546158dee 0x2196268866389f6 0x228c3c5815b0e12) (w 0x103c1ff835904ca 0x1e7245fc6dd0c2a 0x202c2f5879d8a52 0xe041ba84470eb2)) (q (w 0x15942f548d18bee 0x5d434c45eb8bda 0x1e722f6c4d104fe 0x17b42a9855106de) (w 0x17dc165868b04ca 0x1d7a2f6c8d104ba 0x22fc12e85ed028e 0x17b630a83cd0bee))) (q (q (w 0x1f723cec0cb00b5 0x3ac1d981450aee 0x1c140218431019a 0x16441e483bb0e02) (w 0xba402d48bf8566 0xb8446248d185ce 0x22fe15988bf028e 0xc143ebc25b0fad)) (q (w 0xc0246ac44b086a 0x15c414f81bb0f06 0xb8415788d50bd2 0x16442fb88bf0d1e) (w 0x17b630a83cd0bda 0xc0245fc3cd0d19 0x17ec0a382b105c2 0x185630a88bf0dde))))))) (q (q (q (q (q (q (w 0x17aa46ac26504fd 0x20f446bc80b086a 0x202e40585ea91b3 0x1ac238cc7190d51) (w 0x12d638c84c1096a 0x202a38cc8a30db5 0x1b6a405c381088e 0x1e3435248db84ca)) (q (w 0x214a46ec8db0596 0x202e29685fb1016 0x1abe0ba81670d5d 0x1e02405c4c91015) (w 0x17b446e4853859e 0xb7402d45ed8c2a 0xd941a3461585be 0x1e741db436586d2))) (q (q (w 0xd64223837d0a6a 0x21341b2834d114a 0x1d0a29ac593066a 0xf6c1d747438afa) (w 0xd9420d83dd87ba 0x16a3cec593066a 0x146c2e948a5822e 0x137c1ac48dd859e)) (q (w 0x15442a988df86de 0xfc0e2882c91c3 0x14d41588875076e 0x4e43ce8335019a) (w 0x1a7439986ed0992 0x15f42c085830e86 0x1db407345358af6 0xa7c06488068ddb)))) (q (q (q (w 0xfb4465476d8542 0xfb446586fe8f3b 0xeca2f6c5ed0596 0xe6423f4807818e) (w 0x5bc14143998abe 0x20b619a83ae8abf 0x21d629484ff0a9d 0x1a7c361816f1071)) (q (w 0x12b426a84cf09d6 0x2362471c8e10a9e 0x1e7c29488e304c2 0x202c362837b07fe) (w 0x132429685509017 0x95c43a879e91b3 0x180c405860306f6 0x21d616783029017))) (q (q (w 0x158a471c5d5107a 0x5bc22e87e3072e 0x133c34f86c50d86 0x20f447084d50992) (w 0x4e422b83db0866 0xeec1e686c10d0e 0x1ae42cd857d04ca 0x202c1bd86030d92)) (q (w 0x154c27f879e872f 0x180c1bd825709aa 0xb3c46086fe8d8b 0x14d422b841d0606) (w 0x180c2d880db0272 0x153a29ac25706f6 0x180c18346c98a22 0x9ec160814104ae))))) (q (q (q (q (w 0x202c1cb86c50a6a 0x99414a4397872a 0x16042c186e28a6b 0xf141dd872a8d8b) (w 0x239613287809017 0xe5c473c3c50ded 0x23a60b786c2872f 0x23ae1e283cd0d2d)) (q (w 0x2102446c57d1119 0xeac24d48418a5a 0x188633d862091db 0x23be2c98335076d) (w 0xec61d88569076d 0xe5e2f683970ddd 0xede30d86810c65 0x1c520a6c1a50299))) (q (q (w 0x14a319c3c9078a 0x14b42a543b7876e 0x160c36d48f18bf2 0x119c261848891e7) (w 0x23de1e486f091eb 0xb041834397872e 0x55e0ab857891f3 0x185247dc5f90dfd)) (q (w 0xac417e80eb007e 0x23ac31980cd1062 0xe5c37783c51016 0x1ffa319c6ef04ae) (w 0x3b23ffc043019a 0x139c108480b8086 0x13fc02583810a9e 0x8463cf86150c06)))) (q (q (q (w 0x84610886030ead 0x842273c0cd0761 0xe5c31986ef04ae 0xe5e2b8829e8423) (w 0x18ce1ef83db0bd1 0x1d5e2cb80d30541 0x20c61dd83cd0d29 0x1aea47ec2b10601)) (q (w 0x18d2108c5ed0422 0x19d22f6c63f0cf6 0xd44291865d0d06 0x19760f881588c7f) (w 0x92612c824900b5 0x13e247fc5610505 0xd4432d86810ce6 0x13e62cd85b886a3))) (q (q (w 0x128a32dc56108f9 0x11ac0ac46738ada 0x240e2fb87c09203 0x1f7a482c0930501) (w 0x180c37b407180e2 0x241e18584808fbf 0x239c30187c111ed 0x16e2484c6ef0422)) (q (w 0x1824001490b87e6 0x243605f82988c13 0x229a310c62100a5 0xcd425048a7866a) (w 0x10c4229490f8b26 0x1262489c5fb1223 0x17e4182491588ba 0x8bc0fb491785c2)))))) (q (q (q (q (q (w 0x8be115878883ef 0x20023c4c2af0fb1 0x9c43fd47d989a2 0x200625788388ff7) (w 0x226241cc58d11a5 0x12cc3ba4899880e 0x1db6159876c8eeb 0xa307c60f0005)) (q (w 0x187c02940038c26 0x186e30d80528c27 0xe22029c62300a5 0x1a0433443898cca) (w 0x186e340861a8c3f 0x1822311c6830c85 0x1a0c41146098d06 0x195e33f86568c87))) (q (q (w 0x18e2316c67f0c59 0x19fc1c446398cfe 0x199633d86788713 0xa307c67b0c1d) (w 0x19bc02940038cde 0x18a6326862880a7 0x18ea318c64d0c61 0x13fc1ac463b8c9a)) (q (w 0x12942b384a88c9b 0x19a61328296894b 0xe82337c5770745 0xdac1d146798ade) (w 0x9a4305436b86de 0xdfc03b467b84ce 0x11a42bc467f807e 0xecc2c983388d03)))) (q (q (q (w 0xf3c34846838762 0xf4c38a482387a2 0x1a5234bc8230d2e 0x1a42411c3bf07a6) (w 0x1c723cdc8230f36 0x1cea34ec69d07a6 0xaec17e473b87a2 0x11b4274482384a2)) (q (w 0x185c33848d38a66 0x4141eb842900ce 0x230417882ef0b7a 0x15bc1cf46718b36) (w 0x44c04280d89233 0x163429984a0810b 0x19b633684288227 0x169c2d4851906b1))) (q (q (w 0xeba48dc5c70b96 0xe441ac491d8ae6 0x9cc40b491f8766 0x14642828358902f) (w 0x248628683588a0b 0x248e20f84230f6d 0x6b4259845d0935 0x161c10449258b16)) (q (w 0x249e185847e8413 0xd62494c30908fd 0x23a2495c5130a02 0x14042e448e982ce) (w 0x68c25145018b4e 0x24b623e81d108b6 0x24be18b84c50911 0xbe615182f9054d))))) (q (q (q (q (w 0xa3a498c2df1079 0x4142ea49338326 0x19ac21449358206 0x145628a85c88cd7) (w 0x24de2ff85f10e1d 0x21ea324c0030c91 0x9bc161487b8be2 0xa2249cc28d051e)) (q (w 0x74a49dc26f0552 0x2c4005493d8066 0x7524a0c09f127f 0xd62008c1d10022) (w 0x17c437f487d90fa 0x25162c186ca9287 0x1af24a3c12505e9 0x22242e349499236))) (q (q (w 0x253628386c29297 0x1bca11fc23f03ad 0x10c422a494f917e 0x5740d281d092a3) (w 0xb6016816882bb 0x5a618389310601 0xe442bc49318552 0x2556170881e92a7)) (q (w 0xfe24abc2730015 0xf4c38843f98cc2 0x90c09182f48cc3 0x9cc138893e8247) (w 0x128a143c287051e 0x25662ca846f0386 0xa224adc5f70ded 0xb5c177495d84e6)))) (q (q (q (w 0x8f44a3495f8476 0x25861e686f2928f 0x231a4b1c3f31195 0x118430549658862) (w 0x117c23d49678cbe 0x25ae10d863e92d3 0x25b6110821b03a1 0x1dca4b7c2cf0f09)) (q (w 0x119c3bf497188be 0x25d61f985bc92e7 0x14244bbc4fb06b1 0x209e41386ba92f3) (w 0xa324a8c5fb12a1 0xe4c3f7497b813e 0x664005497d81a2 0x26061f885bc92ff))) (q (q (w 0x1dca119c233038d 0x95c183498389ea 0x161c21085d0930b 0x26264a0895c930f) (w 0x262e16a85890ba9 0x6b40ea498d8b36 0x26462b983a0931f 0x12324c9c4310f31)) (q (w 0x1b224cac31b1322 0x182212cc25906f2 0x1eba1bcc26b04da 0x25c2364c597019a) (w 0xda448c44ef89de 0x10b422946798cf2 0x9c195497187f6 0x26660b7847e932f)))))))) (q (q (q (q (q (q (q (w 0x266e19986570cbd 0x23fe0b788ff1331 0x266613282d5052d 0xa0a423c25f108d) (w 0x1954199499d82f2 0xb1c366499f8c12 0x41c31780c29343 0x183e14c82950c1e)) (q (w 0xb4c4d1c12105e1 0x269e0c788b6934b 0xe7a2ecc5d90b85 0x119c25349a98aee) (w 0x21a42b684889357 0x1dba4d6c5070b8a 0x169c1ac476f8b4e 0xee61dc86f0935f))) (q (q (w 0x171247fc09311fd 0x106449583590b4e 0x233a495c5d9080a 0x10644d749b1827a) (w 0x26be2e585c5080a 0x1aea4d9c12505e5 0xc7442149b59236 0x26e6200839e936f)) (q (w 0x2b41d0801f01d1 0xec605c83b09377 0x19ea4dec38b0739 0x5bc37c430d861a) (w 0x2706057839e937f 0x12aa4e1c34301c9 0x163429685f7107e 0x27160ad828c907f)))) (q (q (q (w 0x9d42ca81c3054d 0x272616482ee938f 0x16e24e5c0150c4d 0xfb42de49cd8ab6) (w 0x274642e86ba939f 0x2ce05080b30015 0x85410584e503f5 0x6c01281e68417)) (q (w 0x274e1c7800a89cb 0x1eda4eac3090745 0x23fa4ebc2d705b2 0x196c13f49d98616) (w 0x2776048867a93b7 0xe7a4efc28504fe 0x278e04589e187da 0xbd24f2c55b08f5))) (q (q (w 0x1eda4f3c243024e 0xbd44d282d1024e 0x73c13f49e985de 0xfbc32f41cf852a) (w 0x27ae2de85bb06c2 0x27b61f7859f0b79 0xbba4f7c0a90749 0x14d20e7c265039e)) (q (w 0x6b44f8c2d50b12 0xa044f185bc93e7 0x27561f689d493c7 0x9124fac4a50df5) (w 0x16742cf87b709ee 0x186c31e85bd0b7e 0x167427885ba93ef 0xfd4459824513f3))))) (q (q (q (q (w 0x186c31e89f707de 0x186e16882d30c2e 0x235a31ec2530a95 0x1506130883d0a82) (w 0x17ac1c0843500b5 0x46c2f348d78a9e 0x27de296858d0bca 0x27ee21885f70bc9)) (q (w 0x16ea4fec3350d91 0x130c45c49e593ca 0x27fe09c875e9173 0x20ee46c89f71075) (w 0x122a3bfc77f0d75 0x2806233850b0316 0x1fe2501c1410ded 0x5f44c447f98b36))) (q (q (w 0x1e1a143c2870eaa 0xb5436d412d825a 0x149c23684a28f0f 0x149c236890e9313) (w 0x106428685c8940b 0x25ce2618972940f 0x11fa504c1650c15 0x1df2505c27f0ac2)) (q (w 0x16343f84a0d8ac2 0x43407447f18be2 0x3240754a0f81da 0xcd44c940eb8566) (w 0x181c32783129327 0x219c2ae85ba8c0f 0x1f12327c17509ea 0x32415247c5818a)))) (q (q (q (w 0x96c125861500b6 0x117c4b342a58576 0x5d432d886692cf 0x13b42dd4a1189ea) (w 0x59c3514a138b3a 0x1f4a50bc6b9142b 0xcd425447d3830a 0xa72254c593099a)) (q (w 0x5fc005429d8fc2 0x223a50cc1910fc3 0x1b40f3488f84ee 0x240cf4a1b83c6) (w 0x12fc4ec4a1d800a 0x276600f832c897f 0x287e13a81c30545 0x288621685ad0bd1))) (q (q (w 0x21a42e2856d091d 0x10c0f548698a0e 0xb8c29885e69447 0x289e051800a944b) (w 0xcd41a54a29873e 0x28b616487ec9457 0x7aa3eac2710fa9 0x14842e94a2f8322)) (q (w 0xe8a518c58505ae 0x7a2519c38f0102 0xa7a0f1c1e3003a 0xa2a0f4c1bb05ce) (w 0xcaa51ac273013e 0x28de1d0839f06d2 0x105451cc40306b1 0x1d542bb828a9477)))))) (q (q (q (q (q (w 0x9dc06b4a3d871e 0xd9c039838281af 0x27aa51fc54b0aa2 0xcac1d14a419426) (w 0x11bc0dc84a29487 0x89c23381ca948b 0x139401381eb091a 0x4b2272c0070036)) (q (w 0x4b617f83010496 0x2a523c4190b95 0xe741cf80270102 0x286c02381e68103) (w 0x18543ab805a9437 0x26ae26389aa8eaf 0x26c609689b10c29 0x266a431c4d310c5))) (q (q (w 0x26aa4cdc421083e 0x122a4d5c1bf0b2a 0x101c1ac45678ace 0xe82525c3fb1493) (w 0x1ac0244a4d8636 0x283e50780d8949f 0x249e22e84b1124d 0x8b6116823509d1)) (q (w 0x246a089c46d0225 0x16ac46942358bfe 0x2536287894c91a7 0x281247ac50711e9) (w 0x165c4474a058992 0x22562848894911f 0x25ea497c467125d 0x119c448497b84e6)))) (q (q (q (w 0x27ee2c789fa9123 0x28920f4c59103d1 0x12c44454a258bf2 0x222e2cf89808963) (w 0x21da420c58d1081 0x15142a0486390c6 0x21de2618a008a83 0x2024c0c2af1361)) (q (w 0x17dc46b40818ae6 0xbb6176861a91af 0x264230dc38b0f65 0x12223d9c82b0636) (w 0x15cc24449b19322 0x1936288864c94a3 0xa624ccc5891331 0x294e132858b035a))) (q (q (w 0x2a52ac8350f01 0x4a20c0c1810326 0xac415043b7876e 0x9fc4ee8a4094af) (w 0x1eda4eec2c7050a 0x20dc2de84f307de 0x16fa52cc59b1426 0x29762798a5b87ea)) (q (w 0x201a4efc2c713bd 0x297e21888078726 0xc04114806d1149 0x9c41444229860e) (w 0x13f41ac48a58016 0x1714503840514c3 0x298e2ff8a078b8e 0x298a532c4050b8d))))) (q (q (q (q (w 0x291c20283590b4e 0x2992202c5ff0b96 0x143427e83590b52 0x1892202c5ff080a) (w 0x14c33e450d89d6 0x175411185d08c4b 0x299629685ea94c7 0x291a533c1850519)) (q (w 0x13d44854a478bfe 0x29a616588369217 0x152a535c2cb0fd9 0x19ba536c55106ce) (w 0x15c45124a6f864e 0x29c61b183a4944b 0xa324a5c4111295 0x145c1ac47c38f86))) (q (q (w 0x145c3334a738a06 0xb1c36e45178306 0x15842ab82948ccf 0x1b6036804494eb) (w 0xa4e14d85590525 0xa6214dc0a7051d 0x187205dc26d0176 0x29de32182390482)) (q (w 0x1eda53cc4eb14d1 0x1ec14c4a7b8482 0x29fe163883694fb 0x1ec2540c16f03a5) (w 0x24ea3d8c23d0592 0x13d44004a83816a 0x2a1e0d68292950b 0xa22093c1270c2d)))) (q (q (q (w 0x24742554a89855a 0xd430c8612923b 0x2a362f885c49517 0x752547c4110b95) (w 0x9bc5444a918356 0x2a4e06282a29513 0x2a5613782ad0515 0x274a0aac155038d)) (q (w 0x2a2254bc1850332 0x2bc5444a99814e 0x2a7606086089537 0x1d82306c14b0c19) (w 0x1c9a3b0c08d0122 0xc6c1d24a9f9476 0x253428586c69543 0x2a8e01387a6929b))) (q (q (w 0xdec1a34aa5873e 0x15644414aa78992 0x1564141488382de 0xe7c04582829553) (w 0xf942bc4aab8ab2 0x28644318a1a87cb 0x1fd44cb4aad88ce 0xe7a4cbc39d073e)) (q (w 0x2ab2013c39d004e 0x2864438439d898e 0x22d645a874490e3 0x200c38682cb0d79) (w 0x199e33386ea955b 0xee01d83191455 0xc66233850b1055 0x102c515c38b0e91))))))) (q (q (q (q (q (q (w 0x2ac6275848a955f 0x1abe35788e90d3d 0x23a62aa855913c5 0x71a4f1c52d0945) (w 0x56c5584ab3829e 0x1c6c3e886be9563 0xf2e1e587208fa3 0x1ad439f84bf0e51)) (q (w 0x2ad604988cc8e43 0x12fc3934ab78e06 0x1c8438e4ab98e7a 0x1acc55c871a8e43) (w 0x10e4298805a9573 0x10e646885e90bce 0xc7c1ac87a712a5 0x281447a8467112a))) (q (q (w 0x157e2ac855e912b 0xd6239dc57d0e75 0x28145538953862a 0x1d0c19a884d066a) (w 0x15ec2be85810e66 0x1cfc25e88fe9577 0x222455388950612 0x1d0c19a888d0af6)) (q (w 0x22562be85810e66 0x225447fc8b50501 0x156455d87290126 0x119c44f48958afa) (w 0x22243d385791552 0x102430d80270116 0xe2c3a1888d0af6 0x186e2be85810e66)))) (q (q (q (w 0x186c3a288b511d1 0x1cec2c087330716 0x130c4d6461b8afa 0x15f43a1887b113f) (w 0x1ca4390809311fe 0x1cec21f88950c36 0x186e2be85590d6a 0x248235ac31b11e9)) (q (w 0x1d94415472189fa 0x1cee2aa84c508ce 0xd6244ac2c70df9 0x23fe1d188b58642) (w 0x2902553c3d10ded 0xa024eec9dd1412 0x13242a44aa9858e 0x740364abb8a5a))) (q (q (w 0xcea036c85911b2 0xd3c1a3806d155e 0x1c7c18d837b099e 0xcdc45c872e80db) (w 0x169420485c6955f 0x2afe2968724957b 0x113a560c5e5157a 0x1f0417388d910c2)) (q (w 0x1cbc20487f106f6 0x16042bf871f0d8a 0x21842188ac090c3 0x21862bf857b0b4a) (w 0x1c9c3a089930e61 0x16042bf857b10c2 0x1df439648618bee 0x17dc2ac806d1583))))) (q (q (q (q (w 0x273c227406d8b02 0x2b0e1c588e8939f 0x179455d842d1241 0x1324296837b10a2) (w 0x15ec398872f0b4a 0x21462fb85810afe 0x113a55ec5f31579 0x231a562c377080e)) (q (w 0x2182463c5a50be6 0x2af438d4861879a 0xf4c1e688610e22 0x1b6163806c90c3) (w 0x10c42fb837b139d 0xf3406d855500da 0x186c5538861058e 0x1c44561871280db))) (q (q (w 0x186c43082c700da 0xf4c1e68581154e 0x1c0c4c9870080db 0xf4c036870b0e0a) (w 0x2a9c30d857b079a 0xd62036c5810afe 0x16ac2d688d1158a 0x17dc29689fb0bd6)) (q (w 0x160c351857f0d62 0x160403686ad0862 0x1aca430caa70c36 0x15fc358857b118e) (w 0x186c2c086ad0862 0x27ea30dc06d154e 0x2aa430d46b18a5a 0x1a9c43086ab0126)))) (q (q (q (w 0x2a036c55900da 0x105c28a461b804e 0x1ed62ff87b48a2b 0x1f92430c57d0dfd) (w 0x14b43f248c78a66 0x273e36289938bf2 0x26f2554c5810de9 0x10241c58579154a)) (q (w 0x1d14300894a954b 0x10442e346018afa 0x1bac4aa87309297 0x2884299835892ab) (w 0x1b1439782e10fca 0x17ec2c0857f0af6 0x25542fd894a8fcb 0x252e2fd85830b02))) (q (q (w 0x1ff4069849f054d 0xddc1b3836300b6 0xd9c207895086cf 0x10c42f585370f06) (w 0x1d04398835905c2 0x16942d585ad0dd6 0x18042fd894b0ae2 0x15ec2bf85810b06)) (q (w 0x10241c58aaa86cf 0x18061e68728893f 0x16040b78733093e 0xd9c2be87450e7e) (w 0x1cba24fc06d154e 0x16042bf894b939e 0xdf422b49518b4a 0x12fc3c1805b0dbe)))))) (q (q (q (q (q (w 0xb9417186e70dc2 0x10c455e881f05c2 0x160c2fd85a512a2 0x22644168ab8897f) (w 0x16ac29b83590f06 0x207c51085eb0ade 0x1d0439882e10862 0x16042c184bf0dd6)) (q (w 0xd9c24f85fb0afe 0xd9e553806d0af6 0xdc224fc1c500b5 0x1a0452444bf880e) (w 0x1e0c043891312e2 0xb8417282e301aa 0x10c43e585fb103e 0xcdc24f84aa81ab))) (q (q (w 0xdc421a85dd06ee 0xdc62b6845308b2 0x15fc2fd881f1295 0xe2c06a449f8b02) (w 0x127c43040d58dc2 0x16a24fc06d154e 0x1b1421887830ef2 0x177617082e505c6)) (q (w 0x2a9c43085fb093e 0x101c38f449f80da 0x1d062c087e50d03 0x1d0440f82e101a9) (w 0x36c2bd849f0422 0x21842fd836705d6 0x3562c1806d154e 0x17ec2bd814106e1)))) (q (q (q (w 0x1cbc362806d154e 0x16b42d583590afe 0xdc62c0886101aa 0xd641b882110d01) (w 0xd9c553806d05d6 0x3542d685ab0b02 0x14b437d437190c2 0x10c42f5857f093f)) (q (w 0x2a9c43085fb06e2 0x84422a437180da 0x1e0c44c83770dc2 0xb94171835900b6) (w 0x16b41b885df05c2 0x17ec2c180d50b56 0x2a9c03682eb10c2 0x24a41d240d586ce))) (q (q (w 0x156414185570116 0x18021b8c4bd02de 0x102c1b843778afa 0x2a9c2be873f06ee) (w 0x16ac463437181aa 0x15040e288d686ef 0x14b4420883f06d6 0x12fc19b89cf0ade)) (q (w 0xd642af808b0282 0x1b14397872d06ee 0x15fc2fd857b1442 0x504489436b8b02) (w 0x220c38f414186d6 0x29921bbc5810e5a 0x3540a083770862 0x2a9c03683710bf6))))) (q (q (q (q (w 0x17ec2ee857f0df6 0x5060368aa706e2 0xdae2c0836b0e3d 0x17ac2d58a49157d) (w 0x28841b58431103e 0x8442bf85fb0af6 0x14cc2f2436b85d6 0x10c41fd8a490b56)) (q (w 0xb8436286e90dc2 0x15fc2c1821106d6 0x3541b885fb0282 0xbac2bd8aa706ce) (w 0x15e2036c6a500da 0x22d424640d58726 0xd9e16388cc8283 0xe2c2aa89e10b79))) (q (q (w 0xe5420b8a9e86d7 0x1bf42f885c686e3 0x262425183710ada 0x1bec0df84cb0a5a) (w 0x160c2bf857b0db6 0xcdc423883a86e3 0x1fc425289f705ce 0x1cc40df85a50be2)) (q (w 0x132c29685810d8a 0x10dc536835886ef 0x17c421c85e504be 0x1b41b888608873) (w 0x215c3d3857886e3 0x10e225fc4c708ce 0x10e6265852d1312 0x15cc2a0ca3b073d)))) (q (q (q (w 0x14b404589890946 0x1b140df83670996 0xdc4430806d0af6 0x2c01d83588abf) (w 0x129c089843708de 0x25f419a84cd075e 0x15ec34b81bf0716 0x2184036855f01b6)) (q (w 0x13ec0fa88d28077 0x20e425181b90a82 0x132c1c584671402 0xb1c4ee45418a5a) (w 0x17742a086e68bbb 0xd9c0458091011a 0x15ec2af803b0dca 0x160c430806d0aaa))) (q (q (w 0x22c1b5403b86e2 0x15fc39782c706ce 0xee1b8803b0b02 0xdae263846713c5) (w 0x1e9a01dc03b0ddd 0x264a0f1c1bf03c6 0xabc14f83718ae2 0x157e0df854185c2)) (q (w 0x16ea300c06d0af6 0x15542ac827f1562 0x218430086da8d03 0x1cba300c5830076) (w 0x4b234bc57f0b02 0x1ba417082af0bf2 0xec300857f0b06 0x218201dc86100da))))))))) (q (q (q (q (q (q (q (q (w 0x15ec21c412d8fe2 0x218403681bf1552 0x1c9a21cc5830db6 0xec1e38703058e) (w 0x225437744398872 0x1bea397c5a50c03 0x15fc430872f0872 0xec55a86e08873)) (q (w 0x1c0a3a0c4390b06 0xb3c21c803b0ef6 0x10e42ac8905025a 0x17741b587228ef3) (w 0x1c9c1b38091011a 0x6fc3bc8ab7156a 0x218403685550af6 0xd9e3a084390076))) (q (q (w 0x10e41b38ab50e49 0x1c521b3c57f0076 0x6fc29684a90796 0xd9c39b872b0dca) (w 0x15fc01d886100da 0x1b6a01dc5830b02 0x1b4430803b0abe 0x15fc37d85830af6)) (q (w 0x17cc4b28aa88077 0x15f42bd86ff0e5e 0x1bea1b3c6010076 0x21ea1b3c3670afe) (w 0x2c4be8997087e 0x2a9401384bf08de 0x1b42bd84090716 0x15f42c087330076)))) (q (q (q (w 0x10e648287288797 0x15f41b385590796 0x1b21e5c57d1112 0x17cc4b285b106ee) (w 0xec2bd83cb0b4a 0x160456187328797 0x15643a284390afa 0xf2e1e583670afa)) (q (w 0x27dc3b1883300b5 0x19cc4fd443986f6 0x15b42fb84388abf 0x14b4266857b0946) (w 0x132c29684a48873 0x20221cc439066e 0x128c4ac846d1496 0x1b40df857b0996))) (q (q (w 0xe2c3e5852d0076 0x6fc01d84390862 0x1c7a040c3cb00da 0x10e62c08559120a) (w 0x19822afc4cb0abd 0x157c21c43cd879a 0x14b42bd806d0076 0xf2c040806d037e)) (q (w 0x2b0c362408186ce 0x10e6296855e8797 0x160c55e83cb0dd5 0x20444683670076) (w 0x160c48286e08797 0xd9c2ac80810796 0xf2e48287248103 0x211c22783fb11c1))))) (q (q (q (q (w 0x34c2fb84d506f6 0xe2c3cc83b30672 0x1a5c218806d0af6 0x160c374803b0e86) (w 0x15fc1e580810afe 0x2062ac83670102 0xb8415783970bd1 0x10d406b4367837e)) (q (w 0xabc1b3829d053e 0x245a06bc1bf05c2 0x7a43ab878304b6 0xec301898083d3) (w 0x96e0368081111a 0x17ec2bd80d70d89 0x10c41b386da81af 0x36c2bd80d70bf6))) (q (q (w 0xec12d858300da 0x15c40f440d78102 0x10c417082af0bd2 0x17ec06b86970dd2) (w 0x2042bf858304b6 0xee2bd806d0076 0x25aa036c8050d1d 0x131c431408189b2)) (q (w 0xfe01f805a81af 0x1db20f4c55708fd 0x70c253425b91a2 0xcdc1a08aba86cf) (w 0xd0645c850711ea 0x27ba1cbc0750a95 0x211c3a843cb882e 0x17762aa89748abf)))) (q (q (q (w 0x3b4065803d00b5 0x105453840cb81ce 0x180e05487770706 0x152c3fa80750705) (w 0x130c47a890f0a92 0x10dc2f2407588ce 0x132c31e46618b5a 0x50c098805a8c7b)) (q (w 0xc9c0cb848e8ce7 0xe7c31988b48d2f 0x6fc15246338742 0x1ba61938842854b) (w 0x1c5615981bf0539 0x1852392c2c50f19 0xec346472b807a 0x1cc428a86c08e6f))) (q (q (w 0x145639782c7058a 0x2abc35a873b0e61 0x16042bf871f0a2a 0x207444a451590c2) (w 0x18cc4e387be8e77 0x15e42d585db0bbe 0x119c06683b30f4e 0x1d22edc38b0dd2)) (q (w 0x1d629685f10a0e 0xe2c40e88e90dd5 0x160c2bd88610bb6 0x1d22efc7370e76) (w 0x130c34040758b4a 0x14542ef86f28c67 0x1b742ed87028a2b 0x16042bd85150e0a)))))) (q (q (q (q (q (w 0x145639b88610b06 0x11cc430894d1519 0x1cbc30082c5058e 0x253444845db90c2) (w 0x1d443045df82b6 0x1e342ee85de80eb 0x1776239855904fe 0x1d42ee86330e71)) (q (w 0x145455484670bb6 0x15f449b889e80eb 0x176a2eec6010bb7 0x25d438645db80ea) (w 0x1d438385dd0bb6 0x9fa03ac5550a2a 0x20743794515858e 0x9fa2edcaa90e6e))) (q (q (w 0x1b9a2eec559137e 0x18042ee45df8efa 0x1d647380750bb6 0xd0643085f30681) (w 0x5bc23e45db80ea 0x13ac2ed872d097a 0x16942c085570ece 0x155e03a88610be6)) (q (w 0x7a418588510e25 0xd0439684bd02de 0x21842c085570e3e 0x24420f4c0750b62) (w 0x14cc29b87950ed6 0x17cc0f484310bca 0x1cdc430857b0b4a 0x156428a41e980ea)))) (q (q (q (w 0x31404c84da8683 0x124418f83430016 0x14cc089850312b2 0x4ec4814343898a) (w 0x2abc36283430f3e 0xd040ad81670d82 0x2b042c088610afe 0x16042ac8731058e)) (q (w 0x1f2c2b786b08683 0xd041a1c431019a 0xc5c1ac44db90c2 0x21341d7811314a2) (w 0x13162188335098a 0x29ca28ac55904fd 0x131619a84c5109a 0x2c28b87590d61))) (q (q (w 0x218452f838b0dd2 0x145450b84670af6 0x1b8229bc1cd0b06 0x131436f85370792) (w 0x73426d8515142e 0x7a403a83410c02 0x15ec2c188610e6e 0xd0426d85de8683)) (q (w 0x160c2ac81e90c02 0x1b720f4c0750e6e 0x1d40f487050686 0x21842c185810e6e) (w 0x3341b88a5680eb 0x21842bd82e11552 0x1d6479873700ea 0x21842c083770d59))))) (q (q (q (q (w 0x1a920f4c5b100ea 0x35c3d3434180ea 0x2a06bc575037e 0x157a1a1c0cd1376) (w 0xdc613a800b006e 0xacc0df888f0546 0x33409682e90682 0x1cdc430857b03d2)) (q (w 0xd6421b884a825b 0x229c089834d06c6 0x44e19a8043099a 0x29b43308a610a95) (w 0x132c2f889f7108e 0x1b1435185a50a5a 0x21842c1857b025a 0x15ec1b5412d80ea))) (q (q (w 0xeb415341e990c2 0x6410742a78bde 0x16ec0fd815b09d6 0x1a1c173825f04fe) (w 0x12ec50882a711a2 0x128c348856d0aea 0x262425484a512b2 0x7a434c852d0996)) (q (w 0x15642bd869b00da 0x4b4430803b0aaa 0x661a081bf1552 0x223c15182e906e1) (w 0x6406682b30e2a 0x6fc55488610af6 0xd040df85410682 0x1a0200cc8610af6)))) (q (q (q (w 0x1a8c3758467098e 0x64096866700ea 0x180c2a6406d8b06 0x9fc2dd815b09d6) (w 0x1ae429684cb04a6 0x12ec1e18a110dc2 0x1b7c37585550ab2 0x1a2c03a86a30226)) (q (w 0x15ec43086c50076 0x6409686670dca 0x1b4373412d8b06 0x1b62c18019025a) (w 0x23c4536866112ed 0x131c2fc852d04ba 0x1a8c36288610af6 0x1b42c180750032))) (q (q (w 0x68401280ca825b 0x1bc27f82e303d6 0x19841ac83050706 0x23c45368a3f0aa2) (w 0x17e4296825d0996 0x44c03682bb025a 0x64362868b0d46 0x160c01d827b0af6)) (q (w 0x16a036c07510c2 0x17ac2b7823110aa 0x17dc35884390ec6 0x1a8c218852d0996) (w 0x1b400c86c50d16 0xec2bd886100ea 0x662bf86fb0b06 0x28da01dc46f06cd))))))) (q (q (q (q (q (q (w 0x2a036c28b031a 0x44e04c8075814a 0x4b6531863f0ba1 0x43c071801d0091) (w 0xa4448410f80aa 0x68647a85070652 0x1b620f4c9630df9 0x6820f5c9a10c02)) (q (w 0x203436641a18832 0x1a8416386b2841f 0x1b6416486b68463 0x165450f425f9006) (w 0xa9e16c89a28547 0x1bf2174c07b0c4d 0x28b437c43419196 0xdae0c2897e86cf))) (q (q (w 0xdc6162823d05dd 0x1bca1bbc2490429 0x1841db43ad8776 0x10e628385c88787) (w 0xeda252c12b01e9 0x12a617782f10486 0xbc21bbc50b06ed 0xdc00544c58886)) (q (w 0x156c2e7849889b7 0xf409b80e28a2b 0x182431b81b0826f 0x19c11c83b68a5b) (w 0x202229bc2f105de 0x14922a0c4d5108e 0xef437a45578cea 0x15ee05486f28ab3)))) (q (q (q (w 0x1eca2c0c35f0c0d 0x24642e445cf899e 0x1ac3ee45db882e 0x165c06680e901ce) (w 0x17761e286f280d7 0x15ea2efca990d99 0x133c1a3457b878a 0x283423f45ef8636)) (q (w 0x180e40e85dc8bef 0xd061c589e10681 0x1bca303c3cf0de1 0x180c0f581e90682) (w 0x1bbc2bd8a990ab2 0x2a428785da83d3 0x7a60f486f68683 0xd2a2bdc0a91159))) (q (q (w 0x176e021831b09a6 0x18ce04d80c501d1 0x272a0f4c1e90dfd 0x9fc142826704d2) (w 0x4c0a586268cc3 0x28dc01483a08297 0x188412180108d03 0x18ac31783790c43)) (q (w 0x20d429084230186 0x1e04543874f04da 0xdac1464687835a 0x12dc16a86868d33) (w 0x11fc2ad898a8d0f 0x191c33285228d63 0xc4423f4647859a 0x19960c9828c8623))))) (q (q (q (q (w 0x18ac31786210c11 0x9b408485210186 0x2954543874f04d6 0x188616a81ad0f02) (w 0x29545438a7511d9 0x8ca315c1ad096e 0x8ce25384a1029e 0x73a317c23d1391)) (q (w 0x8c19541cf858e 0x15bc2d488fe8d6f 0x2632362c4390a02 0x1ab435986e58842) (w 0x48409346e78d46 0x1c0e0f486da824f 0x174c20e851b1239 0xa5c0d1855d106a))) (q (q (w 0xa52149c5930526 0x90c17947078442 0x2e41494715823a 0x1cbe19a88ef0527) (w 0x98c2bb88c9052d 0x5c60b883108e6f 0x2452188c56b0e6d 0xcbc1d84737835a)) (q (w 0x6b425b849d0f22 0xba60d282e88763 0x24ca39dc2d5039d 0x1e741cf47418156) (w 0x199c37587438152 0x73c1e7871a8e8b 0x2a416a83a10636 0x5bc0f588d4839f)))) (q (q (q (w 0x73c39d827b0e7a 0x262a0e7c38b0e8a 0x166c16a88cb098a 0x1a8c11886b3098b) (w 0x9ec2ee8603039e 0x18ac34341cf83d2 0x105c362423185aa 0x108435846878152)) (q (w 0x1b0c36086af097a 0x1a1c1e583410612 0x73c38182d506e2 0x1cc21a0c6a50bba) (w 0x1d1c39d8371877a 0x7a40e783410dce 0xd0620088b4839f 0xf2e36c89a10989))) (q (q (w 0x1ea2343c62f0df9 0x1aec0ca889312f6 0xe2c37482d50d0e 0xcd414946af815e) (w 0x129421d42938fde 0x1343c9831100d2 0xe2c1cf84030326 0xa4c51b86bb015e)) (q (w 0x8c416a86870df6 0x1abc057838b01b6 0x73c0f486db0796 0x1a635286030bba) (w 0x15bc1c687210b91 0x73e2ee857b082e 0x8c636c86e50da9 0x1a637780690ab1)))))) (q (q (q (q (q (w 0x1bda149c681051d 0x18ac310406980d2 0xa1a188c2d5096e 0x61c14d42878572) (w 0x26721e5c2b90537 0x12bc44e44a5812a 0x235403d814a8ab3 0x99414089f11332)) (q (w 0x15ee1ca80db0297 0x1b2301c17511a9 0x1b8a036c28b031e 0x8c43654621877a) (w 0x199c1c587428463 0x18042bd462b8dd6 0x17740f481cf0c56 0x13144d086d88af7))) (q (q (w 0x73c2bd86d90d96 0xb1c1b844c583d2 0x18841ca80db0296 0x17740f484c50462) (w 0x1f543a9414b839e 0x2bc14781cf8f5a 0x1774034814b0572 0xe344dc40698dde)) (q (w 0x9cc04d828a8297 0x1a603486f68137 0x7a60bd81b903c9 0x158c4f884950ba5) (w 0x2302118c26505aa 0xb5411886690752 0x85c30642318b36 0xbbc178853500ce)))) (q (q (q (w 0x1a603486fe842f 0xe821b8c0ad0f99 0xc6c45583a9952e 0xc6c1d48858892b) (w 0x2ac0cc828e8753 0x15ee1328724898b 0x4c334807b042d 0x27e453d89e8842f)) (q (w 0x29dc4f4460d934a 0x23ac3494621934a 0x107c2ea462b87a2 0x1a434646878b46) (w 0x6860d085c28d5f 0x17222e1c9f914f5 0x87c24c46b18a26 0xf1e1e386ae8d83))) (q (q (w 0x1abe13782ab0eb5 0x1b0e13782ab0511 0x16e2358c4190d61 0x13b42dc46c589e6) (w 0xe4c06883b28dcb 0x1c0e28585528dcf 0xf1e2e682eb078d 0x24fa194c0230651)) (q (w 0x1c9651a828f0faa 0x20921e3c3c70ded 0x60434f473b830a 0x165444b41818eaa) (w 0x14602881288d3f 0x1ae23a1c03d01d9 0x22235cca2d0536 0xa12044c0cf01de))))) (q (q (q (q (w 0x41425440cf8736 0x85a1cdc95f05e2 0xcc0ea47458202 0x1d4e03c860a8e8f) (w 0x172a082c105076d 0x16a41ac840d0a32 0x16c43e886bf0b4e 0x190c31b81b28a33)) (q (w 0x11ec4b4846114ea 0x1d5e2cb887288c3 0x1752362c3f70d89 0xf2c35d439b8736) (w 0x1d6617581eb0797 0x109c10d85c30eb9 0x23042e982ef05e2 0x232c1f883f70b36))) (q (q (w 0xbbc10d86708eb7 0x174c1e3843f0eb6 0x1d1446a46718b36 0x1d164cc82f10ee2) (w 0x23c3adc2690501 0x55611581548ebb 0x253235bc36d0d6d 0x165401d476388e6)) (q (w 0x7ae17581ea8077 0x1b9a315c43f0c55 0x6429a46e78b2e 0x19a600c86688a6b) (w 0xc6228bc46b0a2d 0xab431943198986 0x22613b80888c67 0x1cda152c5950549)))) (q (q (q (w 0x155428a44b38966 0x13960c884e48a2b 0x12fa1a1c38b0685 0x45c08744bf8b2a) (w 0x45e2c38230821f 0x1cba118c5fd0a31 0xb2430645198b12 0x161e16485c28aab)) (q (w 0x12ca12dc59104b5 0xb243ac44b38b16 0x170e165864e8b13 0xec2306c4bb120d) (w 0x8e42c343b18b16 0x85e13e82168b0f 0xbc417780670209 0x24d42ae8296820b))) (q (q (w 0xfc1a4458b8202 0x193e012800a8693 0xa2a397ca990d19 0x28da39bc0ab0332) (w 0x17223acc043006e 0xa400545058a0a 0x2244244803b0ecf 0xe9201dc4670986)) (q (w 0x26523b5c327015a 0xc6c26987eb06e2 0x1dde35b80fe86e3 0x28da013c0271451) (w 0x14242444779871e 0x13dc27888b28f07 0x27e41b083f889e3 0x13c23cac8371196)))))))) (q (q (q (q (q (q (q (w 0xf5c040479d87de 0x20641b88cb06c2 0x9e2b9846f004d 0x11400e801b1329) (w 0xc6c1a5834700de 0x1be1fb83508037 0x1e1a0c3c1870585 0x5bc2fb42c38e5e)) (q (w 0x190c335812c8bef 0x1e7e47b86f28cd7 0x1bf23d9c0430fed 0x33c2fb47bf8fda) (w 0xacc3ff40cf82de 0x33c1dd86a50dea 0x94c45d47cb9196 0x1bec35281bf0566))) (q (q (w 0x1f2c25684af097a 0x1efc37e86bb0d9a 0x19842fb47bf8f0e 0x1efc379466182de) (w 0x7ac161879f0d1a 0x1a4a161c6f90586 0x17341758069078e 0xb0e16183c78afa)) (q (w 0x282a3cfc5fd101d 0x1bc40ba84bb0616 0x246c3cf86bb041e 0x1be436685fd0822) (w 0xb0c1e3868d1532 0x19c2161c6f30f0e 0x1efe2cd857d0736 0x33c46547cb858e)))) (q (q (q (w 0x4a2067c4bd058e 0x24d4094c2450bda 0xbbc178821b00ce 0xb1c3f682458ba6) (w 0x1efa2f6c57d0b36 0x10fc39786d903d6 0x33c37e47bf878e 0x1f4610d8104819f)) (q (w 0x1efc06785ed0df9 0x33e16183c7087e 0x1f2c067872f0dad 0xf1c21f80cf0e7a) (w 0x13542a840cf8586 0x1efe390854e8bdb 0xff420e85d70a36 0x8dc08e87c108ae))) (q (q (w 0xdec2fe82ef05e2 0x1f2e3cf82308f83 0x8e413f81051069 0x416177843f02ea) (w 0x41608287c10461 0xf2408282c50f95 0x33c16183c70bbe 0xf2438b41058d1a)) (q (w 0x33c34681050f3e 0x162c25440cf878e 0x4162be895f05e2 0xbca188c57d0621) (w 0x25ac31f863500a2 0x14621284270c22 0xde441087150c39 0x16e40b8856307da))))) (q (q (q (q (w 0x144276845f0a3e 0x174c3628387084e 0x1bc4460841d0b36 0x15f425e83110792) (w 0x1bec28c86f5087e 0xf2437888c1083a 0x1b6c37e857d0622 0xbcc11b87be80a3)) (q (w 0x115c227811d07fa 0x8c62fe823106f6 0x75c0d4858b0785 0x5ac11e81d105e6) (w 0x19221bcc4bd0afa 0x44166816104da 0x6a411d896d052a 0xc2c26e8646870f))) (q (q (w 0x4141bc83870622 0x16c4118857d097a 0x10fc02886db06f2 0x175420e851b078e) (w 0x117c29142318afa 0xe6400185630cfa 0x12944b681a5011e 0x9940b789f11142)) (q (w 0x12f436d83110462 0x5bc16640038afa 0xc3c33a847f0c46 0xa540d4863f0a46) (w 0x15742ad85a10b46 0xc4408285b10006 0x14421f86db06f2 0xe2be83c7097a)))) (q (q (q (w 0x182c30f80c10851 0x30608486450c82 0x228423f808f0ed1 0x69406082cd02de) (w 0x168c14b829502e2 0x175c2ae855b0b42 0x4141bc80030ba6 0x12f402885b10db6)) (q (w 0xe2be83c7087e 0x199c36582b90d71 0x1a8c2be82eb0ce2 0xf2436f40518dd6) (w 0x1a341e380510f3e 0x14616180cf0006 0x23042e987d105dd 0x4a2047c59b0afa))) (q (q (w 0x19c2e989350436 0x23e21f808e8183 0xae429b829b0d8d 0xbc43a286d90b16) (w 0x10fc04786b30afa 0x23c2c486a4811f 0xc34683c70dfa 0x23e02882c3019e)) (q (w 0x15f4178858b0a6d 0x14416183c7087e 0x157445e83b6820b 0xbc403380c10b16) (w 0x10fc082857d05de 0xb0c0678003078e 0xa1c107405180a2 0x26d2033c1fd0d4a)))))) (q (q (q (q (q (w 0x14403385fd0822 0xf1c3468003011e 0xe37c80cf0586 0x14615c84d50f65) (w 0x912001c0030de5 0x58c43340678afa 0x7b2047c60b0cf6 0x17c047800102e6)) (q (w 0x13c43db865f0c76 0x1d7441b89f905ea 0x232c1f883f70b0e 0x17e0b982848003) (w 0x2a3a060c08f012a 0x2067c5070bfa 0x1cbc36682d705b2 0x1db2000c2d50db6))) (q (q (w 0x62c3ec8567007a 0x1e9a082c2b309a2 0x142c3ec8105006e 0x436d86bb0566) (w 0x1a3416782d50dfa 0x24d41db41058006 0xbbc17882410472 0x10fc084c59b0afa)) (q (w 0x4a637e8105078e 0xf1c21f859b00cd 0x1bf40948105039a 0x10fc000810880cf) (w 0xc5c5284001878e 0x174420e83b3123e 0x165c27584d709b2 0x1e1c37a8351019a)))) (q (q (q (w 0xfc41fb88370776 0x133c2cd84731196 0x434680030afa 0x107408e8820820b) (w 0x232c1f688c105e2 0x10fc1cd41098afa 0x4762cd857d078e 0x4161e381050211)) (q (w 0xce2033c0670d49 0x1b9c273885d1122 0xd4426c85d1083a 0x166c23986bb0dea) (w 0xee43c384eb0afa 0x232c1f883f7106e 0x4082868d0006 0x637e8067023a))) (q (q (w 0xf1a033c4cf1359 0x60018001019e 0x1c92067c36d0651 0x416352818f0572) (w 0x1bf2084c39512c1 0x4a635d811d8592 0xa320b8c41d0259 0x13dc2df41a582fa)) (q (w 0x1992118c3f703db 0x103c39c40b18162 0xa6e0b581d0848b 0x61e14681870511) (w 0xb0e3fa85130ff9 0xb3628484cf0a91 0x118c2de806f0b75 0x1be445855b08ba))))) (q (q (q (q (w 0x1bea187c9cd08f9 0x103c37b4311866a 0xca60bc8a08862f 0x19ec140808d011d) (w 0x197c2cf89ea866b 0xe1e234835886f3 0xd621ccc8b50f05 0x1eb40c0439b871a)) (q (w 0x904176877a876f 0x906164812505ea 0x8e616882391391 0x37617880dd0cd1) (w 0xa7a176c6250a49 0x1b0a1dcc26f0552 0xdac42c43c7816a 0x4a609486ee881f))) (q (q (w 0x5ac212c4f510dd 0x5ac3534427897a 0x3a2214c7090d7a 0x1344381445f941e) (w 0x12964fc89ea88fb 0x27e42df83f50cbd 0x135e2ff88688953 0x276a26ec1671145)) (q (w 0x20417744e78976 0x166c2be88c10ba6 0xdfe1bf85508103 0x1d1a28cc59d0dc9) (w 0x1dd4384451f8972 0x1f82292c6a70e16 0x14de1b884d310ae 0xa6414a81070185)))) (q (q (q (w 0xe4c06383b4852b 0x132c0f1869e876b 0x8c1b6832c83c7 0x4561f381148047) (w 0xebc426843700d1 0x197a196c0190722 0x8c64fc82311116 0x2563ae8095011e)) (q (w 0x158a1c8c467110d 0x13d44ed456787b2 0x162e046875a8b13 0x13e22d0c4cf1055) (w 0x277a2d1c48113aa 0x87c1e145df8652 0xbbc0e881d70206 0x16f43ce85ba83af))) (q (q (w 0xb2427a89e4843f 0xc0416f87d68787 0x13ac27c461f860e 0x16e2312c3ed0c47) (w 0x1f222dcc59f07de 0x13d4306463584e6 0x18ee055828c8c1b 0x17a320c2650f15)) (q (w 0x129419a805f8122 0xcd601b8a2e8123 0x192c3398a2504b5 0x9742fc89170b22) (w 0x12f4437425b855e 0x12960b782cb09ea 0xbd22fcc3290cbd 0x254140464583ae))))))) (q (q (q (q (q (q (w 0x20e0418114812b 0x2048c2cb0121 0x40417840018212 0xc0412882c08203) (w 0x13442a942f18606 0x13ec2a4464784ba 0x130e26186fa8c93 0xce2325c7510df5)) (q (w 0x124c19d43398926 0x119e23386fa8677 0x1bea236c46d0df5 0x129c37d44a18942) (w 0x128e25186fa894f 0x72a255c4ab0df5 0x124c0e441cb8926 0x8be249822e8393))) (q (q (w 0x1bea264c4c90df5 0x133437d45958b2a 0x131e26386fa899b 0x1bea265c4cb0df5) (w 0x163437d45938b26 0x6fe0df86fa8b1b 0x1bea237c46f0df5 0x14cc37d45278a4e)) (q (w 0x14be29786fa8a67 0x1bea0e1c1c30df5 0x6f437d41b98372 0x7160e286fa837b) (w 0x1bea332c7ef0df5 0x236437d467190b2 0x12d624984b48ceb 0x1bea33dc92d0df5)))) (q (q (q (w 0x24bc37d46b992b2 0x1b0e47a86fa8d7b 0x1bea362c8910df5 0x281437d46c79312) (w 0x1c0e3fe86fa8dcb 0x1bea385c90f0df5 0x25cc37d471590ee 0xe761ce86fa8e4b)) (q (w 0x1bea18cc3190df5 0x12fc37d472f90e2 0x157e2af86fa897f 0x1bea31ec63d0df5) (w 0x35c37d46b58d6a 0xa9615286fa81af 0x1bea151c2a30df5 0x8cc37d473993fa))) (q (q (w 0x6860d086fa8467 0x1bea0f4c1e90df5 0x26ac37d43a98752 0x1a7e34f86fa8e8b) (w 0x1bea3a3ca450df5 0x213c37d403b8076 0x9e01386fa8ea3 0x1bea161c2c30df5)) (q (w 0x78c37d440f881e 0x124e249852483c7 0x2421c8c3910df5 0xad418340918b36) (w 0x1bee0dc89f48a4b 0x15e20e3c227038d 0x7523adc38b0b26 0x2a2a0ffc1d303fe))))) (q (q (q (q (w 0x21b4540821900c6 0x6414c88e5020e 0x217a031c1ad04ca 0x41e1808227021a) (w 0x85a086c0af1035 0x59c0eb41018202 0xa720ebc2c505ea 0xbec3eb82178192)) (q (w 0xac40b442998576 0x96e170825a82d3 0x19ca0f1c72b03c5 0xbee0b482ff05ba) (w 0x143c11a876f0b89 0x9d42bc42358bfe 0x13a22e2c46f0b2a 0x1cae2d3846d0a4e))) (q (q (w 0x17923b4c4cb13e9 0x9bc39b476f893e 0x141c3624737855a 0x1e0e18883b48ef7) (w 0x20f231dc1930c75 0xc0217dc2fb0262 0x28c1d4478b8236 0x119c2bc479d881e)) (q (w 0x1eb6235800a8f3f 0x2c1c5809d0741 0x176c0bf81910676 0x2521b8c31b06e2) (w 0x56c45140958596 0x5d4257886e8bb7 0x2aca3d9c2cb09ea 0x50c3a14227844e)))) (q (q (q (w 0x1d0e26787ea8287 0x16823dfc2d50101 0x9dc54947c188ce 0x1f2e26a8a228f93) (w 0x23541408101052d 0x192a080c2650032 0x22043ed41e383c6 0x1d02325c6730376)) (q (w 0x14342474741856e 0x14362ba83270cde 0xcfe435833f1249 0x1f9a3e8c31b0f99) (w 0x17e41a8433f867e 0xfd415385868bf3 0x1a322c3c8cb07de 0x1a600c8069154e))) (q (q (w 0x1f562c98311094d 0x1a62f885fd00d1 0x1bda2f8c5fb0ded 0x17f437b45f38be6) (w 0x102620486f68bf7 0x1bda208c4110ded 0x4ec37b413f827e 0x102e20586f68277)) (q (w 0x1bda206c40d0ded 0xdd437b4407880e 0x112622486f686eb 0x1bda218c4310ded) (w 0x10bc37b442d885a 0x10d621a86f6885f 0x1bda219c4330ded 0x112c37b4447888e)))))) (q (q (q (q (q (w 0xdee1bd86f68897 0x1bda1bec37d0ded 0x113437b43818702 0x51e0a386f6889b) (w 0x1bda1fdc3fb0ded 0xffc37b43fd87fa 0x10ae21586f687ff 0x1bda09ac1350ded)) (q (w 0x4bc37b41338266 0x5260a486f6825f 0x1bda0a2c1450ded 0x113c37b445988b2) (w 0x114e22986f6889f 0x1bda22ac4550ded 0x115c37b445188a2 0x10ee21f843a88af))) (q (q (w 0x106a1c1c43f0705 0x10fc302441b887e 0x1a62ff8068887f 0xb322fec4d11051) (w 0xabc30f42cd86e6 0x50e15d814286e7 0xbea302c2c9128d 0xaec0f142fb8562)) (q (w 0x187e15d864a83c7 0x24221a9c3530731 0x51c22c439985d6 0x20f429785508c97) (w 0x10242e346f780b6 0xd2c1b183588b8f 0xdec2a9434b869a 0x112c3c5843c8fb3)))) (q (q (q (w 0x1cc227478b87fa 0xc441d7407388a6 0x1b944a983468fbb 0x10ae1bd842b0622) (w 0xc4437283dd12a5 0x26a013c0270b26 0xc441a3409b831e 0x1f8605388be868f)) (q (w 0xfa61f483eb0af1 0x5a21f1c3e307c9 0x141c244416985f6 0x169c2d488b50ada) (w 0xd6420983a285f7 0x16a42d3856f004a 0x83c050885c87cb 0x22c0ad86cd050a))) (q (q (w 0x22d42b783a30dde 0x204c20985a70b52 0x1fb60c28a268fcb 0xe8c3f685ff0fc9) (w 0x16a445a83e50ade 0x204c20985cb0b4e 0x123a17dc2fb0906 0x15b445a82fb1242)) (q (w 0x1bcc17dc5a90b4e 0xda43e144138fc2 0x204c2b68513091e 0x151443e44138826) (w 0x1bcc000820f10d2 0x169c2b685070916 0xbec20988890b52 0xda403485ca8907))))) (q (q (q (q (w 0xd643678513091e 0x16a42d3856d0906 0x204a1b4c4d70826 0x1852209c507148e) (w 0x223c19b44838292 0x66a26bc745037e 0x11623e1c0050012 0x106448d437586ea)) (q (w 0x9ec0e6819b00d2 0x40c5820e8fc3 0x1f8437986a50fcb 0x16a41ac836905f6) (w 0x1f86444827b0b4e 0x3bc19b843b0d05 0x2a6407e823310f2 0x1bcc084868d1282))) (q (q (w 0x130c36185fb06da 0x16a42b2856f0ada 0x141c35e82fb0b4a 0x26b42e08369039a) (w 0x16a41ac86cd0986 0x63c35240ef8b4e 0x1b4c3f286a081fb 0x1f8436640fd81fa)) (q (w 0x30c54386da86db 0x107c28e865f0c5a 0x17542e982090846 0x2a642e587870bf6) (w 0xd6c084868d0832 0x3bc1b686f30afa 0xbec2cc87e101fa 0x2c03c850706d2)))) (q (q (q (w 0x169c2d4888906b2 0x1bca061c4130dde 0x1bbc10780ef8002 0xbec0cb819901fb) (w 0x826444841306d2 0x30c0c2818301f9 0xbec44484130412 0x2bc3fd40c386d2)) (q (w 0xc4c328865e81fb 0x1f7217dc3f50413 0xd621adc5930716 0xda606185010d62) (w 0x19221b6c58d0edd 0x16542bc44138a4e 0x1324215441984de 0xe2c2c98311075e))) (q (q (w 0x101c1fd8358883f 0xc6c51588450847 0xe341fd87488857 0x50633181408a03) (w 0x1f7c0a481350ded 0xd341b289d88a3b 0xc4428e834708b2 0xd621a3c37b0992)) (q (w 0xd421b2c45707b6 0xa021a8c36109b2 0x11d4134856300fa 0x1f6226cc0190652) (w 0xffc22a456589aa 0x170650183028b4b 0x115a2e5c0570705 0xdec1a645d58702)))))))))) (q (q (q (q (q (q (w 0x37616a80dc8c5b 0x4d609a814900b5 0x2302324c2490a9d 0xc441ee46518afa) (w 0x280c18043dd8b26 0x1b4e14386928d63 0x12aa37bc2c90b7d 0xdb23a4c1a308b6)) (q (w 0x2a743c8476f885a 0xb4c03082ed0c3a 0x754008815d13f2 0x6b417a862f0472) (w 0x576164823d096e 0x152230ec4f114b5 0xd621b1c48906c6 0x131400547d9862e))) (q (q (w 0x131615b87d30f8e 0x3023e3c13f00b5 0xae404d40c18eba 0x5c00a82848137) (w 0x4dc044805a802f 0x72a044c0c50132 0xcd439b81e7049a 0x63c15c8007006e)) (q (w 0x4de3218556800f 0x72e26581bf0d8d 0x79e26a837b069d 0x261219ac941051d) (w 0x134c3f5434f8fbe 0xdec09d845889a7 0x584135814c8aaf 0x3520a6c60b12ce)))) (q (q (q (w 0xc341bc40d584e6 0x21bc276827f1416 0x9ae308866c82c3 0x402186c243131d) (w 0x51c182460b85aa 0x41412f46118fbe 0x10e2082c77b0d36 0xad4342466d8186)) (q (w 0x19ca3eec7bb0d1e 0xdec2a4424b8496 0x6e267801a8fc3 0x11621f3c3e701f1) (w 0x6e43ea47e586f6 0xdf422b47d588de 0x304118437d828a 0x514099805a8183))) (q (q (w 0x58426c89ea8463 0x12ec1fa85bb09da 0xa940f141618b7a 0xf430a82fc83c7) (w 0xa6430f81e1054b 0x212407341e18566 0xa6633982b30286 0xa64089c1b70225)) (q (w 0x187a0f0c1e10376 0x7860f083730496 0x76401e86150539 0x38a0ecc1e10566) (w 0x92e15987db0ce6 0x29ac38d83e50f69 0x1c5c01481890d7e 0xa60f0825b0e3a))))) (q (q (q (q (w 0x29ac38d85ff1301 0xa4005817b0d7e 0x7840ed82b30f92 0xa612d871d0e2e) (w 0xa42b480a90d01 0x274125402983c2 0xa4368417b818a 0x7840bf817d0053)) (q (w 0x6340c8802882fb 0x1c440bd817d0016 0x51c076402983c2 0x1b241df86f482f7) (w 0x1b520bec1e30672 0x5f40144189877e 0x1f7c2ea861482fb 0x1c7a0c6c1470c22))) (q (q (w 0xacc44781e3877e 0x54c3ab81e2853b 0x7840ed82b30016 0x92c06681e286e7) (w 0x5f414e8373004a 0x13540f081db0052 0x5f616f82168053 0xacc0a788090fae)) (q (w 0x9414c414f83c2 0x76e014878903c2 0x2c06280990495 0xa6014814f03b6) (w 0xa62089c1130495 0x44c0db80c50c9e 0x1162089c1e10376 0x10f41ed86150702)))) (q (q (q (w 0x96c0c686110fbe 0xacc0be87d7028e 0xa601483c50226 0x223c12587e90c9d) (w 0x44c01480cd0b2e 0xa92014c1e10566 0x77415981d901c2 0x246a014c1e10052)) (q (w 0x1afc38d841700d2 0x222070c2c5058e 0xacc3ab83930376 0xe4c044411384ee) (w 0xdc07440898566 0x2220a7c0cd0566 0x53c005888f0376 0xacc2cb80cd0fd2))) (q (q (w 0x1d408986f48113 0x165c06687e90112 0x18b203ac6f50566 0x94c3e540898086) (w 0x22626a80888227 0xb7c30a87d70081 0xcec2f74041855e 0x134a0a7c37b0f3a)) (q (w 0x13343ea418d88d6 0x28c428a85d6836f 0x76629081ab05ae 0x99c13480170b01) (w 0x5e13f8a0b13b6 0x125c24d82210361 0x182432a86370666 0x1f9c0bc81650b16)))))) (w 0xf4c1e08019058e 0xd8c45d095e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,954832945695694908),(1,1026937271796375576),(3,70126146961678702662951015),(8,468400752277372933),(11,31435797930625203016474660),(12,974901),(13,8449568162993812078744),(17,125358554259597),(19,68614473322459135542206566),(20,106115154387097),(22,3837138964855463813125),(28,8560248627436069265541),(29,8707894635969509474406),(31,905319193217540233),(32,70125113998065867097972902),(40,905323042515001497),(41,222654191878160),(47,270245117720469509),(49,17282053283478733099583598636000542724),(51,140754468774089),(52,17249050677),(53,7932928714643803938964),(54,527425932720628156471704887444),(55,4612149943620537385004),(56,12819243169),(57,1153043565162668128),(58,100616656592982),(64,4686036000755103023164),(65,14966546581),(66,117659959255191),(68,905332388095271008),(71,14647277773618883477508),(72,4686035998005518508057),(74,562996686222671917),(77,1031423831812808851),(88,99517749108869),(89,14295515285),(93,531454995149824019),(96,562996686692458541),(97,16980599013),(101,64986551989824697889136788),(103,116561655931021),(106,9224480046622352777363),(107,8449437548707738624102),(110,4685765761687045447705),(112,7859213734912524263477),(117,6752269527286323290248),(119,116556755902524),(126,959366238043398297),(128,292768064666525749),(130,4645097700180280554031462188646424),(131,77378373754333815217905815),(132,696345),(134,990910129817165977),(135,495233748711197223085636001940),(137,7416419875081774465177),(138,14966546578),(139,38388006922701498422321205),(142,138542827675693),(145,292766963879583761),(147,1842025578270933025),(148,138551351410749),(150,314473646569893875051563532364),(151,10805829728),(153,88521357598816),(154,106114550341728),(155,4649079464413601824814),(157,10805780576),(159,10805715040),(160,8560320698775345209508),(161,869287647083921553),(162,88520954880096),(163,106113677860960),(164,106113677795424),(165,139102919499924),(166,8052366703741283899272020667547652),(167,8449572673190710648928),(168,8707917141872414662796),(170,100067035119783),(171,9224480046622017118371),(174,311998672632199914525856997417),(176,37783433323428040417968181),(180,140750441865369),(184,552159645417589404103428751436),(189,7121271958905895845984),(190,7121271975399778410649),(192,815242252061605928),(195,58035154771594431362695316),(196,117659824365620),(198,8449568162991865888931),(208,77380587633863379367034982),(210,815249400431665300),(216,2535556246632437586557112940822553),(219,968384432145981542),(220,92919941062758),(222,96218610196582),(223,100616656707686),(225,100616522457190),(226,100617059360870),(227,819752450236145826),(228,783718705347706983),(229,1108014713231712358),(231,959367887847760037),(235,257520544789345295033002434584),(236,4685941425712683933737),(243,905331288583503968),(244,70124191570778093102628966),(245,138550545227837),(246,563000536124063789),(251,131403183644834),(255,3837197511650619736072),(259,563005484933062701),(260,32039855012065095822385156),(261,6494037635399687618700),(263,98967589756989),(264,995364242830393397),(271,15053106181177134776365),(275,819752450236145829),(276,9445602261633181343881),(278,9224435015574619676847),(279,100067035111527),(280,95668317397088),(281,609136625364764877852272533606),(282,139102516682925),(284,562985691240587309),(287,3837125451857222836232),(288,37782510824071676731654169),(290,1135028615890567264),(292,11879686302),(298,106114751766686),(300,1153052360249286801),(303,1135006073687121981),(309,32040076422541273759055902),(323,12148088985),(329,68916630976875148487336084),(330,688330328327437770552456183826),(333,3837377657285250457638),(337,828762947690086502),(339,572010483352567839),(353,77380587633865029775368294),(358,1153052361860161737),(365,4648863263041232551952),(372,207990550842772254959538970628),(374,4649079464410648657936),(376,633883637795493608715499864216),(380,77682560577619534917451926),(381,2535563673064669929034303272427524),(390,31435871632023757810442248),(391,4612172464368527310884),(392,118210990497894),(395,14832738400),(396,1031441426146500710),(404,1787984580960362514),(406,74357018548586763449999413),(410,101167217803426),(412,13423403111),(413,14362927207),(415,3800484182882397790244),(416,9335106469518751998149),(417,64987621946024666032447634),(419,633894216818887559941291032672),(420,62871559102898838361587865),(421,8634121181469878042760),(423,869295894763405408),(424,4095668131704727093292),(425,8634121187518869840077),(429,999917329072070758),(433,77380034168492423705805005),(434,77379886526972643801038944),(435,1026890542417977389),(436,139103590645978),(437,125906229436562),(438,1153061709118423142),(440,8449568162991865798759),(442,1153042464644530272),(443,1031419433430794380),(444,14610384314612012646460),(445,14027399264),(446,9445732875367754113120),(447,9445804950007443751057),(448,14026940512),(449,941364485729419361),(451,125909316878540),(452,14647120165776485146642),(456,1062975417483559014),(459,9445804952208547651729),(460,869282697402032181),(461,128657156366540),(462,567036991072847916094341660774),(468,8449568162992671064166),(470,1736791),(472,8191322703126977765417),(474,1108003719121936531),(475,7859141737248580796456),(476,9076667383459068944550),(481,4612154448318535573549),(483,117110270763177),(485,99517144965164),(486,14228717593),(494,995415928602173542),(497,1108009768114151602),(499,1004423677880828052),(500,1108009767845380251),(508,3911142140323983687756),(509,121510733455456),(510,139103053766752),(511,14832853088),(514,2072769),(515,121510330736736),(516,139103053717600),(517,14832803936),(518,139103053652064),(519,8449568162992671047782),(520,16980353120),(521,9445791439210440949862),(524,9224389965831564861542),(525,9298154428528259072097),(527,968391031362732128),(529,128657693253728),(530,4612154448317998538788),(531,563005482785415209),(532,8412580083309285474341),(533,8560320692727695614048),(534,140202699612256),(535,122610244640864),(536,140202699579488),(537,122609976205408),(538,140202699120736),(540,139105000005852),(541,1144036915529629793),(543,1157564759123951713),(547,122610379268192),(548,141302211256416),(549,122610378874976),(550,141302076940384),(551,1153043565163184224),(552,999920077515260000),(553,1153043565162791008),(554,9445732885816805687392),(555,1153043564357484640),(556,1153042464845856864),(559,64684320570941040716038280),(560,147019264542846490786566762667680261849128),(563,15369789542),(566,15772442726),(567,15235047526),(574,9445764404414980137129),(577,869299743725199456),(585,68915856024422285364953133),(586,1031441426146566292),(591,17114718310),(592,9076870068534930620518),(593,9076870068534930358374),(594,563005482315653161),(595,9076843043636752203878),(596,119688268314308807794065453),(597,9076870065234516426854),(600,486445391383535689),(601,495452590638030889),(602,109962437927015),(607,75566313294082264026914918),(609,15638241382),(610,125907034874009),(611,128108473950310),(612,15638012006),(613,15637749862),(614,128106594902118),(619,69218382699329952165290086),(620,119990389093253819467735077),(621,761197407736316041),(622,562980193548214313),(626,70126146975196649444515973),(627,3984951623619828949028),(631,481942341511651369),(632,1837537374759501869),(636,69827377856604),(640,1031444725486919776),(642,1139548159443943597),(646,567040919897271695007047196794),(651,1031441426414936227),(652,68726658211932),(654,8560226105037402456160),(655,3800358068347996520473),(658,9445602259984987791520),(659,16040943718),(662,16322195845417702990692356),(663,16040452198),(665,140203773485158),(666,34088551882790),(667,69219342060636069860417682),(669,72241767348670681707782182),(672,7416419872882348507272),(682,309514329593226966059486396461),(683,1153042464376037472),(684,531485236082286662),(687,6789226070776260657254),(690,9445795925764081000544),(691,4501537032623471943730),(701,292764215905984553),(707,38388006895667805694599213),(708,37782769240621044566695972),(709,32988905807891),(710,17114783846),(713,16577650790),(714,16577388646),(720,1062975421309165769),(721,4320673225129247021761557875695652),(722,9445732885267049873504),(732,68726725288027),(736,1153027620231053408),(737,68726255165485),(738,1126015367845797990),(739,1153060609606721632),(741,941364485729673313),(743,1062975420436652180),(746,1153043561136136288),(748,140754468774108),(749,743162661684289581),(750,1736801),(751,119990499737669673026789394),(757,1153061708313116862),(758,9445804936813304217769),(759,1031441426616492230),(760,141304358510688),(761,141304359002208),(763,3837377668281373466665),(764,269902968419188923580549472274),(765,17249050720),(766,125907236135081),(768,138551350501429),(769,454896551404675117),(770,4612122903328390979609),(771,1638497),(772,216056316706820),(773,571992890830938165),(774,4612140928723895820324),(775,2393537275542229060697059556999172),(776,7121298997547969486944),(777,217706389553168),(778,106115691372688),(779,224853215133712),(780,3252489),(781,990909030104055954),(782,123315045723609250253996077),(784,262472608100382515613655293997),(785,130300651741276),(786,130306959990909),(787,3099206139966084235268),(788,3350805),(789,14228324449),(791,562985691710332969),(792,3350807),(793,824258247879975048),(794,959366236768223379),(796,3252519),(797,815249400700018821),(798,9445804952204587901030),(799,4095654622005155168302),(800,563005482449936429),(801,216061149134924),(802,257520544789376820230125551640),(803,9445795941159391469737),(804,9445804952206936744094),(805,9445723872019474489440),(806,15906586797),(808,69827377741886),(811,3252551),(813,486445941139071012),(814,71032730632416633300484259),(815,217710416576588),(816,31435797930618605476847640),(817,129208187396260),(818,968389382095683686),(819,9298023804337721360437),(820,34088551882774),(821,21103969179243074555277377280701726750),(822,16980418780),(823,990909029164671124),(824,1031441426146426982),(825,106114550341785),(826,9445881498006969516134),(828,138003005153428),(829,40878588658308655252281199112474664996),(831,7416383839136856023180),(833,999917328870736022),(835,572022030372397118),(843,8707894651364685750405),(844,1031423832416747666),(846,139651399745662),(847,7010591510958326489190),(855,100617462063273),(856,1153027620231118944),(858,1139536614101950566),(859,125357748953229),(860,1071984266945257574),(862,1062975419899781222),(864,35667370430758769427734575),(865,139103590449254),(866,129757741351014),(867,1108014716520022118),(868,968391031162069145),(873,954862638146945048),(882,129207046316134),(883,122060220588179),(884,1031441426750316677),(886,455610297135174810505186828338),(891,563009333223759917),(893,8781695123062290407526),(897,1062977070777794662),(899,4353931535042644164655),(901,8781695138458540515430),(906,125905692598374),(908,819723855215304740),(912,16980484314),(914,125906229502054),(917,1139540463868788838),(919,69217792367483099657945190),(922,8412440461270913384512),(923,1031424932129742981),(924,7933059328928937877606),(925,1062977070777671843),(928,869294245495906437),(929,1031448573777617060),(930,1031433178601300070),(931,9076870068531105128550),(932,9076870049834910638119),(933,14362542177),(934,16980459741),(935,4058752127206357917737),(936,1108014716520284262),(937,218262923395076),(938,99517145063570),(940,68916630976858103976460425),(941,9224389968582357172326),(942,46733271146515),(943,9445602257235738886297),(944,1842001386934575125),(945,130307496837164),(946,130300517498940),(947,108312969625746),(948,1071965574308085862),(949,1031445275242340485),(950,74355948493304303560368272),(951,9445881521097921052768),(952,32989040254996),(953,3984965149814423920681),(954,486445391383207977),(955,8412706199493961580692),(956,8412674674293281546372),(957,139103590187110),(958,454896551270432809),(959,1044961022799421484),(960,463904850171019305),(961,9076766468696171503718),(962,1153027620231028896),(963,100064081485887),(965,5192925808547570935605493191082080),(966,270245118056177705),(967,121504424362044),(968,4058752127205888016406),(969,117110136520868),(970,38388006891177951573278765),(971,120960574496915),(972,1108007568553976006),(973,14362935448),(974,1031441426146566246),(975,9224480048271284650086),(976,35667370430758769427669033),(977,139105000063189),(978,1108007568553975958),(979,12282388612),(980,99517815996548),(981,12148170884),(982,125909316288644),(983,1108003720128938134),(984,4686035980413466681385),(985,563006585048571949),(987,3911115109377417396240),(988,9445804950007913652393),(989,833265447134036008),(990,7859114700806403817619),(991,4686036000755103006775),(992,1062975420436652134),(993,810742502202318995),(994,7859141738347287961736),(995,95668317438048),(997,7416419876731041906841),(998,8449631219985530691716),(999,120960977641620),(1000,8449631219985866236036),(1001,125906430894243),(1003,106114751733918),(1004,128657693294688),(1006,833265441161150488),(1007,17248559200),(1008,9445804952208547586144),(1009,30240126828564),(1010,1153042464376094816),(1011,56631627382820),(1013,8560320698775009566884),(1017,1153061709319864540),(1020,4686036009554215968823),(1021,99517413482644),(1024,59380540940324),(1027,1108007568553484435),(1028,8560118009301034098824),(1029,7416419872882147139732),(1032,17181941980),(1034,106115020243113),(1035,12349513875),(1036,124809335447700),(1037,120960709206164),(1038,139102651064473),(1041,7121298991500185829529),(1043,1044961020786016300),(1047,68725651243059),(1048,14362542165),(1051,69827377856572),(1054,12953460894),(1058,129208187396292),(1059,11879653534),(1060,824254399589310608),(1065,860244157367992361),(1067,8560320698775009304709),(1069,1139531116543770772),(1074,129207985578148),(1075,562979093835259940),(1079,4612172464368527048740),(1082,1153027619291398207),(1084,14631002263),(1085,141304223744096),(1087,6161744002556537618502),(1090,16980345025),(1092,16980598910),(1093,68725584339004),(1097,1031423832416952468),(1098,138542827675701),(1101,292766964148150304),(1104,454893802491289620),(1105,562980193548214308),(1106,828761847171793028),(1108,7859195782094451409044),(1111,130300517253180),(1112,9445800448059164459184),(1113,224307486343244),(1114,1053968221517553861),(1115,869294245227561108),(1119,1245269),(1120,572025880072405054),(1121,563000534983155732),(1122,9445602264933326987424),(1125,69827377725500),(1127,9445602261633785397393),(1130,32989040255012),(1133,12214247475),(1134,1076465322825826422),(1135,131407546130650),(1137,633883636688580848761388843102),(1138,463904850171043881),(1147,1638485),(1148,633883637500336694137533497496),(1149,17248559230),(1150,9445602264933259804825),(1152,8449410519962276364451),(1155,3984965149813551734820),(1157,4612235513113774563373),(1158,4353823444802960932889),(1164,138003474981012),(1169,38387305919409498479771664),(1170,463926291654434857),(1171,463926292661215268),(1173,17181941989),(1176,1153027619761332384),(1180,7084364968207005712532),(1181,106115154485396),(1182,3837251552646923583513),(1184,12148031637),(1185,17249050750),(1186,100067638698036),(1188,9445872497404179644460),(1191,1736856),(1193,1053962173867958469),(1195,99517816127620),(1197,17249067104),(1198,101167217672339),(1199,571992890830872617),(1200,1736729),(1205,4095654622005155168305),(1207,1153027619090071615),(1211,130307497607372),(1212,15906676954),(1217,4612154448320548675625),(1219,572024230268117079),(1221,572024229194113079),(1224,124808865546388),(1229,38387305919409498479984711),(1231,3173164278886158188548),(1232,98964435640381),(1235,1031430429688012948),(1236,120960574709908),(1239,17181941996),(1240,8707908163812835491988),(1241,436884902143983641),(1242,140754468700204),(1243,959382182840967301),(1246,120960709206212),(1248,990909030104211609),(1249,60755865127073550221623444),(1250,99517748903973),(1252,562985691710357549),(1256,125905155538988),(1257,117112149655684),(1259,38387305887873854989656080),(1261,3984965149811873849380),(1267,436884902009708561),(1268,262472608100382515613655294000),(1269,14610384323408709820476),(1270,68725987041340),(1271,120960574849177),(1273,4685936901221664596009),(1274,1071984267951915110),(1276,68726657876013),(1279,1153027619291472025),(1281,12953329760),(1283,17181942010),(1285,3837377668281373466660),(1288,563007134804385837),(1289,68726658211900),(1290,6715371477258046119973),(1292,125905424130194),(1293,574464631308560197744541761668),(1294,1026919682362613907),(1300,8117526774613701574788),(1301,1031445275377049801),(1302,572025878931316781),(1304,572024229798092847),(1305,990909029164441747),(1308,128657693253836),(1310,7859263336088862007444),(1312,14610384323408374276156),(1313,564567156693471053444235296900),(1318,1031441426750709908),(1319,900812295256481924),(1321,463901001746030614),(1322,4685936917165052977193),(1323,74356059205296692592320662),(1324,314474552637028732027707572240),(1326,563005485268705340),(1331,1031423832416870548),(1332,572025879400980525),(1333,572025878931218477),(1334,1153052362061488304),(1335,8449599694786998206597),(1337,130307497607341),(1338,54429986775078),(1340,1067422939064213549),(1342,4353679326865300561939),(1343,572025879401078837),(1345,117110941868213),(1346,563006585048506404),(1348,100617461899412),(1352,3837386664484639416328),(1354,824258248618221716),(1356,12282405017),(1357,117110270763161),(1360,1031445275242733716),(1361,108314177724565),(1366,1135012670756855861),(1369,819750800968704165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76e111821b05dd 0x1fca0eec95b0ce9 0x1f920f0c5f30822 0x78e3ef8a030816) (w 0x1060df84cd0081 0x1ac2083c10705fd 0x30c3cf42178fbe 0x92e260893c8443)) (q (w 0x1e8212dca03060d 0x752133c583096e 0x9b453e4299846e 0x3c00981d2853b) (w 0x4e11b867a801f 0x74e2ce859f0cbd 0xe7a152c58f0f5d 0x16f2177c38b0152))) (q (q (w 0xe7a1b9c56307b2 0x4240014393816a 0xf9605783a487b3 0x197a24bc2d10e0d) (w 0x232c26c84750ace 0x20dc27684f304fe 0xd5c390449b8b36 0xc7405b83a089a7)) (q (w 0xe3c1c580d8816f 0xa24139818081b3 0x6060e682b5116e 0x145637784171109) (w 0x1bca290c3bd0da9 0x254c1d145158a2a 0x159e2b785a70b52 0x3a60738a4f01d1)))) (q (q (q (w 0x1f1a1cbc3970705 0x5cc13f4581825e 0x12a42dd808f0aba 0x175e11186c08953) (w 0x1ab434286c90d55 0x7d411584a28be7 0x1dd435d41f583ee 0x8ae12b86ba83ef)) (q (w 0x95e26b81bf0739 0x7b20d0c0c30341 0x27b411c855507ea 0x12ec36841ed8592) (w 0x8c422b439d8dae 0xdec4ad844e89af 0x35e06b869e8aab 0x9161ac840d0489))) (q (q (w 0x27a20c5c18b0d75 0x27e410f859f0c3a 0xdbc1ac461d8592 0x2934550838d0c3f) (w 0x60e0c186ba8c5b 0x149c2c9833713e9 0x10bc41e46378d8e 0x1f7c28e855308aa)) (q (w 0x192e1bd864a8a3b 0x176436183410341 0x9161ff82448343 0x135a1a0c2c70c15) (w 0x15fc2ac44d786f6 0x193e28586ba8ab3 0x274c19b8a190319 0x16ea0c6c38b071e))))) (q (q (q (q (w 0xb5c0404675858e 0xbd216bc59b1462 0x166c2c3821f024e 0x65435d421f85ae) (w 0x161e264870a832b 0xdb64ad843106d9 0xa8212cc2590d75 0x14241b14107820e)) (q (w 0x15621b1c4c30543 0x1044408467b8662 0x10406b46818bf6 0x274c13b85788083) (w 0x81410181d081af 0x8161388a668407 0x189a307c29d0c1d 0x1e34007846500de))) (q (q (w 0x294c140807b04ce 0x1a7e13281ad096e 0x267a358c4dd0d75 0x1be235fc51f0022) (w 0xe1c29d46c18966 0x152420683fd0aa6 0x141c2ec84cf06f6 0x133c1a643878bf6)) (q (w 0x1a72206c3cd06f6 0x1a0c152841d0ba2 0x103400d879b0716 0x185c006805d008a) (w 0xccc32a86590c12 0xcbc35f821907a6 0x2e405e855b08ca 0x1e44133849d0e9e)))) (q (q (q (w 0x12dc0e685830176 0x3634686c1035a 0x6b425b80bf0f21 0x6c1e8800c8037) (w 0xb1c34f400d8d1a 0xa6200dc00d01b6 0x207439e402b8056 0x1682022c7230e5a)) (q (w 0xda438d872712f2 0xfb41ea83ef008a 0x1c6c51587268177 0xfd4022866d0e62) (w 0x19541f680bb0c86 0x1d0c38940458666 0x10741d8872d0e3e 0x116c2318045088a))) (q (q (w 0xf1400682670966 0x6b425b81d102b6 0x90c09383cf077a 0x185c25b830d00ca) (w 0xccc32c82d305a2 0x160c24e83cf077a 0x12dc3a781ad096e 0x2bc1b588a8808b)) (q (w 0x56c3a14065856e 0xc6c03286d50fc6 0x1cb4382871f0e26 0x116c2598045078a) (w 0x18c414a807b00f2 0xf3c24e83330cb2 0x15842c1800d01b6 0x12dc3c883bd04ce)))))) (q (q (q (q (q (w 0x163c37f4045835a 0xf1437987af00cb 0x1e4424e80b9065e 0x10742e881ad096e) (w 0x156c2c180450762 0x3c031404584ce 0x7dc396400f82de 0x78427585070a1e)) (q (w 0xcc424e4063808a 0x2e602281e080f7 0x1c841fe842d0aa9 0x160c03d87750e2e) (w 0x13ac02281ad096e 0x2e428786bb0a0e 0xe1c39f406380c6 0x160c03d871d0966))) (q (q (w 0x1ccc02281ad096e 0x4cc21e406380c6 0x2bc3f2844f0296 0x2e61bd85fb0812) (w 0x116422b82b70f15 0x2e400187350e12 0x1b5c03d871706f6 0x17342fd80db0e5a)) (q (w 0x6b425b85831256 0x12cc02285fb001a 0x1044325400380c6 0x2e6022800d0bf6) (w 0x6b41c384b30e11 0x2e602284b70172 0x12dc05dc07b0de1 0xc4f980b90dea)))) (q (q (q (w 0xe0d6858300c6 0x1cf42f783bb0e4d 0x1ec38d837b0966 0x12dc2c180030e62) (w 0xe19d8045035a 0x18e10885570e01 0x45c163815d00dd 0x18c0a3878480df)) (q (w 0x1ec022800d00de 0x23941678267035a 0x137435d8583096e 0xd34015855280c7) (w 0x18c388837b099e 0x11426e86bb0a16 0x160c25b81ad00f6 0x1c3c03787288057))) (q (q (w 0x12742ad83ab0ba2 0x1f7c4ad8a5304ce 0x1140d684b70b06 0xac031872280df) (w 0x26dc3e8402b80de 0x117401540638ae6 0x1cd43c2402b84ce 0x1f7c022800d0e12)) (q (w 0x12cc167801b0e12 0x1141bd85ef11ca 0x1c0408b871c80df 0x239205cc7df12b6) (w 0x1c040a380b912de 0x12dc0d6807b0036 0x6e00680450b06 0x12400f89910d2d))))) (q (q (q (q (w 0xac037801a80f7 0x133c2a9401b8d62 0x5b4307402b86f6 0x1be132827f0ee2) (w 0x1c140a387df0f09 0xb3c232806f058e 0x6b42c188e504ce 0x1aec022800d01b6)) (q (w 0xc19d801b09ba 0xadc1a786ba8007 0xe00186cc801b 0x1bd4022814f0759) (w 0x6b405d40038006 0x1bd40018583096e 0x174437f40038d82 0xec42ad841d0862))) (q (q (w 0x114001858304ce 0x1bc0af827e8007 0x21d43c0401b84ca 0x10cc471404584ca) (w 0x2a037c7df083a 0xc4426681b70072 0x228201cc5930f06 0x25a007c1ad001e)) (q (w 0x194c03e80978c52 0xd7c2da83130ac6 0x1f9c4008017002a 0x64257845d0fc6) (w 0x4dc2ac407d84ca 0x13640d783330b3e 0x126c1bc829d0cae 0x9941de84f30c4e)))) (q (q (q (w 0x9f4509817902ca 0xf141e783d100fa 0x16e417d40b98032 0x284c05c85bf08f6) (w 0x5e4257845d04fa 0xf141e783d100fa 0xe2c3cb861a80fb 0x16409880ca8173)) (q (w 0x7cc0ac40bb8576 0x12a205ec471036a 0x58c046876109e2 0x99413f89ed0502) (w 0xb2c06040bf8596 0x4c6238865c822f 0x4ce27b808f03a5 0x7540ff82010b75))) (q (q (w 0x8fa09bc0330496 0xb24213402f805e 0x57612986ba829f 0x1aea0afc1970d75) (w 0x143c35d41638326 0x64e28886ba82db 0x1aea0cbc4ff0d75 0x83435d41af842a)) (q (w 0x13e02786ba836b 0x1aea0dbc2130d75 0x7f40fc415182a2 0x66e0fe819a83c3) (w 0x1aea0cec1fd0339 0x13435d41f384a2 0x7de28186ba809b 0x1aea0f8c1f10d75))))))) (q (q (q (q (q (q (w 0x7bc35d41f9848e 0x12e02586ba83df 0x1aea0ffc7fb0d75 0x95435d42018492) (w 0x84e41186ba841b 0x1aea10ac7850d75 0x145c35d420b8416 0x8fe53986ba8433)) (q (w 0x1aea121c64d0d75 0x1c5435d42479126 0x9460fe8aac8493 0x97a129c3770d75) (w 0x7f4107425583fa 0x97e35786ba841f 0x1aea028c0510d75 0x17f435d40b18162))) (q (q (w 0x61e0c386ba84cf 0x4a213ec1fd0851 0x11f435d412983fa 0x4c609886ba852b) (w 0x1aea14cc5050d75 0x18f435d42a585e2 0xbc618c86ba85a7 0x1aea17dc7250d75)) (q (w 0x7f43e141e983d2 0x8d611a86ba8627 0x1aea18cc7410d75 0x3f435d43338c76) (w 0xd3634b86ba81fb 0x4121a7c6490d75 0x44c35d410583fa 0x7d60fe81f48227)))) (q (q (q (w 0x122a03dc07b0d75 0x58c4e941fd847e 0xe8c0b1c1ff051a 0x1eac14441ff8cde) (w 0x8fe37782b70632 0x7c623881f109d1 0x16fc2dd835d03a5 0xc66257845d08f6)) (q (w 0xd7e34881090e21 0x18721b4c3890cbd 0x943e64127824e 0x193c41384891362) (w 0x290452e81d286ef 0xe262c585df070f 0xd6419d85090d79 0x17bc280842b108a))) (q (q (w 0xeae1bd84cf0636 0xe7a1d6c40b0749 0x4cc4f543b18816 0x23e25489f9011e) (w 0x6ba099c2c91135 0x28c12343fd832e 0x172c2a640a384e6 0x10360b689ae8813)) (q (w 0x2a42208c7df0c95 0x5742b2423b8476 0x10a60b5860c884f 0xde055803701d9) (w 0x1742055c38b0cc9 0x14c1eb867d0a46 0xb5c46582d913ae 0x1b12029c59b0afa))))) (q (q (q (q (w 0xd741fc442b8c9e 0xfe626c801686bb 0x17e2c5805f011d 0x852222c1350605) (w 0x1eec3504463826a 0x362232c2eb0576 0x171a024c04900aa 0x8f409340d990f6)) (q (w 0x17da093c1330472 0x7bc4804471897a 0xf442441c18382 0xf611880ed01ce) (w 0x6320f7c13b1015 0x131c23384bf10ae 0xe3c1d0418d8e8a 0x11f618d8537013a))) (q (q (w 0x27ba245c2c50a29 0x12a6184849b87da 0xd2a114c22901cd 0x1b942c98311065a) (w 0x1bfa188c04309aa 0xdec0ee432d8ede 0xd2e1c58a4c83bb 0x87a259c0c501d1)) (q (w 0x644a2421f8592 0x133626e86aa897f 0x1a6a26cc3ff0fb1 0x1aaa060c2510182) (w 0x119430844f18212 0x14060a3875e89ff 0x140e46d8a1504fd 0xcda282c2310195)))) (q (q (q (w 0x142e3a386fb0b26 0x206ec2c701b9 0x1c6a000c6f303d6 0x166c4c341eb8d02) (w 0x38607086d08a1f 0x14461c685a90831 0xd464f6835114fd 0x1d9228bca690df9)) (q (w 0x14de21586c50596 0x2aca29dc15509d1 0x114a113c2270812 0x14741c0805b085e) (w 0x149c09a88b507f6 0x10263ef87030a5e 0xd3228ec3e30dcd 0x6143f541f783ee))) (q (q (w 0x120c10b455588d6 0x120e15487df1262 0xe7a1a3c7df068d 0x58a1fdc38d07f6) (w 0x58a2abc39f1352 0xe5c2a441638aee 0x67e0cf820a872f 0x186176806103a9)) (q (w 0x14520eaca030731 0x1f7c28040938126 0x10c437f420b84ba 0xf5c24c866a85db) (w 0x232c2e882d90a5a 0x166c16b80dd0ba6 0x15344ad851b0dfe 0xf040ae84d5084e)))))) (q (q (q (q (q (w 0x5940bc816f02ea 0x13ac1e986f106f6 0x162c23a84ed09e6 0x376163801908ee) (w 0x6c40e9826506e5 0x13c420f85df0bf2 0x11e42c580dd0d5a 0x6427984ed08ea)) (q (w 0xf041e986f1058e 0xc6206ec16f02ea 0x1574140808d0bbe 0x148a046c2c70b76) (w 0xdb437a41b183b6 0x19d42cc859b0dfe 0xe22046c08d0782 0x23604681db858e))) (q (q (w 0x174411b81dd0dfd 0x12bc0d883d705ea 0x19dc0e9865f01be 0xa1413f8017105e) (w 0x13cc163858b0bbe 0x1bc404680dd09da 0x42400c81db07a6 0x2361d586f0802f)) (q (w 0x1bfa06ec95b0dfd 0x8f40eb40df893e 0x11a429384a28363 0xd541a941d78986) (w 0x9bc08383b883b7 0x177434041078552 0x134c140c7a303bb 0x1a44da42c78b4e)))) (q (q (q (w 0x225416282c70e9a 0xb1e0b687a2858b 0x165c06984330765 0xb5e34086fc81a7) (w 0x5e37c801707a2 0x1bcc1e983d10119 0x1bfa00bc0170212 0xc4186408d885a)) (q (w 0x6e00c801a8063 0xcda186c09d0965 0xc6603a8745074e 0x2702031c06308f9) (w 0x1a0438643538ad2 0xdb61ec86f286ab 0x1caa1b9c3d30de1 0x16540e5438989fa))) (q (q (w 0x5f6158817c8397 0x28a20fbc46903ed 0xb1446a43b993a6 0xa560ae829487a7) (w 0x1021ecc4c30825 0xae401b4041855e 0x7060c181c0806f 0x1a209c59b0ba5)) (q (w 0x15dc34c400789a2 0x7f60c181fc884f 0x1a921b1c46706c5 0xacc01e442d897a) (w 0xd1e20f8346807b 0x95a036ca3d00d9 0x1418642578632 0x10c62be85d0861b))))) (q (q (q (q (w 0x6c2219c2770a39 0x41421541b1802e 0x23e165808e820b 0x1bfa23ac5910dfd) (w 0x16b437f44798b56 0x12662c686fe88fb 0x1bfa24fc5f50dfd 0x14a437f44b38bc6)) (q (w 0x140629886fe89fb 0x1bfa28ac5e10dfd 0x10dc37f42e185c2 0xb9e17386fe886f) (w 0x1bfa171c2e30dfd 0x14cc37f42e585ca 0x148e2f886fe8a3b 0x1bfa21ac4350dfd))) (q (q (w 0x179c37f45298bd6 0x14c62f486fe8a5b 0x10f2299c5e50dfd 0x173421d443d8b9a) (w 0x15662e685ae8877 0x254a21fc5cd087d 0x44404688471162 0xdec3f284d5089e)) (q (w 0x146c33d80de8223 0x162616585888ac3 0x17b22c5c197069d 0x4fc2d2458d908e) (w 0x1cc097805a8b1f 0x12c03b407388a6 0x165e08c843a8b23 0x1f3a1d6c0a90759)))) (q (q (q (w 0x2a41d845a58806 0x169e26487e08763 0x154c22a812f0401 0x3ee02580fa8b53) (w 0x16ae03282ed0f49 0x3ca1bfc4c906fd 0x16b607a81af143a 0xe5a2d7c25d13fd)) (q (w 0x141c26182c30a4e 0x68634080c30342 0x2ae055859706b5 0xd620abc46f02ad) (w 0xd62161c47d08f2 0xa3a237c36f07fe 0x46c26b80a7021e 0x11d41708530821f))) (q (q (w 0x93c087883c8237 0x43e0a38217060e 0x14a210bc4670831 0xcb41ac44198a02) (w 0x165e06e85318586 0x13541bd87df0f71 0xb94171805a8b6b 0x11be26f846e8b73)) (q (w 0x96a1b2c23106c9 0x171e3ef82b504ba 0xf361e683c90d21 0x1f7c2e5c2b7021d) (w 0x17463ba873c8b9b 0x176615b840b129d 0x11bc2da810f117d 0x17643ef840b0de6)))))))) (q (q (q (q (q (q (q (w 0x112c20c8134821f 0x1943cc44198fbe 0x194299444b85da 0xf24393446f85da) (w 0x16e429445d98e36 0x177e22b85390702 0x178620583c90de5 0x177e06e81470bbd)) (q (w 0x137c29c850106c9 0xeec1e6871308de 0xdbc161871101ba 0x25da1b2c40b0bc2) (w 0x43c1b2453986de 0x14b423a82c0821f 0xb8447c45e1860a 0xb8c20c45e18bc2))) (q (q (w 0x102c0114419826a 0x16e4171867f0692 0x10d4181841906f6 0x43c20c85e10bbe) (w 0x187c271853901ba 0x132419d84d50a86 0xb9c296402386ca 0x1bdc2e8410f88ea)) (q (w 0xd2437b86b28693 0x132426a80230926 0x14e41b284eb07da 0x8e30f81970d02) (w 0xd2635986f70d4d 0x10d4294807108ad 0xdec06e83490b1a 0x154427583ed0d02)))) (q (q (q (w 0x1c61b2837b01ba 0x13ac1f681290b7d 0x1cf21a4c1970d02 0x65c34083490536) (w 0x1cf431787088537 0x68c167829b097a 0x1a0424c84a30a5a 0x8dc270819709c6)) (q (w 0xd941bd80dd0aa2 0xfb437b8492846f 0x8dc2e881cd09d6 0x65c34084eb00e2) (w 0x16e421a852880e3 0x15440388261107a 0xdec06e861f0046 0x20f2011c53906ca))) (q (q (w 0x8a038c529086a 0xb0c237402387fe 0x237c06e836f0046 0x8de312802387fe) (w 0x1a0411b840b0bb1 0x1cc440083468537 0x5ac20587270776 0x90c27585b50d66)) (q (w 0xd6426f89790e7a 0x1a041b783ff046e 0x102c1b6429b8536 0x8dc4bc829b0e1a) (w 0xa6e340802307fe 0xa6c2a5844d0a99 0xf6c21e84b2868f 0xd2614d84570a9e))))) (q (q (q (q (w 0x155a1b7c0050ef1 0x4321edc0b50816 0xdb41de86f5082e 0x105c1dc410d8d02) (w 0xf761ee80aa8833 0x434226c3d10d19 0x43637e86810dfa 0x1bd20d2c2710349)) (q (w 0x105c1de80a91036 0x1b32270c36d09bf 0x138434684e3802e 0x52c14c410d821a) (w 0x434340414b8152 0x13863bb83ac821b 0x14e600b82c50cc1 0x3fa086c10d0df9))) (q (q (w 0x14b2026c04d014a 0xc12052c0df11f6 0xcda2a1c26111f6 0x14b22a6c4a108de) (w 0x2dc1b945b581be 0x1bcc13882730016 0x2de27185770212 0xb0c05245d18f26)) (q (w 0x27422ecc4990b72 0x11a40c1834d01ae 0xb8423a852c81af 0x182c0e586da8bbf) (w 0xc2423882c50d4a 0x232c1f680a9074a 0x5c34686f9058a 0x72e377836d021a)))) (q (q (q (w 0xa7a238c9430819 0x524467429f85ce 0xc040fc813485cf 0x11d4083413585fe) (w 0xe042ec410785c2 0x7e606f855114da 0x3fa2c1c5831219 0x37a027c415009e)) (q (w 0x153a2f0c51b0006 0x11522a7c455046e 0xb9441e45e38966 0xadc09c8301060e) (w 0xd2422c45e591f6 0x51c114817a8693 0x46e046811a82f7 0x8a620580a909c1))) (q (q (w 0xc04270c2e50419 0x143c1a885bc8603 0x7e21a8c59b058a 0x97426581f98a46) (w 0x17a621a84d68bcf 0x17622f5c237089d 0x23ec264837f14da 0x39417680848bdb)) (q (w 0x13f4087408588a6 0x7c1ac805b010a 0xcac21a808d0702 0x3741ba845308b2) (w 0x246409d86b701ee 0x7e1d680a90816 0x7c07bc0dd0fc9 0xfc2c8805a803f)))))) (q (q (q (q (q (w 0x10d4100834f0a02 0xdec22c84570536 0xfe09d80dd11ee 0x7e205813b003d) (w 0x191201fc03f0de6 0x43e164816b047a 0x1be4195c2c90849 0x109618583c286eb)) (q (w 0x1aa41bd878f08b1 0x13d409d80dd084a 0xfc216810f0592 0x164637c80db0dde) (w 0x102c4d489c506e9 0x1a8405385910de6 0xfc2168a11021e 0xb5c06d86f90dde))) (q (q (w 0x43e34086b2807f 0xdd6380860109cd 0x14e2273c6810d35 0x22fc29cc6cd097a) (w 0x22fc37983db0df2 0x15422c8c03f0dde 0xdec009c4c90026 0x126406f84290e02)) (q (w 0x12f40b586f30eea 0x1dca214c0dd09ea 0x206c19b824b0e92 0x1b3c24c80df016a) (w 0x5ac38083750eea 0x102c27a85b1097a 0x4a1bac68f0852 0x16c28084930932)))) (q (q (q (w 0xdec3f2812f027e 0x374214840b06ea 0x12f42c8816b09ea 0x4e1aa803f0df2) (w 0x2d440d83c10e61 0x1bcc20586810db2 0x53c27380170212 0xfc37c85910026)) (q (w 0x1a841ed84f08027 0x1a9c01f8685002e 0x222406c412f8026 0x4bc216832b0d66) (w 0x1a8405a828d02b6 0x1a1400b80b709e2 0x1be401f80130d4e 0xfe02c85e88027))) (q (q (w 0x11ba02cc56f08dd 0xe9206cc47909fa 0xfec1ac8953080e 0x29c3dd828e825f) (w 0xcae06f82d2827f 0xa2c280857108dd 0xa7a1aac0dd0a0a 0x6fc3b441bb8376)) (q (w 0xa7e09d8228837f 0x74a0ddc4750375 0x16fc2dd832907ee 0xf4a0e9c75d13b6) (w 0x13cc1dd86e30bf2 0x1d74509888b03a6 0x74e1e586cd058a 0xcac0cb81930a61))))) (q (q (q (q (w 0x1cc20c9c1d3095e 0x64e0c981978776 0x1bcc0c983bb00e9 0x114a0c9c0dd129e) (w 0x364176813b09b2 0xdec2f5856481b3 0x5160a285d483a7 0x1bbc0c980dd01b1)) (q (w 0x40206cc6f90026 0x3644a74101858a 0x37c265855081b3 0x163419d80de8327) (w 0xca61bd803f0112 0x1c4a195c4bb0849 0x374194832b0776 0xca637780130df2))) (q (q (w 0x1bac36682550c05 0xdd61df873084ab 0x29c1ba81ef0e35 0x6fa0f7c2550572) (w 0xcf44938561066e 0xfc19d855e837f 0x6fc38d80430112 0x1cc4366817501ba)) (q (w 0x1504005403f8566 0x10c01b863301d6 0x6ec11883bf0e36 0x7bc159803f04de) (w 0x1bbc00983290e62 0x29c40540378df2 0x93426b403f8276 0xcac06e86f103a6)))) (q (q (q (w 0xdc17686ef0df2 0x29c1aa40eb8026 0x201c12a82b90eaa 0xe9c03a806505da) (w 0x4c37c803701d6 0xde06c86f30dde 0x3ae01b88310de5 0x3741bd878f089d)) (q (w 0x42427382c909ea 0xcac1af80eb05da 0x1be406c803709ce 0x1a0437786f30212) (w 0x36605a8186806f 0xda075c2370221 0xe4a00fc68d003e 0x36436641118816))) (q (q (w 0xa4405b801701b6 0x27e41ae83c2830f 0x13d42dd859f040e 0x12ec37841bb8592) (w 0x61c1ca81bf8376 0x61e01b86ef0df2 0x2c05e858101ed 0xe941c78755063a)) (q (w 0x2d40c3812f0222 0x4c36680b70816 0x2f601b86ef002e 0x163414d8435089d) (w 0xdec06e80df0b4e 0x1bf405e801e81ef 0x61e12f80d8817b 0x36c01b80130d9a))))))) (q (q (q (q (q (q (w 0x1bbc00f80b7002e 0x12bc07b839c83a7 0xdc1ca80130376 0x1bbc00f80170df2) (w 0x8b429640f783a6 0x160427e856901d6 0x4441d289191032 0x2d420587e5025e)) (q (w 0x74c07b81bf01ba 0xe5437780130df2 0xf1c37540eb806e 0x5c05e80eb0db2) (w 0xdc3778013003e 0xd1404240138d02 0x8a41d6845901f2 0x4c50185230152))) (q (q (w 0x1384183401f8816 0x148c00f82c1054a 0x7e0098a0307b6 0xde05382b702f5) (w 0x102c240830907c9 0x1ca042c4f502d6 0x3fc07d8099022a 0x162c1ac40738096)) (q (w 0xffc18b85e10702 0x83418382c100e6 0x148c17285b905c6 0x148c10a8a030522) (w 0xb8c03940999406 0x85450185230b72 0x1aac35086850422 0x280c29182eb0132)))) (q (q (q (w 0x2660098291003e 0x162c2a7808d06b1 0x2f62f0838104b2 0x280c17285b9041a) (w 0x148c50182150a46 0x1f74180825a81d7 0xbac501809901d6 0xd2204cc0130a46)) (q (w 0x16e41c0814505da 0x3ae0a3852305ca 0x1c6a07bc2ed032d 0x16e407b837d0792) (w 0x91422940f78a46 0x14a428d80030a3a 0x3dc181820d086a 0xa44291801f0e4e))) (q (q (w 0x7e3598013028e 0x126423c851d0a59 0x26400f84e681ef 0xb9441e80ea803f) (w 0x3ae34680130133 0x148c18185e100e1 0x1c600980eb1406 0x1a1401b86410d41)) (q (w 0x4c29186f900e2 0x1b6a00fc6fd003e 0xac436d407185c2 0x4c2918071026a) (w 0x44611585c081d7 0x148c075868b05c2 0x295a075c01f0026 0x3240be81c904ea))))) (q (q (q (q (w 0x7c03880128193 0xde01b86ca80e3 0xda097c4a50df1 0x7c291812f11fa) (w 0x1c40758013028e 0x1a8c17088fc806f 0x4c2918147006e 0x12943424037803e)) (q (w 0x1c4083868880e3 0x148c37c80370d16 0xb5c075801f0026 0x148c05e86da803f) (w 0x16e40098149041a 0x170201bc01305ca 0x1c62918435041a 0x1c4294850108c5))) (q (q (w 0xde0098523006e 0x148c01b82e10b81 0x1a94009822b0026 0x92c53a86de806f) (w 0x17b419b84ab0346 0x13d43ba898308b6 0x1454167816b097a 0x20f417082ed0966)) (q (w 0x20f42a7407185ca 0x1c43ba838101be 0x148c17285b90292 0x160c389407189ea) (w 0x15b425581a30496 0x12642f6852d066e 0x148c2f087750cb6 0x1c40b584bd09ea)))) (q (q (q (w 0x12ac0d1824a817b 0x14b419b86df0ada 0x1dd424c80df0bda 0x10d4176883d017a) (w 0x1c40b584f50a46 0x37a05ec6f90026 0x2f4075c5290eea 0x4c03884f50a46)) (q (w 0x71422240bd8df2 0x13242b683370956 0x1dd40fc80df014a 0x148c21a82ed107a) (w 0x1be4009807109ea 0x7c01b80bd08ea 0x4c291807101d6 0x1be401b84f5003e))) (q (q (w 0x3fa00fc6fd0d4a 0xde02580fb0106 0x1dc0ef83fd06b1 0x12c01b8447062e) (w 0x1b6c32086cc806f 0x52417287d7006e 0xad4170808d0b72 0xb9c37c8013003e)) (q (w 0x4c2dc8523003e 0x1c627e87d8806f 0xe042a784550b1e 0x7c17287d70a46) (w 0xdc00985b90292 0x97429185c0806f 0x1bf400f80370026 0x7e0f985c08027)))))) (q (q (q (q (q (w 0x1774009c6810025 0x117424c8578806f 0x25c459407788b6 0x282c4f68269002a) (w 0x13b4279877d050a 0x12f4162816f10de 0x1be41ca86cd0107 0x23637780370026)) (q (w 0x1da04bc33d06dd 0xc541ac847f08f2 0x1bc41d085a50612 0xccc0ad800b012e) (w 0x58c37c84bd051a 0x181a03bc0fd015e 0x58c03b87ab136e 0x2bc37c8013029e))) (q (q (w 0x25e057855680ef 0x2343778077006d 0xde35286fd0d1a 0xdc03bc3d10025) (w 0x23624c85b4806f 0x2f64448943140d 0xc443824037806e 0x126c404876681d7)) (q (w 0x10c26a87cb0f8a 0x6944ab828c81f7 0x16dc2d9816081fb 0x4be1e586cc820f) (w 0x11ea09ac4a908f5 0xfbc2ad859d0412 0x16fc2dd817907ea 0xe5409782c510de)))) (q (q (q (w 0x1f40d941458d1a 0x40431c829d05a2 0x5e446183870c4e 0xb14417827f02ca) (w 0x1b341ca81cd0032 0xacc089407d8796 0x1f4080c6db0de2 0xb14417827f02b6)) (q (w 0xe1a03ec3cb0d9a 0xb1403e85b307f2 0x5141ca83cb0d9a 0x1f62ee868d079e) (w 0xa740d184db03c9 0x126406f874700f2 0x5e40b287710c4e 0xe540ae83d302b6))) (q (q (w 0x40200cc2c50032 0x16ec2ae827f02b6 0x1bc200cc2c50032 0x20bc36d82b301f6) (w 0x6423b83d304fe 0x12bc256815d058a 0x1a341e586cd0976 0x4c37c85dd00fa)) (q (w 0x6637e86ef006e 0x36c01b818709c5 0x6408486f3016e 0x1c0200cc4710dde) (w 0x170c37e407d81d6 0x1be400c82870d9a 0x170c34440eb806e 0x5c36540fb89c6))))) (q (q (q (q (w 0x9c1d041018d16 0x1882013c38b0b0e 0xb244f68a5d1426 0x1bcc195835e8227) (w 0xfb418483a4828b 0x51425d82070786 0x2dc155806c8293 0x2d40a486910dbe)) (q (w 0x9c3a5406d828a 0xf0a013c0b501be 0x167c2ce83f50412 0x2a142dd86f702ee) (w 0x9c25782c909ea 0x1b419e862b072a 0x3ac37e80fb0226 0xdc00986f90dde))) (q (q (w 0x16944a940198032 0x2f400c40278152 0xde054880a8033 0x19cc2a180c900b5) (w 0x16e15882e108ea 0x4fa036c24f0609 0x24c14240bd85d6 0x127c50340938916)) (q (w 0x1bf2064c0191112 0x1be406486cd0f66 0x3ee09e85b881d7 0xad412e852505fe) (w 0xbfc07d83068227 0x23ec08986a481f7 0x1bf2075c0eb0032 0x324075816b150a)))) (q (q (q (w 0x50c1c140eb8df2 0x9740c98a6d0bda 0x4c47d84cb01be 0x1c6a089c0eb0032) (w 0xb9441e85ed0732 0x4f606f8499014a 0x29b412e890b0d65 0x12ec09e85990586)) (q (w 0x4f606f88fb095a 0x5d409e85890df9 0x1c440548112827b 0x19e404641138d52) (w 0x1aac17285d90152 0x17b412e883d04c2 0x23ec37c84bb0226 0x23607580df0032))) (q (q (w 0x44e16585af0d65 0x37c2f6825d0d49 0x276c27a86fc8287 0x23ec09e808d0226) (w 0x1be40ba80eb0026 0x23606480190272 0x1a4438d80bf0dbd 0x177c172883d0bda)) (q (w 0x37c47d8499014a 0x29b412e86a8814b 0x12ec05282c30286 0x44e06f88fb095a) (w 0x44c09eca110df9 0x1be407580190026 0x4f2046c08d0192 0x32437c808d097a))))))))) (q (q (q (q (q (q (q (q (w 0x23600c85e50d9a 0x64064c4050df9 0x4c046844c81d7 0x3d41f08878811b) (w 0x7401080e301fe 0xa241478271033a 0x7615b8139014e 0x16e4106804b0b59)) (q (w 0x86046801905ca 0x19a2071c1f313fd 0x128a089c53505d2 0x4f624c846d0a3a) (w 0x50e07d81390601 0x50c07d81f30d09 0xaec352414391f6 0x640a1868d0032))) (q (q (w 0xcfc0074143811a 0x542007c16f097a 0xbdc010804b06ae 0x23400c85b905c6) (w 0x640e684eb042a 0x5bc141808b011a 0x21d2010c6f90286 0x541f981130456)) (q (w 0x4e40108481061e 0x1b6c0b788db0506 0x12f400c82b1011a 0x1be40a1801301d6) (w 0x1a34366801911f6 0x23ec11580fa802b 0xf440468019002a 0xedc35540138026)))) (q (q (q (w 0x60200ac3cb017a 0x543428693016a 0x1a3200ac2eb0fba 0x4e00980190bca) (w 0xf9a00cc2b50d49 0xc8c0ff40218806 0x4a045c0b5082a 0x434377401380ee)) (q (w 0x236064801300ef 0x86055802106b5 0x4c0468a6b0df1 0x2f620286ce8157) (w 0xa3a055c0ab0d99 0x3ae0ad816b0032 0x2342cd890b0df1 0x28b437740fb8026))) (q (q (w 0x44e04680130df2 0x50e05380b50d25 0xad445b81cf0da5 0x7434941458286) (w 0x2ac07d8113028a 0x1a541c585a28293 0x3ac34283bd097a 0x50c0a28149003a)) (q (w 0x1be404684f50026 0x76055811301f6 0x22dc15a895d0ea9 0x761e8801c811b) (w 0x1aac3428a9b0d45 0x3ee1b3801281d7 0xb5a0a1c5c70155 0x7401f4145803a))))) (q (q (q (q (w 0x1c0201fc0ab0572 0x4c1ca836d0962 0x28f414941498df2 0xfc0a486f3015e) (w 0x51427a80ab0572 0x9f440041498df2 0x1be427a814901f6 0x56c09f4149828a)) (q (w 0x1c0425d830b0902 0x13d4055839506da 0x4fe0a280130df2 0x1bcc0578a3d0761) (w 0x73415c803f027e 0x114201fc01d0156 0xfdc09d84ef02e2 0x7427c83ed07e2))) (q (q (w 0x4c2be859b09ea 0x1a9c37c84bd028a 0x524009839506da 0x4fe00e837b007e) (w 0x10f43a881191385 0xeb41a98451004e 0x13241bd813b0816 0x1bcc05783fb083e)) (q (w 0x740a480ab027e 0x21437940278026 0x1a9c0138701120e 0xfc21680fb04fa) (w 0x13d400e80ab0d1a 0x50c013c6f9028a 0x172c055403f803a 0xfc00e80270fbe)))) (q (q (q (w 0x78c4b040278d1a 0xdcc00e8113004e 0x4e401b401d804e 0x146c20940278576) (w 0x230420e8452806f 0x102c00f8a03059e 0x4c2be87df003a 0x5c377403f85ae)) (q (w 0x61a042c6cd0d1a 0x7404286ef016e 0xa7c042c03f0d1a 0x3ee1fd83588157) (w 0x1f9c0ad887f03c9 0x1b32089c45d095e 0x214055801d00a2 0x1440e580fa80a3))) (q (q (w 0x44c0f4800b013a 0xcbc1848315063a 0x1354021808903ce 0xfc2be80850156) (w 0x7400986f902ba 0x2a8c4de403f8d4a 0xdcc34640439352 0xa7a042c1e300a3)) (q (w 0x1bbc042840b0822 0x2141ca8538810b 0x741ed86f9007e 0x21628d834e807f) (w 0x1bba044c5c70d49 0x253a055c03f06da 0x3436640fb807e 0xe6400e8a0301f6)))))) (q (q (q (q (q (w 0x4c05582d71406 0xf14006c03f0de6 0x2ae2ee800c807f 0x1bd207dc3bd0019) (w 0x4c1e786f10042 0x2ac09c80a9001a 0x52a010c68d01f6 0x3ee05484170ace)) (q (w 0x216c1d1856f0531 0x2a407f80fb0d6e 0x3ee20b801d0272 0x3e37c800f0db5) (w 0xbac007823f0d99 0x2ac01080a9003a 0x1a1c03f8368801f 0x1a9410982cf052e))) (q (q (w 0xfb427c851909e6 0x4c1de8139007e 0x1fe00e86f9001a 0x13452180270d49) (w 0x9942b1838500fe 0x2a4027858508ba 0x166c37c801d0272 0x1d6407640278026)) (q (w 0x1a8423286d50716 0x1bb2027c0a90272 0x1acc15d8213059e 0xef4027802704ca) (w 0x2a400780150db6 0x7401f800d0272 0x8405580130b0a 0x3ec2ee400f8d1a)))) (q (q (q (w 0x1a4a00ac00f001a 0xfc0078015046a 0x240cf400f803a 0x3d420180f3000a) (w 0x185416f804b01fe 0x24ec11582fd05ba 0xac401480ab0152 0x1a34007801d0272)) (q (w 0x261e8800c800b 0x1074210835b0d59 0x4b4354800d0026 0x15f437c84ed020e) (w 0xfd41f780130b36 0xfe432f400f801a 0x1be427681070b6e 0xfbc009859b007e))) (q (q (w 0x1b3200ac00d07ea 0x2400240219506 0x4c086870c800b 0x1b3c3fc86ca804f) (w 0x1a9416983cb0a36 0x3421f857d003a 0x13e00280270026 0xf4c36f83110dc5)) (q (w 0xb4c28d850f00fa 0x4c006843f003a 0xf4c351407d804e 0x12ec23b807d0d4e) (w 0x232a03ec6f909d6 0x13c03e80150c02 0x4c27580090d1a 0xbca027c005004e))))) (q (q (q (q (w 0x110c20984610436 0xfd424d898b0612 0xe41ce84f907de 0x1b2c16a83bd0daa) (w 0x7435283cb0d9e 0x15f437c803f0de6 0x14013859b001a 0x29fc00940398026)) (q (w 0x1a3401c80270dde 0xe602780050012 0x87413680110299 0x18fc32f84970352) (w 0xb54209868712d6 0x4c2be800d097a 0x1b6c37c84f309da 0x1401c86ef004e))) (q (q (w 0xb5422086508073 0x2434680970d96 0xe427c8a7f07da 0xfc379801d0dde) (w 0x4c0028027001a 0x13e00286ee8073 0x152c26a83cf0da1 0x1b2c16a84130a36)) (q (w 0x1a9402783cb02ba 0x3421f857d003a 0x24346802709d6 0x1bba03ec013000a) (w 0x1f400a88cb058a 0x1be401c84af0026 0x266a03ec005004e 0x249452a89230062)))) (q (q (q (w 0x76400686f905aa 0x1f437786db0026 0x1401384ed09e6 0xc637c8039095e) (w 0x24346812f0d49 0x4d4346407d803a 0xfc379800909f2 0x117400280270026)) (q (w 0xc437c8039095e 0x25c2b880d88063 0x1a40b686cf0b92 0x16c420b810d1292) (w 0x1bcc00e80130062 0x296200ec03f000a 0x344af89e7054e 0x1a92018c0130df2))) (q (q (w 0x2a244d04039878e 0x2434680a90062 0xfc379804f00fa 0x260028027003a) (w 0x174131876d001d 0xb3c029827f1196 0x13cc27680130102 0xfc00b8083058a)) (q (w 0x11dc2ca86f9001a 0x54465400d8df2 0x32007c013058a 0x5c346800f095e) (w 0x1bcc37c8009009e 0x14013801d007e 0x2453f804e801b 0x140098027001a))))))) (q (q (q (q (q (q (w 0x242d880768013 0xd0a002c0050026 0x1ce4066830d0546 0x12004c0290562) (w 0x2d44d3400d88e6 0x3e35286cd000a 0x2acc19b84370281 0x14cc02b826106fe)) (q (w 0x176416184a30942 0x76c24c80df11f6 0x4e00284670986 0x193c11584090a95) (w 0x5600287df0986 0x2a00ec2fb0009 0x65405182470a1a 0x9e002859b040a))) (q (q (w 0x7dc537808b1471 0x91c05182050016 0x22d2018c005016a 0xa341d1876701e2) (w 0x18dc253856b0ad2 0x1bc426081370346 0x3e410284670986 0x102c40d83371406)) (q (w 0x2d43ce80270b36 0xf440e68013000a 0x24e2007c00f0d9a 0x9e0028195016a) (w 0x3f201fc0b70519 0x119c2638857031e 0xb243df404f800a 0x2d402786a70d46)))) (q (q (q (w 0x15e30286ee80a7 0x14c37787870c5d 0x14e00786cd003a 0x2d406d804f004d) (w 0x13e05a804e80bb 0x13c35382410d45 0x131c06f84a0809f 0x1a94002849908ce)) (q (w 0x102c3ce881b066e 0x1402e80b5009e 0x76c3a88596809f 0x1424c84670986) (w 0x1e7440d833700ef 0x17402780570816 0x1b340298005016a 0x130c331400f801e))) (q (q (w 0xe3c207404f800a 0x12843ad8579066e 0x130c06f81db0586 0x14e002849908ce) (w 0x12007c00f0df9 0x924002405d85e2 0x31c0de872e80fb 0x2ec07380cb0fae)) (q (w 0x1415d80a90272 0x2062f3801280ff 0x10ac0ed82270945 0x119c261864f01be) (w 0x12041c0050932 0x3c346808b898a 0x1ea414540978d9a 0x1417d86cc8147))))) (q (q (q (q (w 0x63c04d80a28157 0x119c26388570572 0x1a9a051c005015e 0x1ec437740bb843e) (w 0x1b7205dc0a30176 0xd1a05dc0bb043e 0x108c31b8527038e 0x5040cc81850772)) (q (w 0x1e7405184670986 0x2ec00280af07f6 0x3c04b868d0156 0x1ba400540978d9a) (w 0x14c2bb827304e2 0x2bc1d440ab800a 0x25c05540bb800a 0x1bf400786cd0d1a))) (q (q (w 0x1041578256801f 0x11f408d4041800a 0xfa41ac40978a46 0x1d4404e80c50f7a) (w 0xcdc1a6803b0f4e 0x130c0ed82f10c9e 0x2ae002859508ce 0x211431640cb8012)) (q (w 0x14261831b0f82 0x39e18d800481b3 0x12076c18f0009 0x134400240f18a0e) (w 0x3e6327800481e7 0x1207dc77f0009 0x11ac00240fd88d2 0x41e248800481ff)))) (q (q (q (w 0x12086c48f0009 0xc9c00241138912 0x46e24280048233 0x12096c4870009) (w 0x144c002412f8642 0x4fe1928004826b 0x120a1c5090009 0x133c0024145863e)) (q (w 0x52e0c280048293 0x120a6c1990009 0x5fc002414f8322 0x576246800482a3) (w 0x120b0c4fb0009 0x209c002416390ae 0x5ae361800482cb 0x120b7c4e50009))) (q (q (w 0x1f4c00241719432 0x5de10c800482eb 0x120bcc9790009 0x28ac002417b8ec6) (w 0x5fe45a800482fb 0x120c0c6e90009 0x173c00241858d6a 0x63e1298004830f)) (q (w 0x120c8c4950009 0xdac00241938e76 0x6663b58004832f 0x120cec2670009) (w 0xa54002419f859a 0xee01d8004834b 0x120d4c6c50009 0x2a8400241b38986)))))) (q (q (q (q (q (w 0x6f633880048377 0x120dfc4670009 0x1dec00241c58722 0x19e0338004838f) (w 0x120e4c7430009 0x1cdc00241cb8b42 0x74e4228004839f 0x120efc3710009)) (q (w 0xf64002409b8136 0x5060a0800483c7 0x120f3c4390009 0xa840024007800e) (w 0x30e061800483d3 0x12082c1050009 0x88400241ef8f82 0x7e6213800483ef))) (q (q (w 0x120ffca4d0009 0x60c00242078c5a 0x7f60fe80048307 0x12104c3630009) (w 0xac002420d869a 0x6560ca80048057 0x12109c2470009 0x57c002418b8316)) (q (w 0x1ee03d800482bf 0x120e0c1c10009 0xddc00242158696 0x18e03180048433) (w 0x120c6c18d0009 0x10ac0024205840a 0x87643280048437 0x12110c6470009)))) (q (q (q (w 0xc6400242278aaa 0x75e0eb80048453 0x12116ca6f0009 0xeac00242358812) (w 0x76e0ed8004846f 0xd4211fc5370009 0x35c002400d801a 0x85e10b800481af)) (q (w 0x12120c7ad0009 0x31431a40058342 0x3160e783eb0016 0x572010c021001d) (w 0x18d20d0c119029a 0xfa400583df1466 0x74c4e98359042e 0x9bc2ca80e7044e))) (q (q (w 0x6fc0d981a103b6 0x1a3402b8038839f 0x1e541ea83588073 0x206c19b81290ea2) (w 0x741ca80b50816 0x16540d981bf03b6 0xe600e81cf0072 0x564027852f03c1)) (q (w 0x6fc0a581c30d72 0x13e00e81b304de 0x31419b87510ab1 0x2bc05d82ad00d6) (w 0x13c4e98039042e 0x16540df81b30342 0x1bf4137805304de 0x3e00786cd0042))))) (q (q (q (q (w 0x6a2010c05d00a1 0x840078a6909d6 0xe40ad87188073 0x8637e8021001e) (w 0x39421d805500f5 0x164c06388070b4a 0xef409c86f5013a 0x8340c180150016)) (q (w 0x17407c821b00fa 0x166c11f4039837e 0x1b6c01c85db009f 0x5f201cc021001e) (w 0xe437e405387ba 0x1bbc16287be8073 0x1b8a02ac039001e 0x16f41f682ef001a))) (q (q (w 0x15433386dd043e 0xe42cd8021001e 0xcdc0b88232801b 0x15a41c781bb0236) (w 0xec420583ad05de 0x3402780a9037e 0x182a006c021001e 0x34375870d058a)) (q (w 0x142a006c00f0072 0x58c03c800b01be 0x27b4342808f0996 0x137416580bf02e6) (w 0x6fc0de821b1146 0x4f201cc00f001a 0x5fc23c851d0a76 0x62c0df82430226)))) (q (q (q (w 0x228c0c58012809f 0x3c006803902b6 0x56c1e986ee80ab 0xe600780550072) (w 0x15616589ed00bd 0x20201cc0390db5 0x15e202bc039001a 0xcdc2d582c3010e)) (q (w 0x4bc4e9800b00ee 0x58c50d815d0372 0x6f424c81bf0996 0x5c2bd868480bf) (w 0x15c15f805f0dde 0x34007827b0436 0x20436e40578072 0x9ec02b805f8202))) (q (q (w 0x15e01c800d001e 0x37402782c30659 0x13e0df81b303b6 0x1ae02b8039001a) (w 0xe402b85db00bd 0x3c13d800d00d6 0x13c10d40398b62 0x15e06182c6809f)) (q (w 0x2f202fc1c70041 0x30c36a875b016e 0x2352035c0ed037e 0xef403580778916) (w 0x24a035c15b072a 0xe5403586cb0202 0x17c34680ed02b6 0x5aa035c02100ae)))))))) (q (q (q (q (q (q (q (w 0x1e618981530ece 0x1e43ad80770da9 0x56c0618395037e 0x17c02b86db077a) (w 0x1062035c02100d6 0x17c035814d0296 0x8601086810042 0x29202fc17b03dd)) (q (w 0x5c386817908fa 0x7bc02f806b8d36 0x10dc19b405f867a 0xe5c29984a102f2) (w 0x37c0d982090586 0x1de24c81bf11f6 0x5c386802100be 0x20401c869b001e))) (q (q (w 0x1a6c00780170e1a 0x1201cc0210072 0x1e60c2805f9286 0x145a010c0210072) (w 0xe602e81ef09d6 0x1bc412581a305f1 0x60c3b386a501a2 0x6cc10d811302b6)) (q (w 0x8343d380410b2a 0x10cc0bf407b837e 0x60c29387670103 0x76c10d83970226) (w 0x21e2ca81bf0366 0x84007803900f6 0xd6405085a480f7 0x6cc0ed87510076)))) (q (q (q (w 0x1ec19b8595037e 0x3e400780390042 0xe404886fc8073 0x3c00b86ef001e) (w 0x5437740398d1a 0x1ee00780170072 0x44c35c83130ecd 0x6cc11a823f011f)) (q (w 0x166c020827b037e 0x20419b409194f2 0x16540df81ef0226 0x5c04886ee8103) (w 0x3c010807b0dfa 0x6a201cc68d0072 0x6fc0d98235011e 0x2c13b81f680f7))) (q (q (w 0x5b4106859513a6 0xe6c2e2408f837e 0x9d40e181830262 0x23e061808f02ee) (w 0x85c1c78197038d 0x83c17a40918186 0x1a843678125047a 0x30c0c684050122)) (q (w 0xe4010868d011e 0x7dc05b86ce811f 0x24e1ac838d0a22 0x23e01c808f0d01) (w 0x28600b84050ddd 0xe601c868d011e 0xe407c81ef00ed 0x3c00b86ef002a))))) (q (q (q (q (w 0xcf403581ee802b 0x3c01c805500ee 0x9ec03d406b802a 0xd640a180210082) (w 0x25c170852301ee 0x3c03580210072 0x3c00b86ef002a 0x7bc02f40158d1a)) (q (w 0x24a00bc039002a 0x101400b813509a6 0x543468595037e 0x5434680a10042) (w 0x5e00680cb002b 0x860d483130075 0x2401481ef066e 0x5c53c827b002a))) (q (q (w 0x2637e800d001e 0x2ac07c805d010d 0x24006843f002a 0x112422385528013) (w 0x60c1d982010172 0x86c066838b01a6 0x16540d980ab01f2 0x260068009002a)) (q (w 0x5e00a80630451 0x39c0f7849b0c45 0x13ac0104039802a 0x75a01dca69066e) (w 0x5041ac819b0386 0xecc0c087a707c6 0x165400a80cd0716 0x6cc0df81db002e)))) (q (q (q (w 0x9ec01c803b0083 0x2437e800f002e 0x1740414009801a 0x24027800900fa) (w 0x18c03f8336801b 0x37c0d980130942 0x4e24c8015037e 0x39c0f7849b115d)) (q (w 0x240094039802a 0xd6409684e88027 0x201c1d084370282 0x55c0fa8279013a) (w 0xb0c19b838b0eb6 0x6cc0ed84a10946 0x126400a81bf01be 0x3c13d82510072))) (q (q (w 0x3400480130dfa 0x4e012819a801b 0x83406b80810015 0x86c35c84a10586) (w 0x37c0d981db01f2 0x340048499037e 0x6f400980d8804b 0x1ae42508041066e)) (q (w 0x12640df80df0366 0x94007827b002e 0x12004c009001a 0x15c004400580d2) (w 0x3e0c28008801b 0x2402980050d99 0x4c06a87a88027 0x164c1c5875b0302)))))) (q (q (q (q (q (w 0x240618015037e 0x148400780048027 0x18da002c0130012 0x1722009c38902aa) (w 0x4c1ac40258186 0x6cc0ed80250802 0x2ec00481bf01e2 0x1600280150146)) (q (w 0xe7c22f804901d1 0x1434040138332 0x2b411640058012 0x1403c8008804b) (w 0x9dc012800a800b 0xe3420085c503ee 0x562ca80c3002a 0x960df80430eb5))) (q (q (w 0x9419b87210041 0x5400b800d0186 0x105c0078009000a 0x244004400d8012) (w 0x6ba002c005001a 0x360b28009819e 0x712007c3990de5 0x142ee401581da)) (q (w 0x67c13085d8802f 0x8606f88fb0bda 0x5d4139816f0015 0x9615a8815011a) (w 0xe637782c501dd 0x1403e80950de5 0xee36686fd11b6 0x6fc06f80dd0a99)))) (q (q (q (w 0x7a416140418932 0x1040df80df01ba 0x8ac07c85528083 0x1b3a021c7df06f6) (w 0xe601c80050002 0x3e418188dd0a95 0x166c0d987df0456 0x280c00284bf0e4e)) (q (w 0x75437e4049802e 0x12600b86cd0092 0x13e37084cd0e4d 0x12402781170df9) (w 0xe401d80050d9a 0x84020403b800a 0x169a010c0170366 0x12606f80dd01f2))) (q (q (w 0x82027c1b30081 0x12402740218076 0x1f9401185a68093 0x4ec02780df01ba) (w 0x1bcc02481090182 0x5c01d86cd0042 0x3e40064021800a 0x67c0f18596801b)) (q (w 0x6cc06e804106f6 0x4a441b402381be 0x9400e801509d6 0x3ba00ac0210996) (w 0x943868109020a 0x1c9c07684cb039a 0x560108015000a 0x1734012c005129d))))) (q (q (q (q (w 0x1060ba89408077 0x1bba00ec01d0041 0xec002812901de 0x7400b8021002a) (w 0x9cc04f8212802b 0x5c00a8022803b 0x41a00ac0170d02 0x8a010c14502be)) (q (w 0x140074017802e 0x1bf436680250272 0x3c0028038801f 0x104144400f802e) (w 0x9200bc26f0552 0x77400780151532 0x1543464005800a 0x3fc0c181c8801f))) (q (q (w 0x8e0bc81ca802b 0x8a012c573071a 0x1054201835901fa 0x39c05980250746) (w 0x1b3400780148047 0x7e2007c6fd0046 0x2d40c84015871e 0x3e1e286f3001e)) (q (w 0x5240c980210015 0x2c4005402181f2 0x8e00e857501fe 0x2a40c381d3040d) (w 0x1bcc01cc14901ce 0x13e2007c00f078a 0x1425b88cb0406 0x16c47d806c8077)))) (q (q (q (w 0x1417082b10052 0x1060a480428053 0x1b3408b82370de5 0x3c16b800f0082) (w 0x102c05a81ba8083 0x115421781788087 0x15242a8829b107a 0x52436d80030a36)) (q (w 0x14501837b0fbe 0x3c02084830112 0x3c2ff8066801f 0x8bc02381e4801f) (w 0x6bc08c81b50096 0x3c07c819d0316 0x32020c00504ba 0x3c0f9818b01e6))) (q (q (w 0x11e0078606801b 0x1b42024c00f0de1 0x104006404b8312 0x23ec1158044801b) (w 0x18540064041800a 0xe0407980e3003e 0x502006c7df034a 0x102c177401f82a2)) (q (w 0x3600686a4808b 0x42c135404f808e 0x146c21885d307ae 0x27e41b084eb0a96) (w 0x166c16585bd106e 0x1bf4029c0050afe 0x97407987df0d02 0xfb4037845280ab))))))) (q (q (q (q (q (w 0x1acc2cd82cb1196 0x1b342bf8a0300aa 0x13c02387df0d02 0x9740294055800a) (w 0x15439886ad01e6 0x11c3ef86810d9a 0xf34349404f809e 0xe9c3cd405386e6)) (q (w 0x152a02ac00f009e 0x15fc53484eb006e 0xaec30882cf000a 0xde3ef80f304ba) (w 0x3c01b83bf0d51 0x1aca006c6cd001a 0x154340800d0416 0x212006c047009e))) (q (q (w 0xb7c30a85d30702 0x170407c87df059e 0x14201bc7df0456 0x214c36d404f801e) (w 0x8ac01b85c111b6 0x15fc36680050fbe 0xea01bc0050b36 0x15fc037845307da)) (q (w 0x6b43ef859b028e 0x1b440c480050d96 0xdc3ef8169001e 0x1f7c0b488da8077) (w 0xdc01d816710ce 0xb5c027800d008e 0xd942f1400d808e 0x16e41c082210aa2)))) (q (q (q (w 0xde12e8523001e 0xce43cd844b00a5 0x148c088403b800a 0x11c006803a809f) (w 0xdc27f403b801e 0x51c0e680f304ba 0xbb404c852880a7 0x1a842f083bf0daa)) (q (w 0x3c368852300a6 0xdc46240538d96 0x51c29180f30576 0x102c02086aa806f) (w 0x16e417180730422 0x148c17586db009e 0x1a92020c037028e 0x14c01b804109ba))) (q (q (w 0xdc02082cb0a06 0x11c01d800d00a6 0x13e34087308083 0xbb40328059075d) (w 0xc28d83bf009e 0x1a04375404f800a 0x7ac01b810f009e 0x14291800f0672)) (q (w 0x11c01d800d0082 0x3401d81470052 0x24086400d808e 0x5d40cb83348013) (w 0x3400c800d102e 0x3e411580088033 0x8c0ca800f0062 0x4dc3464009801a))))) (w 0x6b402484b90b36 0x1400c86db0012 0x26064800d0116 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135023666410545217),(1,60480052191273),(2,102),(3,815244451555352679),(4,12953501823),(6,1581236),(7,1646785),(8,468400752277372933),(9,36558110847163277778099714061788938386),(10,117112149811348),(11,12953510069),(13,25994118978730491717664792),(14,12147908652),(15,8560307183578080682147),(16,110513066491948),(17,15235194924),(18,14295916745),(19,7859177766045801971756),(21,1153051260469248096),(22,3837138964855463813125),(23,3837125451857222901777),(24,14295670828),(28,14295834777),(30,6752292050231859773536),(31,815241702440181785),(33,117111478722656),(34,118211795427424),(36,1581128),(37,117661167419444),(38,990879889220476972),(40,1638552),(48,20937592543553152504557237182979645470),(50,16577650814),(56,1076481821607182432),(58,100616656592982),(77,99517144965267),(91,12013019161),(97,2072827),(103,116561655931021),(110,17248010336),(112,7859213794286621958205),(117,6678478005603368501272),(118,12148088997),(119,116556755902524),(120,2072813),(121,1908905),(124,1941548),(125,127558516908076),(134,129757540286628),(138,14966546578),(139,68725181423661),(142,138542827675693),(145,292766963879583761),(147,4612122903329062101033),(148,138551350501421),(150,15906414757),(153,562985690569449504),(159,13758931077),(160,1044959372995371172),(164,1908937),(166,12148056197),(167,11342749829),(168,11342749859),(176,1941739),(191,128657491927237),(192,117112082473093),(197,11342749740),(199,90170557825068),(202,12148056108),(204,120960574496901),(215,1062946280089681964),(216,3837355148633499344937),(219,1062942981554798636),(224,824256600089059372),(236,4685941425712683933737),(238,2072788),(239,959377232891158631),(243,16980590812),(246,563003284097785901),(248,9224444023324233981996),(254,1044959372994961452),(255,117112082866324),(256,11879563308),(258,12148039828),(266,118211795820692),(268,1044952224692903980),(270,15771967652),(271,572025878662881325),(280,95668317397088),(283,14295834720),(284,562985691240587309),(285,3837386673830488252424),(288,15234908292),(296,1135012663307706413),(320,16980590828),(365,4648863263041232551952),(375,120960709206169),(412,13423403111),(416,572025876515315765),(419,1071984269495500896),(444,14610384314612012646460),(445,14027399264),(470,117111142948960),(472,117112082473056),(474,1108003719121936531),(485,99517144965164),(489,35737819324452),(509,120410818642016),(511,14832853088),(517,14832803936),(518,17181941804),(525,9298154428528259072097),(538,122606217838688),(549,968391031161602144),(550,1245281),(555,1153043564357484640),(556,1153042464845856864),(602,109962437927015),(623,139102516355169),(625,12080128025),(655,3800358068347996520473),(722,14698586260),(724,633896635297761134148405952556),(744,959366237438615577),(747,4353900032388126728239),(750,1736801),(754,106115020038270),(761,59848580335907143879557144),(777,217706389553168),(780,3252489),(791,562985691710332969),(832,2072672),(868,968391031162069145),(891,563009333223759917),(937,218262923395076),(971,120960574496915),(987,3911115109377417396240),(1006,833265441161150488),(1036,124809335447700),(1037,120960709206164),(1047,68725651243059),(1075,562979093835259940),(1101,292766964148150304),(1106,828761847171793028),(1147,1638485),(1164,138003474981012),(1180,7084364968207005712532),(1191,1736856),(1200,1736729),(1224,124808865546388),(1236,120960574709908),(1241,436884902143983641),(1252,562985691710357549),(1257,117112149655684),(1259,38387305887873854989656080),(1267,436884902009708561),(1270,68725987041340),(1276,68726657876013),(1354,824258248618221716),(1356,12282405017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xce437a844b12c1 0x243468005001e 0x3e2268049077e 0x3c00485e50019) (w 0x1bbc004c00d002e 0x3e34684e3001b 0x5e0058241003d 0x6605a80ed0519)) (q (w 0x2dc00c821f004d 0x24346800f001a 0x30c20b81e6803f 0x2400f870d0053) (w 0x2d4076803e806f 0x3c01b80270077 0x1d4a01fc0090d1a 0xbc0058613034e))) (q (q (w 0x56c0a682d903a2 0x8140ec89b3005a 0x12dc11e80b51272 0x24002868d0d66) (w 0xdc01d803f0052 0x7e007868d003e 0x1a32013c027001d 0x3400780ed0ba2)) (q (w 0x142013c009004e 0x7e4a7801f046e 0xe8a014c02301f5 0xa342e48015025a) (w 0xb606180b5082e 0xac2d484350401 0x37407c814906f6 0x15241ff80708057)))) (q (q (q (w 0x3e41bd802b0292 0x175c16d402b81ba 0x3a017c0050ab6 0x6600680b70032) (w 0x147c11d81ad05b5 0x48c08f86f10066 0x1a9411e889b0c5e 0x7c0218019096a)) (q (w 0xb4013844d023a 0x1400680b7001e 0x2dc007802d0dfa 0x3e4a7868d001a) (w 0x169400b401981b6 0x1941c58181076a 0x1400780390672 0x13dc1fa86f6802f))) (q (q (w 0x241e78700803f 0x1a9c0ef8700804f 0xb6004800f000a 0x1c4c36d8341002d) (w 0xef407981df00ea 0x5e002800f079e 0x5c35482150d59 0xef41e7802d0d9a)) (q (w 0x1b6c0d6801a802f 0x1c4c36880e10d92 0xf3c1de8339004e 0x6e00780050032) (w 0x5c00d802503fd 0x229200bc00f0152 0x1f74353809b000e 0x64002800f0012))))) (q (q (q (q (w 0x3c1e586a48037 0x1c15c88a4804b 0x1e002800f0136 0xe5407581ed0049) (w 0x3c00b80af0036 0x5c05780070032 0xbbc371401b801e 0xd41f68a950662)) (q (w 0x4424e85bd02b6 0x6ac111802f03a2 0x2bc3db89d70476 0x186400c8005001e) (w 0x7c3178379024e 0xb244f689f913ce 0xc411e81330242 0x3400284b70afe))) (q (q (w 0x4637e80170036 0x4600884df001d 0x5fc00581510439 0x102c1d6838f0332) (w 0x441fd86a70762 0x5fa00bc00f0012 0x3c10c818b043a 0x5040bf89908037)) (q (w 0x3cc00883fb043a 0x3c0548016803f 0x102c1c78012802f 0x3c00880450762) (w 0x1e5c40d8012804b 0xa440124013801e 0x73414882bd039a 0x240088237002e)))) (q (q (q (w 0x1b241df8704802f 0xce438080170dba 0x3c0048011046e 0x5e00780a9000a) (w 0x20bc433402787a6 0x9342958346805b 0x9c01686eb007a 0xe7c1d083ed02fe)) (q (w 0x53c366825113a6 0x7c00d815b02a2 0x3c00883fb01e6 0xaf4012401b8012) (w 0x2400882370522 0x1a8c1df85f2803f 0xce400d86a9003e 0x640088395046e))) (q (q (w 0x660088681000a 0x4440d82370095 0x2415e80128037 0x14f429f84588027) (w 0x7040fe81f10462 0x7e00781610022 0x7c00284b70361 0x2c0bf801b0026)) (q (w 0x24641d289a91032 0xfec00b87970332 0x4411b8019039a 0x2a4008840b001e) (w 0x541d84013801e 0x3c00980af0022 0x6b411c80608023 0x12dc4e481030006)))))) (q (q (q (w 0x1bca001c005047a 0x442ee40058022 0x600880008027 0x401588f70009) (w 0x440ee8013001a 0x1bf408b80048003 0x440ee80010d9a 0x1600880ee8003)) (q (w 0x106a004c0090251 0x4406740138022 0x56095800e8023 0x3a00bc0a7001d) (w 0x2a640074019809a 0x4540098456801f 0x6407a840d06ae 0x542a2854703f6))) (q (q (w 0x63c0d7813f044a 0x434008800b036e 0x81407c80210052 0x65400b8023003a) (w 0x5c003400b8002 0x1b6a003c6a50002 0x1c44d89f90006 0x340058009000a)) (w 0x6000800f0dfa 0x407880c30501 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h29 h44 h56 h58 h60 h64 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1089,Z2361,Z3306⟩,⟨(R u65 Z415 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨(R u7 Z710 7),(R Z1655 u94 94),Z2784,Z4067⟩,⟨Z895,(R u120 Z2057 120),(R u60 (R u57 Z3002 57) 60),Z895⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1148 7),Z2388,Z3386⟩,⟨(R u78 Z473 78),Z1390,Z2641,Z3981⟩,⟨Z768,Z1755,Z2824,Z4133⟩,⟨Z915,(R (R Z2167 u108 108) u122 122),(R u57 Z3116 57),Z915⟩⟩,⟨⟨Z186,Z1196,(R u44 Z2436 44),Z3598⟩,⟨Z509,(R Z1444 u124 124),(R u60 Z2667 60),Z4009⟩,⟨(R u78 Z800 78),Z1845,(R u120 Z2892 120),Z4160⟩,⟨Z954,(R u60 (R u44 Z2233 44) 60),Z3187,Z954⟩⟩,⟨⟨(R u7 Z339 7),(R u120 Z1228 120),(R u57 Z2497 57),Z3666⟩,⟨Z577,Z1586,(R u101 Z2732 101),Z4041⟩,⟨Z868,(R u37 Z1913 37),(R u57 Z2927 57),Z868⟩,⟨Z1017,(R u101 Z2311 101),Z3256,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1102 u150 150),Z2367,Z3319⟩,⟨Z436,(R (R Z1337 u94 94) u122 122),(R Z2588 u122 122),Z3942⟩,⟨(R u7 Z723 7),Z1712,(R u120 Z2791 120),Z4073⟩,⟨Z902,(R Z2086 u33 33),(R u57 Z3012 57),Z902⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),(R Z2404 u39 39),Z3420⟩,⟨(R u78 Z479 78),Z1421,Z2645,Z3987⟩,⟨(R Z780 u14 14),(R Z1760 u97 97),(R u120 Z2834 120),Z4139⟩,⟨Z922,Z2183,(R u121 Z3137 121),Z922⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1212 120),Z2464,Z3603⟩,⟨Z525,Z1515,(R u120 Z2679 120),Z4016⟩,⟨Z804,(R Z1866 u108 108),(R u120 Z2906 120),Z804⟩,⟨(R Z966 u67 67),(R u60 (R u44 Z2237 44) 60),(R (R Z3209 u94 94) u122 122),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1245 57),(R u121 Z2519 121),Z3750⟩,⟨(R Z596 u108 108),Z1598,Z2748,Z4045⟩,⟨Z876,(R u101 Z1936 101),(R u121 Z2937 121),Z876⟩,⟨Z1021,(R u101 Z2320 101),Z3260,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1126 u94 94),(R u78 Z2371 78),Z3324⟩,⟨Z454,Z1341,(R Z2593 u122 122),Z3948⟩,⟨(R u71 Z740 71),Z1732,(R u120 Z2795 120),Z4105⟩,⟨Z906,(R u121 Z2102 121),(R u121 Z3038 121),Z906⟩⟩,⟨⟨Z160,(R u71 Z1172 71),Z2414,Z3430⟩,⟨(R u78 Z483 78),Z1426,Z2650,Z3994⟩,⟨Z790,Z1773,(R u120 Z2841 120),Z4145⟩,⟨(R Z938 u3 3),(R Z2218 u108 108),Z3158,(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z305 7),Z1219,(R Z2483 u108 108),Z3635⟩,⟨Z535,Z1558,(R u120 Z2686 120),Z4022⟩,⟨(R u65 Z843 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2910 120),(R u65 Z843 65)⟩,⟨(R (R Z992 u28 28) u148 148),(R u60 (R u44 Z2242 44) 60),(R (R Z3232 u64 64) u191 191),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1270 121),(R u121 Z2532 121),Z3757⟩,⟨(R u78 Z632 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2762,(R (R Z4053 u29 29) u93 93)⟩,⟨Z880,Z2048,(R u121 Z2941 121),Z880⟩,⟨Z1056,Z2335,(R u120 Z3292 120),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1137 7),(R u78 Z2375 78),Z3353⟩,⟨(R u78 Z467 78),(R (R Z1365 u28 28) u155 155),(R Z2616 u179 179),Z3954⟩,⟨(R u71 Z749 71),Z1751,Z2799,Z4109⟩,⟨Z910,Z2126,Z3105,Z910⟩⟩,⟨⟨Z182,Z1184,Z2427,Z3501⟩,⟨Z493,Z1434,Z2657,Z4000⟩,⟨(R u78 Z796 78),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2888 120),Z4151⟩,⟨Z947,(R u44 Z2225 44),(R (R (R Z3179 u58 58) u64 64) u190 190),Z947⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1224 120),(R Z2487 u108 108),Z3651⟩,⟨(R Z545 u67 67),Z1563,(R u37 Z2703 37),Z4032⟩,⟨Z859,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2922 57),Z859⟩,⟨Z999,(R u37 Z2281 37),(R (R Z3236 u64 64) u191 191),Z999⟩⟩,⟨⟨Z387,(R Z1282 u93 93),Z2560,Z3822⟩,⟨(R (R u78 Z701 78) u94 94),Z1639,(R Z2776 u56 56),(R (R Z4059 u29 29) u93 93)⟩,⟨Z884,(R u120 Z2053 120),(R (R u121 Z2945 121) u122 122),Z884⟩,⟨(R (R Z1073 u69 69) u93 93),(R Z2351 u14 14),(R u120 Z3299 120),(R (R Z1073 u69 69) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1091,(R u78 Z2362 78),(R u120 Z3310 120)⟩,⟨(R u65 Z418 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2580,Z3868⟩,⟨(R u7 Z713 7),(R Z1656 u94 94),Z2786,Z4070⟩,⟨Z897,(R Z2059 u103 103),(R u60 (R u57 Z3003 57) 60),Z897⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1149 7),Z2392,Z3388⟩,⟨Z476,Z1391,Z2642,Z3982⟩,⟨Z775,Z1756,(R (R Z2829 u39 39) u56 56),Z4134⟩,⟨Z917,(R Z2168 u122 122),(R u57 Z3117 57),Z917⟩⟩,⟨⟨Z187,Z1199,Z2439,Z3599⟩,⟨(R Z515 u3 3),(R Z1445 u124 124),(R u120 Z2674 120),Z4011⟩,⟨Z801,Z1848,(R u120 Z2898 120),Z4161⟩,⟨Z958,(R u44 Z2234 44),(R Z3205 u122 122),Z958⟩⟩,⟨⟨(R u7 Z340 7),Z1235,(R u57 Z2499 57),Z3670⟩,⟨Z593,Z1588,(R u101 Z2734 101),Z4042⟩,⟨Z869,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z869⟩,⟨Z1018,(R u101 Z2313 101),Z3257,Z1018⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1123 u94 94),(R u78 Z2368 78),Z3321⟩,⟨Z440,(R Z1338 u122 122),(R Z2589 u122 122),Z3943⟩,⟨(R u7 Z725 7),Z1726,(R u120 Z2792 120),Z4074⟩,⟨Z903,(R u121 Z2093 121),(R u57 Z3014 57),Z903⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2409,Z3424⟩,⟨Z480,Z1422,Z2646,Z3990⟩,⟨(R u78 Z785 78),(R Z1761 u97 97),(R u120 Z2836 120),Z4140⟩,⟨Z924,Z2188,(R u121 Z3142 121),Z924⟩⟩,⟨⟨(R u78 Z287 78),Z1213,Z2465,Z3610⟩,⟨Z526,Z1518,(R u120 Z2680 120),Z4017⟩,⟨(R u1 Z814 1),(R Z1868 u108 108),(R u120 Z2907 120),(R u1 Z814 1)⟩,⟨(R Z969 u67 67),(R u44 Z2238 44),(R (R Z3210 u94 94) u122 122),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1250 57),(R u121 Z2523 121),Z3752⟩,⟨(R Z597 u108 108),Z1606,Z2753,Z4048⟩,⟨Z877,(R u101 Z1937 101),(R u121 Z2938 121),Z877⟩,⟨Z1022,(R u101 Z2322 101),Z3261,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1127 u94 94),Z2372,Z3325⟩,⟨Z456,(R (R Z1362 u28 28) u155 155),Z2594,Z3951⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),Z2796,Z4106⟩,⟨Z907,(R u121 Z2106 121),(R u121 Z3039 121),Z907⟩⟩,⟨⟨Z161,(R u71 Z1174 71),Z2415,Z3469⟩,⟨(R u78 Z484 78),Z1428,Z2651,Z3997⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2843,Z4146⟩,⟨(R Z940 u3 3),(R Z2219 u108 108),Z3166,(R Z940 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1221 120),(R Z2484 u108 108),Z3641⟩,⟨Z538,Z1559,Z2689,Z4025⟩,⟨(R u65 Z845 65),(R u101 Z1891 101),(R u120 Z2911 120),(R u65 Z845 65)⟩,⟨(R (R Z994 u28 28) u148 148),(R u60 (R u44 Z2243 44) 60),(R (R Z3233 u64 64) u191 191),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 Z1271 121),Z2541,Z3810⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,(R (R Z4056 u29 29) u93 93)⟩,⟨Z881,(R u120 Z2049 120),(R u121 Z2942 121),Z881⟩,⟨Z1062,Z2341,Z3293,Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2376,Z3382⟩,⟨Z469,(R (R Z1366 u28 28) u155 155),(R Z2618 u179 179),Z3958⟩,⟨(R u71 Z751 71),Z1752,Z2806,Z4112⟩,⟨Z911,Z2135,(R u57 Z3106 57),Z911⟩⟩,⟨⟨Z183,Z1187,(R Z2432 u103 103),Z3525⟩,⟨Z496,Z1437,(R u60 Z2661 60),(R (R Z4001 u29 29) u93 93)⟩,⟨(R u78 Z797 78),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2889 120),Z4152⟩,⟨Z948,(R u60 (R u44 Z2226 44) 60),(R (R (R Z3180 u58 58) u64 64) u190 190),Z948⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1225,Z2488,Z3661⟩,⟨Z546,(R Z1579 u29 29),(R u37 Z2710 37),(R (R Z4034 u29 29) u93 93)⟩,⟨Z864,Z1905,(R u57 Z2923 57),Z864⟩,⟨Z1000,(R u101 Z2304 101),Z3240,Z1000⟩⟩,⟨⟨(R u1 Z389 1),Z1288,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R (R u78 Z702 78) u94 94),Z1641,(R u120 Z2780 120),(R (R Z4060 u29 29) u93 93)⟩,⟨Z891,(R u120 Z2054 120),Z2999,Z891⟩,⟨(R (R Z1075 u69 69) u93 93),Z2356,Z3300,(R (R Z1075 u69 69) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1094,(R u78 Z2365 78),(R Z3313 u124 124)⟩,⟨(R u65 Z424 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2583,Z3940⟩,⟨(R u7 Z714 7),Z1657,Z2788,Z4071⟩,⟨Z899,Z2064,(R u57 Z3010 57),Z899⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1158 71),Z2394,Z3390⟩,⟨(R u78 Z477 78),Z1392,Z2643,(R (R Z3983 u29 29) u93 93)⟩,⟨Z777,Z1757,(R (R Z2830 u39 39) u56 56),Z4135⟩,⟨Z919,(R (R Z2169 u108 108) u122 122),(R u121 Z3132 121),Z919⟩⟩,⟨⟨(R Z188 u67 67),(R Z1205 u56 56),(R (R Z2459 u64 64) u176 176),Z3601⟩,⟨Z522,Z1511,Z2676,Z4012⟩,⟨Z802,Z1857,(R u120 Z2903 120),Z4167⟩,⟨Z961,(R u60 (R u44 Z2235 44) 60),(R (R Z3206 u94 94) u122 122),Z961⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1239 57),(R u57 Z2503 57),Z3701⟩,⟨(R Z594 u108 108),Z1589,(R u101 Z2736 101),Z4043⟩,⟨Z873,(R u101 Z1933 101),(R u121 Z2935 121),Z873⟩,⟨Z1019,(R u101 Z2316 101),Z3258,Z1019⟩⟩⟩,⟨⟨⟨Z35,(R Z1124 u94 94),Z2369,Z3322⟩,⟨Z443,(R (R Z1339 u94 94) u122 122),(R Z2591 u122 122),(R (R Z3944 u29 29) u93 93)⟩,⟨(R u71 Z736 71),Z1728,(R u120 Z2793 120),Z4077⟩,⟨Z904,(R u121 Z2096 121),(R u121 Z3036 121),Z904⟩⟩,⟨⟨Z155,(R u71 Z1169 71),Z2411,Z3425⟩,⟨Z481,Z1423,Z2647,Z3991⟩,⟨(R u78 Z787 78),(R Z1763 u97 97),(R u120 Z2837 120),Z4141⟩,⟨Z926,Z2214,(R u121 Z3143 121),Z926⟩⟩,⟨⟨(R u78 Z290 78),(R u120 Z1215 120),Z2475,Z3613⟩,⟨Z529,(R (R Z1525 u14 14) u29 29),Z2683,(R (R Z4018 u29 29) u93 93)⟩,⟨(R Z833 u145 145),(R Z1869 u108 108),(R u120 Z2908 120),(R Z833 u145 145)⟩,⟨Z970,(R u60 (R u44 Z2239 44) 60),Z3211,Z970⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1251 57),(R u121 Z2525 121),Z3754⟩,⟨(R Z598 u108 108),Z1608,Z2758,Z4049⟩,⟨Z878,(R u101 Z1938 101),(R u121 Z2939 121),Z878⟩,⟨(R (R Z1049 u5 5) u29 29),Z2329,Z3262,(R (R Z1049 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1128 u94 94),(R u78 Z2373 78),Z3327⟩,⟨Z460,(R (R Z1363 u28 28) u155 155),Z2607,Z3952⟩,⟨(R u71 Z746 71),Z1749,Z2797,Z4107⟩,⟨Z908,Z2117,(R u121 Z3040 121),Z908⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1175 71),Z2418,Z3472⟩,⟨(R u78 Z485 78),Z1431,(R u60 Z2655 60),Z3998⟩,⟨Z794,Z1799,Z2845,Z4147⟩,⟨Z944,(R Z2220 u108 108),Z3167,Z944⟩⟩,⟨⟨(R u71 Z320 71),Z1222,Z2485,Z3644⟩,⟨(R Z540 u67 67),Z1560,(R u120 Z2692 120),Z4026⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u57 Z2919 57),(R u65 Z849 65)⟩,⟨(R (R Z995 u28 28) u148 148),Z2276,(R (R Z3234 u64 64) u191 191),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1276 121),Z2548,Z3820⟩,⟨(R (R u78 Z699 78) u94 94),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2771,(R (R Z4057 u29 29) u93 93)⟩,⟨Z882,(R u120 Z2051 120),(R u121 Z2943 121),Z882⟩,⟨(R (R Z1070 u69 69) u93 93),Z2343,Z3294,(R (R Z1070 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1145 7),Z2382,Z3384⟩,⟨Z470,Z1388,(R Z2619 u179 179),Z3959⟩,⟨Z758,Z1753,Z2817,Z4113⟩,⟨Z913,(R (R Z2164 u108 108) u122 122),(R u57 Z3110 57),Z913⟩⟩,⟨⟨Z184,Z1193,(R Z2434 u103 103),Z3545⟩,⟨Z499,(R Z1442 u124 124),(R u60 Z2662 60),Z4002⟩,⟨(R u78 Z798 78),Z1818,(R u120 Z2890 120),Z4156⟩,⟨Z950,(R u60 (R u44 Z2229 44) 60),(R (R (R Z3181 u58 58) u64 64) u190 190),Z950⟩⟩,⟨⟨Z334,(R u120 Z1226 120),(R u57 Z2490 57),Z3663⟩,⟨(R u44 Z553 44),Z1584,(R u37 Z2712 37),Z4035⟩,⟨Z865,(R u37 Z1910 37),(R u57 Z2925 57),Z865⟩,⟨Z1008,(R u101 Z2307 101),Z3251,Z1008⟩⟩,⟨⟨(R u1 Z396 1),Z1305,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R (R u78 Z703 78) u94 94),(R Z1653 u94 94),(R u120 Z2781 120),(R (R Z4063 u29 29) u93 93)⟩,⟨Z892,Z2055,(R u60 (R u57 Z3000 57) 60),Z892⟩,⟨Z1076,Z2358,(R u120 Z3304 120),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1097 u150 150),Z2366,Z3317⟩,⟨(R u65 Z427 65),(R (R Z1336 u94 94) u122 122),Z2586,Z3941⟩,⟨(R u7 Z722 7),(R Z1658 u94 94),(R u120 Z2790 120),Z4072⟩,⟨Z901,(R u57 Z2067 57),(R u57 Z3011 57),Z901⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1161 71),Z2401,Z3412⟩,⟨(R u78 Z478 78),Z1393,Z2644,Z3984⟩,⟨Z778,Z1758,(R u120 Z2833 120),Z4138⟩,⟨Z921,Z2170,(R u121 Z3136 121),Z921⟩⟩,⟨⟨(R Z189 u67 67),Z1210,Z2463,Z3602⟩,⟨Z523,Z1513,Z2677,Z4015⟩,⟨Z803,(R Z1865 u108 108),(R u120 Z2904 120),Z803⟩,⟨(R Z964 u67 67),(R u44 Z2236 44),(R (R Z3207 u94 94) u122 122),(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1244 57),(R u121 Z2516 121),Z3746⟩,⟨(R Z595 u108 108),Z1597,(R u101 Z2742 101),Z4044⟩,⟨Z875,(R u101 Z1934 101),(R u121 Z2936 121),Z875⟩,⟨Z1020,(R u101 Z2317 101),Z3259,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1125,(R u78 Z2370 78),Z3323⟩,⟨Z450,(R (R Z1340 u94 94) u122 122),(R Z2592 u122 122),Z3945⟩,⟨(R u71 Z739 71),Z1729,(R u120 Z2794 120),Z4078⟩,⟨Z905,(R u121 Z2100 121),(R u121 Z3037 121),Z905⟩⟩,⟨⟨Z158,(R u71 Z1171 71),Z2412,Z3427⟩,⟨Z482,Z1425,(R u60 Z2649 60),Z3993⟩,⟨(R u78 Z788 78),Z1765,(R u120 Z2839 120),Z4142⟩,⟨Z935,(R Z2217 u108 108),(R Z3155 u93 93),Z935⟩⟩,⟨⟨(R u78 Z293 78),(R u120 Z1217 120),(R Z2482 u108 108),Z3632⟩,⟨Z531,Z1553,(R u120 Z2685 120),Z4019⟩,⟨(R u65 Z840 65),(R Z1870 u108 108),(R u120 Z2909 120),(R u65 Z840 65)⟩,⟨Z971,(R u60 (R u44 Z2240 44) 60),Z3225,Z971⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1265 121),(R u121 Z2529 121),Z3756⟩,⟨(R u78 Z626 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2760,(R (R Z4050 u29 29) u93 93)⟩,⟨Z879,(R u101 Z1939 101),(R u121 Z2940 121),Z879⟩,⟨Z1050,Z2332,Z3263,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1135 7),(R u78 Z2374 78),Z3328⟩,⟨(R Z462 u14 14),(R (R Z1364 u28 28) u155 155),(R Z2615 u179 179),Z3953⟩,⟨(R u71 Z748 71),Z1750,Z2798,Z4108⟩,⟨Z909,(R u44 Z2121 44),(R u121 Z3041 121),Z909⟩⟩,⟨⟨Z181,Z1182,Z2420,Z3500⟩,⟨Z486,Z1432,(R u60 Z2656 60),Z3999⟩,⟨(R u78 Z795 78),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2850,Z4148⟩,⟨Z945,(R Z2221 u108 108),Z3178,Z945⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1223 120),(R Z2486 u108 108),Z3645⟩,⟨(R Z541 u67 67),Z1562,Z2700,Z4028⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),(R u57 Z2920 57),(R u65 Z851 65)⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z2278 37),(R (R Z3235 u64 64) u191 191),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z386,(R u121 Z1277 121),Z2554,Z3821⟩,⟨(R u78 Z700 78),Z1637,Z2773,(R (R Z4058 u29 29) u93 93)⟩,⟨Z883,Z2052,(R u121 Z2944 121),Z883⟩,⟨(R Z1072 u69 69),Z2346,(R u120 Z3298 120),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1146 7),Z2385,Z3385⟩,⟨(R u78 Z472 78),Z1389,Z2627,Z3980⟩,⟨Z764,Z1754,Z2821,Z4132⟩,⟨Z914,(R (R Z2166 u108 108) u122 122),(R u57 Z3111 57),Z914⟩⟩,⟨⟨Z185,Z1194,Z2435,Z3548⟩,⟨Z503,(R Z1443 u124 124),Z2663,Z4005⟩,⟨(R u78 Z799 78),Z1822,(R u120 Z2891 120),Z4157⟩,⟨Z952,(R u60 (R u44 Z2231 44) 60),(R (R (R Z3184 u58 58) u64 64) u190 190),Z952⟩⟩,⟨⟨(R u7 Z336 7),(R u120 Z1227 120),(R u57 Z2493 57),Z3665⟩,⟨(R u44 Z559 44),Z1585,(R u101 Z2729 101),Z4038⟩,⟨Z866,(R u37 Z1911 37),(R u57 Z2926 57),Z866⟩,⟨Z1010,(R u101 Z2310 101),Z3253,Z1010⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3854⟩,⟨(R (R u78 Z704 78) u94 94),(R Z1654 u94 94),(R u120 Z2783 120),(R (R Z4064 u29 29) u93 93)⟩,⟨Z894,(R u120 Z2056 120),(R u60 (R u57 Z3001 57) 60),Z894⟩,⟨Z1087,(R u78 Z2359 78),(R u120 Z3305 120),Z1087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
