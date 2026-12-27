import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125357211287616) (lf 286739) (lf 286739)) (lf 132503030849705) (lf 1810525) (lf 3383707)) (node (node (lf 1234000593027235859) (lf 139654083887216) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12684992669) (lf 1925283) (lf 3342663)) (node (lf 12819095707) (lf 44535120437257) (lf 7315742763) (lf 3539327)) (node (lf 8486322024707295297670) (lf 123709085524113) (lf 1085498367919587536) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 1396149973036613654) (lf 123709890863261) (lf 3375385)) (node (lf 47832447049751) (lf 69823216705583) (lf 13208364209916567142438) (lf 3244383)) (node (lf 53328528744465) (lf 647245) (lf 68727060930637) (lf 1695879)) (node (lf 58827831877675) (lf 1540282755513507862) (lf 16980476124) (lf 138549740404776))) (node (node (node (lf 24740957921293) (lf 16107044943) (lf 24740957921293) (lf 24740957921293)) (lf 2039961) (lf 105785658223678075989245982) (lf 3506473)) (node (lf 88520954929301) (lf 70922862583841) (lf 66527500754985) (lf 3506535)) (node (lf 11476983971) (lf 5167947789) (lf 139104396091565) (lf 85772107743256)) (node (lf 90673421238059478307651620) (lf 48934106505241) (lf 140203706269886) (lf 102266795671606))) (node (node (node (lf 1695919) (lf 126458870415456) (lf 1695919) (lf 1695919)) (lf 35738222026781) (lf 106390194929471084095537184) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 11953832472922519257092) (lf 136904835915977) (lf 3375481)) (node (lf 1026915284316102818) (lf 1827023) (lf 110620845065368920025317422) (lf 139648178307096)) (node (lf 16040452263) (lf 16711950553) (lf 70926620958785) (lf 109963645616186)))) (node (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 132503030800529) (lf 68725987057693) (lf 3326217)) (node (lf 1243008891927830546) (lf 9298023808194401632412) (lf 15638241477) (lf 3195211)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 1941739) (lf 10470088732)) (node (lf 57727649128487) (lf 8855446076609906966672) (lf 1085498367650955440) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 131954818023496) (lf 22541666230281) (lf 22541666230281)) (lf 1581239) (lf 16980353181) (lf 3522841)) (node (lf 118209782210711) (lf 140200686117051) (lf 131407277777095) (lf 3408225)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 68726792233005) (lf 15301640199)) (node (lf 10994736881380318601250) (lf 122610110881991) (lf 139104060407996) (lf 105564659515436))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 1116998272919339160) (lf 123710025162911) (lf 3309867)) (node (lf 32437673631771) (lf 96718788228421268288176160) (lf 62129454227497) (lf 3211631)) (node (lf 55528088969251) (lf 14832738501) (lf 139104127393965) (lf 102264782405656)) (node (lf 6936768500368374268044) (lf 66526963769369) (lf 70927023808625) (lf 12214460470))) (node (node (node (lf 5435957261) (lf 139653010145376) (lf 5435957261) (lf 5435957261)) (lf 68723839311917) (lf 123710025212113) (lf 3375425)) (node (lf 121506572230805) (lf 125358017413317) (lf 132506789388457) (lf 3506553)) (node (lf 30239724216359) (lf 62128917192781) (lf 140203907735727) (lf 102265050841116)) (node (lf 35737416622121) (lf 16711884953) (lf 3195139) (lf 123157785346106)))) (node (node (node (node (lf 73735) (lf 15301640259) (lf 73735) (lf 73735)) (lf 1548437) (lf 123709890977949) (lf 3260687)) (node (lf 1286293) (lf 35738356244511) (lf 1062977070777794724) (lf 3342673)) (node (lf 53328528793625) (lf 128107132035271) (lf 1925291) (lf 12214255623)) (node (lf 10920940892388331929608) (lf 120960776175764) (lf 1024101) (lf 11274936360))) (node (node (node (lf 79791760533807327459983364) (lf 14362001487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16711688375) (lf 53332690034775) (lf 3178789)) (node (lf 963870386419851398) (lf 140200551866551) (lf 62129454243941) (lf 3514795)) (node (lf 123708011454609) (lf 1794255) (lf 139104396091627) (lf 16107044871)) (node (lf 102816082649251) (lf 118761685827734) (lf 1720445434923434046) (lf 117659287601196))) (node (node (node (lf 1187975) (lf 123159664394326) (lf 1187975) (lf 1187975)) (lf 1414164371881811994) (lf 8265145767599913156766) (lf 3457327)) (node (lf 102265185861787) (lf 12953575601) (lf 66528037642313) (lf 3375473)) (node (lf 55528088969221) (lf 14832738445) (lf 62129856929895) (lf 13892780056)) (node (lf 3154468903) (lf 16711885015) (lf 70927023743041) (lf 125356540198966))) (node (node (node (lf 82209907429036952849055752) (lf 138553766936676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 139101174472891) (lf 1013431976714698912) (lf 3506497)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 136905372803273) (lf 3391869)) (node (lf 56628540137507) (lf 62127843385361) (lf 62129856946225) (lf 10469629980)) (node (lf 62125695672361) (lf 9150593986187843141784) (lf 3326211) (lf 136351925076026)))) (node (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 15101305037) (lf 3391763)) (node (lf 30238650343447) (lf 69823350956087) (lf 61029808136231) (lf 3490135)) (node (lf 35736342732817) (lf 8560226109437932765320) (lf 62129722712109) (lf 12886007872)) (node (lf 1400875) (lf 120960776175764) (lf 16712007896) (lf 125355600674856))) (node (node (node (lf 900803498022609030) (lf 15301640271) (lf 900803498022609030) (lf 900803498022609030)) (lf 1581209) (lf 53332690001951) (lf 3375401)) (node (lf 10330573015638421454868) (lf 140200551833759) (lf 66528037642343) (lf 3539301)) (node (lf 2617548835) (lf 1679437) (lf 139104396091621) (lf 16912449543)) (node (lf 1417261) (lf 53332287348809) (lf 17114710206) (lf 131952938975276))) (node (node (node (lf 1302663) (lf 136353804124246) (lf 1302663) (lf 1302663)) (lf 103366643761306) (lf 53332689952801) (lf 3473719)) (node (lf 33537319477269) (lf 1613893) (lf 136904835916005) (lf 3482023)) (node (lf 15369281699) (lf 778319) (lf 62129856897071) (lf 126454038577176)) (node (lf 11879702699) (lf 123709622509721) (lf 70926889525313) (lf 138550679928886))) (node (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 139100906021037) (lf 1925349) (lf 3195205)) (node (lf 10805829783) (lf 1035941177416278150) (lf 8855486620552901755048) (lf 3383707)) (node (lf 127004935774371) (lf 132505178579145) (lf 111225898279995991730552880) (lf 125354795368476)) (node (lf 62126769446953) (lf 14967087323) (lf 3449251) (lf 12885549120))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390276241) (lf 68725987057755) (lf 3178761)) (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 16980091053) (lf 128658297356450) (lf 3424585)) (node (lf 14966579355) (lf 48933703852041) (lf 7449960491) (lf 3244417)) (node (lf 1384489) (lf 132506252353681) (lf 1085498367919587504) (lf 139648446742556))) (node (node (node (lf 13745036271621) (lf 123158724870216) (lf 13745036271621) (lf 13745036271621)) (lf 12819292327) (lf 139103322218653) (lf 3424537)) (node (lf 84023517438318590189256710) (lf 69823216672815) (lf 1612349146650951718) (lf 3318163)) (node (lf 53330676293657) (lf 876621) (lf 68727060930605) (lf 14362001415)) (node (lf 32438747488291) (lf 1540279456911376406) (lf 16980476092) (lf 139649252048936))) (node (node (node (lf 24740957888517) (lf 16107823216) (lf 24740957888517) (lf 24740957888517)) (lf 16711688361) (lf 123710025195735) (lf 3522857)) (node (lf 88520954912905) (lf 11806208975238779502624) (lf 57731273269289) (lf 3539303)) (node (lf 1400995) (lf 14027432133) (lf 132507057627309) (lf 92369177608216)) (node (lf 90673421238059478307651596) (lf 66526426882073) (lf 70927023841393) (lf 105565330604086))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723839311931) (lf 106390194929471084095471648) (lf 3440955)) (node (lf 85837127663781805736280076) (lf 13758963909) (lf 136904835915945) (lf 3424633)) (node (lf 1368103) (lf 1958095) (lf 110621361578709332567638062) (lf 92369446043676)) (node (lf 16040583343) (lf 15101272217) (lf 70926084087873) (lf 12482895930)))) (node (node (node (node (lf 2483101701) (lf 139650862661696) (lf 2483101701) (lf 2483101701)) (lf 7084346957107568115856) (lf 12839492372788972978204) (lf 3162383)) (node (lf 10537345173) (lf 1564735) (lf 15906676933) (lf 3244363)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 15906726059) (lf 11274616839)) (node (lf 57727112241161) (lf 14832836805) (lf 1085497268139327664) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 136352864600136) (lf 40133852274697) (lf 40133852274697)) (lf 1499305) (lf 139103053652125) (lf 3391773)) (node (lf 819742003801809030) (lf 140200686117039) (lf 16040911047) (lf 3440993)) (node (lf 123708011454623) (lf 1695949) (lf 110016824881924623630630956) (lf 15301927012)) (node (lf 102816082665643) (lf 122060287959238) (lf 2089087) (lf 109962706092076))) (node (node (node (lf 647199) (lf 16913129596) (lf 647199) (lf 647199)) (lf 1531963) (lf 140202833862815) (lf 3326251)) (node (lf 32437539397651) (lf 11806492703664705503264) (lf 66527500738633) (lf 3285391)) (node (lf 55528357404707) (lf 15906480325) (lf 8855504637150434525356) (lf 105563317338136)) (node (lf 8707709976289488486564) (lf 66526426767385) (lf 70927023808609) (lf 13893025846))) (node (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 68723839311901) (lf 1013431976714764496) (lf 3408193)) (node (lf 8117414157133615890572) (lf 1630279) (lf 136904835899593) (lf 3539321)) (node (lf 56628003282983) (lf 53331750395921) (lf 140203773485287) (lf 105563585773596)) (node (lf 62125695688745) (lf 136904298930377) (lf 3227907) (lf 125356808634426)))) (node (node (node (node (lf 188423) (lf 15435874371) (lf 188423) (lf 188423)) (lf 12684927125) (lf 16980353243) (lf 3293455)) (node (lf 1237015) (lf 69823350956091) (lf 1892455) (lf 3359063)) (node (lf 53330676293663) (lf 128107668906183) (lf 1941613) (lf 12214919222)) (node (lf 10920940892388331913224) (lf 14765719700) (lf 2039929) (lf 13892911144))) (node (node (node (lf 79791760605864921497911300) (lf 14362992726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12282306713) (lf 69825498701915) (lf 3195173)) (node (lf 1253401) (lf 140200551866543) (lf 66527500755045) (lf 3539297)) (node (lf 7084274890716363292816) (lf 1925327) (lf 132507057873069) (lf 16107233392)) (node (lf 129205167022243) (lf 999917878962077846) (lf 1720445434923302974) (lf 123156845821996))) (node (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 105016045559963) (lf 9371954918371161129118) (lf 3359031)) (node (lf 119857371906203) (lf 869299194305052832) (lf 66528037642281) (lf 3408241)) (node (lf 10773348923200854310916) (lf 1695823) (lf 69826572574827) (lf 117657945423896)) (node (lf 7449468971) (lf 14564384921) (lf 70927023611969) (lf 126456051843126))) (node (node (node (lf 10805715081) (lf 139653278580836) (lf 10805715081) (lf 10805715081)) (lf 12685107373) (lf 1013431976446263456) (lf 3522881)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 136905372803241) (lf 3416479)) (node (lf 56628540203047) (lf 62128917192721) (lf 111225898279995991999184976) (lf 13892812828)) (node (lf 35737416605713) (lf 1794139) (lf 3350935) (lf 138550948364346)))) (node (node (node (node (lf 1237127) (lf 17046683715) (lf 1237127) (lf 1237127)) (lf 170428463505446) (lf 16980386013) (lf 3195157)) (node (lf 47830836387863) (lf 69823350956079) (lf 1612349146718330950) (lf 3539287)) (node (lf 53328528777233) (lf 8560262138234951729288) (lf 68726792478765) (lf 13422362631)) (node (lf 32438747504683) (lf 1761367) (lf 2072701) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 15302516836) (lf 1155085) (lf 1155085)) (lf 2040001) (lf 69825498701855) (lf 3408169)) (node (lf 10330573011789929414664) (lf 7084410014100092207262) (lf 62129454243913) (lf 3359079)) (node (lf 2886000675) (lf 6241787981) (lf 132507057823949) (lf 16912539772)) (node (lf 26941055131661) (lf 66526963769431) (lf 17114579134) (lf 136350985551916))) (node (node (node (lf 1433735) (lf 138552827412566) (lf 1433735) (lf 1433735)) (lf 104466155389082) (lf 53332555800657) (lf 3506487)) (node (lf 51129237020685) (lf 55530505183301) (lf 136905372803303) (lf 3506545)) (node (lf 11611218085) (lf 909391) (lf 69826572574767) (lf 131951596797976)) (node (lf 11745452199) (lf 136903762043081) (lf 70926889394241) (lf 139650191573046))) (node (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 139100906021021) (lf 1876131) (lf 3227973)) (node (lf 12819112095) (lf 1035945575865442438) (lf 9150634525732254580904) (lf 3441023)) (node (lf 127005875298467) (lf 132506252353741) (lf 111225898279994892218925104) (lf 126454307012636)) (node (lf 62125695639569) (lf 14832853147) (lf 3457285) (lf 13893107776))))) (node (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 53332555816989) (lf 3211529)) (node (node (lf 15944596496403) (lf 139654620758136) (lf 15944596496403) (lf 15944596496403)) (lf 16980091037) (lf 1876069) (lf 3457353)) (node (lf 12819095703) (lf 99135754527527676485877828) (lf 1630363545496281130) (lf 10201653272)) (node (lf 57727112241189) (lf 8265082710607389065360) (lf 8892402629997261095088) (lf 94569274638376))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 12819292311) (lf 16980353229) (lf 3473689)) (node (lf 84023517546408279781031942) (lf 69823216672799) (lf 16040927463) (lf 3342687)) (node (lf 53330676293649) (lf 745551) (lf 68726792429613) (lf 14362402902)) (node (lf 10994520702001000833058) (lf 12617996333166656798742) (lf 16980345020) (lf 100067101294636))) (node (node (node (lf 42334217805837) (lf 16643981391) (lf 42334217805837) (lf 42334217805837)) (lf 16711688345) (lf 140202833862875) (lf 3162411)) (node (lf 7969714099905612644488) (lf 11806492703664705601584) (lf 66528037642341) (lf 3457387)) (node (lf 1351717) (lf 14832771277) (lf 139104127590605) (lf 94568200896536)) (node (lf 90673421238059478307602444) (lf 66526963769417) (lf 70927023841377) (lf 12214362166))) (node (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 33539064438813) (lf 106390194929471083827036192) (lf 3522875)) (node (lf 85837127663781805736230924) (lf 15369576645) (lf 136905372803301) (lf 3449251)) (node (lf 30239321546787) (lf 1712209) (lf 140203907735787) (lf 94568469331996)) (node (lf 1450033) (lf 16711885001) (lf 116061638510497148659695712) (lf 13893058618)))) (node (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 8855301943827497320592) (lf 15101305051) (lf 3211535)) (node (lf 10537345173) (lf 35738356244535) (lf 130307766132933) (lf 3342667)) (node (lf 18144022470681) (lf 114912455614661) (lf 1958123) (lf 11275395112)) (node (lf 10920940892388331929636) (lf 14832836757) (lf 1024121) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 138551887888456) (lf 40134926016521) (lf 40134926016521)) (lf 1499289) (lf 9298167940976811278492) (lf 3490079)) (node (lf 963857191877664902) (lf 140200686117023) (lf 1071984270166769830) (lf 3473761)) (node (lf 123705863938193) (lf 1794253) (lf 110016824881924623227781164) (lf 15435874311)) (node (lf 102815948431523) (lf 999917878962077846) (lf 69826438225983) (lf 11543371820))) (node (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 11584834534455803985946) (lf 140202699612375) (lf 3391789)) (node (lf 50031738724379) (lf 11806492703664571285536) (lf 66527500738601) (lf 3309935)) (node (lf 24741763391493) (lf 13758931085) (lf 9298226494919463764140) (lf 109961363914776)) (node (lf 8707709974640019669132) (lf 15101272279) (lf 70927023808577) (lf 117659958689846))) (node (node (node (lf 5435957257) (lf 131956697071716) (lf 5435957257) (lf 5435957257)) (lf 68723570745373) (lf 8302034753247350751392) (lf 3440961)) (node (lf 1302559) (lf 56630687899719) (lf 136904835899561) (lf 3187075)) (node (lf 56628540153895) (lf 62128917192777) (lf 8855513644349823500462) (lf 10469531676)) (node (lf 35737416605737) (lf 123709622395033) (lf 3252619) (lf 126456320278586)))) (node (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 12617810068) (lf 14832853149) (lf 3326223)) (node (lf 30238247673875) (lf 35738356211759) (lf 61029942616103) (lf 3424599)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 62129722712165) (lf 12483354682)) (node (lf 11879653543) (lf 14497120404) (lf 1693423836756508760) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 15033172047) (lf 110512261243017) (lf 110512261243017)) (lf 16711606441) (lf 53332690034719) (lf 3227943)) (node (lf 48929945346069) (lf 140200551866527) (lf 57731273498697) (lf 3391845)) (node (lf 8265006124671624773776) (lf 1925339) (lf 139104127639781) (lf 16643981319)) (node (lf 1053937981860438178) (lf 122060220711062) (lf 14093889002892771967038) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 104466222637226) (lf 9371950412022486253726) (lf 3408183)) (node (lf 1286173) (lf 565315) (lf 62129453998121) (lf 3441009)) (node (lf 11342749859) (lf 663631) (lf 62129856929839) (lf 123155503644696)) (node (lf 7449468967) (lf 123709622509769) (lf 70926889590849) (lf 131953610063926))) (node (node (node (lf 11879456905) (lf 131956831289446) (lf 11879456905) (lf 11879456905)) (lf 12685107357) (lf 1013430876934635680) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 127008023060679) (lf 132506789159081) (lf 3539325)) (node (lf 88859811084653856798556166) (lf 101553310987325458780586000) (lf 111225898279995991999184944) (lf 117658213859356)) (node (lf 62126769446957) (lf 6241869851) (lf 3375365) (lf 139650460008506)))) (node (node (node (node (lf 1368199) (lf 13422420040) (lf 1368199) (lf 1368199)) (lf 170428463505430) (lf 15101304989) (lf 3277079)) (node (lf 47832447000599) (lf 69823350956063) (lf 1612349146718330918) (lf 3195229)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 68727060930661) (lf 13422878792)) (node (lf 32438613270563) (lf 52232775720983) (lf 14020102025498287898684) (lf 131952670539816))) (node (node (node (lf 15944059559941) (lf 15435874383) (lf 15944059559941) (lf 15944059559941)) (lf 1384601) (lf 69825364451415) (lf 3424553)) (node (lf 10330573015638421454856) (lf 9371810785588751483038) (lf 62129454243881) (lf 3424615)) (node (lf 11476967587) (lf 7315529805) (lf 132507057823917) (lf 17046683655)) (node (lf 59926672416811) (lf 53332287348761) (lf 140203706269886) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 1548349) (lf 106390194929471084095537232) (lf 3522871)) (node (lf 51131384569877) (lf 55530236715013) (lf 132506789404873) (lf 3539313)) (node (lf 15369314469) (lf 1712335) (lf 69826438324327) (lf 136349643374616)) (node (lf 16040452267) (lf 136903762043033) (lf 70926621089889) (lf 105565599039546))) (node (node (node (lf 1543675923) (lf 136355548954736) (lf 1543675923) (lf 1543675923)) (lf 12953559213) (lf 1925351) (lf 3211591)) (node (lf 14966595743) (lf 1646665) (lf 9150666052578913616040) (lf 3473791)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 132507192107241) (lf 131951865233436)) (node (lf 62126769446929) (lf 14967070875) (lf 3482023) (lf 117660629778496))))) (node (node (node (node (node (lf 1327238) (lf 136352327729216) (lf 1327238) (lf 1327238)) (lf 132503030833297) (lf 53332555702301) (lf 3227913)) (node (node (lf 15944596496389) (lf 139654889193596) (lf 15944596496389) (lf 15944596496389)) (lf 139100905906333) (lf 13134568226422339960868) (lf 3490121)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 16040960235) (lf 10469212167)) (node (lf 26940786663433) (lf 8855378520966094717072) (lf 1085498367919390896) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 104465886920854) (lf 14832738461) (lf 3490073)) (node (lf 118209782161559) (lf 106115691405495) (lf 15638257863) (lf 3375457)) (node (lf 123705863954589) (lf 876623) (lf 59930162339885) (lf 15033491552)) (node (lf 10994736874783114616866) (lf 1540282755446259734) (lf 139104060407996) (lf 102266124582956))) (node (node (node (lf 112160656195725) (lf 16644694136) (lf 112160656195725) (lf 112160656195725)) (lf 16711491737) (lf 140202833862871) (lf 3195179)) (node (lf 1269787) (lf 11806492703664705601568) (lf 62129454227529) (lf 3195245)) (node (lf 24741763391523) (lf 15906513101) (lf 139104127590573) (lf 100065759117336)) (node (lf 130303739125925) (lf 53332287234073) (lf 70927023841345) (lf 109963377180726))) (node (node (node (lf 2214731789) (lf 138553498501216) (lf 2214731789) (lf 2214731789)) (lf 35738221912093) (lf 106390194929469984315408416) (lf 3350935)) (node (lf 103914386186389) (lf 15369609413) (lf 132506789388489) (lf 3473785)) (node (lf 56627600613411) (lf 53331750395977) (lf 140203907735783) (lf 100066027552796)) (node (lf 35737416622125) (lf 14564270233) (lf 3162371) (lf 117660227125306)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15033172035) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8855301943827497287824) (lf 139103322218715) (lf 3244303)) (node (lf 1253525) (lf 35738356244527) (lf 130307497435301) (lf 3211601)) (node (lf 35736342749209) (lf 128106595147973) (lf 16040943787) (lf 11543830572)) (node (lf 10920940888539839889416) (lf 14765719748) (lf 991333) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 139651399532616) (lf 40134926082057) (lf 40134926082057)) (lf 2039991) (lf 1826911) (lf 3522847)) (node (lf 7896026205551489900678) (lf 105015911309471) (lf 1908841) (lf 3490145)) (node (lf 123708011454617) (lf 1925325) (lf 132507057873125) (lf 15436144742)) (node (lf 129205167038635) (lf 122060287959190) (lf 1720445434923434078) (lf 13892943916))) (node (node (node (lf 9961593105864873607174) (lf 17047347326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1414164371881812010) (lf 140202699579551) (lf 3522861)) (node (lf 102815008792731) (lf 12953575613) (lf 57731139051561) (lf 3342703)) (node (lf 55528357437477) (lf 15906611405) (lf 1957999) (lf 10201194520)) (node (lf 8707709976289488437388) (lf 14564384969) (lf 70927023743073) (lf 123157516910646))) (node (node (node (lf 5436088337) (lf 136354743648356) (lf 5436088337) (lf 5436088337)) (lf 106115557187741) (lf 1013431976714764448) (lf 3473729)) (node (lf 2214846491) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3219847)) (node (lf 30239724199971) (lf 53331750363153) (lf 1974385) (lf 109961632350236)) (node (lf 26941055115281) (lf 136903761928345) (lf 3293443) (lf 131953878499386)))) (node (node (node (node (lf 581639) (lf 16643981379) (lf 581639) (lf 581639)) (lf 1499191) (lf 139103053766813) (lf 3490065)) (node (lf 47830433718291) (lf 35738356211743) (lf 57731273252903) (lf 3473751)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 68727060930667) (lf 12885426183)) (node (lf 8560081976655523119240) (lf 14765555860) (lf 16712016089) (lf 123156577386536))) (node (node (node (lf 756688309946753158) (lf 15034081376) (lf 756688309946753158) (lf 756688309946753158)) (lf 1581225) (lf 69825498701911) (lf 3326247)) (node (lf 10330320810210796666888) (lf 140200551833775) (lf 57731273498665) (lf 3424613)) (node (lf 1335331) (lf 128657491869900) (lf 139104127639725) (lf 16644104312)) (node (lf 1053944579064422562) (lf 1777753) (lf 17114710238) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 131955757547606) (lf 1695889) (lf 1695889)) (lf 104466222637210) (lf 1843297) (lf 3424567)) (node (lf 51129237069845) (lf 581699) (lf 66527500509225) (lf 3457393)) (node (lf 11611185315) (lf 647239) (lf 69826572574823) (lf 125354526933016)) (node (lf 91277957943850287122169894) (lf 136904298930391) (lf 70926889525345) (lf 136351656640566))) (node (node (node (lf 14026940553) (lf 136354877866086) (lf 14026940553) (lf 14026940553)) (lf 16980091067) (lf 1892581) (lf 3178821)) (node (lf 10805829787) (lf 963883583378350214) (lf 136904835670185) (lf 3359103)) (node (lf 88859811120685952352403462) (lf 101553901283135817486237712) (lf 111225344864161882050265136) (lf 123155772080156)) (node (lf 35737416572945) (lf 6376087579) (lf 3416479) (lf 109964048269376)))) (node (node (node (node (lf 1630343) (lf 13893173320) (lf 1630343) (lf 1630343)) (lf 170427993604118) (lf 139103322218701) (lf 3326231)) (node (lf 47832446984211) (lf 69823216705591) (lf 1612345848116068390) (lf 3211615)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 62129722662957) (lf 1695751)) (node (lf 58826892337187) (lf 1540282755513507910) (lf 139104127525053) (lf 136350717116456))) (node (node (node (lf 42332338626565) (lf 15436734566) (lf 42332338626565) (lf 42332338626565)) (lf 2039977) (lf 105784551419033653416149022) (lf 3457321)) (node (lf 10330573015638421438472) (lf 1581121) (lf 66527500755017) (lf 3457383)) (node (lf 1351843) (lf 6241755205) (lf 139104396091597) (lf 17046757502)) (node (lf 90671650296583557193433100) (lf 66526426882121) (lf 140203706269886) (lf 139649520484396))) (node (node (node (lf 1695903) (lf 125359358771296) (lf 1695903) (lf 1695903)) (lf 35738222026797) (lf 106389051217826615441096736) (lf 3359035)) (node (lf 85835946946058649289785356) (lf 11953940561512800755778) (lf 132506789404841) (lf 3252619)) (node (lf 15369347237) (lf 1695943) (lf 69826438291503) (lf 138548666662936)) (node (lf 12819226791) (lf 15101272265) (lf 70926621089857) (lf 12482797626))) (node (node (node (lf 1812111379) (lf 138554572243056) (lf 1812111379) (lf 1812111379)) (lf 16980123837) (lf 1892515) (lf 3227975)) (node (lf 10671579287) (lf 44535120453641) (lf 1925227) (lf 3506559)) (node (lf 8486285992611741450374) (lf 132506252353737) (lf 132507192107217) (lf 136349911810076)) (node (lf 132503030849709) (lf 122060556427418) (lf 3547567) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284e04983ae942311dc42a4a0f8e2a018a506c4771005282e0498a09885e0eba503c50f03692816218839e8d2b17142d945e78dda179c001467b8dbe19ea303c6df0c0d17e623085f90d29280e29f85a0818701cc06180368ca7194c05e4a01917a18e24ffc273042927f605e89c3059927ee1e7839293f3104c1ff49f786de0c224fac58d110d25260f689528dc717741b6859512921b8a4f9c28d058627c645b89ec93df026404a85ec93db027410e49eb85da127a4f4c11708cd279e1e389d68c471b943114629813a27122ffc5ff0c51278e0fa89e28c1b1834027460185da126a096c601013a04b24f2c66d0cae26ea31fc4e10b3117f62fe863e93c7177c4a949e18bc204744a9c9530b29277e45581928c7b1b9431e49dd82be08524edc28d02da26ec485819093b3064c16588ab915618f24ebc36d08cd275613089d48d171a2c19449d5822a0b1a4e9c12303f200bc0c980bf13a318fc36c8624939f13ac2cc49cd805e02fa4e5c14d0325272612f82c4938f024c4aa49c58b2a02e437486278d62189a4e1c8ab0c45270613c81af039926fe1e28594937b0f2c2ca49bb82da086a4dcc013002a087a4dbc4b702da06324dac2990ba20b124d9c413072d0e6620d83e107311a4e37c869293630fec06949af85ce0e3a4d4c58f135126b62b285310b0126ae14c82c493531de438488b08403080403149a788fe001a4d2c531134714fc19b49a18aae10dc2da41fd83fa0dcc2bd499f84ae0ff42e0499d820203424cdc10307fa114a4ccc29f0439265e0d68254932b11e419b49938d120ca24bac09112e9264612f87f2931f219c13487b2931b0acc15a80629317111c2dd468d853e202a046c08d12e916f62de884e8be717cc3464989886e16ca4c3c42904f616924c2c5db1105260e04680c48a0306fc0e2850103512606278859892ff0b941cc497d884625ee14285a492f30edc1c942ad85560ab4031490d921a1aea4bbc1ad039525d6214839292e70a2c12b49718b1e1e624b7c4c509721e644b6c4770f3525ae2c687a092d30a0c4b3c15704292596386858f11621e62315c6f30c55258e0ae82e50a7212424b0c2830b5315042d448a38b4211e4451495f86960d242d0495d87ca16624adc5390b4125662b385b892af0a34161495585ea0ec24a9c8ad059925462c78756929f16343af494d8e3222c24a5c35d06be0c7235ac6f30d69252623385f98bf21aaa4a3c5410b45251609e8160928711dc3ac4941888e0eba49fc8ad059524f6335864d8de6193249dc733000d24e639b80069187230c35a49378a8e168a49ac70f000d191e377864692670f9c498c2e5011e0e52497c705116124b62a385a692570dfc23a49298e32001a35bc6e50d6d249e38a8006924b09fc2d24923811e0e62490c239047a1e2a48fc241047a1e7a48ec4470b6d246e26c859892331bdc1644917851a22ea48ac8ed0d4d242e45a86388bef1c74003881f0bee11ec4128591105a120445445f78e3a001c2fb890a9227040c069490b92161694416491186920ba2487c1ed0f55243637c86d08bef08442fb46538ca61be4310490b8b2211ec41249058ab2154446ec04f0652183437786888bef17dc11d87f68bef17dc459c22f0f8d17de2fb8241120a1d322fbc8b30f56097411f878f03da23742fb828b051a0a643f0882f04ee16e441685990a9e1644257882509b213944138829113217643618673059917de0f688bb0586209c33585f70b321ad425784d909b62094414814f0a3e121c483c2d907292376120874d04ba0f44410809d11ba20b413b87e1051a241c16148dd87a220841f08823076e176c46e48b3850622ca484c2c7120f22dc10e48b3905a16444594905822a048c3b7882307c2240e20e8392920313942cc48ff87c223da47ec4290b4923ee29c85a291bb027416686690c02194c34988dd043a0e8441788f9851610bc2dd48f788360e4a47ac46111e719c4357c6b10d5d1bc637886f30d511b4e45f86d291e315d42d788d591da1b4237bc8d50ded1af637286bc8cbb17fc32e48ef823a1182476c6f90ded237614c865311ba08741e8809d104123ae35e86e50df5237637b865305322372474c6e50dc5239e35d849c91cb18042fc86530dee1b8c10d85b1092a1652471c0ff0155238630086930741237e08a82cc91bb08742d98093013a10bc1d7882091b71bec32bc6e50cad236637d88d78dca1a5246ac6f90cd1234e1e188208067013c019860b0dda180a468c0910429233e13a8214919b1a0430ac04f0be61852465c40908c1232635d8898918f19642fe86bf093923162068419066d230e379866a918319ac45fc6f30de122f637c86ba917707b40b682c31173086c45bc669116b1be432948b3904a1c74458c47b000d22be09f8482915b1b8c455c6e50cd917b6001804f0bd21bbc30645eb800617b42f546738bfe19ca454c413084a0cda453c3b5114b024c10e48a3881e107c19b405580a6015415d48a180060ca42f586df0d15227e20d85a0913b09fc2d145f1800617cc2f8412d8ca60872093c12d024e018a44dc5690b7122660b6849c912f05cc2ac849c912b028421c83a0880f0da4203846691271014218846091230b941c7488f8f9a0eec3e7488d911a21ac25c886c911b1314259887491171fc43dd887d1113097c14681f50589) (q (ReplayFast.packedGroup 6 0x64258dc1e905360b1258cc47f0fd92c5e3f58b1588f6249a586cb0d10bd2c4e4a68800962311ec3514b0f88f624ea586c47b0dbd2c2e0af8159126926e64dc8710961320e4408872911b92c1e1ea846e960b07d43c249cb804a272a581c14702ca0632580c21b14e60872318c63102a52bfe0128151032504e60c9813903212bf6425833695f7048c16349a395ee268a57cc37b08e12bd62a0854915e92bde29c854515eb210c19b49a390da20ec4d145478a82151a579c7b90a721ed2578c28b0b712bbe21785b695db07c40fc87a895d7046c2334ae9828a0632573c261023a0b1a005c18d00160642572c5e90bd618342aa868a95c70a4c4e44ae1805e063a56fc7bf12d21a8a21ac43508c12b761aa835b0af11d9614182850ec9151e2a3886c927f134c0fc893f0b292b6e1aa835908c92b660f4828f05892b5e08780f301712b4e0908ad295ab0d6c1ac85ae95a700a40fd837300e12b463c9833680ef0c6c18a8077006d2b3e14985b2959b0a4c54c4acb8f7a055c36c4ac987d6273a563c63502ed2b162ab85ae8a2b154c28a857491e312f42ab88f095870174029820e9583155c54c8abf91aa15d255ec47f1271070e0cc81c2957711ec49c4ab98526275255bc54f0b712ad63fd8336956719a447685b495630a6c14e85f4955f0a4c4c44aad8a0e15b2555c123022a1dda554c7cb066d2a9e0ac8928954b26243e64aa391b20e7a550c293153f0b1454ec6f715312a6e1b7836715192a662ab85b0952f11dc43c4a958bea19fc1784a9389e229fa548c3db139d2a3e23b886e951b10cc21d88dc951700bc26a8192951325a449c4a87817e02e401489ee83df07bc02081c4950b1ebc4d187b8950709742d24a8187ae166253fc3db0b3129f623f86d88c93183c3124287850e16920d3c36911b9000e0018649034d298e4f6821d14c61f9a53dc2f908fe1a1253cc8b5137527260f689c894bf0a7c52f899894ef21e4270882c94e705a45394a75851616ea52fc21b14be29ce0b289ee94e3196c31683a294df07c42bd48cd8af618f436a42f386ae23341794a6d83ea15ea535ca690eca097c3b44a6984c2099c3d34a6789b61662532c04106de01c2531c09314ad29860a7819294bf05a410d4a5d8f221e342f64a5b8706162a352c6150d49296622283fe93a720dc1e487508e431c8441b49938dae0f0c36248d38dbe0f2436b4721877620ca384c761079620ba379c6f311a61d32379c3bf07961d4a377c34f06960e5a376c3fb04b11b961e389d28dc70f1437146df8e4e001a36cc73b000d1b5e38280068d8f1c4c00346c58e4a001a35fc709000d1ac639580068d471cfc003469d8e1a001a34cc71d000d1a1e39083368d0b007c00342fb86be0bea17bc35f05ed0be61af82f88ccf1c8400342f386ae0bca178c35705e10bbe1ab82ee85e70b5c17942f185ae0bc2177c2d705dd18de33386368c3f199c30f46098cce1822027c6a3009d000e35180028c6b1b7c31a467f8dbe19fa341c6ef132517a637785e88cf31bbc36346758dde1a72330c6ef0cf1186e377861a8bf71bb42fd46458dda191207ac67501e9190e33a86428c9f19d432746518dca1a0a040c6f3010118be37986608c171ac430540718d6201c2316c6b10d31186635886868a0b1b6428241d78db2075a007c6d9001d185e36c86d68c271b6435f460f8db21a12282c6c50a09075e32881d681eb18bc07a460b8c5a03d2040c619010101c630b8070809f184c02745fb8c16013a2fac60f009d003e2fd800e8bdf17d400740038bde000a515ca1d1455274e26a89d293df004c4f7432986b60ca2371c4d10dc5245e12f89168067004401941fd8bc607f24d0c5cf1341295e1ed8954938314dc4e04177802a05da0bac01502e9158e1ad856286ef0d541bb42df85aa0b7a2b0c35b0ac111061ac8440887f0d6421f42e185aa0b82018c01100610bce00b82f285e3005c17842ef802e0bba1bac35506e9029600980a48147004c0514a3b86ba28ea52ac2b10b8100de00c80368073006401c438786ba0e1a1c2c35d07090e261ae8388815b006c05640b1803602c2055c01b015502be00d80ae82ff00740bf456d86c615b20bec01d02f9060600e818088a70d84229445586c21152228c36108a1281e0ee8a068187006406140e981d226c24cdc3611335238e00d88e294a70d841af83b5106529463f684bf0fc1232604e83a08c23184402746f98df22322527c09d043d17a62f480028d931334269886c8ccb19d4332465f8df2197a344c4450b7507fe10381ff00c50ca619485610d121bbc364464b91da1b822f9c1a7065217cc3254a4d87f216ea35dc6f90d76126a053c0a70759283e3f28a0e9497141c2db4a498aca16e2523c53d092129161548254948710bc2a785c0948311dc3974a3f8ad616e251ec54f0af11b2e2ab849c8c671bbc31943b385ea0eca308c6cb0c2128ee1a283889473058c2a784ac946f0fec12b4a358fd21fd421b87e69467150c2c348e78df2239a518c1af04a928be1b1835f095928b63978006945716242c5834f0a0e0cda514c3f90755289e00e801f0959289622383aa9447288c26b84bf0f35288e3c784c1104d288638684d70e39287e15b82b900c528365068800943b0d8c1ae858894371494291886c9433006c0034a1786da15ea50ac47710bd) (ReplayFast.packedGroup 6 0x176c2f1887e979b0cd428780d304b11dce3b9833696430bb41dc843716412a862e88aa0934b211c4d24bcb805e0f1c05f4bc986be0d841da4bc7937627b43ac4bc58d0e001a495c3df12552f0e14088d0978310142198460977f0db422e48a991521e9a2f3c5e70cee0b8231ac6350be92ef6215853f0b4d2eee2b3891c97730f3c1d54bb78a62168a5d5c3d107252ea609185db059926ae2e389aa958312c45604b2d8aba2372515c6f715f50e8e04e83c105da0e8c5d4869680eb136c0ef407382da2eac54c403787d60dfc18e803700e601d4596847307f228aa5dac123131202f45d9c5ff0e01077e2b38959095a11fc0ef817c976316cc48a8460975f0f440554bad87f2114a5d5c8db04412afe55f85b0921706444858220963b17fc3218b1d01792d3e1f08150831f02142f541518122240a0a4c2950cba190c0c7819102a205240fb8b4e830311ec0c04ba98c26127a218c439086223725d3c3e51301154e2ad855311b91a56476869493870b1c4e180bc974b045c4654ba389c612b25d0c14516d12e7e25d82ed06112e762588b928d9712c436546018aae180246cc5b311b20e925cdc269058905ee0bd8226947f28fc1d24b99896e22625cbc36d08c902ae1d880ab07552e562a485a68157041c0554b938aae126a5c8c65b171f18b41d04b8d811e0e4a5c5c12505952e262098392834f0dcc0d34b878a822e1614185a291c30ef457d88e10cd12e0e37b8b7296e32dc42bc4b818b6e16e4217828b08ca2dfe47982ca96fb0db426a857896f7147c2ba4b79882616925bbc3e50c7d2dd61a785a496e7048c1654b71921a126a5b7c4010b492db62a785b69643126c58bc6c10c5a0e7a534c16d149d29461f0859891ff07b459f48c985b20e3a45dc537066d1fce10888fe8e2b1ae43218a8a81fb03f422a46e583f20a644f289b489b3249c5b78a510e2a1b943f985910fd6136427284eb05f21fbc3f088bb0bb22db245dcb170f1223240478749005e02443b4808304761f74135811511be19b431180bf016e0edc1e0809307621f9a372cb710fde29445b988a90dca2c82454c5a30b4a14dc45446e596da2c5c3c487a7029e07c4464808f0e9202443b484af022a29a411787c10dca1f8427087ed117626dc14c86390fea2ce645a88bd16711b9658b87891192020c3728b630fd12dce10888c896e3232410885a30a6222a42d24a5191922944047874894a329445b7cb6f0fe116b609181f9005e0db426a80bf0c4a188c30b866d0d5615e416585ad08c9231e25e816d0aae231c10f4a518b322dc458b878907a20f841f287e70fc200bc58b8789119208bc11d80910f821f74555809d14a12dc61db8b6f0b321fc25b7c58f16412c5e11f87f10b1e2c5a5b5c89713dd22a63f288a896cb045c05c4b3d91da262258ac2ed1679298e4dd88b7059528fe31686c093a319b41614995899e00bc482c19313a202f2464c9950fe2232411f8788919326543f88b6b132a1fc4531839507d21d241f287e1005e2c543f585910fe61f944d98397084a0cdc47f87e908521da408b83d10fce0edc04e8905017a1fb431088b50d2627b4464828b147d298e4ca87f1162a1fac2c887f311fe1f945b283e505c60e4c2098429066e1da411787c1047e1e245318b6d84761f72531c7e9023a2db453182410e91298e3f48b6f0fde178c5314b6f94ce14c43f685a304ba0a0c45d87a696db0a2c14c87f50a1a16e2531c1f9059619a445a8a630fda26ec5b54a6394c62dae11787c08d5b183c3564b6983f22a2a5b3cb5d05992446488839296cb2c543f585910fe62c664af82e88bdb0a5c2f6490582da0bb44824a51817a188445a821f02da2c6251ac8bd093d277e4ef82cc932b16342c787f30fd626541428b66932b163c3f5858d0fe61da451a87dd16ce097414187a714a226cc1cb87e5084a2652528c2e505ce1f845b2878914a21f945b481f50fde11e419b841312b52da65b58b690fd12dae20d823d16d5294623b8a5096cb0b943f081ed09ae2da43f4841b16ca2dae3a481150796278c4ad87ee96cb0b943f084d716d21fa420d8b6507252da61e289e096cf08540ac892696cb0edc1f383e30fc21fa426b89e0946b163c3f5858d0fe609fc51a4b638836169251ac7e50b4614d42a285a508260cda464c7e7146a2322247c397091e169a137c3e70729096e12d825504de034a5b0c2c916bf15ec5aec6170cdd2d6e1e883aa96b3077c0f085b8840308241004b578b32136c27882f895f7174c57d4b55804e17b25a9c3d707552d461eb8a24969f27bc10f4b4d8b9e2a625a5c0f901552d260b689bb0942184c32c4b4785d20e3a5a2c40d088a11ba5a1c025010e02fa5a0c09b012e17b259fc14f136e29e431c4b3d898605b4519c49f0d860df632e89ba840f081c1be8a3296770b941ca48d591aa15ca59cc16d093a153c578821a966f05b40c84b358c461aaa599c4c305da0c241b285810a9e126a598c4370b5d2cbe0af8a46965b0dfc1f58474920b29c410f48df83f2237a086c0c9021a03821b4c57b0aea0dcc1b4890496570a7c4c488db13d92ca614f8b279376236c54c4b2588ee2c8e23d8a2c964311ec3f540f181e203cc23040ef852203bc1634b1f8fa211ec36340ef81de0942318c5e70c611db62b285b68e0f1c1c3b688dc960f111c5834b1d8432))) (q (ReplayFast.packedGroup 6 0xe7414c883702fa211c02b833106660cac62a8773023a313449f4c55850a23f21cec299042e05f442380570bbe07e415f818306ba0d841ce86eb0ce60b2c085841b08da0f8c124439d853205f442380570bbe07e4269835d06c216541db841b08da042c1658669116a23b410e88a70b660e744194a1d82fa211c02b85df1096134c1ae8361143a22d4370859518a30edc2978c4c943b28740be8847137620fc23b8c5096a70d841b185c08ccf3154333417d845e05f441b8b531066015c11d87fb0bc607e43e58c4905323194120875098cb27c45b94b5386be0d845ad417d86be0d840be8b53106505f61208751047608bc62487cb0ff6060c63283eb0b2e207c0be8bff107d319602b85d1053207e41ae836108e6042c631c9f1059531861af836116b620ca421cb5d0af113ce5b982318dee2f5202bcc6110761644425823100ae22743fd405798be08c4421835d06c6015c279858080af0afc6318057109501861768a3280af08c4421806100ae0d741b18587170a082a631c66718c3317c118884306ba0d8c272858098bf211c2c78c55107531361af8361189931764f688a71065316e1468ae698af018402f833304aa095c0da80e9027a08524e9c1ed136d0b4616889d2989f0f341d54ae582be27fa517c1ed175128761b0836318ad233e04888ce824b049430a494b82da0882453c35f06c2229a390c2710b4515361af8361076e313a168c35f06c20edc16842318462252c423452f883611aa168c0a70e4108c62a6818310860cc41998a2f1076268c29e852f09ca1ebc11887cb05a2287442742d180c2015c1ae836106c616fc2c482d10415287623b883f02da31740f68269053222e44d5423189ca060c03080570462082c50e4a2f8a9a210c5728a2f045e136c41f87af18b607b462ec23b0ff5316e3e587af06c20d8c11d87fb167e0a2c14c85bc945f060c030805706ba0d8c2c4823b041505f60308a2f08fe05f2572c84306622bd42c88ae498b307dc164454d90860cc42a6853d15ea2b94333c591107505e60bc86668a9b15343c9494b86620ccc2c6858f1346212a01ac035129531462c7883a8a9b31442a64c57851617022a6c3330656153462ac47b0ccd31461988333134608fc6284c53822a27ca628c58f108d06de0308333036e050c0da41b7836e06b43334c4f87860eac4194c4d876e0eac39041b780c20ccc0a181b685530aa42df4c4b88f621ca624c36306c216dc4274c4787d60f5c17b4c458b2221aa621c5910f3131065ff8828863f0fac270831e987f024c4e24c3d941616ca563cac7156130ee437887d0a3a220a61cc591100130de3cb81f910c530d62c8885e98671e642c887a09177152445d48d98f2e1e3c3ca87a10f0e1e6c3a1843705da171404e88d89863055c5e14c2b8f2e1e3c3ca8c2b0f352a9655287ce985f30bc618886b097a21b2618c4b7099221d2617c7990f3a12c43cd4c2d985a132426a8824985b21b4267882896eb0b8c213838e93ef2dd42d1402d805a27da615c79d17da1e8a614c29f0435309e2098425155130963258988984713945f04c2186860e4260fc589068e160a308c611178506ce0d98aa8963f2c7c3ec4c17982e1f62366c1590d8d013e02786cc983b00bc3e34c1b848a00da60cc3d115ee2eba60bc58d0fad06ce12a81b30d8d30565f087d88c3b142c12a461182ae1b1a052c6110c3a0292609c87305321f4234acafb0d2a19a25abc409023a10dc1dc8bb08a5f14ec2978afc968318f45b4882c93a318f44e84a3382da12dc5194a61899e29821bec59909e2136c17c8241045e02aa0a4c16d005e05241be4ae58a8614cc57e426f85ca09ba56ec4130b41048601581208b5b0f1c2d6493f8bbe24fa1b4cadd06d12b061ad8ae491c310dc4704121878e048216dc2d505b528fe1e08a3e95370d6454d455386b6154a0d3c355034d10c61ac84308b5b178c2d64a8d80262d023b8c3591519179e16a85e68e0f1dc43834a658236299252ec70b14b9170e2e18ac08c0312c4300403789e200da57bc01f16ad2abe2e98aae959b174456642f3802e0bca542caf51509022e04586d695eb14dc57a4af38a6a2bda2a3c54715e530463d78336981f1f9419b4c0d908e0cda17dc01f05f50be600f82f8981709fc47d490d897a07e40c64649921a1282090c36f02420c2432480bc981306bc12c4c078a6e168a602c5d70b392d9604e83bd16c9300e14182770f7e245c3fa4c0184ee16925ffc16d09860e8a5fec84f066d2fee33682ca97f32aec4374abd957a21da5fbc255035a24e25fac40108b9235646a85b486270ed418983ae97e714d42d14bf18036007c1d84bef8a4621c217bc01f05ed2fb625d855716412fae1b7812508cd2fa61b7846485bb12d44f542db85b60b744504be78b2221b25b0c5e302460db45b04aef8d2622f424d83a50a9e2bba51fc2ed013a28fc24d46f1878e0db42eb86f097cb0ea42db441188220ffa5f1c2830a9524464888394963f164458f46f1822e102423386f10b392f862c887d097bf24342ba455f8536157c2d84389868e0e22560c51d158124d60aa8934953b2a741644bdd84ee095a5edc80303ea1eda5ecc5910ead2f5e46d8988971f10dc2ab8bd7171e1b025ebc4b109392f562e989888fe309dc13f87f10526201a5e9c0ff01592f461e688f6979f) (q (ReplayFast.packedGroup 6 0x329e2c88852994b215442b8ca383f22a823fdc4130ff5328621b8854993f163443c4c9d84e61ef264dc7b7145b30c45164c9984de200264bc59110dd0c5617284e70629282650488588c97174c1dd8aaf0c96165264ac11d1927099c63a4c9188f61b12647c479066d1a1623d86848d77155c35d4c8d8b1e21ca5c9c4bb1725322e2c68c898b1e21c2551c2ed1545321e23d885e990b16344334c838b1a216a630cc610ee932064318c37154120ee298883a98ff0fa43bf4c718b1a202216bc2d718e2203263ec4791569312e17c83b482ff312c3514141828205fa633cc670dc131ee13381ed13c1076e009801707490506113814104a905fe113825503b605fa63cc4790d0d31de2f083b70b2a163426b83e7105931d60f682cc97d3046c5f44c7398621b7a638c437073d2a561ab8a9498df23b45ea880c98db31ac2d24ab18bea2ac40f482ca98d7104c62748ad915a165248cc25d0ba61fc414182770f7613640f68919155d31a62c88a8e977f173c5df4c6791da2f52630c7b118621b1262fcae70def1bdc5574c5d82aa24e262bcbf1116131462ea85e110cd313e2128c4d88fa0cda4dfc4d7137d312622685b680f701ec1c24c2185160b1a607c3d301192f2613c85a2978b2df43d94bb3890230325d1c58100f6160a5c8c41918192df629b8336944b0f5c2238a810b6e12a451248f391e60b325bac1f916f9138e27184f705f12da6401847f12512d4e29a85a09633176443e4aeb8a6e3032215c4170856303229dc53b181929563d28537184d289e51389a6918b11e44624a53884a0cda265c4c510da132c4144a1f8562089a262c4d1098a209250ec2e3066d14be1e7852e94330f3c5ba49ff884a275e2098bfc9343308423a498d87aa11ca4acc4d7099a2092481c47f0d6123161738336917710942a285a0914f16944fb84131819228e23b82f891130f5420d8890909f111c62745f18a7217c2425c52b108f109420984791819210e2b48062907f178c4eb483b882e0cda41bc5db058d20ce0fa881f8246178c16647fb884a2ad23f2c827078221523e5c7cb0f1e12d43cd47cb899e12dc41347af8716124409f847917891e4e20d855a8ee725642b3822309591d462178b968e3f30c434e4035806a22ea365c0351189080601a8200866f00d419b4667806a287a31ac03513190ab601a82ac83ff00d40ff45f1806a228a031c03500c5049e01a81268b7b240c3bf45a988261094606455b96320e3a2a6c47f0d8d14be17a80aa8a5b138c270878e8a570f3c44843ef89ca2a021cec47f0dbd0df62e8836386fa21fa1b0cbab10a50d7e3ec84290ecd0d7643b885900be20aa1a9c77f0852220a19dc85b10f220b417a8b5a8667118419d846486571e04213841515f90c8e44187bb0b5221f20bcc52b064614b202fc47f079e28644aa403598be199c425835d06c200d441b83e10a5d00d602f835f06c600d40bc883e80af10dc5c8403598c20cac3fd8c4900be015c1af835d17da207c27b80350ea2048c1de83e5063a08d401087cb013a0a6405e8bb3134100d602f84f707de00d2198c84305950cae121805e85a3177c44442a9851a0b120e3c06d0af106de1b98aea82fb17c4340417982f22e8a02fc05f0f2505de1f28b3a81d30bb41cf40c383f20b1202fc17d108e163402f40a784d6237a02fc05702fa211c269884b00be1fec06187cb02ee06dc41b85dd0b2a1b8445a80a7047231743a840a780be1fec05382390ea1029e06180e906660cc419581c7181e212c145825702fa211c0bb87cb00ae134c0db88370bba165437088b50166238c05382d1043d029e061833306620cac0e38c0f01d2212c14582570166238c3e5805f0ff60d8c1b082a9109e05f4423817700ae134c0db88370bba1654370869304322f24053883285a3027452941c782fa211c425817701861f2c02b84d3036e20dc2ee85950dc223b445a81c7114e20cc4c48c48838f0d841b1828b053e16f20dbc84b00be1fec20d892482ef0d741b08c5081bb05b436540d981ba036423040e980be1fec13f884a8187017c11487fa814f10dc1d0405f9096017c199833106560a2c5a9884f0526303c05381b704a9029e199833106560a4c13b8c0e80bf0e743e5817d108e015c2ef81f91096134c02f825d058a19b447485950a9a029c3a8405f90960e743e5805f02fa211c02b85df03f20cc4199835d06c20cac1b180e914aa213c06187510a9a24fc085810f023e04543b9842308da05f4423805709a615342ca86e70c2e1bac321871f06a60f7c2d3881f0a2600bc2ba81910272155c2ad863502ed030e0be884700be015c053893f07c6042c1ae8361083611b2053c05f02fa211c0c1835f06ba0d841db80a710660efc40f841b08da163c41d82e50722030c18b40e990960e743e5805f06ba0d8407483b70a5d029e1af8361014d03a63f2884b073a1f2c02f817d108e015c2ef81f909a60cc4199835d06c20cac2ca893f0dd6042c3398643058a272413087af0ee6108c23683df103e08b43a88b69028a2f0a02fc22d02fa211c02b85df09a60b442ca86eb0ce620dc0fc836106c61d445b9828b0b8205f442380570bbe07e416884d3106e1d44091895304ba1654375867316e60a2c19883330656213c1498c0f04ae095402f85a50b46315c07481c713fd0e764258a1d109e) (ReplayFast.packedGroup 6 0xa3444087f50a8209545ee85a7035e0fec2128bfc937f023c2f089bf105e0f9c59d8c8c95bf023c405825d11fa1e0c1338ade921b05b4486488f8a7e223a4e0c2790b49080e29b8279035e27040e58203008d2a9e11e808c95131f4c3ea87cd17da1f1a536c3530b4928564d4877e93d7131c28f836d14d925161ad83590b691c7e08e8267058d0236046871f10ce1634477c24110c91c7e120808d0e3e2184432858f1429223e29883368e3f02343ff88650b9a023c3cb822d0f9e0a642c789bb10be22d462a86690eee049465c87b286bf0a6459342f397560e5417282f916b60ec40838bac8547130c4f5408d848202344038c71045a02343c5880705e61f0c151835f0ffa0eec047871f0dc22cf4145829f0fba09dc12a8393082610942888ab48e3f16542c784d719321fda1afc08d0f1608b43e182a3011e0e4c2098425156a1c7c145829f0fba09dc10a825506be06bc4a2471f811e0e54116880705e61f0c2c7880105ca1fdc1e284d70b2a1864370435f811e2a9a0afc6190cd103c62c8877881a709540698258811b090411680f1011a1c7c2e9815f0fae220c42c829913121c04339835f0efe10ee08e826b058d0d7e14c85d317361eec118cc311271057e2e98c170532163439c843b10b5023607885d30546057c14c82310f3e1e5421b83bb011a1d8c08e867f0f1209dc5b78bb08463057c07882a306be08c442c467f8ba6317a118c08d0532174c118877f024a2a221afc15f053203c42e9858f06be214c394843b886e0eec4c487010dfe1bec339865d0c5a23a410d89bb112a0e7c4df859502d22a540c48b8a86bf0a642e98c5513520d7c21d84d915ce19a44768bd5142110ee2e98c551352047413b85a50802284421b83bb17610d7e14c85d313762f5c21d415f8b3603c42e9822d0fae1e1c3e6888f086e023c2c787d10cfe2abc3e0827702be1694338840106be1abc477467f8fa2023c3eb85d30df623a44df826f0f8d057e13b859b15ca16943d28c9506bd03c633f871f0cfe0e6c2e982a3045a305c14c80f111061644047886f0c3219a45cd87bb02be2b945e184d915ce1dfa30cc8b511da30f410e40f18532174c645858d011e0e4c1ca840105b20b9441683c509ae26fc65a86e10dd61ba445a88ed0ce61864357821d01e2086a03dc07b0b052ac63de82630f4d19fe2e982a3045a023433f87870f3e1d8c14c808f023a0e542c7879905ca1e3c1e2896d0f1e12fc2ca86eb0ce632c4163467f854602341cd822d15d2163c613843b0cfe21ac0478c6b072519fe0478393072a104c462443b8532174c0b684c1197626ec4df89a90cb222d432b811d0c2619a437d849f12d62b542d9801705de10ec33f8ab0984f1f44047839308f2309a574c08d011e0e4c2d48c6d10de2ba423e887695d31dfc08e808f0fae0a642e984b715d22a263dd808f151131b6047884707252ba60f6891715d231a613b84d881e305a40784c678aae239a612c61311312fa602b821c81a704040694ab383f2155c55982ca977f284c4a548db9852236c2d94b57986224ea541cc310d61294e4a387d4938f05b4260849c92ef055c4bb48a5987a26621d9c8b507651c5e0058030876722941d946c794162662325c9c7043911664cb86c6854708b41db845907d20f9c15187cf0f2e1ffc3bb886510460a642e684d70b2a1b8453c8c850ffe21942e683b70b2a1bac3398299024a1ecc430828318d90a962098a5285470f4c1f383e908b20edc11682f30c961f0c3c5876b100e1ff43fb84d7086e165437086e90d5e2fa459e829f054a0a8c3ee8c7105e6201c1db84d70b2a1ba435786e111da22f43fe87c304ee1b344008a830b4a1c5c3fc86150d9e10dc2008413084a2efc55a84ff0ac22cc2541c16d05b91b362d28413084a31f2325c3e905e60f9c1e98459076e08b463b811d0c961e1c3ca871f05322a0a325c22d08b20f4c1f383e905e631dc1db864b0532319c3668c2510562d5c4414c67845a0edc1f483d307ce11641798c770c960a6408e8c6715062082633c3b705320bcc63f8b1518ce31a41db82f3023a0a6421b8b7f123208c42cd812518d60c8a5bfc1f916fe2e5a633ca2310ee319c2ca4c7f853204741798859137e32d437588550ce60b1c12e8c6c950710dc5ea8bb10e0210043398a83058d192e08e82f30fae1f343e3843709ae26fc32586e90f821abc23088cb080230043ec4c778ece31fc3b187750ede0a64634cc67137d25ae0fb8119059504960f682670589044e089812488b30edc11683e907ce11643e787970ffe219441182990b9a135c2ca86eb0ce631544338b9b18e61eca22cc3e908b2201c62a8c7088b30fa41168c5508b21c7e4b5879e88b30fa417983e708b20a6438f8c251056220c58a8c6910ed309614c8c2518ed1c7e1e983e90d9b320c42c445987ce0f4c1f487d70f9a1f1c3ec84d70c961f0413a88d10d9a2f82183c71f0f090bce2e985cb100d05f60be82f081e32fac07882f3060e0c140c382cb08b216ca511ca2310ee130c4154b9b83da2e6a65ec21502ae24e265dc299196932e614189dc996f0a6414987c0954f2a9c10a4cb594f21b82659c58f0fa132c612e8215195f056434e4ae982da0b2c336863d15d20852656c591110d183e30786e699571694215c413066d09ee13d85a50b4618742154ca990b6)))) (q (q (ReplayFast.packedGroup 6 0x204c3e984d5053226ac334866d0cde22d431e8617139632bc2bd435f8a4607e417c85c7197e12f42ab88f10f8e15d421786d116b622f45c9835e914b10bc5ad48358cd20b1a0afca7b175d02962e38ad5106a1bfc09180a481d7023405980eb02be08bc5d78a7d05f117ce47688b5114903ae0af80eb069b08fc3d040eb82be20b4046885b005e08bc3ec80eb0be6219a075c82d10b62ffc43c809d053200bc1e08819109221c41f088c3190a21fc0fc89bf04ba282c08581150f02024420e80eb069a0e42505cbfb017926fe26782c5192a19a433688b50c7a2bfc580494783da277a0afc591151e282c1e88825011a02cc2d5802f045e1f446098baf02be217c1e389bf04d6251c3bc49bf8246171c4df415f811a0f442e3815115ee1de4436826b02be237a505ca0b151f08fc3cc4a0b941609a41358c3c94172094046802f10a6282c42f85f3045e1f42505c825011a00bc42983c10b8e16ac5058b4f0ef1282e08a822f0fa2304c04e89c2940b015c4f6498f98e6263a356c7670ede1ddc01785f28bf305443ba4403940a100c2fc430988ca1ab418448e1853202744704a0982a21d8a4eec1510edd26fe34a8a0b1385251e0488910901f20343e285f3101d23de0a8877c91870f8453346e5886e1a5230cc3c7078221422f9c299013a2ed22dec093141110fe2068b90887b269c43b42f385362b1a077c13b03a217ca046c5ab057e0bcc3ae808f045a08f448f808d137e1b9443e883b1106164443785bd011e0afc04685ab0fae26fc372887d1076220c2e384570532211439a826b171a10042068419181a13fc137882b087a1eec23b8ae510ee288c26c816d11b630a432a8659116a18bc309866904a2127c62c8b1b01de0334176843e887b171c14c8817173619a433588b511da22fc2d985b10b3a14a410d89bb02d20ca430c843c90772e244d2889e846308c43bf46e58fae32fc43b86e5151d1fce2ce857b08020d9423546e58b560afc4df808f0b221b92367c4c9029e147c09288c3090d0bce12086cf0eaa174c179875f045e1d1c14c823f0e8623dc3ad883b0fe6299c64c8758907720ec3a08bad0e3e251c3a248f784820bcc3af88f70d9e1d544ee8b89045e08fc3a1856f1982313c1c949dd848208bc11f87430ba61d1c14c83b707a20f943a9874d086e2dfc08e8c550e8123de12082f30ebe08fc3a1822f0dae084447b875b128716942128413176e0cda47bc56f08fe330201ac0350b4d1fce33483d1167a1d4a367c24105e61d7c20d87f30b490bce11782410e8e08fc3a188f70eaa16443ab894308ee1d542e385ab0eb21b3c0b68c470e8a277462f88db05e62ef2623c5c7053232645cd4943845e09043a38299047e1d0c0488741087619a445a89bb128523de1178241047e1d0c1f088f7188e24043ad4c478ade11dc66048f784822f62372c8f711050c0628f814f0cd619b433786b50c7a185c2438193060215ea2e1c6e503f2170c3e846cf85320f441f28cb0811b0f8c04646378dae11ec5ec4561897e12cc4124175916a197c4768c29049e16c40ea850302ea158431b86ce95c7279457145118b222fe20e1c11511be2c1416641bf8a22050c241417582ea30a208cc0831979038e13b81190082070c0418215028a07bc0df85130332169c12c8401018e038a0e1c0e501be100406385a704b2144c0e14bb58ba62ed2551c3bf154505262678148976b0ef45da4c27984e21a2101c32f0405236e14f88da8877176c21d467f852619fa5bac5e316e9268620c89a095bf0984629437d8b8e0df213cc27915bd2a5600b8a9492ef09cc4bb4c1b8486306a511c18314452bde6238af6869b0d34174496f89a625ba0d7c1af01a53356269819099a715d42bc833d06e92d5e135877d04d22d5c3dc4cd184c6328a1afc79506be1f32667c5411791333628484828aa7154c04c821c9997240c4354cc997ce21fa49bc0f10f0123ae14189368c032a644758600998f06e4285c54b0a16034a662c5451821330e1458cb717ba09542d285a313ee0fec2858aa899831d6c3a38759197f17441af4cbb88ee2ffc43c4cb984d209ac183403787d62bdc01b4cb597fe1f4264dcc9b0ef5022e134826304d61d1426c874101162b92658c74d162a1d4a657c371160105d6127813b02e9327601781908357073c0e681ab041d326614c89e4992b047c01589fc953f07e454f4a9d8ba20a4c1308a9c990b171c2e8887e9907107c2d04c7f83ea2dea63bc5a50b46103c4d2443d887a216262cc11918b1022e23d808a97270bb45c94c6d82ba32ba635c2771939317e3a482730e8924d60ad8934961b16445864915922a2e5a052c6af15b5004e00980a4987b1de4541ca830f69309e14c8c17845e1f3a21fc6a5087d300e4a28b0097f7188c5fd46118f4a18443b34307860e1d8a529ca530f4909ee26c827b0efd2f5e62e8214978707b45304bbd886e1d4a41dc28510752eb612e8283058a07b43a24b8b84ee2f742d185a513ee0fec30e833696df13dc53f46918a922ad2304c6090d212c9e200895a95d302745f44adf8a6e06bc0e5483b977a169441d85a2954f10cc2d949bf954e26fc1208884937f2a9c4fa8241047a2a9c4058869110a08b43ed87a315be31543c1811d137e300c43d8477191926fe08e85e1137e1bac3398c93059a0b1c3df81f90516) (q (ReplayFast.packedGroup 6 0x31dc4b0825d050a1eec3bf811504561f5c04e89f313da079c0f986570cb6198c313824f04a202f405c819d019201fc5aa42af828213641498071004a2164046887d0ba20abc11587d713da22d433489d511161dfc0ad88d0855f009442c80a500e2023414182850f761dfc0fa8adf04561f5a0a0c0a500e20094437882b10b209dc63b887d04561f5c14c8403157903ae62e88ce80e30234012807110ca048c052879f10b2166c48c80eb09b219fc53640eb804a1e7c0388865014a02340918859123220ac1e0843701d621f42e9886f099e00bc2cd814102f61eec19185410b5211f421b886f10561e7c267802f07821cdc43b84fb17fe0bb459087d70612153c1b2858514620abc0ff417b83da053c4ec4141814a009404688590e6e02cc145829917ba1f5c5e9814102f6001a0a0c0a5004a1e7c046812312320502075c5d3011a048c012879f105602942d68b9716fe020c35987f1042a190c5d04071814a0094415808d0f3e21bc20d807109b20a4c0758c7704ba00bc4b082850f761dfc08a89d081d701c426c8293004a21bc415879f099e023401782f710b221f427e85d103f2100c43b880f139203ac165480f8cd219b4476863d0b6228e40c8407180e20292377c3970d5b1bbc1744025847e0092300ca9b05b60c12201c5d10c010d0e25384f882bf097c4e84025811a009405983d117e208bc0af407184ee2d8a012c8a3014a0234038880f09b200943c7879507820d0c46187970246174c21b8b2717610d0e012879d0ba22364117897d142100961a184030d5a139429c88fb045e09741418285122a174c57d88b30cd200bc0148025116a31bc40e8a5f0f8d245642887770f661f3c0f68ade91672aac16389c30cd219b4338865f11da188c35785b1154a02fc2a7809d0b020944428877506ca035c23346ad8686245445986ad10412456504885710c62cac487c22f0fa922ce1a18a09045e11dc4d588b2868717c4117897d08ee0d0c3e38827197e20a21a1c02f14e2288c2e881f9022a2a743f28342901f16ac407890e91b316ac46c490f84ee23ec5b188d988ee30aa459ca890f9d203e13b88fb16c6282440788211052208c11781f918ca1f1a407c8fb16c62824117847706de2a244d5885717fe21d2038c8a3014a02344df807109b1036e5158aae80e301c43c788210d5a20a406d88230ba62cac45940db8836036c4b0890e8d5b17440fc80db10462e0c55740db845e25f43e38adf0edd01c646c840300e2036c3ca87970246174c21b8aaf17621c04200867312c21e1412f82c681b700bc62a8aab01b6174c42f877704c227445c387b281b700bc2018aab045e036c35682610cfe270c04e87ce81b71dd41308b8714f501c646c8403141201c43ca879d0f2e10dc5578123122901c646c8a09080600bc6168071050a08bc06d8145101e27640c981230c72214409687ce901f28240f681f9186e294c595885681b70244142821480e300bc5048aab14fa27641658a0b0cd219b433888ed0c4618f43578945017e08bc0c8800d101e29c45528a73013a0dc403888510eea036c2334a7d83f230dc42b867f0ef929ee42989d10f6129c63ce88570faa1df401783c1013a0454329899894471dd43b38bff0ef528463ca87630f0e2ae404e8669073322d44cc434388360f8416586690cda23b431185b3017e10bc041846f08d60e641a18079070d27460f689d114c128262e985d110c526fe13b8943137d27762d28531054926fe13b898713ee168c2d284130a1614dc15249ab880616ac615836f197e048c6508b7e92db0be45d748a3814a0a4c45184d8928f1e5c46cc3e10f25228e14c822f04ee330a30cc3b50b8f238c1ff43ef811a2bec1638865022a1dfc1e6815086cf11dc511435f84e62fda052c0a51576029414ecc97110508c60a7894681d71eec08a8230814b023407580a5053a0d7c1b3882d10ce0f1c42d823505361f621afc0a501d61e841af836787a2315a1afc08d014a03ac54b885b105a2ffc11787d8853b03ac04680b3053a08d41af88a311ed0d7e05280eb053a023442d847710f220b41e082ed046a1f6414c809d14e2087214ec0a501d602343d0822f0fb20a741f7887f197e2a5a14ec7d90f4220b465d885a814b08fc052429b85322ba2052c35f01d60234059822f014a228c5d740a5845e11dc20180b3014a23641b781230b8e324421b8bd517621a54380840904d219744f68610814b100c05285c705320a7414d87870f8e1f1438887cd0f9e1f4c017812306cd100e30c88230c320ef4410436f904621443e78bff10c10d9e21b82ed0986100c1848b2106ce0dbc59648f787c202aa46dc8a50f36135441348a5897612f43c7435f847e03ac046835f09b208bc1f085c7114a230c3ce896d05262a64380867315722822452c47704c60a4c1f082f9118622943e9887503f226ac33488b5133227b404983b11421229613185c719a22292461c3e11201229617c87d5105205b45ff88db114a32921afc0eb011a08bc1af826904d60f8430889dd08ee326c18383e1197e2ffc2fc83ef11ed0d7e1f0890108ee171c1af879d0f361e1c2ab82990b621c0433989ab058e07d408a830686bf0f842e3835f08b321d43ea829911ee29e408a883486bf171c1af8b23197e2a7c3d2828b04e611621afc1f90b8e148c1af8827107a) (ReplayFast.packedGroup 6 0x30dc63187ce84f70f9413d429b90c232fc3e74289806e0a2c65b81bf04a906ce012803716c501ce50e838e804b023401287a1000601cc059822f0fb20a645d782eb05ea1a1443c8a3310e105d619b80f18902001a012c073011a02cc1178baf0d0a0094134826b01e216445414025800601cc04680b307b600941178baf05ea0df40d98175188506ce001807307b60094117808d06fa00dc0488a191756105461a812303660b1c34a8669085e22d41d780930b2208743e841b385160a640d98cb682eb023455582890ece1dec14c8174851316ac2c8885f182621ac3e881f393ca10ea012c00300e60f6c04680b3004a07cc134826b16ae05443b1822f0c2232fc64d82f511ed07ce0018073011a02cc0f982f5045e23da0f9c08d0166000c012807305120f6c1be822f03e50a2629584790d9507ce62181f308b105d653c883480e70234039822f053611dc0ba828910ce216c3ec82af813a0ef414c8be88537000c1f28073045e023405982fb05360a2413d81748537219c3d0885b10f21f641de816d0532027402b822085130234134826b18c2184414c809d05120ef45024289931e1dda0bac08d02ea0a6c433407380e611dc14482af19721e82157c289000601cc04680b3045e009464283e5055e216c43f87d903f20a644f882cb022a05443c042af811a02cc0018025190a09a41358b570c2230f40fc82990992147455f854f09c2289a144c073045e30cc04680b300060094144885b10fe1f640fc829913e226d2144c591120501ce04680b3000608bc01283e505f601cc144827b89d601de172807680e709ec642808d04d209ac3088c9b0bf20a6404e8b5700e60c1a144c27b0512310a13dc27b10fd0a265f381f383e6170c622403780060a245b7803680e3155c63f403780060a241ed807104ba0234059827709b20a4c01b85d3045e2bec33488b511da2ebc17a85b30b6210bc1d7809313321f4c2ab8ba70fa900de01b807104ee1364001828904ba29fc27884e119022182144c23f045e000c038803704ba023413b8283050a136465b82890ba6036c50887b10f9a2b8c5bb8854851324543cb4071847e01c40ad800280e30234001803707ca01c412e828910ce0d8c117829b90b623843ec4289806e08bc144808d000600dc0598baf05ea30d4621825d0b561644609886b0fa2279457d428984ba05d60468c350b2216ac60986e510a501c6001807102b713ac4ae4071847e00dc15f8003011a09745bb807109b20a24117828104f6056c0ba886117b62ea2144c2930ba20974555822f058e05d413d407184ea174412e8aab045e07cc163866911da01c413dc7a110f232fc3ec41f38b560a6460985910fb100de001803716ee106c56483eb04ba0234059823f045e25f413b8283004a136465b81f310ea1e743ea877d0f72080e08a891683e717440ad87b710d61e6c3bd81af91921b3a0adcca3160a2a8201bc003006e0fac1088b3a806f02340598003004a00dc664414184220e4a01bc141006e1364149808d0166000c0128c8505fa056c3de82810f022ae433488ed159a08fc11787a10fb207e42d98adf085e0cea0adc23f02b505d633488ed159a31120adc15b0b221ed4140877882b7000c0468ab90cd222d44768acd0b221e6443581f9045e1f444cc8adf0126295c4294141806e000c1f582bf03720544144403784ea00dc49b41198b221e0201bc27304ba023408a803718d602962c887b4806f02340598003004a332411f803680e316ac2c88c13153221aa01bc08d0166000c0128c8503ea0b3433786170cd61ad4334803710e21e8428f84c9029e08c42bd8c7f090e00841b2855705b20c7c43c403791da22d4046800307d616ac2c8822f18261f4454c85b313da21ac21783b310a5009611f8036804731dc43e4003804a02940f98003035e21ba001c025023207cc11587d703060504432882b108a1cd440b808d0406136403887bb02b6000c468877e80070a641e385d30246098455c86690cda19c445a865f11da194435789991852093c2d985b11782025409d81d10a0605d416d8a9b0006101c263855300460c2a038c20309b2009408c822b0fae0a640388183028221942e9882b108a1cd440b808d04be0fbc334866d0cde23b432886170b6627ac2198174840704640f980a5004a0a6c06a827b0f76056c2d282030b510a6e3bf809117ad09ee012811903e608ac3eb8299011a20ac0a08865078e174c09180710e3e19b433886230d5e09ec2008461085e2f5c041838d142602e213dc0a503e6169208cc02503e6029408c81af908e169208cc02503e602942cd886f14da02340528025028207cc43281230ba61e7c415802f099e09ec3dd81af09b22ae4336862302322f2a0d7c5a5082616a421481ae84f708c40bd825f04ce0a2c13d41f3804a2aec01280a5050a1dfc14187bb04ee13643f8825d011a20ac0a08865078e174c09188450e6a205c437871f02be19a4336866f0ce21e7c32886170d5e2f044f5822b0fae05d647685d30b6216cc45a83c702ea30a44cc84b50abe12642ae8171012a18020afc02f02bd050601287371162029403883cd0f25036e14980da80e301c40128aba80e301c4012882b011a21641e0814110ca0234115829b0fad05060528071004a20ac04688590782211439a881702821364149841b055e))) (q (ReplayFast.packedGroup 6 0x18c31a889a84470ecc533837d0ace0ea411185be832b136c1be856706be06546248c1f1899128e47a82c6873b111c1eb8b511502262c2db82f903c62ab418885a308e609dc1fe42538b4a16844d2844d07fe16ec129899c86270ed418982f881f703ec2d042bb9316111c2db81e3177612641fe82bb073a04146254499860e111c3b6898b066e103c1ff82530b49116637c86e0887b0be421e4433803e2d4207dc98b088e10cc07d85b703c60aea219c98b088e2c1c02a85b708e215fc219443f870a161a21ec44d0c3110ce1a3838688430cdc298886288232bcc4d1853110d9100e284833687fb03ec15d43ef8a6a0cda1d9c4db0ee50e761bf844713190df653384db0ace2f9425643778baa2c62061c5d901850d7e53384db0ace2f940ef422183f2134c45682c4824f08ac3864101857e17542ec87370efe216443e8447123a15940f182bb024e04041af8411181907460e8822086bf108457c435d86ba216c2ea885886bb262c1ae898510c901ae03581ed00650ce65cb802b06710d764c58c5086a71fa414687ce8047008c432433b8af2290c23243398d4a1102191c5b90b4a293418fc9f70617168c283833683bb143c0ee856c860f14fc64142f38992053c0c642af902e1cd44228c0d0672237214dc5bb0b72112c421428987fa244a143c13d140d084e19c8336839f216411f879482ab055410a40e39562036e13489908153184c251408d89020cda045c08b0ebd00ee2c78002806f055435840299916000e012800310de00ec42380da8007009401d803701b616a40018c070f75000e0018025011a00a43eb82990076036c20d88650ba6076442c83cf08522aac2cd8353080200dc133871f0cd219ac33688b50c5618f4054887701c61e7c0e780e501062f5a0e7c025000600a43eb808d053200ec20d88650ba6076442c83cf0b360d4c38f8669116a02a443b8845102e01040d7c04301e3086c10e817302e227ba071c14f13a5036e01d80370b4902a63258858806f009401487d7007609dc26c825d05320234001803710ca174c4708afb10b219a41e785f2806f009401d800307be00dc2e8887d042220ea01bc00307be009401487d7007609dc26c82850efe0a640468ab90cd222d4476899913da16f42d94029804a00ec0148037108e169401d40378006009401d802900ae0b9412e82850efe06bc29c84e70922084c23c85a9072d00a601d859b004a00dc3bf835300520a1c3dd4029804a00dc3bf802910ca00ec001808d130e136412f80db10b20f3c4ba4071818e10bc4fc4029800600941ef8029006f00944378037004a00ec39b80710f760a0c2d280f10b5101c6038802510ca174c046811501aa00ec13380e3015208ac3cf81ed029e0b3433586b5041e08ac3cf85a70e6e144c003838f08fe0b6443b84b7090d02a601288650ba600ec001808d0fe209dc16384d90cd2036c47688590b6610bc1d780a901a227e40e7820f8b52120449c41cf8e6e0e3c00382e31765038e133856f0ba6023408a803b004a211440b800305fa0edc1e78859086e19fc26c822b0f3e07b40a782cd0cd219ac33888ed0c56193435780e308ca2f04199846106ee100434781510d06144c0e085030b5d01c601d802500e21eec0d9c2830357169460385a880e30094432887d0356174c10b88450e6a205c04682670a3e08ac419879f0cd219ac336866f029e1324476864d0c7a185c0f782db038a063428a857500e2074c09d80450ee20bcc2d941af804a219443e803b0356023408a800305fa09dc0d784d9153a0d720d7c5d3007600943f8827705921bdc26c4037804a00ec00183df006e21f441d821118ed00de0128037035707e40bdc22b0f3d00de012886f006e174401d841b011a045439b82cb0cde185c0bd87bb050608ac2d3879f0a2613242ba8557087905ee2e8802510de00dc001803b07be106c437822b035e1e7a0a8c2770b4d00de2e8803b004a02341458293006e1fc411584d90f761e7c13381f50a3e053c46f82550cd6066432681c08077009455d803a80af0f7c23c843f112100ee012829c806f0094145829306be1362014c1510efd009611f8003011a02cc0d983e500ae2a4c1178baf05d60bd401287970f0e0a6462b879d0f361e645ce86bd0df62d32012c00300ae0f945f888b1011a06cc012800307ca015c4ba8aab152608bc0598baf05ea073c1758a09006e30bc144803b03f200a45b984d90cd222d447686bb0b661b1c3e9403b90da1f545198874805330bc15f81f916e619a4336866f0ce222d447686bb0c7a185c40987d310d62bfc601806500522b4c0fe817b13b200ec28987b7028a06aa0e7c29b10c5015e00183e5036600dc046822f055e015c5338a09060e0c2c18f81d910ae11dc0e741d9877a2ba20e7c1f918ca07e45b9866f0c2e19b431e866911da22d43388853101a07e409182bf09922bfc601806500522b4c0fe817b13b200ec28987b1028a07340e781d9041d0c7e04687cd0faa07e4279430b811a08bc0d982af073a015a183c2990a990b6e40f893d03810abe3cb8795055e1e1a02bc0030366015c5d38a0880af000c5d3800307ca00944ba808d0166000c17d827b045e06cc55582db05120c1c185885710ea0ef404e805712950c2e0fc8cbf16e627c442a43078f9a1f543e9843715650b6e2d58851184e) (q (ReplayFast.packedGroup 6 0x12ac2b6402380ae008c076828313ee168c2d2853708262b4205ac09d016903c6091883681df03342ec84090b3a086c290851701dd03b602b80e58f421c344588c42816f11342e384b480af08fc02b40b5851a242204cc54915d501ae22689f880af008c0d9805680731474378402b84ce00e2011c02b045e008a01cc409058100ae0bd80238072008c3cf87870ec61e1408a826701ca1e8404c8795005607d4035808784ee2d8c2d2832308260ad4279402b8f0e1e5404e879f022a1e745d3878f05ee0f0403a879b05da02dc31086690d4e02e405e8083010e021401580b507c21e5c07680410f321f2c1d185ad02e605c41618a5d03ca10e451f83a50a9e1a6c2c480f506ca035c22f40ed8b2e1e7a05ac79d174e1e3c3ca859912022e2425789470746115c0b9817114ba03b421c845116da28fa04cc267022a1c2c3c687910f0e0afc05983d1183216643ce84af03ea04843cb85e3106619a4335866f0ce222d445e862b0c2e1abc096878f0a5a2a443cd87990a3e31fc0fe80b50a9e02642dc8087051603c2096c5e306da0f1c51e8b808243106c1ce80fa81cb00e401187630f0a099c3cf878701ca07d42ec8523038619a4335866f116a22fc30b859d08121e5c52883e1095e15d43f9854f088e1e5404e8af1043903963cf878701661e745d3878f18321e5417b83c100ea1e6c17680b70cd21a9c07283e10f2e176c21d88f9174903962af879c816f0274349812d11f20e9203dc3d114ce25b2035c4d914d627ca011c23f0045010645d853912b62b743d7403395ba323a013c3d10b32138c5d74023855e00e43dd877f0046099c0358865106619bc30b866d0c4619ac32686690d2622d42f181f5022a1f5c422802710b202741de8b6513e622544fe8083010e136413b8215028a0574437851f13d60b6c0e2819900820954019828b03a1009e3eb806b10ca099c419866f0c2e19ac35a8669117a22d42f18817108a1cd4059802710de147c4f5882b079e14bc43b84b1112e07f403d8083010e02141ca82d9090e052c5b580e480f7211403d809984ce20cc33786170bc627ac28f866d0c4619ac3158669117a22d40fa84b10af6225c0fe80b680f7099c419866f0c2e178c4f5882b079e147c335862b0cd222f445a81f5022a205c4228735012602641d8895505d621dc2588369093e07f4202807a804f212c1cd826710ca20cc33886af0cda188c33785e3022a1f5c40b88450e6a16ac059882b078e20fc2038401080a009c041839705ce11e423b843d1819009e2f183c7172e07d405f80b915ae0ce4013809508820a54350869f0bd61a0c0b7819f0aaa075a072c5ed043902de08a8267016e02e422d80e5008600cc06fc297043902d6257809301320c4c1d88369085e0bac2028461093e02d403dc219035e0392035c1f50836169413b841b0fae0afc26c80fb15be2162011c87d03ce1dfc01184570fae211405980df04ee04840c784d910b201ec17e806a83cf2edc453406b877a027408a8adf051a079c10e865b0c4e2d9405e808700d606ee21c80c90c1501ee14d8425082616a44d289ad0aca01ea0c7c84712b5048639b8253082616a44d285650eda160c227820081bf115c3bf87d7057e02cc25784df09ea21dc41580df07e2216404e82ed02420e8c0b8817308ae205c42287350b5a04b43108b650106021c0428b890bd626942fa85a101da16a4228876c81bf1cdc1298425082616a44d285650eda168c2dc844f04ee0154100843e804721f43eb88170e6a166c2d582bf10ca008c2a9889f08360aec4d28859088a0ffc0638c69022a099c56f828d043a195445a862b0c5e19a412682c7033a06ec2f280df0e06021c0c742c18a4620cc4608c04855f08fc02b420987a22142054c0a90d2d00e6104822f00710a6e1f8855a84131e7c1158038837b1af424d403998aa00e2071c25d11f900e658f80570072038c075c23f0f09038e1a680e30246176c13482c70cd219ac45a88bf012227b407581810a4a2a3a0c0c59d080216441b040eb812208fc3ca83d117560e5420a88c481c70a2c14684d9047e09d412a88d1027a31b40b040578a22220a01cc5af00721e7c3dd88650302220c075841d01aa325c44184d90fae042c1bb892b10560b042a98269023e043c02b89ed0782195432d84770c5e18b443b824f04a20bb40d0819b018e0e941fb80e283031f5c432855311061eec134841d0072047c087855d09b20a3410e8655116a18bc45f8669049e094416281a1033606f4063859d07ea164443780e388f2296415740398b5e038c3cf87bb01d6220c1bb8865053609a401c829c82031644441405782020d7201cc15d00ae1f5c26c837701aa0afc059820900aa040401c89f308ee07940cb8b5903010a6e2748c9684131cdc2dc868905361594104853b14b5038e2de84d901c6170c11f87870f2e0244146841d058e2eac334812d0f29170e3eb8865051a154c48445bd8aba16be11f8b4f0f2d16b61458a750b7210bc2a78a3e8b0b07d463f8bef0ae9157e4808c428abb03ac3cf45538126027442c83cd1281153611587888a2b079c035450f84d6098c3b444fd876a1c9224cc09d12950e7624c8a25073913ee57a8a850a621ee2279c451063e16da273c5a313ee100a25ac44d075d0ece19a84828753153c5cc437d827206440b58a8c86bf) (ReplayFast.packedGroup 6 0x19a40b8870d18da11dc274802b0922039c108823d118a0b943518b8900d60fc20b8c041122e29020a5c58f0e5616342f8873a823f163439d858f0e56010400286eb0ce6047c494814b04ee0a0c14289270e1e1afc14682d115ce1ccc2f887268297163439d85a50b1a1cec093c58f0e5610942098c78823f09fc2d185a513ee14d4209868681cf23b402085b3085e22d400f8005003626ec386823d0dae27b427e40778762264a020c2a7023e092c389805b00b2007400d80410b5607f2020c713045a039c0b8801f000a1a8c0208727109e1c940ba84270e3a0efc494807709ae16543758673023e1c4c00e801b0dae052c11386bf0516275203bc1270e250106389812702ea05c400f818305ce1cac18382db095e134c510807700821cca183c22d0e250b9e0b88713099a08b416dc45702e2001449480e702ea047c389801d0036234c0a58595044e1afc375828b05b505c600281710e250b262128686857b13540968b5d103d039e002871302e2001407386df0bc20a9c38c40e782ea047c125800508360a9c49485cd0bbe1a8c21387330b4216944ad83070a620ba434389b3088a1a241ff80e713390a9e114871283fb0af411341758e761c4c117858d0e6d047e389805b00b2014400e80050036283c50f873f044e0a9c4948003031e047c00d801d143e001402d8059003e0ec41e683b51336114c19a83f9138206d413b8258823f006c00e8a1f0e7e001411382a71252000c2e6828b00b21c940ba873b045a1b5c4c981fd0d7e04540938277127e1ccc1648401083626c420984250dbe0cdc21b8c09023d0b260a885390583163c39541fd800a006c00e8227054e24a40ba873b143e1cfc00184290b1e06bc39541758036007450f873f000a089c15382e71251047e38782670945043e3ad879d10ae31043ea40fb87de1682078c3cf075d03be2f188f3107d01fe0fc881e80af09c42d2403387a60e4a015c72f088200ac13b85a513ee168c20984028057123c43b82410fda00cc43c842b1006098c247800310f621dc24f87d3051a1cbc3ac844f005621841f0805710aa27b404e865b116a189c33480c310ea2e9c41387e5005e02f405d810b01062d144d0817480af306402b402b80561edc24f87d30856200c3ac848f000621ec43b844f0fda00cc43c8263051a20f440980f10cd219ac45a865f117e2f1c127825110aa306443a8a2d01de1dea015c49f0fa610ac4018759091e000c43d8877089e1fb4019887904c607b403f8861024627cc42a8c1910ea00ac160877b080202445d5407f8856200c247800310f621dc22781ed093e1f4c3ac87ed006621e4131828d107a204c3968a5108b612bc17c8827109e00bc42a87e513da02744f986550cb2196c485810f023e18bc2fe862702ca05a43068251139602ec03f85e8806710ac401848f000621ec43b87ed093e1f4c0fe87b704821d6422781ed0066218420d897d01f61dec56f8854806707f43db842b1006123c001887b10ee090422781ed0eb21fb412f849f0fa6048c4f9885518320f4443a897500661dea0fec2830b4a168c4fb841316f900ce24788770856200c001887b006621ac27185e30fda098408e849f0fa60a3441e88130f6e2f6c16486690cda19bc45a863d0c2e27ac41383e50b3209042578759089e2bfc0fe8b0089c7144c28f84e30b4500ce2478877073222ec43a84f30a2600ca279c42b10061fb4130848f10ee127c3e9828d09e6166411f824107ca1e6c3ac882711b607e45b044f38856200c2f1848f10ee127c3e987ed051a12bc27584ed104e1e6c1b681f916be2b9a271c2830f6d137e2918a6e896b07c44e5442b847621dc64f823b10ee09fc2d189f7124a163c4358535085512c606482508957144c16c8486893f08bc2478876888321e42c88440891f1cbc003858f08f621aa22fc6e10b29116e564886b084e164443c444f8b26008c3ac4441916221aa0bec3a1073e025c0be443f80f6201a136c4090bae09b2060c0c1169510f62c787b4884f109c20d889f07be0e3c1718402811b0e3c171808c884f106c1ef8891066a0cb4213889f17c61692213c3df113e0c1c29883371712106c1fbc2110b490d0629381c50682121a1fac0b30046217444280270f450ece2ac816b09410e762cc88bb0d9a0e7456e8c7c873b12342cf838e86c30a7c2f9407b900a08fc120822f0e960d843fb807b0ffa1e2c3e18bff16d10e66272804112010dde29b869086c32e9c402435f898632721aec63506be16ec0818256869b0e643ee433989ca291a189c7fd08ee0c4a191c94d18710c565d787fc86272ffc40142a1975e0a82136c52304da1672096c12302590bce12a81dd0b710b9e2c6800285b719cc57342bb925e254211ac8cf0e81009e11a8026855f047413382cc85432ffc3fe429b8542093c0e985b084a70f4417b424d865a0cd42a5421d87a20e3a10cc3a1073e028454a41d183e20bca0e1c8010f52053c3c541b3851a26ea0a5c14b12f506be14288d10122123a0cfcc8b08f6001c0c7c58d0e7505ce2c886b08297109c20a814b066e12040b8c22f1271052e2138415191e052a0b7c4c118d9052e2148c8a82430ecc228404f86b6013c2b1410588ee0bec18a40f5851a27b202bc3cd088e0ebc5f8884f00ae262c2db8055020a078c0314057888e262c2db82b30a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5be37c86388297060c2c98243048e20143ad80030046220209ac22f175d049e047803281cf06b461880d2800b00141ae406b800a0cea031c0050401017e002866680b7001431a4059800a0ab2028c00503fd010600288b0803f0014031401d87ca0e5200dc1f10ae9001e0028006803315a415585be800b063c002801d0032000c0b8892880330774002805b000a006434c81dd0d460c6c00f806b04f6006c02880590082017c53a4041800a006434c81dd174e24ec02886df0bc61a740fc8041063605b403586d711722dca03ac28d14c501ae12081dc803300140ee801d0032000c02dc23b1251006600280191276006c362869d0082085c0ee801f0d4601d45ff82410dad0066002801b0d8a077400c86d900b624a412286d7026a05ca00cc005003224a400d86c50d3a077402082450dae2ffc0fe80e71249006600280510dbe0db4093869d00d6007400181f90032178c3518b810a9e2dd419886db14ea1abc3a8401b83ba007c00d83d10761049e00280510dbe007c00d83b707720ec43624019800a014436f81dd0032006c085811d02461afc36b83e91305016e15f800500a21b7c020821703ba007c12086d7175e065c362405183ba0f840ee800500a2060c0ba814b00a3077411d800503ba1a740288699139e1ac42c884270db10146002892907120bf402d8051070e007400186a3024e1b140b781fd0d0e1114206846a8713001400e892900061a8c09386c503ba05bc18c41dd803a1cda0dfc493037d048624981dc80bf124c090402b80be00aa179c49305e50de62498aac8447088c0154195832a00aa1b7c49306dd0d2e2498a22868f18fc01543458926333219dc9a700550cbe3b9802a863b124c61741df83be00aa18dcb77005501d603a802a8633299c015431792aa00aa183c91b00550bd617a802a85f715ac01542f988fe00aa173c49309f10b8e254802a85b7138401542d189ba00aa164c4930ad90b06256802a854f124c446425b8ace00aa125c4a70055087624988ae841b124c24141fd88fa00aa0dac49305f5057624982f880ef136c015405b80b6007439b83e100ee0d2c1a7838e80b701dc1a3834b065e0cb400e87370082016c02c801f0032001436f824b036a1c7418b8319076e0f6c27b84f109c213ac39284510e1a1ccc015856d0e5602740b68b8f02b906d612580050dbe01dc1a5834f003a1cdc10e8725036a1ccc0b88197800a24a40fe81f9005e01ac0cb4135808211dc0158bff026906d6020801d0e6e014402d805900ee0d3c1a5821d0e4a092c05980050dbe0cbc1968217003e063c29f85430e1a1cec10681b50e5e01d439f80030b8a076459587190516096c507424b8e0a01dc1a5834f003a1cdc1f4892282eb24a40ba81fd800a007400180230d4501de03b81358e1a007439b8005029624a400186a3048e008c36b4077826a01da0aec5b70d4504d600e8737003e006417183e5062e0d141c74077800a05c449481350e6607e438e84d502ba00bc03b801d0e6e00141f083d10dbe065c3924077803a1cdc00281711252057438e802f026a1ccc26a81f90082007c00d83b10e4a2ffc04e83c10e5e065c393841914a2168439d85d903fa282c085811500ee26820fec01d00060014351828b094a16e20cbc3c10082027400e8003000a1a8c2f1836d024602f450586250c460a2c30b86ab0675057600e815d0e6d05c600e823b0e6d04d600e8737026a063c386806b0e3a0de41f2817080d7130c267806a826b007439b81350e7e000c11d8718826b007439b8135174e1c7209ac005003e007439b8041042e063c03a802b0e1a04d419681970e5624040fe8041003a1cdc02c83dd0e4a11441768a7516da2d220cbc32d0082007439b8059003e006c10683e907621c942288196841b007439b8041042e007c00286d7175e2ffc39241fd8dae2ffc60c8724832f29d4030418f803a08fc39b414b803a090c39b4135803a1cdc0938725026a299c015814b06f605c438e816f0e1a0014494802302eb091c3824171803a1cdc00f801909e20c720b7c01d0e6e01045ff815d84821c120a5c01d0e6e010400f8005048a306c36b871d17fe090c3864135803a0f8439b4127803a10cc39b401d831e049c00e411f8a621682073c4130591007600e80e70e66177c492871881cf256c160407781221afa035c72f08ee1caa00ec05900a2006400d858d0e76047c00e80770b2a0edc035808f02960314214841b047204d203bc0510b1a1cec2c7872b003e0064257807705ca0c6418d83df01ce28ec1c485a681cf12bc29c8477092205bc01540778b1e1cac38e84bf148101ae00286d70b1a1cec2c7872b11a6264c1e588890e39007608f805100b6163439d858f0e56007400c827f050601ac10680e700ee1c346368197042208f425784ef17a21bcc2ca40778b1a1cec073841b000a09dc493827f125201040358733051a097400f801b04420edc03b814b876e163c395808f006625fc39283bf0e39039e2c6873b04fe014402d828300d608343998041000a24a413b8927051a0a1435f80590032006c36f8135023a039c386893f076e234c04780c481cf047c2c7872b003a0064002815d032e08f425788d30b2901ae02080050b1a1cec13f892904ee249c14682850d7e0a0c387805901a2163c39585930a72052c36f871f023a) (q (ReplayFast.packedGroup 6 0x47c40e84bf0445047e08f807284470d5c1aa89bd07960c120efc0e90092210402680a900c601ac220843300f20dfc0ae83ad01f225d41c9808f0265013607483cd00c5012e201845a809301ac05487f901d2018c1ad835706aa15bc2ef84b90092213420d85bb0b6e078c1bc85a305061eb40fa8b70809301ac25c80a90ff2177c0748063064e0c94190804d009601241ac835b06aa0fac1e6897507261c1c047874f03be07e43c8822b0f920dbc14c870111aa19cc28989d502a21f8a0efc35b06ae0d545b840a980d60bdc4208223047621142e480a906b2077c56242f781d20b9613f8bb708d1088e074827f00c6213444e841b149611a2074c0e9044608dc3fc422381d20bdc2f080e905ca1ba4357838704450b9619882e500d6018c19383250642013402580490b2a163c25f8b090a562072198c327064a0c84026804b00921094209858f066e11e458442e581d20f24111c23d0e9d03a61d280e9076e0f141e4881d0e9e023c1ca82e5074d03a63c883a504461784035833101d1088e3fc822310820e9413f88fb074d088e1d287f904461e44198835906aa17741ed86db124a1abc5fa41df80d6077c37e43a58f220cc4035884506ba0e9442043db86b60d542b9851311390e961ad835706aa08ec11787f90f92178c0fc816d0c9215e21aec84500c609041178c188663018c03584c1098612f4422881d1526210217bc23f1089018e17b884500c620c41178331077a0f6a198c7c9106201ac1ae83310d8218b417b884506b20d5c1d2809d07b709043a7435d85ee2114035835d108212f41ed435d85ee2114035835d107212dc1edc23f0f210d7617b839910890bde0358327064a0c84026804b00920bdc25784c1097e12e42598791103a21044b18b0885ef018c17b87f90bc220c41dd80e900d50bde4188063077601ac1ac835707b602a603584b9108201ac193832506420134025804905ed018e4188063015211c43fc42f7896611aa054c06b06b20d6c1ab82f7108a000c426822f048202a43e442f780d60d6c1aa83eb05ee110408583dd08a6097414187ad0b42144c1ae8841097207d45b3857286bb0fac1ae843287bb0fac21985df108216841aec37f0a72156a17bc3eb00d60c9c1928321009a012c02483b707be207425f80e90bbe21042c785a10a722c22074c35d08bd018e0748063109a20c417b87f908a617340358327064a0c84026804b00920d641ad828504ee1c1c3f183eb052616d43808aa30ce620741ef83dd011e2ae43a743dd92fe0e9e2c7883885ef03a40358831047208dc114874f0f221f241e1816d07b903a6031884d108a000c11d87f880c701ac418835906b60d5c0318845045e08ec12087c90ff202a63a7809d004605b405483a680c7107420f806b10620d641ab80e9103a018c1ed83b7078611bc3a7406380d612bc26084b909661e44420841100c60dfc2c540e980d612fc074869703bf184c19840e980d620c41df835901d1065611f819500ee08bc17b81de88e30fac4924033811e00cc5c4844907d511be047846d87d60e4a235cc0b161111a62d289f708b7103c19b4457883616da229c3eb0b49088e1e482390e9d0656111819488a3174454f4301898e0c020d7c429035d01ce1ef8072876712f41d9444f84d228ba225c5e313d510b622b842c87e3115c1f8438588ae0e12224c45708a5111e22b8450810f11cc043444588da021a221c471010d11062378086886711ac043442b88ea021a098c131010d04a60948086825704ac04344278886021a207c40f010d10362068086825f04bc04343cd879a021a1ecc3d9010d0f561ea808687db0fb404343838706021a1c0c381010d0dfe1bf8086884711a404344218892021a20fc44b010d107622280868837111c043437b86f6021a20cc419010d100e20f808687f7107404343ef8846021a1f1c3e3010d0fae20d808687af0f5c04343e187c2021a1efc3df010d0c16307830487d30fac04343dd86b20d6c1ab809d01520e920b8c17117310f6e58b8330871305745d743878792048c2f08ada86df173414c894486bb22f41984353877e03a219dc7bb0f722e9c3d5433186ae0d6c24d42538636094c2cc432f8b2205fa155c9f70b4a14dc4eb42458902001a104c32f03bd063e1e9891082eb26ec59241718d86190c4864087961a219c0ba8865048a1ffc001886902e2063c3aa82ad0f2e31541cc815b1556218c1558c3710461ecc01784d5010e08bc18387cf02ba0dbc48b816d0762136404988e304ee25cc4854087848a1ffc4338175000621940c7875518aa1ddc434817107320aac3d98267055a30dc55583d10412021c26c89f3182d063e0ba88ee82e305d4432886706622e1c3d9856f10be05c40c7433190be05d4432886705561ecc198817184ee08bc0ba886509b209143ff800304821d544338c55155621a415687970f9e0d4c48b815f02e10cc60ba8865048a1ffc00182410eaa219c62a8aab10d20ab43cb82ab0f66217c2d289f70b460a9420985070a1616e426c828b045e057c3e78823122e0c6a156c18300450aae43381b9050616944fb85a308262f12122c17504762192100c4d7137904fe09f800683ff06fc12a41dd84ce278a0cbc3cf062d063e43385a50b4627dc209842082eb1b7c2c78c8680e70a94039417387f60cda0b8c31b1045) (ReplayFast.packedGroup 6 0x48c05a8ca8867f0a7c127407386fe01ca113c3eb071e106c1d5830d086502fe1f08900801b0bb41e0802f09aa0cfc4ef82cd0cda188c31e8651017e04e45cf800d06e2089a1a3c1e902d611ac56c433f817a2bbc3104227812e17ac04d81b103d20d52028c53300a102b6056822686772f2403a433397be2e62192c3a703a10bc613b845285bf163c42942d78a3e0b064668a8a81d305ec3eb405987aa106c1c380e900b10af608b86e2854710244f44133968604ca143c28b13d9040e081844684430f7c1c042198e2e3352104c5e118b50446088843482830f342ad41098212111a095c4d715c1006600c812b088504b61e6838e820b0fac2298475000e11ec10886ee80eb010421e807481d70dfc1ef8104814b16e4143825480ff108459240758f7603ac11080750f621eec03f87b903060b7c3d480030f7e0cec16b807680eb1eec03f87b900ea1ef41e88901014901fe3dd807f04761ea203fc0750f7a05042eb8221000608643df878503f201fc01783c709aa082426a81f90259082611082190f0a1eec0a081230dba19cc1178b73163a1e9203fc7bb00ea1eac0ad82c080ef01dc129820880eb0b7c3d4822104321e1400187bb0f7e050403f825d00ea1eac15181950f722bb415e42a38f7608bc11082df0f5208643c280750f56130c017859b00fe31ac3d380b30f761e945ff89db0f6207e460c87b880eb166c03f8c6b0f4e088416f87a904321e140a081230f760bf418d833b045e178c57680750f4901fe16f87a90006088462a82190f0a1eec3df8141024616944fb85a30802104c28982a3182213ec3da85310a0e178c57684c90a1616dc2dc87a714d610bc145807f09462d8433483b70f5622d41a3822f03661e9216fc23b0f750a8e29a8cc482831eec11d82df05461eec1f083eb0282114a16fc7bb0f52000c3df822107c208643c287b502b60c1c3d5815d08e61ec416bcbff045e1e92160c7b5054716443de427188260e3a110c74504821eea10cc003055a1efa0ecc3e9068d069611b879e83170f341d541898b1e21b20c2c7650f0105e62ef822082cb163c41241638b1a20b208dc3f9088d035e1f585a6813f0f341ed405f87be224202dc5b70b76017c02d81e307f9022625585a080df0fbc2d2406987be0dfc215406787c62e2201ec6e1117a271a007c03d001e0a642c68c8b101208e43af809d00ce2c9201ec00f053e136414582990b960eec01e858f00d201bc21b8239164a1d5c04e83a10d261b842ca84d3046e1e62037c0150b4a168c30e87fa80d3283413885a50e4228dc208403d807a0274033c4370776172c1d0869b0d26235c32e86e10df6087c2ca8495166100f6007829f05320eec2e5803d02da13042ca86e1117a319c151858f09b2019c3a587f712662002033c23900cd00f600782990079019e138875b13ba1c8201ec03d0e8608e43c5403d846e24843a5401584ee09fc3ee400f8b96076400a86e10776163c4c487010cba086c2ca800f086e1bfc316839f092e2c9401e403f8342066c192403d8f3208f43ab40158b962cf2007c16502d205b40b180150b96076421b83bb073612bc26984d703120614266818b13121c0437f86fd11da1994327862d0d5e0b5c1d0858d013e08641cf82eb05e20b0433e854f0cc2186c2f4803f05be01bc01e84050112003c033806908c900f633a86470cf200f4190406f976201bc22e403d881600f42f780d901ae094428081a502f2141201fc36b066600fc22e811b067e02242f7449187c60e4a247c1f7166d121644382fd090a0f8423b44838bae285a155c2ab0b4503d611580f488fb0f841c940f5846e08fc44287db047a202c23e80f50fea30044fa40f58ec22214146858d110e31542d28783042225e424185e115ce19a4336858f116a23a443980f50b2a256c42e888107260f3c268882e8907120c2ef888112b63232241c28d13aa19a445a80f510ba11fe1e6839288fb08fc442858d110e27fc2c7847910e511de1f5855a88eb0fac2d0447388360f5c1d540518aca1db420f8050882f105c4bd446f851a06cc45b89c888d722ac1af446984ee168a22fc4030b410b760c68a0105b903361468b3e8197032c06683308843098c14683dd93ca030a0bac669116a05d2098c2c90b6d01460288586825704ac098801e87b7106c1d543a7967218e21d2c57f0b6d0e1e20d85ba87031034448437d811a001a070c0cb010a0382039c5a1086614c42138072804b09243c58593004905660ac800683bf0b8433d81de86df023c4b3435d88321034554435b8ce210bc357846286b3107419b40fb91760fac07d43578bc60f842cc4033806614521aac03306f90cc601988a0802700cc00941138066044a0a4c03302910c9e0198a8c864b00cc46e432180661a0a182c0330c290bde019860c85eb00cc2fd4223806629ca0efc0330d1506c601985f4826700cc543411f8b922ca207bc337083a0ffa074c3810262021a019c041006502a62068441000e0e4c02483ff011e024410880f701a204cc00f81b1148901e61bd84190865018e1c18058806720e401985911091013617a8bb88093110403c8432806701ac03180e901521fe40198003109a106c2dd85b706ba078c28682c8806703a41f580a90ff203a403181df083621342e6842708420124420804d00d60e3c01982d90e9e))) (q (ReplayFast.packedGroup 6 0x1a200ac0150b1a1b8445a816d1852221c13f85a5082609fc4fb85a317fa14d464640158dc222d44dd828b156e0002005c08f08fd0006000803d0016106c08f83d9070e0a2c02f8bbe8017000403680a301d6002c2c78299100231c43ee801507563002075cc8d01461fd4005828b0b1a221c13b8bdd180227dc5f98172814701b40058069851a1a3201ec11f047205b4260811302de0634034803d01d6177c0008183014625340e140eb823e00f403485df0b1a08e440440a385062e142d2840f06ed01a62c6803d023e05b4260816f00d206440fc81f100ea03ac404828306de24a2034c16f007a000408f80b302da130408980a30dc21b9c45e8617094201a42bc82ff0432182466940a382de000408f80b302da13042ca8899117a1b4403485750af20cf418180a28227163c01e81f9162600f40f8807501d709f408f8001025e0794005828b05a5028e1ba8609043101a60fd81c6807b163401e887f00d22024036c239023d01a642d8001098201a42c7887101d620b41768b4880d3047c047800105160a644438491081a10645248afc80cf0dfc1f683eb011e01a42198b890252115201ec001023e00f42c78411011e019a01ec4750003000408f80410b1e005e11c88008017017c4dd400180be26ec2f0805f007a0eec1e283b7023e02cc0b684c1042e0a3414b82950002128436188bd0ce6190c368858d0b1e13644dc821f0126002c00b806d0146216a005c1f90af2002c0c883730062181c0d8406d80da07b46678074814721c4047814080db1784667898700ea0abc4d4401790da24c4414400180be005c0b684c11132087c36186430001017e2608c250cb1005e26086f90d4d000601e83c507760bbc340861f052e047c05980a30002024c00b8295060a1304247806d02da07dc005818d022619f431982eb051a17841db89c70d8619cc2c6858f09b2054c15789a900be09bc1d6842f08c61004607825684df261c42d425790b614ac416405f90a621c46078778807b00f408f816d098216342ca858f113217842ee85cb0d861b0432e862d1376087c145809300be0f54438405f84ae017c11c880484af221c047814110b616ec217835304de20b20a0c3d307622cec0ae411f8082050202fcc0b1299015e1f5805700be1bca02bc3eb0a56057404f8709197e047c3fb80570fc105be260816e84430f2c11083eb12b6095a110c82d10b60884295847908322bf212bc8570a5620a20a0c2bb0b1a095c0a0407390da21c4412885307d601ca0a0c16d0982322c2c788990d860e941f5865d10a630044dd83cd09b20a7c0a08227844e21ca12bc25709820f2401e858f0b2a322c2f083d5900224941dcc89d0826104212bc16d09820ee41e485dd04ae16521dcc4c1077232fc2ef84590b1e26f42ca887110e620941db83c3044e214a1dcc58f10e211c440043a58d86197452742bb8306085c2c982490242253a12bc8e70dc1006e2ee801a824304842098924824309fc273410384ae0954090899f0206170207dc28300e903de0f88b7a819b2e1c03a404b819a1d741d28761009616ec20e80fb12a1012e14582bb0eb6012c03a83b904fe1d2c0fa80cd0eba177c13b874904ba0e943b082c50cd2197c1f584750b1e09443ab80c70a8a14d407b43b9819a1d741dc895080b7061c3a540498882012402d40cd819a09c603a804b970a0a0c2d28537009503361f583e108ea166406688bb16a612341388336819b0f841f58757019a07642ad40cd847e11c43a582bb0eb607d43a182f1045e1d240668746877316941d5cbf300950aee15d8761074b061c238874a85770eac15d804b135a108c3b642bb8b4214fc2988337083a0e9421982bb07c21d721d2c53f0a620cdc20e83a487570fac2d0853f0a6215f419b841d0b6d0e9e02585a087030cdc2018a02840f081c03a42bb92b62542122c245054906f64968074830f0aec00140ef8e96176c204811d04d603bc3ad8901174e13941db83d10e9a1d4c59282ed047e1d0c261818708ce0d941ad82cd0cd619b445f859d0a2616042a781bc86b707940f6858b0a7a01d20c3c4c305da1a9c35986a90d5622f433988bf0ca20b342ce81e50a26160c599854f030e1282077c08b08121d2c08e826b03f20d6c1db83e501dd0d6e3a5826b0bb6047420483810b3213ac27683070e9a1d0c0ae83b906da07e43a982cd06b60eaa1c0c381074e1d6a1c0c74b0bb6047413583810dea19cc16681f901150e063a585db08120474135859d0a3a1d5c2cc89cf09da1d341c08742874f24045ec40ef81de1d321c5c873000620021a8c16d00d50cce2648332869f2fb459242d7829e133c0f885cf06da0b5a03fc07f011708fc3a1407f8ebe2f640c1859300061d843af85db0e8e056c045874d00fe1d6c480807709ca0e2c5978075046a11bc26c407f8bb610041b684d5069e01d41d3807f09b10d3e29184df0da6167211ac1ed0b26000c3b08747030601dc60c84c302da1d4c1768a350c7219a40c682af028a08d219cc2630802056c19c81cd0bed0ce6587890107160ce20e6c3c702460e020d6c273000e06b4376842d069e0d440e64175851a05d462d402380461d0a1d3c273000e06b437680e685431f0c120874b0fee057415043a18ebe0d543ec432b84c60984195439f84821d2a1c0c1f901dd0dae60e878686ab) (q (ReplayFast.packedGroup 6 0x45c151878b01172cd45e5407f9252009e2c98003004e08240138593000603ec0e4407582ae0cda013c06b00fe009c0ff81cb02c20d12013c22f00d600142c9807f014e01cc01381b50226136412e8241057e01d4585823f04f6008c05b80c30bb610240ba80ef0f9a1f1c1b584c305da022c10283bd039a19a43368393072e1f5445e86510b2e122c599408b8bb6047421d82cd051616ec217808b11be1f52045c4e512020edc1ad8365061101d62c984d9048201d45d3823f0046022c04f85db0185027e05b83a118b62f82045c669116a06cc60a407589b209045e7809f00ea022a013c241004e2eac1e8822f072a166460c834909120b9c216830f1451029e03f80878386001a03fc593048201ac0028091000e03ac23d8481045e08fc1088023001a021c60c80a9175e0c745e7807f035a0bac09184d9182a0a34195816d146a20d2043c593000e08440068241047e008c1178143090211ec048806b000a03240768ba7016e021c53a81f3014d021e144825909b2098404340ed979e027c081825905660a24098400d83fe00342d240c98fa216443ec81ff14aa1692043c0c90bb6021a064c7d90ebe216c416828d162a03b2061c7d9014f029c3af40b78ede0d2c3a040a987a22ebc0ae80b70119027e26c809f0f0209841d0409f89b2143c5f0807508421d6a043cbd900eb0e841aa8be0809f20940e6886c803b098c05a400d82ae0a92002c00507c20844006831b060e2442006c593043208fc120823b000a097407d8073022613641088075004608bc1f0800d0ece06140278421003a24043be400d8b26086411f82410476001412e80fb022613641088075004608bc1f0800d0fb21d7c08a80a8801b086411f82410476001412e80fb00e6044c26c821100ea0f84117800d003a013c5f0400d8b26008c1f08901139e057404f810f0bb207e421087470e221f343e287c7022a003203ac3e1047e08bc404878b00ea164440089cf054101d61f0805103fa087c1c9400588a6093412080050ebe086403a8781022a08bc3ec8593047e008c1f08599010e136413080a9063221fc0fc8adf10b611cc171845681530a340d988b50cd20b0c0fc887f06c62e9c053c85b17fe20b2043c21907c20144043400584320f84028800509b2021e073800680a310740544005800a164c10c823f04820934011807507c208bc131805106360c641838be1051a0184414875b0efa00bc1e0809d13da04543294061818619a445a89ed17b101461268263000a164c10c823f0482008c1f08599095e01d4117804f0e8e1d9c3e2811500a217640fc80a70cda188c31e86510b221f444e787c706d60f041a38b9f13fa04e45a18371064d01461268241045e086411f83e100ea0014027859918461f52027c2630736164c0118599051a10840d986550cb218bc309824f04a201440278901139e043a027c5ab00c22604398877d009e21b2030cbff0e361dbc412804f81922b7c5cc81f703d2140c02740518eb613945d3875700c21d32002c24d043201d41f08241047e08bc035800509b2143c00e8901139e0884087879508421f3200ec5ab07c216642578241047e08bc2c9801d02ba0b9c04f856f039e1d4c40687230f9a1dd4410885302da0a340d9802f029219544ed86c3093a18bc0fb81e9049e094428180c9009d00761f08599194e11cc20d8311061e021c1d780c100390016035824d04320f842cc8075048208fc1178593008200144c082f305160ad4159805108ae2f3416440518f2a1f343ba885704d60f72002c4af02ba0b9c04f81cf000a1d4c40687cd1042214c0b6838302920144361849d0a9e16dc1038358849b08ec404806b047608bc3e1823f0f160e7c1f085911002273c110822786261fda110c3d70432273c0ae84728433164c117823f048208ec10c800307c208844178227060e0e2c2c88484844f164c00187610f4620bc3ed815d17fe02ac42e42218b26086400183e10476273c1c5859104e2221a10cc23b043209c440442198476164c1f082190415087e20c8ab484331664257823b045e1f0c11f878b073e090418389cf02da1fdc0ae83a30629082e2c8838a84130cbc443407587f6024423e403d807a01d2102c33900e906b60d68074837306e412640a5837202920ffcb8500e907ee5ca807480a3014403a41cb91d601d20e4c2ab00e9071e1b7807481cf039c03a4035806a01d20e1c96700e906ae0dc81c2833f06ac03a4099813201d20c8c27900e906264cb807482e706e4576416f946201d20b0c96900e9055e29b807482a706e42a5414183720582097c1b9041504a60e58074823f150403a411384e601d2075c15700e9028e102807480e70a0403a406d84fa01d2034c28b03fd017e4bb807480b3078c1644057829621f449d847b031100560e480748003067c00a80010b1e00f403a846f162500f60478969000d005600084c1002a16541db858d007a1d2c3af81b312ea012c45a87410cd2082201ec4c1002a165400083b70b1a0f2410083c3007a088402b880904ae0a340fc83fb14c604544d4403d8b1e16344008c8b00e620944298cbf044d000626080150b1e165411c80010eae322c1e484708003163400081210ebd0006260858d0b2a00041e48201078608842ab8057105a216c02c8886802b1b8445a89bb051600042a780150b72) (ReplayFast.packedGroup 6 0x21b42ef806f0fd60004035406f8206029403b8277003201bc60089f701fa168a052c10304ce038c05340778182040c0f680770fd6178406986eb0ce60abc05240d38fd6040c13b85e1030616541db83bb0792214c3ab8975024e023c2098215028204f406940778bc20aa41468669116a01da081c58d10e103f62078cc681db07b42f18301055d01c608180fb1106325c08180fb110608e4403822d00e6029c07e891f08f203b460683e300e103f6116891f0472201c04780f9066a03f42d48883082a029c08180ed8fae044c07684d910de0a340f98b2481fb023c07c8239065a201c48f822d0fae0e4c1cb83e701fa220c2ed810300e6044c07680a709b205d44374103838e24e207ec0fb037a0ba207cc3e300cd03b607d8100818303b406080f9096e2fe207cc0c1157a03b607683e5095e1662076c0c101da03ba01fc1c50382011401f40ef985a00b441584cf10dd03b60768b250306130c452882881db00b41b340df84d6029a060c4c100d501e60b183c9076e01e41f58041168d01e61e483b702ca01c620c89ae80cf10341c94049805a040400cc2e50017002c024840f0b4a105c0538c010032256c12e808b005a037c06088010fd617341498ab90cd2197c476825100e22b3a005c049081e256c00c804b07c6002c03380788183022c016858f01bd02be07c80c108fe02ba031c4b309821e62024c0ed0701006607680ef0a7e0d6407e80490032018c2dd40fd81de14fc076845a81df03b41d3404981de117c02440ef8a7e012607780ed066e1074207804881eb114c4bd827701a103be1ef810481db14c423a40eb83da05cc40240df8006201a048c091014d009612080238b2608bc11d80250f16008c04540c992ca02fe05f878b0006022c3cf8241004502fe4b2823b0f3d02964c380a681430fec053408b96223234442808b04821d82045c17f110a022c11d880a811722140458cad07c202cc00280f50f46166c24282f118aa1664117882f014a136416d82030fb5022e44280bf1016028405380c9011621ca064c091000a03d43d1802d110207c40bb882f09aa06bc4438523089e2d7424140a1817e202c07a87a3110a00b4440800510361cf405080c383e2178c157866f0c2e19b431e866b0d6a19343158267029e132428f844b15fe0d0424381d101ee07040f782e103aa04ec28186770bce077c32282f5010a101408681a8817f08ec44240b783320cfa054c3cf06f9017e02f8006814f285412080a5845e02943b1802d0efa02a43bc84c9014e1d0418d876f000a08ec0f8851f029e1dac545863b0c7a1ad436a848708960b641f0811908a60fac108839081532c94053c0a7000a1d9c0528763005a1df405b877902b602a205bc16d097a0c92054c389016d029e2c98783000608ec3b540a58b26091c12187410ed60ab40018782812f025c04fc085017101fe339864f058607bc0e281c105220a3c17b804503420c82016c5930ade08ec03d8003005a01fc11f87a280ff00b42c9856f047601ec001809f0f0601fc12087610246001411781ed0fb602944438399174e30641c5882f10ba053c1e3809d132902962c9800504ce10242ed844f0cd622fc2ce85250141027e11d8593005a027c050c0410715027e2b7823b00f600b42c9800301173154656407980f20e3a03fc02d0b2615bc05f807f047601ec1c58003090a2e9c417407f817e00b42c9823b041501e6174832d06f601e407e842a80ef0d4410d40518142037a016c241045e30642c9807f09b2022c5d380510ade08ec03d823f000a01dc12f8023018607b42ed846f0f8e1d1c3e287cd06d60f1c2618123089e0d1c17689fd13be19b40a3814d0ca200b4193407f845e022c03f86370ebd01fe04f8c1901162e9c028856f047601ec2c982ad00ee008c0618005119e09d422780a50cd20a2c45a859100fe1f1c24c882080ff056403f409f9832022c5d380510ade08ec03d8593013e0ab403b8023016e030c002844f0cd222d405387c714d22082053c5db04d61024227866b117e1674294851b0cd222d44dc86710d5e19b431e81ed02460f1c1af8beb119605b40b587c508621f3204fc08b174e01442b7823b00f61d343af85db047e001411a87428117022c26c82771285022e1178c1907322e9c028856f047601ec2c9823f000a065462a802303da02dc08e89170f8e1d1c3e887c50f9a130c1e3802f029e2f0c4ca815f05ba190414781670c4e29945a1832680a3022c2fb8051048208fc117856f047601ec2c9802300ee0f8460c89010b2201fa028c051048208fc3d0807707c2057411780ab018501461f0847500a2223a045c3e9130101fe4298cb50ead00e602b879c804f2c2c49a8798800b0014013807f04ba03ec0368073101201ec1cf876b0bae045c204808b0fee0f1c01c86f113ce200435386b3164a22d445e822f09761f0c11f878b005e22644dd85711639022e013807f00da03ec404808b02ee30e2045c21100ff009c002809f080201fc0418091071a08ec03d839f014e1dac404823f022e175c3c5808b0fee273c61c407f8476070c03f40a7804e07fc0ab87fa813f021c2d28027000a020c048809f047601ec1cf88090ed608fc2eb811708121e2c04587f7112230e2045c08b13cd027e0488083004e00141db83e5047601ec1cf88090ed61fdc2eb836d047e)))) (q (q (ReplayFast.packedGroup 6 0xafc1db807900b6023c1c983eb078a0592000c00312b2046415f81250cda23a42c78595000201e4116805a804f046400182bf004e039c33688e900d200641f584cb0b2a00ec03c882500b60efc093885280d3046401380e70cda23a433488ed0cbe000c15f8069076e01e41e283bb00b61f843c7882104660d843e340698006046455382670b2a163c26c84c50ac216c42d982511022093c14d842f018e140c19489f903fa084a013c003023203ec0348019023e163c3cc87eb004e08ac0518ae704c21f4409480b70cd101a607d80030232132c03488a915ce19b4474858f0b2a0f14412406981f601a403a80c1066d01d60ab80d680d30fac00184cb02320cb45a383b707c60f342ca81870dc21bac45a8673028e15343f389ed0f81017e01e8035005209dc034805f01820cec5bc807480bf000c08c80e70cda23a402f808f030e01e42ca856100d5039e133871f058a00640fa803880bf000c13b858f00be1e62034c03d006a00a4001811912b201a4092866d0c4623a42c78595104a0f141df806f07d611fc4294069800600d44ac802904ee00f408c800702c2071c0738187082601e408a85a70b2a24fc08f86eb105217fc037403d806a00a40018299007a32cc034828b0232000c0758277045a061c03c8115000e0624133897112b22522075c293020e000a037c003011e052c0c340698526000c0838091036a1bbc0a8403d8532000c1158cb2806b00f41158029007a000c2c7806b006a000c3e8800f10a6055411e87d10532000c08c81870792048c075806f00d22bec16587eb03ca099c49a80c1032232aa0aac1b5012227ea037c2990006046403740eb8532000c08c825d058e01be33488e50cd900d6001801900de00ec00c8057006a097413b80fb0fd607d4550806a806b032401d801900ae0fac08c800300be020c0478187022a08ac3e880eb006a055442983c30c51055621383ff11c603c2075c299000e046413381f5058a19a44768a9905f103260d9809100bf0554003403d8052000c2c780c9007a061c0e586eb0ce60734035805f00d30a4c075800680bf1e640c380030792048c0e781190fd601a45b981e503da151c02f406980d21faa0e7c003127e0a2c1498b8b0fd507360e586e70c2e1e640648119039e000a0e5c7990192046400181cb0daa07340e7c01901ae1b24436851303f215d42ab806a839b00f40c3800302320f242ca80631995072e01e81870006046435e81cb07921654031806a83971e64064803d030e000c08c801901ae1b2443685130b2a07e41e1885300d6155c478849b085e0bac5dc40c9807a061c001811904ba09dc07d81b30192045464986690cda23b4474858f0fd60a4c0e5801910da114403541cb82322b3c217829300060f244c4859510a6018c02641c9845a000201ec03d000608b465941078b1e1faa01ec3e7011e11b414c803d07ce023c5c480030232003c0e48127020e06d438f8669116a163c4dd879883930b7c00140b78cbe02da0a5c083012204540a541c395960852000c7d1000220020bec17d034d062e03b818a835701dc04541979912220a0adcc210359041e0cb81070099042613f81428113104c04489b281d704644ea8afb0122097412f81c281bb200405dc07b0b1e201a055c3cd00ee0eba03dc07b0646202203dc0ab00f602ec1ce83e507a20f843fb834f0ff902ee4008005048202ac03d802d01761fdc18d822f0f8604243fe8b6f004606ac07580dd140226da084c22f0f860e7c04e822f0f860c6c12080ab00f6231c01140bb90020e7c00280ab00f608fc3c580bb0ffa0b5c1f5845304222eaa05dc39f047e1e2c0178005005a03ac055807b045e298416b87c30c720bc404e834c815702ac11787c2815708fc3c5802d000a03ac0ad8801035602ac3fb831b167e26dc1458639034e22f41d440ab80f600140ad88010a3e08fc3c584c9035600b40758217073e090417e8a8b0c76190435a8627090e0b64084859901761ff41a180aa817700bc04e83c1120a02ec041839107d6045c0da410982b62004002823f03561e2c03d84c90a3e00b4075839f151618ec35a848705b218f436a86410c4e00bc1db83d107c21ff41b6809d0aee02ec2a780830116069c4d9810882b70e7c11f878b073a056c1e88226835f06d42d24107820e06ba06ac28b034d01660458059035903460b98586808f035402340a781aa0342039c073014d06f61f780a6836b10a405341b3850a029a067c0cf014d06be2d58448811716dc04541ad8b76022a0d3c5b9011506662df808a832b107c045418585f6022a0bfc2b5011505f615b808a82ef0ae40454175889a022a0b9c565011505b612d808a82d70ac40454013878e004a01fc265007d058e0ed817c82b30014124401b89a6006a0a6c11503b90436130810c81ef132407b414b879627320a4c00307e9051e08c8ab8828700b40f34023847e008a09cc02d134901c6002807081df25640774079879601e2098c02d029504662e6800281bf10041fd80df0b39044e1f18922821f20ac0168828821b0a4425841058e6a00b439840fd883a022a005c2bf0baa177c2f08871001621b2071c75d005a1d6a069c817005a2052060c42503f502962a88559034d01f613a80a6802700bc5e580bd00fa004a03bc41b011501be153806a8003040c05280770032) (q (ReplayFast.packedGroup 6 0x215a02fc11511061f5c17884d9122e01aa003c56f01ba00e40108001002e013c0ac8267022a0f842cc806909b2001c033891705ce1f6423a84530a0e084402f406787c215bc0ec818500ce0d743ec847508a6054c108895f0721001e027811507c215bc037831b122e1f641f58475000e06e4046406f809e045400080670f8e03540af406787c2166413381ed009e0454000828d15be057c0338061104101a60f6814f05e21f64033828b034e06b42a7807710b60274034882d02e20c6a034c3c11329019e0f6814f11fe0b0c0ec8b410cd9018e487887c80bf0f7c0338337143a10641c840218002163c00b80210482220c02dc01910f9008600b83e301ba00e400084c903f209040478071110603e40a782670a3e0fac23a812702260b644af8487066e1ae428386730c86022c0d38193032a0a2c01082c30216031411280b0809305ac0c44039800200e4012803d8b1e1e7a01cc0010b1e0004024814f007200740f6802f002e220c02780a1005a0f842cc803d10fe147c048822f07221f6416c84870d72190c545890d14ed013e025875e809b024404340498002163c01c8001005e012400080a1003a02440398005072608541cb875d10fa30ec1ef814505b213240fc84870e2a20aa01cc0010b1e005c01c403d80020c7407784c903b221f201cc241110600be0de81b30b49007603d88068037163c00040178b220002006c16b02dd00060008801005e21c413f8453001a00bc02d400d805e21c400d80cd001a21bc00d802f10e221b401c896f0f32177400b8757022e0f24000880110221ca411487d1003a1bac2ff86430d622d0c09b8161010604cc4e281eb02d20254318818c802f000400b4039800208dc400401d801a21bc43685dd0002200400e80388037006c017887100022004492856f077100e636485948037003443780011002006c00ec3c90071006e00d800d10de21b42ee800d10de00044008237003a165201cc2390ead006e01e86e70c2e1ba435786eb0c8617fc37088bd10da00344378001100208e411482370eae1f443cc83c9022e0af436481f116862c0c00d8095013d006e1e485dd022e11842178825080e06dc40887290bd617a433e801b0222224c0d8885305de0ecc026401b885e204439483310a32006c5608551087200e201ec40100022004017892510e100e60268852805f003401e401d8d921e62006c00104762002005c36d05810006006801d0002000c437802d10da07d400585e30bb20904438875705e20d5c1f0822f0fd601843e88adf10a5002e006800110de00b443681f500060074133800b009e1d5c08a82cd0cd619bc45f86170072214c0a483d10b3212bc02f887100c2018c2008413084a00bc19b84d90a1211a2031c00d003a0004001886f005a21b4005804f04ce1d5c08a81f5059a19ac45f866f0c2e00e4429814907a21664257805f10e20fdc5d540618156062c03b83eb08ee02bc188844280bf286c13684df0156037c03b8365015e110a01cc00100060074006886f005a21b40fa804f0eae002c3e88adf09b20e6c01c827705e22e2c6008b7902fe046c18f808a8073099c08a802d10da07d4166866f0c2e19ac45f8669116a21c413683e10b3212bc2c2854f050e069a005c001045e21ba000cc8b0002214c031801d00c21d5c08a805f001600341338c010fd602d411587d0800301a403087570002017c00e800d007205d42c68871015201bc262814c80df10442d04039800201a400e80610eae045402f800b001a099c03789fb00721654375867302b500e62b08039099501be0008069003a01843ab811500160034041800700de0f3c17c815d0ac230fc1da406f822a002c13383af012602e4311866d02b501a603180610eae000402f83b700f20f0c1e488530156062c03b812d061a08ac057844480c700740308757022a000402f800b001a099c3cc81ed18ea19b44748201104a01a442983cf000e01ac031808d1916254c0ba89f9079203c407f80f480d301843ab87990016007408a800d04ce31d433688e90402188c33486930cbe000402f8811078616545a18c8b00c61b240b681a71802022c14587eb085e093c0ce816280c3017c006801d04ce023c11e879903da0e4c1db83e707c603bc4f0405f8b1a0914438401d803a163402d401d803a016e4388037836606ba00ec091003a136403e813f04290076006826910de00b443680370f32013c048801d014211fc11788530fa20a34030401d90de00b443685d9001a286c134859b006e1e6402787570122048c227866b117e060400e822f182900de0c1804f012200dc10a80230366040c437404f847a003415f879904820724437403d8b1a21ba006c00510de163443880fb001900ee04b8330807305b4045403582e6069a017c261024621bc3e8802d0052245c18d804e805300e4013c14903ea2b7a009c02d11060fc400c400f82da069a000c029006a000404881b3036a0e5c35685a6800300f401a80290232000c15f805f004e256400080fb0076165437586e90ce617fc32186af12d601a40378075023a2b9c16382cb0fbe07a4009805b045a1f04007818f0fcd004e08e800302322d0c0178bcb042a02f406c814501e610dc0958223002501d6001801907d60e4c1f18187022a051c49f87ee80d31f845738261003205e4414403b8006) (ReplayFast.packedGroup 5 0x99c15782310cd6004435a80c305aa121a006c56f003e002c059815901f6001401480c1001a216403581bf0062169c0ab8099068a08740ba804907fe029c0298ac3008e0052018c005041d003600f801d000a1cd440b800b0166056401480fb03f2000426480070bc6048c1de806b001a169c289815701320fcc10681610106012426c826111be19b433786230c2e02e404d8368801b0ef40028735102e03ec0fc85e3024610042d484ff001a136413088df0cd619b433786710c56188c35780e11686224c20381b708c2119c19884390862059c052828f0346075a00fc0010b1e002c01880e3020a034c06e800700720474000801f029e090443e822d007d012e2d4811b02e6022a01fc14304ee1364120826703da1f5c48b89570cd219ac45a864d03fa16a42d081270a2604e442c81ef07e6014401f403d80fe1ae2018c0dd003e00e400380010a3e13242f18267023a053c0f682cd01da277c334866b0cda19bc008865f0c9a18f430b81ef038207140e8857503a6140c021813b00621814301864705ea04340d44039806e002a017c16d05a205f45d1812f0b05007e000858f003d00a607d804c8017039401480070002005c40487391032002c01280c310fe00b444184cd079231ea012c017000a065a005c0170052202400381230002024401781ed0016220c2f084cd079216544a986eb04ba036c339821516e60a2c012813d0281002e117802d179e053c43f84c90a3e07b4005882d01221f6401e84870d7219cc419825d0072036a01ec14f005a21fc264851f001620b41f2890680730f940a781ed0d72190c4db81ed01661ae435b86730daa2dcc07b828b12e6153c1c980cf11c60c5c08d8198805f024403981c2805300042c780170ebe0904441402580fa0952010c0210b45001e0128007035900864fb8028800f03f40108007004a069c13f85a508060c2a014c50702a500960108007059e114a010c0010b1e0a7411d8006803f0014038875c8033035416140078036001c0c1801901d2091c011401981ba00840128019000e060c00f804b005e00a417884d8804b166c02f4021803e001c0c180010046040200fc23d000f0004003803d004a001e000858f007203740108017000e017c027822f1106016c17884d908ea08bc000856f00d6007c283837900b201740f081e300ee02b200fc735102e06ac42c851f0992099c0f6814f022a05f40d3828b02ee0b0c0af801f0cd619b4032864d0d6a18f40e08341090e12d40ce819b0342179c0658327010a020202fc00504e2220a003c0dd004200e400b804f02b207b402f802d07c21664003806310fe0bc403084d915be))) (q (ReplayFast.packedGroup 4 0x60c11f801309b209dc5eb80070016060c00680110032002411f875d01d2099c419866d0c46020c5b2814880271d7401380e88013166c133811d0306015c09880e301d205ec0a1814904ee0e6c1de809d09b227cc14681e513da196c31380bd16ca002404181bb00660bf40098015171204e200cc23d001500562d080150b52015401a40158b4210942d4838501a1004600880c900150046000858f001f0004005800f0202060c011400f8016060c48f400d8002163c00880248017006c05f80010b1e007c005800700020074091800d01a6041401b801104ce005443e814304ee136400c87d7001e008410785a1027205d40d683ff02ee029a010c001096e050c13b84d90022099c0a781ed000e00842d0851302720fcc108803d011100862d4804b02e605dc0d3400f803a048c01b801110fa050c13b84d900321f5c133814f03da0414069800f0516057c161810f0cd619b4017802b0c9a188c289813910b207140e083f3077a010c02281a1033a00ea00cc1ed15be0a3448b885902be00ac0874015805a243c01680010022053c0f680070246005448b89b709b218f413b866d0042006200ac02d0166000418d810f078e265404e8857026a092c129401181f600140cf400d803e00740038123001600042f184c903f200340a7851f006e) (q (ReplayFast.packedGroup 2 0x1ac003800900060074441827f08a6173c00581f10002147c2ab833304521f5a005c0070006069400e40098036002443e8007000608ec21f40098016005c004400b800e000c084843e8013220c016887e800f006c00080070012164411d888280130484003c0010176006c007800d000e002c00880190012) (ReplayFast.packedGroup 1 0x104003801b00060004002806d002e067c441400380060072000c0010b1e0024003800304760072004c0010b22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h58 h66 h73 h90 h92 h106 h113 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4073,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1215,Z2329,Z3341⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4164,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u90 Z1543 90),(R u121 (R u113 Z2532 113) 121),Z3651⟩,⟨(R u71 Z745 71),Z1831,(R u37 Z2710 37),Z3886⟩,⟨Z969,Z2055,(R Z2906 u128 128),Z3978⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R (R Z1366 u28 28) u59 59),Z2370,Z3432⟩,⟨Z512,Z1568,(R Z2619 u59 59),Z3753⟩,⟨Z776,(R u37 Z1873 37),Z2767,Z3920⟩,⟨Z1032,(R (R Z2193 u41 41) u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R u92 (R u90 Z1436 90) 92),Z2408,Z3514⟩,⟨Z573,Z1616,Z2656,Z3791⟩,⟨(R u65 Z849 65),(R u37 Z1912 37),Z2794,Z3939⟩,⟨Z1098,Z2232,(R (R Z3263 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4148,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1503,Z2458,Z3591⟩,⟨Z675,(R Z1734 u42 42),Z2681,Z3858⟩,⟨(R Z913 u66 66),(R u101 (R u71 Z1999 71) 101),Z2829,Z3959⟩,⟨(R u71 Z1174 71),(R u106 Z2261 106),Z3283,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1227,Z2345,Z3359⟩,⟨(R (R Z463 u26 26) u42 42),Z1550,(R u113 Z2570 113),Z3663⟩,⟨(R u71 Z751 71),Z1843,(R u113 (R u101 Z2732 101) 113),Z3898⟩,⟨Z977,Z2061,(R Z2910 u128 128),Z3983⟩⟩,⟨⟨⟨Z158,Z4110,Z158,Z158⟩,(R u92 (R u90 Z1421 90) 92),(R u106 Z2374 106),Z3439⟩,⟨Z538,Z1583,Z2626,Z3759⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z2773,Z3927⟩,⟨(R Z1049 u5 5),Z2201,(R (R Z3210 u122 122) u128 128),Z4002⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 Z1445 92),Z2415,Z3524⟩,⟨Z602,Z1630,Z2660,Z3820⟩,⟨Z868,(R u101 Z1936 101),Z2799,Z3944⟩,⟨Z1123,Z2242,Z3269,Z4039⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4152,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1515,Z2463,Z3614⟩,⟨Z685,(R (R Z1761 u66 66) u97 97),Z2686,Z3863⟩,⟨Z922,Z2025,Z2841,Z3964⟩,⟨Z1187,(R u106 Z2265 106),Z3319,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 (R u90 Z1326 90) 92),Z2359,Z3386⟩,⟨(R u106 (R u90 Z485 90) 106),Z1556,(R Z2593 u122 122),Z3696⟩,⟨Z765,Z1850,(R u113 (R u101 Z2745 101) 113),Z3905⟩,⟨(R Z995 u28 28),(R u106 (R Z2165 u105 105) 106),(R u58 (R u57 Z2951 57) 58),Z3988⟩⟩,⟨⟨⟨Z163,Z4116,Z163,Z163⟩,(R u92 Z1427 92),Z2383,Z3488⟩,⟨(R Z545 u73 73),Z1592,Z2648,Z3763⟩,⟨Z804,(R u101 Z1895 101),Z2781,Z3931⟩,⟨Z1060,(R (R Z2220 u105 105) u123 123),(R (R Z3233 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4140,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1470 u25 25) u61 61),Z2430,Z3540⟩,⟨(R (R Z646 u69 69) u73 73),(R u92 Z1637 92),Z2664,Z3826⟩,⟨Z880,(R u101 Z1940 101),Z2807,Z3950⟩,⟨(R u7 Z1141 7),(R u106 Z2252 106),Z3273,Z4044⟩⟩,⟨⟨⟨Z360,Z4156,Z360,Z360⟩,Z1530,(R Z2485 u128 128),Z3618⟩,⟨(R u7 Z710 7),Z1788,Z2690,Z3874⟩,⟨Z932,Z2030,Z2863,Z3969⟩,⟨Z1195,Z2274,Z3327,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1358,(R u106 Z2366 106),Z3403⟩,⟨Z499,Z1560,Z2613,Z3722⟩,⟨Z772,Z1867,Z2757,Z3910⟩,⟨Z1023,(R (R u106 Z2169 106) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4120,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u92 (R u90 Z1432 90) 92),Z2389,Z3508⟩,⟨(R Z569 u28 28),Z1598,Z2652,Z3783⟩,⟨(R u1 Z814 1),Z1905,Z2790,Z3935⟩,⟨Z1076,Z2228,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4144,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1498 u89 89) u125 125),Z2444,Z3577⟩,⟨Z664,Z1712,Z2675,Z3830⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1973 7) 37),Z2813,Z3955⟩,⟨(R u71 Z1158 71),Z2256,Z3279,Z4048⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1535,(R u121 (R u113 Z2519 113) 121),Z3633⟩,⟨(R u71 Z736 71),(R Z1814 u97 97),Z2696,Z3881⟩,⟨Z947,Z2049,Z2884,Z3974⟩,⟨Z1200,(R u101 Z2304 101),Z3333,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4074,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1220,Z2332,Z3351⟩,⟨⟨Z440,Z4165,Z440,Z440⟩,(R u90 Z1544 90),(R u113 (R Z2537 u97 97) 113),Z3654⟩,⟨(R u71 Z746 71),Z1836,(R u37 Z2716 37),Z3889⟩,⟨Z970,Z2057,(R Z2907 u128 128),Z3979⟩⟩,⟨⟨⟨Z152,Z4107,Z152,Z152⟩,(R u92 Z1372 92),Z2371,Z3434⟩,⟨Z515,Z1571,(R (R Z2620 u49 49) u59 59),Z3756⟩,⟨Z777,(R u37 Z1876 37),Z2768,Z3923⟩,⟨Z1034,(R (R Z2194 u41 41) u59 59),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3998⟩⟩,⟨⟨⟨Z264,Z4125,Z264,Z264⟩,(R u92 Z1438 92),Z2409,Z3515⟩,⟨Z583,(R Z1627 u28 28),Z2657,Z3792⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1932 101),Z2795,Z3940⟩,⟨Z1100,Z2233,Z3266,Z4035⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1504,Z2459,Z3593⟩,⟨Z676,(R u106 Z1749 106),Z2682,Z3860⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z2830,Z3960⟩,⟨(R u71 Z1175 71),(R u106 Z2262 106),Z3284,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1229,(R Z2354 u42 42),Z3382⟩,⟨(R u90 Z478 90),Z1553,(R u113 Z2573 113),Z3665⟩,⟨Z758,Z1844,(R u101 Z2736 101),Z3899⟩,⟨Z980,(R u106 Z2154 106),(R Z2911 u128 128),Z3984⟩⟩,⟨⟨⟨Z159,Z4111,Z159,Z159⟩,(R u92 (R u90 Z1422 90) 92),Z2375,Z3452⟩,⟨(R Z540 u73 73),Z1588,(R u113 Z2632 113),Z3760⟩,⟨Z794,(R u101 Z1889 101),Z2775,Z3928⟩,⟨Z1051,(R (R Z2217 u105 105) u123 123),Z3211,Z4005⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4129,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1447,Z2418,Z3525⟩,⟨Z605,(R Z1631 u28 28),Z2661,Z3823⟩,⟨Z871,(R u101 Z1937 101),Z2802,Z3945⟩,⟨Z1124,Z2243,Z3270,Z4040⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1516,(R Z2482 u128 128),Z3615⟩,⟨Z704,Z1765,Z2687,Z3864⟩,⟨Z924,Z2026,Z2843,Z3965⟩,⟨Z1189,Z2266,Z3321,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z1331 90),(R u106 Z2361 106),Z3388⟩,⟨Z493,Z1557,Z2594,Z3716⟩,⟨Z768,Z1852,Z2753,Z3906⟩,⟨(R Z996 u28 28),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3052,Z3989⟩⟩,⟨⟨⟨Z164,Z4117,Z164,Z164⟩,(R u92 Z1428 92),Z2385,Z3489⟩,⟨Z546,Z1594,Z2649,Z3764⟩,⟨Z805,(R u101 Z1896 101),Z2783,Z3932⟩,⟨Z1067,(R Z2221 u123 123),(R (R Z3234 u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1476,Z2432,Z3572⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1656 u128 128),Z2665,Z3827⟩,⟨(R Z889 u26 26),Z1958,Z2808,Z3952⟩,⟨(R u7 Z1145 7),(R u106 Z2253 106),Z3274,Z4045⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4157,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1531 90),(R Z2486 u128 128),Z3619⟩,⟨(R u7 Z723 7),Z1791,Z2691,Z3875⟩,⟨Z935,Z2031,Z2880,Z3970⟩,⟨Z1196,Z2276,Z3328,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4101,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2367 106),Z3413⟩,⟨Z500,Z1562,(R (R Z2615 u49 49) u59 59),Z3724⟩,⟨Z773,Z1868,Z2762,Z3915⟩,⟨Z1025,Z2170,Z3158,Z3994⟩⟩,⟨⟨⟨Z247,Z4121,Z247,Z247⟩,(R u92 (R u90 Z1433 90) 92),Z2392,Z3509⟩,⟨(R Z570 u28 28),Z1600,Z2653,Z3784⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),Z2791,Z3936⟩,⟨Z1079,Z2229,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4145,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1499 u89 89) u125 125),Z2446,Z3578⟩,⟨Z670,Z1724,Z2678,Z3831⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1974 7) 37),Z2815,Z3956⟩,⟨(R u71 Z1167 71),Z2257,Z3280,Z4049⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1536,(R u121 (R u113 Z2523 113) 121),Z3635⟩,⟨(R u71 Z739 71),(R Z1817 u97 97),Z2697,Z3883⟩,⟨Z958,Z2051,Z2885,Z3975⟩,⟨Z1201,(R u101 Z2311 101),Z3334,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1221,Z2333,Z3352⟩,⟨⟨Z441,Z4166,Z441,Z441⟩,(R u90 Z1545 90),Z2541,Z3656⟩,⟨(R u71 Z748 71),Z1839,(R (R Z2722 u49 49) u61 61),Z3896⟩,⟨Z974,Z2059,Z2908,Z3980⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,(R u92 Z1373 92),(R u106 Z2372 106),Z3436⟩,⟨Z519,Z1572,(R u113 Z2621 113),Z3757⟩,⟨Z778,(R u37 Z1879 37),Z2771,Z3924⟩,⟨(R Z1044 u5 5),(R Z2195 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4000⟩⟩,⟨⟨⟨Z267,Z4126,Z267,Z267⟩,(R u92 Z1439 92),Z2411,Z3517⟩,⟨Z594,(R Z1628 u28 28),Z2658,Z3806⟩,⟨Z864,(R u101 Z1933 101),Z2796,Z3941⟩,⟨Z1102,Z2240,Z3267,Z4036⟩⟩,⟨⟨⟨Z334,Z4150,Z334,Z334⟩,Z1508,Z2460,Z3596⟩,⟨Z678,(R u106 Z1752 106),Z2684,Z3861⟩,⟨Z919,Z2011,Z2834,Z3961⟩,⟨Z1182,(R u106 Z2263 106),Z3285,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1232,(R u106 Z2356 106),Z3384⟩,⟨(R u106 Z479 106),Z1554,Z2579,Z3670⟩,⟨Z759,Z1845,(R u113 (R u101 Z2738 101) 113),Z3900⟩,⟨(R Z992 u28 28),(R u106 Z2156 106),(R u58 (R u57 Z2947 57) 58),Z3985⟩⟩,⟨⟨⟨Z160,Z4112,Z160,Z160⟩,(R u92 (R u90 Z1423 90) 92),Z2379,Z3465⟩,⟨(R Z541 u73 73),Z1589,(R Z2645 u123 123),Z3761⟩,⟨Z799,(R u101 Z1891 101),Z2779,Z3929⟩,⟨Z1054,(R Z2218 u105 105),Z3231,Z4006⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1468 u25 25),Z2420,Z3528⟩,⟨Z609,(R Z1632 u28 28),Z2662,Z3824⟩,⟨Z876,(R u101 Z1938 101),Z2804,Z3948⟩,⟨Z1127,(R u106 Z2250 106),Z3271,Z4042⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4154,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1520,Z2483,Z3616⟩,⟨Z705,Z1773,Z2688,Z3866⟩,⟨Z926,Z2028,Z2855,Z3966⟩,⟨Z1193,Z2267,Z3322,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u106 Z2362 106),Z3390⟩,⟨Z496,Z1558,Z2601,Z3719⟩,⟨Z770,Z1865,Z2754,Z3908⟩,⟨(R u92 Z1001 92),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z3077 u28 28) u59 59),Z3991⟩⟩,⟨⟨⟨Z187,Z4118,Z187,Z187⟩,(R u92 Z1429 92),Z2386,Z3501⟩,⟨Z550,Z1595,Z2650,Z3776⟩,⟨Z808,(R u101 Z1901 101),Z2784,Z3933⟩,⟨(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),(R Z3236 u59 59),Z4011⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1495 u89 89) u125 125),Z2434,Z3574⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),Z2666,Z3828⟩,⟨(R u90 Z892 90),(R u37 (R u7 Z1962 7) 37),Z2810,Z3953⟩,⟨(R u7 Z1148 7),Z2254,Z3277,Z4046⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4158,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1532 90),(R Z2487 u128 128),Z3620⟩,⟨Z728,Z1799,Z2692,Z3879⟩,⟨Z940,Z2033,Z2881,Z3972⟩,⟨Z1197,(R u37 Z2285 37),Z3329,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2368 106),Z3427⟩,⟨Z503,Z1563,(R (R Z2616 u49 49) u59 59),Z3743⟩,⟨Z774,Z1869,Z2764,Z3916⟩,⟨Z1028,Z2177,(R Z3182 u61 61),Z3995⟩⟩,⟨⟨⟨Z258,Z4122,Z258,Z258⟩,(R u92 (R u90 Z1434 90) 92),Z2394,Z3510⟩,⟨(R Z571 u28 28),Z1603,Z2654,Z3787⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z2792,Z3937⟩,⟨Z1080,Z2230,(R (R Z3261 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1500,Z2456,Z3579⟩,⟨Z671,Z1728,Z2679,Z3832⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1988 71) 101),Z2817,Z3957⟩,⟨(R u71 Z1171 71),Z2259,Z3281,Z4050⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4162,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 Z1537 90),(R u121 (R u113 Z2525 113) 121),Z3644⟩,⟨(R u71 Z740 71),Z1818,Z2699,Z3884⟩,⟨Z964,Z2053,Z2886,Z3976⟩,⟨Z1202,(R u101 Z2317 101),Z3335,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4076,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1224,Z2344,Z3353⟩,⟨⟨Z451,Z4167,Z451,Z451⟩,Z1546,(R Z2564 u49 49),Z3658⟩,⟨(R u71 Z749 71),Z1842,(R u101 Z2729 101),Z3897⟩,⟨Z976,Z2060,(R Z2909 u128 128),Z3982⟩⟩,⟨⟨⟨Z156,Z4109,Z156,Z156⟩,(R (R Z1393 u89 89) u123 123),(R u106 Z2373 106),Z3437⟩,⟨Z529,Z1580,(R u113 Z2623 113),Z3758⟩,⟨Z788,(R u37 Z1880 37),Z2772,Z3926⟩,⟨(R Z1046 u5 5),(R (R Z2196 u41 41) u59 59),(R (R Z3209 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4127,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u92 Z1440 92),Z2414,Z3519⟩,⟨Z599,(R Z1629 u28 28),Z2659,Z3811⟩,⟨Z865,(R u101 Z1934 101),Z2797,Z3943⟩,⟨Z1109,Z2241,Z3268,Z4038⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4151,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1514,Z2461,Z3613⟩,⟨Z684,(R u106 Z1755 106),Z2685,Z3862⟩,⟨Z921,Z2022,Z2837,Z3963⟩,⟨Z1184,(R u106 Z2264 106),Z3317,Z4057⟩⟩⟩,⟨⟨⟨⟨Z61,Z4089,Z61,Z61⟩,Z1233,Z2358,Z3385⟩,⟨(R u106 (R u90 Z482 90) 106),Z1555,Z2586,Z3690⟩,⟨Z764,Z1847,(R u101 Z2742 101),Z3902⟩,⟨(R Z994 u28 28),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u58 (R u57 Z2948 57) 58),Z3987⟩⟩,⟨⟨⟨Z161,Z4113,Z161,Z161⟩,(R u92 (R u90 Z1424 90) 92),Z2382,Z3467⟩,⟨Z544,Z1591,Z2647,Z3762⟩,⟨Z803,(R u101 Z1892 101),Z2780,Z3930⟩,⟨Z1058,(R (R Z2219 u105 105) u123 123),(R (R Z3232 u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4131,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1469 u25 25) u61 61),Z2427,Z3534⟩,⟨Z628,(R u92 Z1633 92),Z2663,Z3825⟩,⟨Z877,(R u101 Z1939 101),Z2806,Z3949⟩,⟨Z1128,(R u106 Z2251 106),Z3272,Z4043⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4155,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1529,(R Z2484 u128 128),Z3617⟩,⟨(R u7 Z707 7),Z1787,Z2689,Z3868⟩,⟨Z928,Z2029,Z2859,Z3968⟩,⟨Z1194,Z2269,Z3325,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,Z2365,Z3397⟩,⟨Z497,Z1559,Z2604,Z3721⟩,⟨Z771,Z1866,Z2755,Z3909⟩,⟨Z1019,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u92 Z3098 92),Z3992⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4119,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u92 (R u90 Z1431 90) 92),Z2388,Z3506⟩,⟨(R Z567 u28 28),Z1597,Z2651,Z3778⟩,⟨Z811,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2788,Z3934⟩,⟨(R Z1075 u69 69),Z2223,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4143,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1496 u89 89) u125 125),Z2435,Z3575⟩,⟨Z659,(R u37 (R u1 Z1672 1) 37),Z2667,Z3829⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1971 7) 37),Z2811,Z3954⟩,⟨Z1151,Z2255,Z3278,Z4047⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4159,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1533 90),(R u121 (R u113 Z2516 113) 121),Z3632⟩,⟨(R u71 Z733 71),(R Z1813 u97 97),Z2693,Z3880⟩,⟨Z943,Z2034,Z2882,Z3973⟩,⟨Z1199,(R u37 Z2291 37),Z3331,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2369,Z3430⟩,⟨Z509,Z1566,(R (R Z2618 u49 49) u59 59),Z3752⟩,⟨Z775,Z1870,Z2766,Z3918⟩,⟨Z1030,(R (R Z2191 u41 41) u59 59),Z3204,Z3996⟩⟩,⟨⟨⟨Z260,Z4123,Z260,Z260⟩,(R u92 (R u90 Z1435 90) 92),Z2404,Z3512⟩,⟨(R Z572 u28 28),Z1606,Z2655,Z3789⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1910 37),Z2793,Z3938⟩,⟨Z1097,Z2231,(R (R Z3262 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4147,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1502,Z2457,Z3589⟩,⟨Z673,(R Z1733 u42 42),Z2680,Z3854⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1997 71) 101),Z2824,Z3958⟩,⟨(R u71 Z1172 71),(R u106 Z2260 106),Z3282,Z4051⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4163,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u90 Z1539 90),(R u121 (R u113 Z2529 113) 121),Z3645⟩,⟨(R u71 Z742 71),Z1825,Z2700,Z3885⟩,⟨Z966,Z2054,Z2888,Z3977⟩,⟨Z1212,(R (R Z2325 u105 105) u125 125),Z3339,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
