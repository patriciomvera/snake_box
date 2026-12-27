import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1910247 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136353669906516) (lf 286739) (lf 286739)) (lf 57727112241189) (lf 136904298930329) (lf 3211559)) (node (lf 927837191354318982) (lf 3691405347) (lf 13134550210374361710628) (lf 3490135)) (node (lf 118209782210711) (lf 516145) (lf 110016824868412175078228012) (lf 12080021511)) (node (lf 6509830161) (lf 14832738501) (lf 1153058409375531192) (lf 126455380754476))) (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 68725718556749) (lf 3424565)) (node (lf 1543675923) (lf 105015777091735) (lf 1908841) (lf 3424613)) (node (lf 119307817394327) (lf 55531042086981) (lf 7449976913) (lf 15301927012)) (node (lf 93469629776035) (lf 53331750395921) (lf 1720442135784439870) (lf 138550545711156))) (node (node (lf 1630343) (lf 1062946280693858444) (lf 6510338079) (lf 3506497)) (node (lf 46732801187861) (lf 1116994424628740264) (lf 8121032777) (lf 3408241)) (node (lf 87421711769747) (lf 8486430125394151096454) (lf 811059) (lf 102265050841116)) (node (lf 99517413499043) (lf 1531274456545771588) (lf 3416479) (lf 13423370312))) (node (node (lf 92919001391241) (lf 3288719401) (lf 141302345375905) (lf 3260747)) (node (lf 30238247673875) (lf 1024045) (lf 1925227) (lf 3416479)) (node (lf 6375596055) (lf 745549) (lf 8121147479) (lf 13892911144)) (node (lf 30239724199971) (lf 118761685827734) (lf 3277077) (lf 125357748158536)))) (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 57727112224777) (lf 6376104027) (lf 3375401)) (node (lf 5435957257) (lf 3557187621) (lf 1892455) (lf 3277149)) (node (lf 1253401) (lf 1597507) (lf 139104127393965) (lf 12483354682)) (node (lf 123705863954585) (lf 8707854109071898083468) (lf 1007675) (lf 102266661453876))) (node (node (lf 11074183301) (lf 102816082665643) (lf 123709890977949) (lf 3359031)) (node (lf 10134659219) (lf 104465954168998) (lf 57731273498665) (lf 3359079)) (node (lf 119307280490633) (lf 112713432342661) (lf 1657385143260479536) (lf 16912449543)) (node (lf 55528894275619) (lf 6510223377) (lf 17249042656) (lf 13893025846))) (node (node (lf 40134925950981) (lf 91277957943850287122169894) (lf 123710025162911) (lf 3227973)) (node (lf 99516071190675) (lf 12752216234) (lf 128108608659657) (lf 3506545)) (node (lf 981871590655615122) (lf 12101532530700077023300) (lf 2040037) (lf 117658213859356)) (node (lf 99517145063557) (lf 1531274456545656852) (lf 3547567) (lf 15033172035))) (node (node (lf 7379454313395251101828) (lf 401453) (lf 9445746397715736690848) (lf 3244369)) (node (lf 47832447000599) (lf 516155) (lf 109412288176133265261609002) (lf 3539325)) (node (lf 12819095707) (lf 1794253) (lf 7986798679) (lf 125355600674856)) (node (lf 100616656707747) (lf 119311441764553) (lf 3326231) (lf 14362001487)))) (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 122060556427418) (lf 3506473)) (node (lf 10805715081) (lf 101167217803412) (lf 108203214782563847118569510) (lf 3408225)) (node (lf 10330320810210796666888) (lf 811075) (lf 7449960495) (lf 13422878792)) (node (lf 123705863905425) (lf 909391) (lf 16980484317) (lf 12080242740))) (node (node (lf 1105927) (lf 129205167055019) (lf 139103322218653) (lf 3506487)) (node (lf 1220629) (lf 101717107974313) (lf 66527500755017) (lf 3506535)) (node (lf 6789122479188201341064) (lf 8412670172895966150788) (lf 1007735) (lf 125354526933016)) (node (lf 55528088969221) (lf 123709085524113) (lf 3195139) (lf 13087752250))) (node (node (lf 79790579942186610048679940) (lf 16040468655) (lf 53332690051153) (lf 3342663)) (node (lf 99516339658901) (lf 483381) (lf 128108608430249) (lf 3424627)) (node (lf 990879889489084564) (lf 119311039013063) (lf 2072789) (lf 136349911810076)) (node (lf 8412526040113757855906) (lf 12618104419007622332438) (lf 3326217) (lf 16643981379))) (node (node (lf 112711552966797) (lf 97318524526761) (lf 7181492323) (lf 3424597)) (node (lf 84023517438318590189256710) (lf 516127) (lf 1941613) (lf 3441023)) (node (lf 14966841503) (lf 1053962173398220994) (lf 8121139304) (lf 98967589650476)) (node (lf 127005875314855) (lf 123709622509721) (lf 3473689) (lf 16643981391)))) (node (node (node (node (lf 1089541) (lf 136354743648356) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 53332555767885) (lf 3457327)) (node (lf 14027071633) (lf 11437512784544503578646) (lf 1071984270166769830) (lf 3514795)) (node (lf 1261025489527668744) (lf 46734412161093) (lf 7449960495) (lf 14362402902)) (node (lf 2886000675) (lf 1712209) (lf 7986733119) (lf 123157382692916))) (node (node (lf 581639) (lf 792728653582860428) (lf 1826911) (lf 3375425)) (node (lf 29139004497941) (lf 136901614297257) (lf 7047258185) (lf 3178861)) (node (lf 7969822190145161576584) (lf 98531217785703672605851654) (lf 1007715) (lf 92369446043676)) (node (lf 88255274414894044026257412) (lf 6107619411) (lf 3285391) (lf 125356808634426))) (node (node (lf 92918464454789) (lf 12819226791) (lf 1585320401457348640) (lf 3490121)) (node (lf 7822230218758660702340) (lf 434221) (lf 136904835670185) (lf 3187075)) (node (lf 1302559) (lf 7969930299079227113608) (lf 1745077) (lf 102265856147496)) (node (lf 30239321546787) (lf 122609976533143) (lf 3260687) (lf 13422420040))) (node (node (lf 9961593105864873607174) (lf 3691421747) (lf 59930430971941) (lf 3359063)) (node (lf 118207768879251) (lf 105015911309487) (lf 7315693645) (lf 10200743943)) (node (lf 6509830173) (lf 7315529805) (lf 991336) (lf 116559775957036)) (node (lf 8486285992611741450374) (lf 119311307448473) (lf 3178785) (lf 117661971955796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 136903761928345) (lf 3227943)) (node (lf 1187857) (lf 3691405331) (lf 13134568224772871192612) (lf 3359067)) (node (lf 6715326495144419672198) (lf 516129) (lf 130307900350637) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 1024123) (lf 136350985551916))) (node (node (lf 10000343173) (lf 1400875) (lf 68725718556701) (lf 3473717)) (node (lf 1812127763) (lf 101717107859607) (lf 7047274597) (lf 3457381)) (node (lf 101715094462601) (lf 55531042021381) (lf 7449944113) (lf 15436144742)) (node (lf 1351717) (lf 6510223433) (lf 1720442135247568958) (lf 102266795671606))) (node (node (lf 1122313) (lf 3288719399) (lf 6376087639) (lf 3522881)) (node (lf 46732801122309) (lf 1116994424494424216) (lf 8121032745) (lf 3441009)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 679987) (lf 13087506460)) (node (lf 125905692565667) (lf 1531274456545771540) (lf 3449251) (lf 1597519))) (node (node (lf 110511187435657) (lf 3288719401) (lf 8302034753247350751392) (lf 3342667)) (node (lf 47830433718291) (lf 1024029) (lf 7449976939) (lf 3441021)) (node (lf 10805829783) (lf 745539) (lf 974951) (lf 116559507521576)) (node (lf 56628540137507) (lf 999917878962077846) (lf 3211543) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 5436088337) (lf 3557072917) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 18143619768341) (lf 565315) (lf 1135037413930598604) (lf 1597447)) (node (lf 88521223381137) (lf 663631) (lf 2072701) (lf 12080144436))) (node (node (lf 13221666949) (lf 102815948431523) (lf 139103053766813) (lf 3408183)) (node (lf 10403094675) (lf 104465954168982) (lf 8121032807) (lf 3408231)) (node (lf 119309428007061) (lf 125907571875973) (lf 1657385143260282928) (lf 16912539772)) (node (lf 55528357437477) (lf 101553310987325458780586000) (lf 17249009888) (lf 125356540198966))) (node (node (lf 22541666230281) (lf 11879702699) (lf 1008928926708908190) (lf 3211591)) (node (lf 117108257235091) (lf 12752216218) (lf 128108608659625) (lf 3539313)) (node (lf 1286173) (lf 12101424440460528091144) (lf 2040021) (lf 123155772080156)) (node (lf 125905424130181) (lf 1761367) (lf 3178761) (lf 15033983072))) (node (node (lf 86321394720901) (lf 3288670225) (lf 6913040483) (lf 3342673)) (node (lf 47832446984211) (lf 4228309023) (lf 16040960235) (lf 3359103)) (node (lf 14966579355) (lf 1925325) (lf 7986798647) (lf 126455112319016)) (node (lf 127004935774371) (lf 119311441764505) (lf 3375385) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 1810525) (lf 3522857)) (node (lf 11879456905) (lf 1499191) (lf 128108608413863) (lf 3440993)) (node (lf 1261025489527685140) (lf 1614019) (lf 909415) (lf 1105999)) (node (lf 1008894837821505680) (lf 1695943) (lf 140754468831452) (lf 13893009460))) (node (node (lf 73735) (lf 129205167022243) (lf 139103053717661) (lf 3522871)) (node (lf 29138736029715) (lf 101717107974297) (lf 66527500754985) (lf 3359083)) (node (lf 7969714099905612644488) (lf 1630279) (lf 974947) (lf 126454038577176)) (node (lf 55528894341157) (lf 5839167571) (lf 3227907) (lf 109963645616186))) (node (node (lf 79791760533807327459983364) (lf 11745452199) (lf 53332689952801) (lf 3375433)) (node (lf 99516071190661) (lf 483373) (lf 136904835899593) (lf 3506547)) (node (lf 990879889489084556) (lf 128107668906183) (lf 2072757) (lf 138548935098396)) (node (lf 8412526040113556504708) (lf 12618104422856248573974) (lf 3162383) (lf 16644595832))) (node (node (lf 253969) (lf 97318390276241) (lf 59930162520101) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 4228341791) (lf 7315742821) (lf 3473791)) (node (lf 1318945) (lf 1679437) (lf 8121139304) (lf 100067101294636)) (node (lf 127005875298467) (lf 136903762043081) (lf 3490073) (lf 16644694136)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 68725987057749) (lf 3277107)) (node (lf 14027202705) (lf 11437512780695877238806) (lf 127558852591782) (lf 3539297)) (node (lf 84122774184073) (lf 55530505183301) (lf 7449927727) (lf 15033171975)) (node (lf 87650737709102135901454371) (lf 53331750395977) (lf 7449862207) (lf 125356405981236))) (node (node (lf 1122439) (lf 1062946280693907620) (lf 6510338139) (lf 3408193)) (node (lf 29138736029701) (lf 136901614297241) (lf 7047258153) (lf 3195245)) (node (lf 7969822190145161560200) (lf 98531217821735768159698950) (lf 1007699) (lf 94568469331996)) (node (lf 95119098552483) (lf 1744981) (lf 3293443) (lf 126456320278586))) (node (node (lf 110510650499205) (lf 16040452263) (lf 1585320401457250336) (lf 3162443)) (node (lf 7822230220957683957892) (lf 434205) (lf 1117020816129425576) (lf 3219847)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 1135043460841767092) (lf 13087604776)) (node (lf 30239724216359) (lf 122060287959238) (lf 3293455) (lf 116561655005256))) (node (node (lf 1302673) (lf 3557187619) (lf 59930162274341) (lf 3408215)) (node (lf 100615985504407) (lf 105015911309471) (lf 7315693613) (lf 10469212167)) (node (lf 2214797329) (lf 6241755205) (lf 17249018089) (lf 117659287601196)) (node (lf 8486322024707362447494) (lf 136903762026649) (lf 3391779) (lf 123159530176596))))) (node (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 57727112241161) (lf 9150593986187843240136) (lf 3309863)) (node (lf 2214731785) (lf 92484965266054652776169490) (lf 13134568226422339960868) (lf 3178845)) (node (lf 7895918115861830975622) (lf 401441) (lf 139104127639725) (lf 12214255623)) (node (lf 88521357631641) (lf 15906611405) (lf 1007723) (lf 138550008840236))) (node (node (lf 10000375941) (lf 10994520702001000833058) (lf 105181121531399715726917660) (lf 3506485)) (node (lf 3422740499) (lf 105015642742935) (lf 66527500755045) (lf 3506533)) (node (lf 119307280507017) (lf 97926090784102505085681668) (lf 7449747505) (lf 16643981319)) (node (lf 29139809902627) (lf 53331750363153) (lf 1720439936224313406) (lf 13087719478))) (node (node (lf 22541666164741) (lf 7449485359) (lf 6376054815) (lf 3547567)) (node (lf 83417800140907063963435012) (lf 1531963) (lf 7047028777) (lf 3457393)) (node (lf 102814874558611) (lf 1646665) (lf 13651140118577370775602) (lf 109961632350236)) (node (lf 99517413531813) (lf 1531270608053633044) (lf 3482023) (lf 14228676692))) (node (node (lf 110512261177481) (lf 401455) (lf 9445746397716005191840) (lf 3178833)) (node (lf 30238650343447) (lf 11658900732827557789724) (lf 7315742763) (lf 3473789)) (node (lf 12819112095) (lf 876635) (lf 974935) (lf 117659019165736)) (node (lf 88859811084653856798556166) (lf 122060220711062) (lf 3227927) (lf 136352864600136)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 14832853147) (lf 3424553)) (node (lf 5436219409) (lf 1387137825643986964) (lf 108203214782563847118798886) (lf 3342687)) (node (lf 18143619768329) (lf 581699) (lf 1957999) (lf 1105987)) (node (lf 123705863938201) (lf 647239) (lf 8389501021) (lf 13087703092))) (node (node (lf 13221798021) (lf 129205167038635) (lf 123709890928797) (lf 3424567)) (node (lf 10403111059) (lf 101167352037526) (lf 7047274569) (lf 3424615)) (node (lf 119309428072601) (lf 8412670172896167502018) (lf 1657385142991847472) (lf 98966247473176)) (node (lf 29139809902597) (lf 123709085556937) (lf 3162371) (lf 136351656640566))) (node (node (lf 40134926016521) (lf 11879702695) (lf 1004422578034032798) (lf 3227975)) (node (lf 99516339626131) (lf 104466155389082) (lf 136904835915977) (lf 3359091)) (node (lf 121506572230805) (lf 12101532526851584983048) (lf 2039989) (lf 125354795368476)) (node (lf 99517413499013) (lf 12618104422856248672326) (lf 3211529) (lf 15302418532))) (node (node (lf 95118293082253) (lf 401449) (lf 7181475939) (lf 3375445)) (node (lf 47832447049751) (lf 516151) (lf 16040943787) (lf 3383707)) (node (lf 12819095703) (lf 1794243) (lf 7986667575) (lf 136350717116456)) (node (lf 100617059377319) (lf 123709622509769) (lf 3408153) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 128105521225897) (lf 53332555817045) (lf 3195179)) (node (lf 14026940553) (lf 11437260579116744491030) (lf 130857454854342) (lf 3473761)) (node (lf 1261021641035644936) (lf 1630403) (lf 909359) (lf 14228185172)) (node (lf 1335331) (lf 1827023) (lf 8255299679) (lf 116560312827956))) (node (node (lf 188423) (lf 130304007577765) (lf 139103053652125) (lf 3277117)) (node (lf 46730922074131) (lf 136901614297269) (lf 57731273269289) (lf 3391851)) (node (lf 7969822190145161576596) (lf 56630687899719) (lf 974931) (lf 136349643374616)) (node (lf 55528894275589) (lf 6107603027) (lf 3252619) (lf 117660227125306))) (node (node (lf 79791760605864921497911300) (lf 12819226795) (lf 53332555735073) (lf 3408201)) (node (lf 117108257235077) (lf 483357) (lf 136904835899561) (lf 3252619)) (node (lf 990878240020267148) (lf 119310502125705) (lf 1876181) (lf 98967321215016)) (node (lf 8412526040113757855876) (lf 122610110881943) (lf 3211535) (lf 16912449603))) (node (node (lf 385041) (lf 97318457409680) (lf 55531981545509) (lf 3490133)) (node (lf 87421443301523) (lf 4228309039) (lf 8389501035) (lf 3506559)) (node (lf 2214846489) (lf 5436448837) (lf 991350) (lf 102266124582956)) (node (lf 127005875364007) (lf 119311441666201) (lf 3522841) (lf 16912449615)))) (node (node (node (node (lf 4630585349) (lf 136354877866086) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 53332555767837) (lf 3375413)) (node (lf 7674638256168252833928) (lf 11437512784544503480342) (lf 1071984270166769830) (lf 3375461)) (node (lf 119307280507029) (lf 55531042054213) (lf 131407344681134) (lf 15033491552)) (node (lf 11208532131) (lf 5436448841) (lf 1720442135784570974) (lf 126455917625396))) (node (node (lf 1237127) (lf 1062946280693907596) (lf 6510338135) (lf 3440961)) (node (lf 46730922074117) (lf 101716973658265) (lf 66527500738601) (lf 3285391)) (node (lf 1269787) (lf 127008023060679) (lf 1007667) (lf 98966515908636)) (node (lf 99517145063587) (lf 46734814781461) (lf 3326211) (lf 136351925076026))) (node (node (lf 92919001325701) (lf 16040583343) (lf 1585320401323032608) (lf 3195211)) (node (lf 1237015) (lf 1024053) (lf 1049465172316979368) (lf 3375485)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 991351) (lf 109962437656616)) (node (lf 56628003282983) (lf 999917878962077846) (lf 3326223) (lf 117661166649416))) (node (node (lf 1433745) (lf 3557187603) (lf 13134568226422340206660) (lf 3424599)) (node (lf 118209782161559) (lf 105015844126878) (lf 8389501005) (lf 10470088732)) (node (lf 53328528744465) (lf 7315628109) (lf 16712016089) (lf 123156845821996)) (node (lf 1384489) (lf 136904298930377) (lf 3195173) (lf 125358553464916))))) (node (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 9150593986187708924056) (lf 3326247)) (node (lf 3288473609) (lf 1482805) (lf 1062977070777794724) (lf 3195229)) (node (lf 7896026205551422750854) (lf 175926021586976) (lf 130307497500845) (lf 12214919222)) (node (lf 123705863954589) (lf 14832738445) (lf 1007707) (lf 100067638165556))) (node (node (lf 11074117765) (lf 10994736881380318609451) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 82814444134824463330082835) (lf 855785096552431766) (lf 57731273498697) (lf 3539301)) (node (lf 119309428007063) (lf 97926681079912863791333380) (lf 1657385143260479568) (lf 16644104312)) (node (lf 55528088969251) (lf 5436416017) (lf 17249042680) (lf 109963377180726))) (node (node (lf 40133852209157) (lf 7449468967) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 86321931657363) (lf 105015911211163) (lf 66527500509225) (lf 3482023)) (node (lf 120409073885339) (lf 44535120453701) (lf 2072825) (lf 116558702215196)) (node (lf 95119098552453) (lf 12544200348022960848916) (lf 3514795) (lf 14362894422))) (node (node (lf 110512261243017) (lf 3288703017) (lf 9445746397716005126304) (lf 3211601)) (node (lf 47830836387863) (lf 1564735) (lf 7449960547) (lf 3506557)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 974903) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 123709622509781) (lf 3277079) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 14967070875) (lf 3457321)) (node (lf 9731940489) (lf 12416622757) (lf 108203214755541699262988326) (lf 3375457)) (node (lf 18143619751945) (lf 680003) (lf 909419) (lf 13422362631)) (node (lf 123705863938193) (lf 778319) (lf 1711436586065690716) (lf 109963242962996))) (node (node (lf 7231862348606289805445) (lf 102816082649251) (lf 123709890863261) (lf 3473719)) (node (lf 84672462880915) (lf 104465886920854) (lf 7047274537) (lf 3457383)) (node (lf 119309428007049) (lf 8412670170696942895236) (lf 1657384043480219696) (lf 117657945423896)) (node (lf 55528894308389) (lf 123709085556881) (lf 3187075) (lf 138550679928886))) (node (node (lf 40134926082057) (lf 12819243183) (lf 1843297) (lf 3260743)) (node (lf 86321931657349) (lf 12550750362) (lf 136904835915945) (lf 3391859)) (node (lf 720662262378037388) (lf 12101532530700077006856) (lf 2072805) (lf 126454307012636)) (node (lf 125905692565637) (lf 12618104422856248672278) (lf 3227913) (lf 15436636262))) (node (node (lf 95118293049477) (lf 401425) (lf 6778806307) (lf 3391829)) (node (lf 84022336846697872777953286) (lf 516143) (lf 130857723322538) (lf 3408255)) (node (lf 14966579351) (lf 1925339) (lf 2039929) (lf 138549740404776)) (node (lf 127005338443943) (lf 136904298930391) (lf 3424537) (lf 15436734566)))) (node (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 68725718605909) (lf 3309867)) (node (lf 11879587985) (lf 11437512784544503578662) (lf 130857454854310) (lf 3490145)) (node (lf 1261025489527685128) (lf 1613893) (lf 7449960551) (lf 14362001415)) (node (lf 2617548835) (lf 1958095) (lf 7986864191) (lf 117659824472116))) (node (node (lf 319495) (lf 130303739076749) (lf 9298167940976811344076) (lf 3350935)) (node (lf 46732801122323) (lf 101717107875993) (lf 8121032805) (lf 3506539)) (node (lf 7969822186296669536392) (lf 98530627489893313900199942) (lf 974899) (lf 138548666662936)) (node (lf 88253503491431971867082756) (lf 5704933395) (lf 3260675) (lf 123157785346106))) (node (node (lf 84122371432581) (lf 16040452267) (lf 1585320401457348688) (lf 3424585)) (node (lf 99516339626117) (lf 1024059) (lf 128108474212521) (lf 3449251)) (node (lf 990879889489035404) (lf 8560262142083443769540) (lf 1876149) (lf 100066832859176)) (node (lf 1368103) (lf 119311441649815) (lf 3244303) (lf 16913031292))) (node (node (lf 385055) (lf 97318457376912) (lf 59930430971973) (lf 3539285)) (node (lf 100615582834835) (lf 4228309023) (lf 8389501029) (lf 3539327)) (node (lf 6509830175) (lf 6241787981) (lf 8121139304) (lf 109962706092076)) (node (lf 6715398561535624495238) (lf 136903762043033) (lf 3195163) (lf 16913129596)))) (node (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 68725987057693) (lf 3391797)) (node (lf 1204243) (lf 105015777091751) (lf 130857387475110) (lf 3391845)) (node (lf 101715631349911) (lf 55530236715013) (lf 131407076245678) (lf 15301640199)) (node (lf 11476983971) (lf 6510223437) (lf 1720442135784570942) (lf 136351522422836))) (node (node (lf 1368199) (lf 1062944631225090188) (lf 53332690001951) (lf 3473729)) (node (lf 46732801155093) (lf 136901614182553) (lf 57731139051561) (lf 3375473)) (node (lf 10404369013426501156891) (lf 7896134315035445444742) (lf 811091) (lf 100066027552796)) (node (lf 125905424130211) (lf 51132995510293) (lf 3350935) (lf 138550948364346))) (node (node (lf 110511187370117) (lf 1450033) (lf 141302345490641) (lf 3244363)) (node (lf 17044108140563) (lf 368669) (lf 1117020815994978472) (lf 3391869)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 8121147495) (lf 11274936360)) (node (lf 56628540153895) (lf 122060287959190) (lf 3522835) (lf 123158724870216))) (node (node (lf 1433759) (lf 3959873587) (lf 13134568226422340206628) (lf 3473751)) (node (lf 118209782145171) (lf 105015575691422) (lf 68726792429645) (lf 11275395112)) (node (lf 6509830169) (lf 14027432133) (lf 16711884985) (lf 125355869110316)) (node (lf 22542605918217) (lf 123709622395033) (lf 3309861) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p1910247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeaa079c03501e503c601a80f080d300ec0344105807a0412083c03d020d040e01e810283f700fc0fd41f9807e07e20fbc03f03ed0e561ca844a865b0c4c196432f86260cba28ec3970a39147e1cb851e889b0e542264343862a0d0a19fc315067d0d0618a834082d70e540b54851807a21424c5c51308d612324c4c33d0929261e1d980e9079d26162f385d98bb201e2475c00311d6178a2d8c5b10005260e02c8216911b025c446498188fe25fe2a0828c92fb09cc04046cd8dda1b324bdc0b70b6925e611582c892ef09740404387870a0e1c11e4975838e085a487c0b10516243c09d49738986196a4b8c22d059125be2af87b092db1114221886692d70ef41e045f98bf201e21a3c457068e0f324b4c50d093d17e62e986d90bf120a637688288bfb1b6c2fe43e3867a0f8a4b3c0dd008604ca2ecc6bd0bb1259613c88f492c701b40a7433186260cc24b0c28d0c1e082a1dec53f077a12024afc0f907bd25761d983c2893b0e5c1c9849c916f0aac15480fb116d256e033813892b30ecc1e8495786de10da4aac4c30ae5254e0dd822b047107ae0dd81eb12a308ac0d0494f828a05424a6c065043d252e371858e9293160c2d0494580da25124a3c8d911c225160c581568b5b1b642d680028c931b54324494384860a5a4a0c56110fd173e36a85ce927f100c26c806706bd19f619983cc8b8711642e1867c8cc720dc30443678cc60d9a49ec1af0976084249dc46b095219e448b847e91170ab415582591115223e447847c9273100c26c806706b524de20d83c2926b14ec1e1493381ca03842da4931835e2252497c1d70559245618e891491130a342a183c28c1f2224307492d83d2219244cc0e90ada0a62351c335091d17d62c788990d4517be36b85ee8b9317242fa45d58baa01e2495c335125311ac24545c58b8a183a493c0790cca1b642e949258a1223ea491c1f10551183636b860c9243218c22e491f8746117248ec1d70666126a48dc0ff0559197e32f83669233046430786c70be1245e34f860a922b11ac23e491381fa0f82488c31d09721212487c043042124360bf81129217030420e89069213120429f83c4920f0c741e44905809e0462481c0fd12030adc15548ff817e0f1247ec55f0aef12c42bb466183d20aa22dcc3670b72198247dc071048117ce34c85f2906720cc2f748f98a1a0ccc24f4191845a08fa0c4c189032123de07e82ac89930cf4264849a91eb15ac0ef8296853700d401b829a8cf312a40ef820a841b077c25a820c83ab1bb433c41d183a200240ea48f389aa072c10e48f187b20d6232dc55d0ae516be2d7865b06cd23be07e88a091db144c21e85a291d71b6c2d848e98686134419f425789d6147412e82570591239e2b382ed0a2612bc21f44e7810e0214183440f89c6139c23e416b82d6103c22545a587660f3a2d1c5a50a62168a472c5370a7a1682471c55d0ae9238603688d891bf1e7c0d7881891bb1b8c338c6d70ce1064e0b1819291b709c410b48d9919e020446bc14305f60b2a467c229119d235619e83e491a70514057465d8cba0d9a468c5530e59233e17c82c88cdf2054170877c8b83170433783c4919b153c3cd48cb82860b3a464c22b059d231e17d82aa8b7f17a41b385bf0cc5231621e85a0915b0b2c16781651159230e13880809183154c41048bf83da0be415348af857e136445748bd85b20b443ba48bb8dd61b7245cc21f033a0882434c41b08b91aa643486a8916f07b404048b590820f12459c2dd0e6d22c616c82dd0f0922be2018580915b095404048ab837e0872454c54d0ea9229e2a3876e914b07c410e48a38a9a1cb2327c6bd0c9d228619e83e0913f160444ec5470b51226e2a684618a921e6a0c9c4610325226636386e4912f07a4156489584f20a32449c01711230c4c18a835a911f1a8c3638672911b093c445c165010122262e28622910f14bc24288858d821a7e370869e86ff0d741ad837f0661170e2e1869291070ecc1e248818aae1cc243fc4b70aed21f619e849a8bef1b6c2fb486190c219ba43dc69f0b8218ec18346158db6185243cc5570ea9129625285728f8b1f1400b48778ede21d62a9875490e70afc15e879e90e3100c1fc88008f6312ac2b946a18dae1a82384c7b10e12005a437c40307ea202a436c6eb0d1d21ae41a860890d31bb435f4629822618a437685ea90cf01e41b385d50db61972432c2a9055a05b408248638c821a5e34c86968dbf1b7c430c6e10d21217e41c86c090bb1bac35f46ad8dae1ab2319c5c90c65216e3a28859883a05e422c48578d3a1bae37686ea90ab09b418348538d5a1b5c378485182ce02b4081484f8a2614a2426c6f10c5b1b5c316484b83e2126a424c3cf108f1bc4422c6d70cf9210e0bf83068c4f1724313461f8c3e1b842f648418b8e18920c8c19101011b363668544907f01e402a85d30db2172a41ec06d048120be32885dd80f216fc2ee4675905e0f0a2e3c5c70ce920ee0c8840108d120e637086de906f1bb435448358dda18a2419c6d70c7916d600180790b621b6c2ea45b3800616d42d948318d8e1a8a321c5c90c8520be31d882d8dc219ba415c00306ce16cc36a865e8c43170c31048298c520a62413c6e10c3d2096163823c830f063c0c38080887f077c2468541052d0bae076843f05d6208e1e785430531) (ReplayFast.packedGroup 6 0x122c0ee882f066d08ce15982ac81cf08cc0d040e381ce038c2da4a1785020a0c2d84a1590ba149a509c565087a16720fbc49b092a096c0fb4a11863a12fc23e853f0781283e34086308217106c2c786dd0dc61b9c0ea86710d2e042a506c0ff1141040619e84950936040412d836f0a39042e20d83b30aca10f449b83cf021611623dcc78f099a1e723d9c7b909921eca505c15b02c21162504c247048a082a288c46d08f9098e1318510940f197c23785b2940b07cc24b4a03884213f42c749df93be0c9a500c665075527be23789ee822b0454187886693ff12dc2a787688e470a5c391829893fb05ec2dd49fb808a06c410849f980de00ba4fbc211032e083a4e7c04b03ce083a288c5110a5126fe4df89cf09f219724fac4f909e611ec1b385bd076e02d41e24927924e0eaa4f9c5290a1a13ba342c685084927c63fb80150016004c363492f8872168217bc0dd125d0bd617b82f50ba927be0d3847e93db153c3dc49d78b6626aa4c3c52f130e0ea42ea45b993ae0f0c4ed85b893d7082c00d820e93d3105422c49e7806a00cc08b49e587160e4429649e386ee0dd41e449e187160e3c22d49df808a008410849dd873e106422b49db87860dec1e245b98b721a24212430f861e0c2c1e249d9809605ec08c49d7876a10241e149d5887a03ca205c3b5082a10ec20549d38ba6175432385b1076e0f0c1e2837b064d05760ae815f0b4127461c8838f0b390bce2c4844105e5261e2978529073e261a4e7c9bf090a0c8432e49cd8a1a125a2fdc5fb0de1272e0eb8968932f0ba44cb499d933a14b24e4c7a1138f0b443df49c38f7a154c4e149c58a26158c2ce49c385a21e7a4e0c45b0a4a168a4dfc4f308da11fa4dec3b5082a0f0a4ddc52d08a6168a4dcc50f09e614a2179c2f30b4126de2b2880a80ff01fc03d8276936b217429449b384ba14724d8c4810d4e1a9431385c7051a150c47f4115806a00cc08a410182020f824d7c6390dd6168a4d6c64d0dda0cdc146848b0c32188a4d5c2ef05e216ea48cc919127926a623584a908fd269e24089a58d3e19524d1c58905d223124d0c2a9055a05b4082c0a902091f063d480150016004c35e47a584da05fc3d283068d930e8c29686cb0d861b242e487c0933f2214294410182020e541ed499d8d2e1b224cdc25903f126662c488c4932f162448447a58c821a5c31e86570bde1e924cac4950936096c28e4993816e030c41548878b3a211c1e6426784ce13ec1d188869323105420c836688cf0e64233498f8d3e1b0442749878a1e1972462c565118924ce266889e9213158c289859e91e316ec326833891d3195c361484d897e0c7448447d78cae1bc2013c02702ad1f4e26684968e87002c3a147cf8876110443347cd809605f408c47cb809e131410847c7876e0f0a3e2c56703b6145414b884d0b3d035e2a9879e819b035c06686c48f870e7c43347a582fe1e923e0c6570d2e1e9602784c5074624141a783bf08b91e360bf88548eb7013c262826d1222245c108472383b61c8a3a1c01500261b12391c1d911211c862a3854d0f411c66297860d0d851c561c6882f06751c4e06e88e88e23159c14b4167901e12f43b3410782ce02b4083470d80da08e2343c26509ea219a184c3090d0e16d2385c145059502761d8809c8dff209c31546fd91e2118a376c27b04fa16ca370c14305f60b3236dc05901391b6627b87688daf1ce40d7874c8dab09e414c46d384f20a5a368c56d130d005e38e80168d8f1cac36346c58e4e1b1235ec7070d791aee38186ba8d9f1c543e246b78e321ada35ac7230d691ace37e86b28d5f1c8435746998dfe1a62345c7110d15112e1c9844a8d0f1c4c3434637806218da18ac04106290c26386830886e30974499434387260d0a19fc393067d0d061c9834086770e3419d4339871a0ce219bc38d066d0cee186833a86730c3419c4337861a0cda00ac01506e1002e00583708027004c1b840178f96005a363c7d7002d1b163e980168d7b1e9400b46bb8f1a005a35bc7c7002d1ad63e780168d671d0c00b46af8f9a005a34cc75b002d1a2e3e080168d0f1f0c00b46378e16005a1b6c36d002d0c5618a801686130c2400b43138626005a2dec6370b79181e31b86068bd318dc2f445d18c6e174203cc68b00f1000e34580028b6f1af42db46038daa180a2f2c6d50bc9193636a864c8cbb1b6c32e45b18db616c2341c6db0d75191636d86868ba71b642e940a78c8a029a309c6450c2517ee36b85fa8caf1b5c32b45df8dc2177a2ebc6e10bad066e370819a8d031a6434046598d321962124c6c70491186e36386c48c331b1c35745db8dda176a205c6ed0815151636985448bf71b442a245df8d9e1512274c6b709d1176e35984e88baf1ad4274440b8d06102a142c61b0509092630c8248833717ec0cd40a78bbe029a03cc5db00f1174e2e980788b77175c03c40038b76000a2dbc5b7000516f62de8002926713ac28e48b7856e22da448c03512650bae2b682ea84af0e5c12b437f91220dfa41fc033107d15862b08574931b157c25248e987e622820c8c5050321112e18a88e8832702640c941e7806e079a077c03501dd079601b81e4864f0c2c1934447871e111a192c30b06490156019805480a700cc02940518066014219dc03906750ce601c8338866f00e419b43ab8716)) (q (ReplayFast.packedGroup 6 0x255a55cc147119124b605f8a19125a0a3255bc0bf07852ad605a87c683570c740d54ab3828e054a0bec17d0096045a558c4bd0ae124d6416883912692abe1148238955b051c165494f819206344a747ab85da1eaa553c4bb14c315243fe441f883e05e421e886c949705b415481a104aa0bf2524c1ad034a16ca2e8c33900a6174432845f982b6076c0c1c5f90305286e2a4881b07ae1c8248bc9171221273647288f492a306ec4a8464d8ace286a2dcc1d7139910460a3841087170e2c5254267861e16e20d5c1ab04cd0c36186864c93a710f4524492f861e274a12dc3ed04b521262b288488b730e3c2dc46c9898a1b22434c4ad10d1099e26282668ad315a455345898aca162218dc30b0635208e29a892e8f870e4453045b587161f0a2b6c56d104515ae01b85b4887f15ac21f40e3806a038a00ec0c3003925b61c7896c861318dc18447cf871e1f3a37ec3ed0df919361c7864c8773161c1dc488b807e222a477c3f511dd2a2e2658a8a8d47003c351492b894624aa4c1c273130524562538914815b0ae4056440b8b0e102a50ec2d714391c5601c87148e871fcc3a1444b8082112a1a1c04106850d0602083408f7b29543de409d80da0272555c19f03f12aa6257826d041529ae53583c4954f0cd41d9846b094e0c74240869d0d4a075432c85c707a20d341e280dd008602c409b4aa5845a0b3a0c9c06702760d740c98136906720cc0894aa38f1e20ac3cb4aa18fc220ac4034a9f8c7a0c1a1eac3d907aa0d6250ac43d0da127d650a85a29307071c4c1464d887a10ec326492d835227d2432c03f10c90cfe020833e910f07b417c82a8836706cc27d8a5c905712b428988868d47004449643a5874a060422e431f894e11ac351431b86360c7c415416d855a05b41544a9d82e20f9213ac73705ba1cb201fc03d007e0ab210cc219029209d202cc27300b2071c11046a98d5214a252dc1f1092e296c1544a818ac6144c27b84a3110a14a417386bf055220dc0eb8a8e90bf13dc20d852910be163a517c56305de146c2cf4a1382f2107451748858b0613dc5404521883610f42c186e30d261bc42c784570a42284a2fdc88508fd16262c489a304fe17ea24cc50d09312a6e134877a94570ecc2b4843d1456144c0eb8848929b075c4a64a2b8a2615945478a2b0d5a037437882ab15330b9c4764a97906e24a254ac68f03aa1692549c4f714b90bd62b382f50baa11042d04a5d88d62972517ca2f08b12a4627b85830b1e158c28986dd106e2a3a515c43d0a262a3c35886ad0d021bc451583ce951f11ac251848c94cf152c4cac54d0f2924160bf890486a7125c1a9849e88bf07cc1564449826a008c09c425b867a22844c483db0936265401e839704b6112422f836b01020d741ab805b06610f5e25f8a66843b113423141498432024c10e40ad899e07c4154849704ba0ab40b68a8f14aa14741b784ed059e02b40a4435580820ab41eb835510ca087410f8007002209cc0e94a8f858a07c415484cf092e296e156816d14b525f6127897c951b07c426784969517072c0df831509350d561aa833e945b291422b459d8d5a1bc435886810aca0f3429d859c910f0cd42b2843d145a14e429f8886925f14ec49784109513095412c81a0950f02ac2084935926a163a542c1af04fa02cc1464a83878a14fc23e49f588f627d41da83c4940f11b4503497f92fe1202452c2b71149058e09d8163026d1ece52a87bd09861ecc0f887588f6729543de84c1096e1eca2afc089010a116a259c55f096615ca540c4a314dd1a1e13784fd0d0d16d60ed81d90b6929fe18b804306b529f606e8a7b86660f8253cc6f70de618cc30c88e694ef05fc20d845890db16844368458936b26d42cf4a75841e21ac14e4a73816a02f42d84a718a5e23a6474834e94df242428989b494db186c29449a588fa26941a4448589ee1212535c6190ce529a6267884a94cf0c744d84a65816204ea52ac54714a61efa513c4bb14a90ee61dc84430aca144c5134a6385de0bc44334a618a2a143c4334a5f804600a410e4a5d894611fa52dc25d05f928be517869090d313dc1d1891510d21a5c3524a59814203ba1a3c697068e0f0252bc58f0dbe115a52ac1af041524a625185630a2624a24c5c4a3131524ae2b285131255294e2a68a2294a307cc1574a4f8746116a314c6290da9293648485390915292e29287c30b0a167a524c63d0d261b0c37883070b4623140bb81810a2a143c2c38867130e1f0c1be8456946718c431686810de228ca424c2a9055a0b9c06e88490b4514ae1838a1f0a55291e1eb849a8633106418c89dd148b21841e04a3b8b0a28ea521c3b3079929061778265060d28fe4f78224947b144c48485a30b0a1f3a51dc58710cd28e606e83dc946f010c12f82168f870ea43e144838a7e120a51ac837091526a60d789a894670f3c29d88c49327105420c899290c7218c1834a31874613142964a2f905a0f0a516c48b0d621ab434086f1079a28ae29d8a1294530ecc1e183cd105a19ea4d8c0bf1361289e19a8886944b09b43e54a2385ba0b5c3c44a218316036a50fc61b0c7d28762a682d10f4128660da828c803b006c00e8a18941f1c2c4bc86c68da3226450786d0943709e41768298936306bc4d885410a7e286645a828c8c9b0cdc326865e936306bc4d8482f891a) (ReplayFast.packedGroup 6 0xcf44da832f8aca1e5a150c79509ee00243c782a11222005435086c313e5087612f8489037607040d189710552087415d8a05099a1ee448b87ca827b08ac11b813d04790a863ca84f7065e1e3c1c48911082617d20b4c22b046e08f40dd807f027b2b0c4bc40699572024c567822b046e04f411c81c10f42254c3b781c3103613c41368069046a207a034c22b00d20b2455c8093159e08dc09e8239033a068c4a981c3119225f4410880309e2095c0b982e70ede09b440d8497099a1f9c43d8910813b190c183406984560b3c164816900122ae40498acf046e04f44a98239038206740d1897d1042232440184f1038602741c3814d002a13ac3b787a104da206c11a881f070a125c24f87af05fe0a84266807d017e1f9c034833f0e6e24441fb869d0266113641a80dd0c990e1624b849f099a1f9c19f83d715d21cda11ac4bb131e26a204ec22b059e0b240b48237027a08e40e0819d0346254c4be800f00122ae40498acf1042070c40d88c9100613c400881570162036411a840104ae0a8446c82bb15d20ab4406844d0236119404e857b0fce125c2b4881e85431dbc3d082a1103508d616482e70472068c3b787a1103613c412b8235101a2ba4150c7af054224c424b8623099a20c448887e6846b2054136881b09761f543fa8729076615943b5843d13a6211433e849e827b2ae411582370386024c4be8acf104213c411a813d11950c6e1c28152827b097c40d813d0e4109461d980e907a106562a08533052d04f625d822b035e2b9c52c81af0c12182c41a869f135211fc40f85330342075c0f986d30f5d024e1158237047a04f4049881f032a2b9c55c822b046e08fc41d81a3047a097c0e1881b03821e840dd876f04a21ebc289846b097625f441088c910060c6c304861d0c7219b434e86bf090214b418b831d09b61f9a41dc4ef0029136e1cc87a1060e05cc1c48413085e205413a84030576243c444431b846e08ac11f81a3047a097c0078ab90386206c0e087a103761dbc12887af0ac6144c4be88210faa1ca441b86eb151e24242d181dd0b0a10e416488d909de2234041809b002a0dcc4b687cf101a20541f7842f08c50946176886a832b094428f4093846e08ac11f81bb027a25f4410823d033a065426684970936094419e827700f6024c04d822b059223240048ab9046e070c0088ac3043a0dac198835f0afe100c4324195846e08ac11f81bb047a065404d8277049e25e20cac13d046e08ac11f81bb0ede07043d0800f00122ae40e1881b1192200c3f383d70e6e0cbc4be8821047a06740ca8389002a25e416784ef111a05a42868ac302ae0aec57482ad089a203408e83b308c62b844244195832a25e210ec2510a39065609e8237045608fc0dd876f03821e8455c81c31036232440187e707ae1cdc11e897d10420674127827700f62b0c03d8ae9089a0cfc24f849b0a3a255c2bd883a827b25f4115800f046e08f411f81bb0592093c13b809b01260b3c0b4888d05ce23240048ab9038607040ce81a3002204f40ab85930a8e02c406c880110321e7c3b684bb05fe16ac0ca84db0a3e2074277846b002a0e2418b832f09020ffc1ae869d06662a5a0cac819032a137c3f28a0509360c74286833f01fa0fc41ef84390b461bdc37786270d3e25fa0cac3ff11de087209ec22b046e08f411f81bb0592093c13b8083059e05a409e825f0382068c4648ab9038606542098431086a005418d84ee95d30aec47b431b8a1a13841738547100220643e887250f3e1db440984bb05fe147c18d86090c3a18e433686bf0422210c5188889018602dc02985cb8b5a172a18dc4bb0dd6102c2d1843d101626ec31086710d420c6c31f861b14621f944778889017e1cd218dc7250fe2210c39a888911de02dc1de87e506360f024ddc63d0d8626ec183486b8cf221ac4b24a598416075c0d048eb91d62962573c2e712f12b8621e881492fb25cc4be4a018b5e28024becab9045608dc0e1897d037621fe43f876895bb02dc2de497d957208ac11b81c3047e2b3c43f881a91971dbc46588c290ff157443f48c9919207ac4be854b0ab22b744b982dd0f3d2b7611b822b119207ac4be85510a962ae40e1881b104212f432d4237846e25e24bec5510ab22b22464c8c912f1230e007895304e6230a464c237001e23240b48add12fa254a56ec559046e154455c822b0386152c56e8ab9045608dc0e1855915c22b963cd8ae385ba206a570c54b157208ac11b81c315be13dc3b784b3103d2b7e40c84f710412b762a88adb85ce2b04564865b15b5215e42b82dd0f392b6e40e882110af160c1368a6e8ed720543d0881b103e23b442b89a8854309b415045038ed222143b541c38386140c11f4ad984da1d52150c76f0f5e206c49d881e820f05a4446824f0102024c099813b0542041a3e5c72d0f1e1f2c3aa4ad78b06231213ac275060d141e3f084b90ed1140e281850695ab05a4561427582fe09d2569c33f093d08de115800f157201c40368015059e05a446c82ff1512097411b84ee95a3203416e8796959f142428280148a0f141c00a4acd8ece1d743b2882b0ed52b2e484879c95931d54563c2dd0edd2b1616e879a9587093c17f4ac1958212ec257881695831da4251876a957f2a2417f47e1897613143f04abd902a0b743cc4abb87ee100c19f495786d6))) (q (q (ReplayFast.packedGroup 6 0x814410880d103e09b416d8753085a200c10c80bf0a6e06bc25d83d712c21f9c0eb80ba840b10c42ae854702030b6c3a840b98002157440985471029000600082dd0201000605c8001035e157440085551031040605c8001035e152440d85510ff902e6136817f017e00040d281ad035e14d40808419082a02e431d863d0c7e190441685ef0c361a5c18788ff13ce241408981190f9a2784193820903fe191c32485af0b5a26ac06f892f0a3209242728262817305fc05f8001034a06b40d7830705de0bc405c869b0d221a542e4882d0c36279c48281190f9a08244f2892e817305fc183859905e20bbc2cb855d05ba02fc05c8001034a06b40d789e108b6081c33b86730b92186c1024207817e157436483a9125e1c942a4871e840b05fc2278119041214a427881170432208208bc5930a8e16aa080c17f0a6a2adc33b86710c861a4c08b40b9800205fc29a841305b602e405f8ab70cee19c432185c90d26046422c8207020102e616e8001035e07f42ae82050432298421985490dad000616c800081670dbc0b5839502e20b2a000c26d000202fc05980b8822f1164080c599060d02e6512844f0aca159c2b1855d0172289c0eb81010a062002080c1010a961fe2080c54b0ffe1f6c05dc4cd10f902e6512810103ae02e42a58a608173207440587e509922062059c001016602e405f817f017609b430586110c1a17cc34b863d0d860b444f0830705ba166422c845b0752045a080ca2504161284080854b154d040640e880b0f5a20043f283e9020100060bf826d03fa15942b385630aba04241438537051a0b7431286230c4217cc34b85c50c7a279c08987cd13c20c1c06e82e705de0bc44d585e50c0603cc00081e7144e089c16182ab0f59089e2a38218817714dc02280bb0232187c146420590021d4421988208337152c401411786ee0bc4177859702fe279c34f85650ace14cc29b89ab0bb2174c03c85d50c92179434486b90c2e03cc213811706c60d9402785b1044e0c940cd820509021404294477b8a9e1dae16e88208a070b742a88820893b0c7447f43938726140c3f985630ace1fbc24e87a88a0715741c9c5030fe60e4c28185710fe51d8621e8a328beb17d418345ff89f21f3a1cbc5bd0ca106de00185ff036d0e4e1c98397094212ac3b5449d8ef61d840f884cf09391e4e0378154897b075c25e477b8a0625cc3f9476b892a1fba388c6f11375140e281854d0f251b8618e84f7078219f646e858e8beb287c296455b8b7a13e41b3450385ba151c3fb44fb887a23144728539051a0efc24044db8dda16ea25ec0e9010912160c085dc88cb071c0128240863709e4176871084d310d42158014849b151c12641b38a260c6c3cc877d04d206ca18dc51315460c6c0d982cd859a1dea18dc26915360b3641587768543205c550880e849b153412687f7103e04f43d0878504d2144c0d982198a92206a0d9c4fb0366128c4cf41bf837e135410c429f83661a8436184a309f609a4427424d8a8e093214ec16d110e020214ac3fd07de0cfa126c1eb0f0a153416c87a0846f133c44f422b8f361d5425e879e827b04f4007cae7001d07ee32d876c83871e6c3ce84f700fb263c52e400f846e08ac00786e1118601a455c81c3158201f40e08239047e153412f84f10b0629bc32d881c80fb01f427b8ac480fb2b042c588571591003e03e8069001e2ae41158237038607ec1268295111a0a740dd88c3047e050c18d429d849a08dc55c822b038601a40fd829e852b254c14f424d83f601a42c58ab9045608dc0e182cd0286230c3ab82ed052a0a8411c41fb83fa08ac11b829d038208e40d0824d03f50a760348ab9045608dc0e18465053a09b456281af0f0e0bb44424465957208ac11b81c300d209b416e846480fb2ae41158237002a25e403e823d09de093c09e851e88cb1e6c3ce878709ee24ea09ec07d04560b3c0a1821d027901f655c823704560b3c0a188c312f2070c034807d053e08740b4875503822afa1c2c0d105210a7e2c5829f05430704564429f85ce08ac11c829584be140a03ec069157213c411b822b059e050c461897905ce070c03e8ac1052a153442b429d902e06bc3ce429580fa2ae4278823704560b3c0a188c312f201a42c581c315b62b04136822b0382068454481fb053e196c40c8a81103909de25d81b106461212042c29d0a6e0a5203ec385097605a40f58237045601f404282390342093413b408583820214150407d843a01f403d82ff12f10e1e416869f15050e160b4821d03d62ae4115823703861e6c0e0823900fe2afc4bc419d87fa13341af4085833a0212150c65b0f3d087611581f3034207040f58ab9046e070c10e81690f3602143aa421d845607cc0d088c9157208dc0e181c100d2162c2ad416985ba01a20afc6ef0b3d02160b48085099a125c27589b312f102164648069034607040dd8169043a13c416e84bb0e021e2c3c8879515b21e1c3c785830ace0bb448889b50d3a1a9c35085150a1e1bac32186130dc6252418382110b1e280c0af8409010a219a10ec4f1043a0b7425d879515b21e3c48886a70d42184c3618a250a521cb42868ae915a508762668257092d05a64648ab9045608dc0e181c10376068c034823d04be05a427b84bb05ba1e542c1821d05ce093c13b809b0542133424b849b0a1a) (ReplayFast.packedGroup 6 0x206425f88130e4e03f421385910a0e02cc4b8822d07ca137c17384ef066609b41d184cd0a1a0d2437986571375039e3e083630e4e1ea40c580e711a61b12073c1f30342294407382c704d11f0639387670f520d8a3b3c18b0ecd1ea63ac88d701011d9e02b806b086b055c017843506591d660fa82f9055d09a613481508e6704b4397c18b08591c7e0de81c90d8903fe07f88d28db30ac40f881bd14950cbe000832e8daf030450946c9831604ca000c55d0001131e2638578854f0adc0f882a6886f1b140f982a887030e0421b469586521d0a2dcc0cf13f1133613684c50b8a186c10585b904c507de19e84cd07ee16042a581f707c20024091837e8d1304c4320c0cf018e1b12308c2d905a212643c187bd019e031c10e86c489331c9c16c82d10f06109c3de430f83d222aa031c063061d11260318080861f062c09d426384da28c2000c00104c6159c3d642638ace098a000c00109320c3c39a85630aca0adc40e880b03e223da1b5c05d089204dc22d8029042d0c3e15c830f0c2210041b580fd0c8200fc574891303da0d040c4895a8c8307c4574436b857210042a48641099e07c40568a690a960634020833f08960aa40b6806704ba0204452813b0a3a0254014836b066224fa308c0010a8e22ca187c2b90002184418783f701fa0f8444f861f899e13641a0430f8002187c308830f00020ae411b861e8c23190426781f10dae092455d849a89331a2424c876b00021cd42b1881d0e4e0b6c16c82d10ea21e0c3de8407031a10c410e815302ae051406786c489331a243b58689102615944058563103a1db40008735050e14cc136854f1032237c25d861110de0fac3f284df10020e8c18e84810d4e1a9435086130cb21b0c51383491462075c19984988c23153c40c84bb050e237c40980010e6a159440580fd0ac62074299850310020f84199833d0fca0e8c30846898d92151c34486d90d291c261a089128db310041b2806511620b742b2818d027a203407e81350892031c36346d78aca1cba364c89d0a8e1a2434a85630aca02ec24986a385ba2032249c3f701fa2ba42c0849307c11a5600088b28d1300042a382bb116519f64a28647807e0fa2320c5630aca202230fc5630e65184618e89a70691183e21a81168897127c22584968c070b744e343af875e27c22e9c2db05a21d022d6c2dd0e55166616887088a6f10ac21a87c08a0f10ac21a874289cb14243a140158026002c00a8016842718140f3416f85a21d62081c25b0b51001e19e88a109360f6c0b781030426001c1bf44c990360f5c401439389e220f2134c39304d10a761c9829c827b0e4c09e400f8726003a0b4c39302d108761c9821c820f0e4c08340938726024a034c39300d1002e1c9800a80270e4c00940158726005222dc393111910ce1c988b6885b0e4c44544278726251a203c39311c106261c9818887db0e4c45643e987262362040c3930101061e1c9818687cf14d4298841b0dc10dbe0b583de86cb15bc1b1c2d10f7902ae16e876f1006286c3f3406585b60b743a940018ace157403287ad015600fc2b2880b0ac62074000876d03e2246c1c981f105b20b6c16887830ea21ef40f588d913061b1210dc0bf121902ae032855d01561daa10ac4390b4502ae1c983630aba0194000876d0ace1eb42b1881d0aca202c1ac87e502120a1c29a85330a6e15442a78801103202fc24e831d0cee19cc3138831051a0b4416c82db03461ef43c1875103d610c405584a1042a11f4278883d04822364037800d0d8902ae1c988cf03e2212c02088e111b2061c139815302ae086c055802301b10d8e2ae806500021db42b387ad0ac620742b2880b06b21f940848535102605fc3bd881905ba20842a88801080e02fc24e86770ce21724349890d01ba0f7c21c8a4e86b307c4192c4d110f901962b382630ac6066c1c9806502120a1c19282b9099e07c42a4884b092e00fc154816d06aa25da192c54700022b1a187c1f10572133c10440658ace0194131c54703a70b743d740658ac601940cdc54701770b7440f406587260a1c0848565000201942a581d30176151c2a48263057229a454684cf03e202b401f82a9055a296c12e83d9053a061c0a481a3012a118c209819b05470b74401419b8a6e02fc0cd8535156d026e16e87e6812b025404d821e84c714d429987630eba1dbc3b485070db2127418e888e83a7152c2a3854903a6092615c823683a7000429a85310ec61d9c3b780bf083624dc36c867c80cb0e4c3b282b914d2133c0f885490d46010419f88650fa60aa40b6800704ba02040a4806503a609cc10f4209948e0ab20cdc841051902ee26683ef0176066c2c082a31141066e266854b0a92096a05cc549101d000616e80010aca158c2ae85330a6e02e4410880d103e0814136824903360a3410486230fce1714418833d0a92133440d84bb127a29fc240419b817e066a124c821044f06bc10c40b98a8e02e2104c537051a183c51240b98aba02e42a8880081730e4c10485670aba1eb408481fd050e0b0c2b2880b0ac62074000881301720b6c16882d90a9e1d443de87831032233c03483d7007e061c3f288d9141a0cf41d8806d0d8a055c02d802b06b108262ae85651016000440983e707da20043f283d7040f153c40c4205904220541f7880c817315942b1855d0172)) (q (ReplayFast.packedGroup 6 0xb4e04d82b7112e22fc169490593460cd437a868110f508be15b822e920320ac34545998366201a169c2b70b320b4c002805d120a09c40e381ed042d22fe15b8689117e240417d803f0101009e01388b78aea204a258c0cf09611ea634487a88bbf0b443db44b1818e005a013c02701360adc25880f7023a15d42ef483b852206f40e486b68963009c25881d11075177e38f82908963009c04d80b30962019c4b782b70bbe154c3a782e3103d21263a4855305c620322efc0d1045d12c6013884901360adc05983eb07ea0aac1a085df116e0b9c25887ff0aee1f6a258c4b10e9e05e420e886d0b06216e2a9881e8963243c37a86970ae212c442d490f8aa625242bb87e68bbf03442ef490580ba033c34481310f5306140404027804e15d440083eb119602cc40e887110561f92399caa30f391a26030818b0261009e013836d91c6092e3b5879e846302ec3ce422f8e6604c2013c3bb01360adc059836d00ce1a2406e803d01ee03ec08e81210aea2074437843d09be16943a881d5108a1a3c37889a30f7a1ea404081ed05f20b24117824b04621b1410b8507004d1ea621e87250fa21fc404188ed138a27742c2858714c51a2604d836d00ce0eec2ba886f087a137c3a882b7055a1ea40f4868891e3144c2d1436d8166026c1b683bb080a03f41a082b705560b9c478879f0ea222dc47b47cf8b3e28bc28b87ce8b2b14e42ca848c91ef10740bc886d0a761b5a478c09b01660db447885770f1e0b6c3a248f18f3a0b6c3a7436d8776101407e8341056e23c406380cf007e0aac15681e906da16641f282fb072923c61dd84050682177a477c5751039177e07e82b7007e0aac15687a904b204c40308a9d0101026e04d854d0bbd170e19a8179083a170c43d45df8136177c47188e190420b8c0e887509187155c40c45df8aa6026e471809b0f32230c22b415f88e2145c2ef815e9187151c409409b91c602cc04d879f0f3a0fdc2018aa28a3f106c461409b91c602cc28f809a8d470ab44cd82aa81371dac20180bb01360fdc41586a28a3f238c059851f0eda0fdc2018acc8a3f238c059851f11b20b6c46ec75107f61d1a46cc2db0ea21d3c1fb84030e921f0641587c09197202c1fd87f89193094c555451f91c6147a2d5c5b1088217522c9c82b0fb513be277881c8a3f02cc28f85471039147e059854709df0b443de82d90f0616ac467826d0a9e147c40c823509e2164c27785069187252445ec30308b122de21c83e4913b0b643be419f833e2272456c79705b61d22277c22d09dd112601d8448915700340a289630101067e157819f0591227615782c904a607e2447c25d08951e262a982e310290b7e16b87b685ab0adc0f882df05aa1dc43c48951055a00fc14e80f713061aea446c0cf0d75222e15b81f1055a03dc54584b70f3521f620a865c90f710f4521438d871a23c2435c509022d215e171873c84c316ec4d58261060d213e2a7874c816715d40594233863a1a7c41681af0465213645887a105c21dc2169c8bd0f120b4c3b845998b321aea119c48104662134236846f132508ce18e869f105a25ac48341a182ee11620b7ca231391039e0b78754816702cc0d081f101ce08cc07e80f7024a1c7c45284d110931564202484788b21a3c0ea86eb0b4a037415582e715ae23020d0c0b30a9a068441dc7510aa61fde17188208a43032406986c4834302cc2a681a10ed907462a9882101a20acc17082d705221e0c3de81cd03a106860d083098ab220020d0c26d0aa620842c182b30f5203444098557083620643fb8adf0976217c437858f0a2a10f41d985210dce295c17082d70ce22114350869707520a443c187bd0786169413b89ef039a07040d080a114160c223fbc81909760eec068881305661f9420283a3063a03f409880430aa62b7c538441f9006160c20f4365887a266442385a4816702cc073879f0a060d923f9c90b0fa719c4349891e86cb0adc0f888f701ce200440980e710160ecc21e82b703e22124286844a81cf07c455d84cf093502ce05980e705760fec1b287d30f321e5c3ca873d087a05e420e84590d1e075437585a501ba0aac1738ad70e411f4e1b287d30fdf0b6c3a547d385ba1f4a3e5c80d0f96200a3e9c3fb0fa60b6c3a347d38a8e20343e5c5d10ea51f063ee85d10e89191e403874d0ba310f4266436586ca1e642a3845785ba20521b2c3fb08060aec1b287970f1e1e5421e872108360d1c56b82e706060aac22c80dd15290d1e1d986ef0dea20b4340834686cb0d9416e85d105b20b7421e854705761ea41fd84030fce200c3c2813d0c220684363806f02ae104c3238057026203742d281d507461a3c22b47a982421cba308c0c7019e1b1a2e8c5471019164606380cf0d6d039e3cf80e70201137e3cf8801099b0ecc36b40e7899a04ac08e80e6899b1e7c16e88210aa21e7c0598363080a0d1440588010766204c3b682dd104210f439387250fa21fc42448109084e006416c86110f06141c136854f07d225c440c808305ce12ec4e9860d108a24f42e883cc884f0744134c2d90f050746393813d07d21b140c5806d028a053a0d0c0f711a502ce07e83f70f3e02cc095810101cf031c067845f0d8902ce1fb879f0ed60fdc3cf83f507d6040440087e50a9e206418e876d11be1e7c07e80e703a20d8c3f2876d0a9e) (q (ReplayFast.packedGroup 6 0xf435a866105ba093417e403d856e01640f4803d05b2023a10bc1ed110e29541748217037f10f44d183650dea1ffc34081be842f20242cc803d04e225d435b41bf8b4a06fa0fcc0fb056e20242c881e9007a166208bc2b702520d0c09b8897019e164435a83131272016206ac71d056e058c09d818b05a2020444387b681970adc07e8091112e032c06a80168203128411040af815e238c40940af86da002415b8027020200fc0fc81170aa222b4471843d015d05360f884cb1516229208bc0270012040415b803f03f207c4225816d0552097404082fd00c2062c09d82570a3a045c276814d059d07e60f882b701fa244c48d82a7112e0dac18a41018012009c471879f02021544400854f1032207415b81b31456202a0d9c2b70122031c0d941cb902e135c1ad830f06561ad20dfc3d3066a1f6a0ddc067056e135c187835d06b60cac44980f70272026421641b3856e03f40488913112e033c18a412981ee031c09b40b38fca200448287bc811f0b343c04009811e153400480b31579010633184908013023c2a6808f0a9602cc56480b300120046151879480130044013808f0576002405989330a9201043cd878f0f421e5c18e841b087a0ecc1a383c110c2093a020c2bb0a922b8c16e872b0fea1f5439482d1101a1f9c3e58a55087a0ecc25f82330cf60b641e7878501ba01a43ac88c70c2202040c581348023023c15d8009016616a4249400981662b24013808f0576227c013808f0166002415d801109a604a4020879d0f3628ac3cb41298ffe1ff4401826d150101065718ad1145602ea008c08f0a921372004c2bb01fa0244489804106822ba415583df04b205c422481f9010204e40088009144102ce2a3808f804e02cc0478553102a04a415980d105c21df414881cd0382005c07b872f0269067e15980fd01220f8422f80c901a7034c18a40b38166009c471881d011e15640cdc141101610f4159880103a21d440bc841d108d050615980fd0122117c290408f91c61e7c3b588e30f3e02cc40e81070ea2023c06780c70d8a0b643c1821d06c5041e16d879e811f238c3cf836311c61e7c013808f084e1c9c24c82d90a0e1e0c4b8822d0a0a01bc1678107104902e604183e8811f235c07e80b907c21d640208081031604cc047836f029d04a6171874a824b04043cf40ef85c61d42059c0b301b6238c470879e81b715d43b540b38166154c3cf855301b502ce24488e30165024607e8137026a024421640b38eda0b6c05940db89661d5205cc70907c2067c02082fb05f2020422486c8816713bc3a840af89be1d4204dc5750f3d014621d89e8807b06ec10b827104e60202013c0270a9a026c15b8027007a02cc40880af112e0fdc40283fb0ff60ecc20187df066a1f243f5829302121e6402880b1025212c403584ad0a260ee408e880f017203bc06d40b994be00a401581d70442121c248825f09e21aa2028c02707f600f43fd809b0166204405783f7100a100c3ef80510e96030408e80b881df027c15682ab03ae0b9c24886ab0d621ab42ce882d0d021bc422289db12b2167c07785850b7d04761d9831d14d624aa035c3b309aa01ac40786ab063a1702057c3f7100a100c3ef833507f61fec38d87c9056e037407b812512b219fc42286190c361bc403580af04be12b4289848b0a5a14e423883a7073a28bc4b689c4815f22e410f8221002e075c0e5831f101d01ae26a892b101d014601e871d01360adc3448051055a07b4057405181360adc44b803d002e0174117403d804e1534013809b056e02cc01e811d112e0fec1fb80510f3a1ffc40483b3087a1b5c3a780cf018e1ad2028c3fb08060fdc02880590d66170a02cc0cf018e2402028c3fb07ee15bc3cb859105a500f60a0802707f60fdc04d80b3007a17441fd840307ee170c359812501f603dc20183f70ade0adc46587dd0e9205e420e80510366198435b80590442097c25683a30a26267448f405187ee1d240bc83fb09aa1fcc323403d804e02cc01e819b0f3900f60a0802707f6100c04d80510b2610f409080fb01ee00f406e84030ade0adc1d985a50cf60754422882d0d1e1bc44d187bd110e020404181bf0cc223b4415870f0fb21a2c4d5801900d619240ab84131456277419383c0849f10f428f41bf81ba10f42d288450de22a62028c12501f603dc01e840307ee0adc2be81b30cc2014435b4059838e093a028c0190fba1c5c3f482b703fa0424154843303ae020c02c806b049e0884017825f037e0c5c4d584ad0746144c2e7852d00a223a2127c1cb0b3106fe12f84ad0746144c29686bf106e1bac2468539121106ce01e82a5043e093c04082730b3206fc47986b68283009c1fd83f701360adc05981b305560b9c0a086cf0f3a1ffc40488bf0e9d1b3e1fb840307f6050436785c38f2e1e3c3ca873d087a170a46cca2b0b251fce20183f70ade232c3ee87490f8310743f946cf87f6100c1fb88ad0d671f042c942d385b623643a34141856e0ab40f6800d0d1202be0408141015d06ce04d82b7004e225c1fd83f701660b4c22d805d036617463ce87ff101217443a7445b8d761adc36785d10d6506ce04d82b702620b4c013889707f60fdc01f82ab05ce116c0d986bb0d6e1b3c35988bf887a23da0d9c1b30afa08820d9c3fb08060fdc0e581c70366191e3cd86470ff9) (ReplayFast.packedGroup 6 0x67e00480c0832715643cc4011802215641fd81930337238c3cf419387f6059647185028077074c3c34011802200ec2a3814b902a0b7409cc54d0f3100ee45b80118076100c1fb800900221d5c3b187650eba0bb405788a6802300ec004840307ee049c2a3854d15a2004417681390f1e02bc3d04139876610f4176827905ba04e43ea87f50fce152457184bf046618ac33d860b0dde1b4c17588c504da0c6449e81db009a28ea09cc0350ec20a6a093c54701931ebc16e80598a9a1e1a01dc07b00760024064403b8076002402c80d111c61eb4148812710de10f42a9882115ae0b5c17086f70dea1ef43c186330d02073404780dd0ad9049e0688291080a154c41082d705c21ef43c181cd027a1b14075c0f911a5016602c812701d604be471880081d70d14244800911c61f44392886f0f3e1eb421e82dd1042153c40c88df01d618ac31786310c5a1d84413869f0b8a1a0434b86f101da21ec2d183330a1a1254250812b887a168c27d8a0908b206041c640eb887a0d1424486d50da603ac0eb81d906a614342d186f70dea189c340893110f6030c1cb8338824f034c202805911c61e7c3b5811b8fca00243d6879f0e4a1f443f883cb0912153c40c84bf063a08cc31d862b0caa1a4437786d50da603740eb81db0236049c199849f07ca143410a4127869a0d241018455060d046e1d28a0b0e2a0d341a4820307360c1c51d84530b41045e2c18a030f8503160b282fe80b30024062834500b2035606a88e30f3e20744b2862d0de223b206ac5750f59034e2ba8800818b002401e854f06d900f62ba88df103a00f43f2403b8afe00ec0048127025e04b409582c10aa62054170877d05be234c09e80d5002d00ee2bf803a815f10f420d834715ad00ee03d8009019202bc1e58405007600241608127025e04b409588e310e2002447187ad0e4a1f443f8834509120a1c0a581090aae206406980d5011e1ef413f83b3087a268c2c486f70dde1bd4236882d0d0221ec19c8633018a192c20c887c81ab07342a9804881a71e0c17088c0818b0ecc06283230781031614b829903b203ac2d885b70c96178419c80c51451032e14b829901d615aa064c2ed0183238c3d640b380de10d2057c0090582049c097812d0256238c43787e50aae206440081ab0f06154c147882100920b5c3de808f91a604f4362406b86461202024c06f02ae053c017840d070100ee4778009007601ec160804907961014004806b05da1eac4c687ac80d710f42ba887110321eb41d9806b0c1219b434786dd0aa620842c1841b0b1e11641e0830508f619e203dc8e30ed901ae41a86eb139900ee01d88e3103900ee01d805980b2238c437405991c61f92024c0090aae0b0201ec4b50af21fc43e88725100220643d6831d08d6120434e86a7106a20dc375861311ea10fc10682810506239428d8049009a16aa01dc03b11fa1db201dc0090a26098c35f8835106e239c4b787ac804f0cac0e785b8801300f42a6803d00120adc0138059007601842ac806b033e07c4219816d111e0202035c00900b2018401e82b7004e01ac06480f7022d01ae013800900b2019c1a08913007a155c035881310221294407406b80ce018402e803b056e01ac471881d01661b140f4829c80d7017415b86b7112e046c41d4059807a002415b802700d6156402c807b09a2212c45281bd03920c5203dc2b700d605340cf807b102620144a0880e80f7067c19f884b094215642b8819a80b301640138009056e00f4035803f00f60d0c0dd808f10261ec4408408f86860adc035808f015e20744a081ca815f025c057896f100102be15b8a2a812f25bc40c408f90162024252880680f70adc07e80911226225c069405980b2204c40885770fbd01660138009056e0d04489803d0aae0a8402c843d11b21ffc3f183b3063a0e8c516841b10b501ae06480f7026d016642482b701a204a441d403d804e00240578249056e1524149803d0f921c6c3cc880f10220164402806b0086019c3ef807b0a961fea03dc335094e04241d9831d0ad20d340d481b50ca619540ea882d12b20f341e28161014223aa035c027001202bc124803d0f32152c15b87fb00d6023c3ef406b8492016440282b71022227c03580b101aa03043a540599226032c03d8067068100f60578009004e00f43ce854b012e010c02e806100ce0d0448980590b85025e01e8009056e02bc013807b011e1cca01ec0af0a96009c0578009012e019c1a0891300c2017401e82b7007e1524323819301ba03dc07d845b0102198444382e714aa04e435983650ffd064e03082b7055a0aac0f6808105f6174a04bc0af0a9600f400482b7015e009c2a4807b0686025c45784d91272064c015837e812f002405780270a9200f403d8647012e04e63a487f90fba05e43e04097887a1acc3ff84cd0e9d01ee15b854901fa244c09c861f068210b41ef807b012e02641ca8221127e0da40168330807b02bc004803d0086017403080670a960166013800903660adc057803f0a92016406e80fb0102221c52a82e9113e0a8425081bf10121fe43ee831d0746265c3eb834e80b30adc44b8059022f10b409a4059818e164402c86b4807b02bc2a5802700120adc057803d011f136444f403d804e002405782b7007e06cc08b80fb01ba04a42a482170102062c09d80cf03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f920ddc12301e207844c2418583be26440dd819282f30604183808d08b904be0618a188203040447180d68203040409741238b7a16dc2d885e701e201dc0398a0b05ea16144c8410182460a1c00880090202101447181070ea204b61b1812180ce162c03480130d8a071c03781910a0e05e40a380cf0d2a00ba080c04d05da048c143801100120fd44718121020e1d442a7812d030a040418d412d850e0bb408387510daa040631686f10c561a7c4168819036a06a43f2831d03461c9c39287d10fe2162c168828b0f7a26f448383c500d2004c20984190a760edc36281790b3e16cc02e80cf0ece050c32f80b30102103c0968271020104861fa88e30fca1c9c026812304f2162c00880090ef6206409080dd030a0c6c3158827105a0a34168890b01621ef43a8806900261b1402e81c700de02cc0f4802e830b03740eb87270b160b6c16887510f7a01a400986c500ba071c067818482431c9c17682790b160b6c36a87510c56209c14682d101621ef403480130d8a01740e3806f016600bc09081e9825a1ea419682711249077e1c8838f0b450616059812d11b61ea2091c2d90245059e30d852c8297027c362412391c61e0a026c009009a0024383858b00220b6c16c873f0ee60b443d1806900261af40e380cf00de064429b8157128a06140408271155d01362a9878680230044091804d029500f6176803c809b151c091403d809a00f2091c0111026059c091881505ba155c3cc41cf8aa61e620b3c0111026153c091c1670ae50046008854b0022048c0e785590f3d073e2ac81ce83b71e1416b8774839f155411585728397238c3b54123850e00440918ac90aaa0b744108ab11035048e2a8801081ab18ac06a86d4803b1d8436a4011803a004409181c98ede06f616e88a883671f0c51d859e833f1c4c326419393820c1a0b4c0b70f8d053e37b86330da904ae43684590a762912093c2db05c61c82050c26d0a2626bc183404d824e013429e88f4806b153439e401d8022048c00e880305ba265200ec1230142004401a801c818b15343cb4035806a110421d838f04da1c842c1841b0a921534380878b0f3612ec27b885f0b1e1454372861b130d013628984af1212049c429843e806b10f416e880d05ba10f4220838f001209b406285a90faa1ca440f8549103607dc02687e6803b048c050801105da00242d4801d0a9a1e842c1841b12921bbc41c85490b1e13dc3cd401d806a152457181af05ba1f5439487f5003a203201ac03d0796152405d81f704da0bb43f080350fc209b4176812b0c7218ec31f86eb0c3625244f287d5103608cc3f3412b84da0bb416e83070faa1fd440d87e702ee0132093c62d0de218bc30c81df095e165448441258a120e22062c26d05da259428984af0c5a1c4201ec2ed0a2629e42d14013818e051438582cf045a08a4062814f02a201c42158012803b0ecc13c82ed04da12ec01e89d30c1a18843168845144e24f449882eb03b6076400e855f12f5048e2a38010819705145528012806b00d4019803714e902860508010809b12ec119831d07461954360834f0a5a0d2402685150a261c52050c009024d00f6347869b0d221bac321869f0b42168c18385870a2a06044df81770ba9007e1998a38802300440d9897300220b8c4108553020d004600888e30ea1004603d8011007a067c06580d305da155c47187f10fa2202c4108819087a0ecc2c1841b15ae21b437b86ef0dea05dc0c083050c66184c41688390d0224dc1e0858f0ada028400f847b08ee15ac105411b8aea1db2008c03d01a2067c176801111c6200406588210b06106c2ab8123129210e44af82d705c21ef43c1813d07be1b140e6811b0521048e41086ef023f20e456f858e805b0dfc016835a80d706c4035411b8246047c02440638dd620d403140d581ba0f7a065c5530079018e19e83e301ba064a01ec07b007a067c00482c105da00442ba87f10fa21c94400880b0f3e0b7441080630912153c40c88df01aa0d1408d86090c3a18e4347869d126202c406180cb0c6218b43b086810de203b443d84bb0255032e13c82ed0c9a03740768135019605cc1358306823710f441a81d50dd61b4c43d81250b450356405843d0e4a1f443f8833f0fca12fc119862b0dde1b4c4e585a280c7202c17680d4807b0db401e807a80bf09a43cf403d833e002416080110a9e15d439388010f3e206446f82d90f0600f41a2811b103a0cf416887bd01d605a436280cf00be0f6c031813b02d60fb208dc2ed03be12a44b2846b0c5618bc316869f0c321bc44d48481091e123447884e306420c3201ec80105da002408d803c8327021414c81d70a7a25a42cf4179819e1e4a092c1d711f1009e02f802681d7031c0754011802204940bc874b05b6064a0bcc12507f601ec004812507f60fac1fc8011077606f40e481cb039e05e4176843d04da218c52741cf92e6202a0e5c9730fc907263d684c70f4d06f646e8739098e1d12092c12500221d2c16d87890f31049600881250e7206ce16d82e310ed04960088009024a15bc1fb84030a8e06fc0d982ed037a107c3fc41bd82f20b8c406843d037a21620dfc73f11ba1d4c3a4874505da02ba0dec69b0c8621520ddc17709090496008812511c603bc41041b385c61eba092c011024906ae01a8037010904962a985750249) (ReplayFast.packedGroup 6 0x2439a817f05a21ef43d683e90106153c40c80bf0e4a1f4408c8017009a0a342a1801d064623fa026c76d1026002439a890d083a1d4439387830f5a0fa4041858b00d205fc39287d10fe2187431086eb0c7a0c1c02684390882048405781c7029501360bf86210c7a0c1c31286970c3a1bac20a84190b42168c2c2824500ee045200ec54304f609f424e85b10b9a015200bc57510262004008841d0ea21c9c16c878300121cd416887bd07d2020c2a78819082a106405f87250fa21fc400e80450c7218ec3758827051a2a1429e827b0dda23942d8859f0cbe110428c85d4802315d400487351002204c0bf82d10f7a1c9c39287d1050e0b6c16c87510f06153c40c80170346237c3b680eb0cda19dc33888350dd6190c349801108b210e409083e90f5a0bb4026831a824301b41398191107a141c28484110e8503ae0da81a90346002439a881302fe0b443de80bf0e4a1f443f889bd156a2adc4ae83c9120e16cc2d8853b0a7e202c18b832108f61f942e6865f09c2141c07587ad05da18a443680dd087210441f283df0e860d44038812481d71f943b6872707d20d640418273103a015438685170232088c2f984e8802f15d42a7881900121cd44098801017e05fc39287d10fe2005c33686770ce21bac32186270b921a4c0088895051a243408c80f908ba116429e827d011210f407985e51356028e051859e802f02fc0bf87250fa21fc455b895d0792241c444853b10160c8c19087e50c3a189431086eb0be61a5c31e890d023203e422e845901ba022421c88d5103a28bc3e7883f05da005a064c5a3018b14ec2c282668167046451b83068037006c0cb8890815f02bc462859f01e609144c240af8832161451d8991048a17a44ea85a2811b127447f805508ea173436685850cb9013607c808c803b002414381fd05860b4416c85750e6a1fc43e8872510021c9c3c187bd0a9e05fc05f881911be0fa4041801d0bd617b43758827105a0a342a188ff06461bb413089ab0882239200ec21b01ba0aac173878c802f02fc0bf80f908b2098421e85e5002e19dc55a888901e618942f9821a802f189c2e48a8501e6086a008c587087622f42d04009803a0024008881505c61d2c16e8799057a0344076866e8013154400440158a2620dc3758a4c801300740e7801d0bbe007402687ef003a0024008889d00ce004c09e84b1002e071c0378191005e0ca400a814708560552026c009003a004416d82d905a21d2c3be87b7002604f4258801700ba071c2a7806f005e0cb41c1860e803b00742ac801d0a96026c0b2801d803a0134008880305c61d1c16e82e10f2a034c3bc401d8166007439082e300220134059801d0e42106c2c180090242032417682bf01d6031421e83b3015e2b5c43686ef02e61534416878f126e019c53240eb802202cc0268127003a0024008804d0166048401a812b0e42294c15f85490e421534075813d0f1e1e6c35d805d019e071c0248173046e21a43ce412b8a9a213200ec2db05ba0134059800900220484064828705da0afc3a9812b05a2203452a801d01ba213439580690c2204dc09a805d0f521b1c096c229028a0b3a095c04d016600240088121024e0afc2a487531162180c39580eb00d21844363805d00de071c0248163005e062c040832d04e20e0c47d40c980120322093c5a9115d048e350867109060f02090c12708060fdc2b781bf01920bb409082dd018a02bc2a6878e82430bb420183f7057e1cac40687e70e420b4400e88b114aa037403486110246048409887a904e220ac11084cf01750486308805d0241048e03481c70243234c36340b3809a004405988e30fed02ce0e580b311c60406439875101861e7a076c1c50521034e15e80c3838a0e12059c8e3104202c61708782813f238c410404d8a8e034c2a9804d033501de03b84410309023618381bb08b9013602682ed0202004400488e3020e1d44046880b087a0ecc00e80ed01ba0b643c1854f1032027c336868f01660f0c1e0845901620c740b987e500ce04ca04fc0110a9e20641d9843d0e4a1f4402682ed001220d4375831b0b42168c4cc85850b0e091c3de85b50242027c3f28413063a28b2046c8e3009a041c3a881010022002416c87830a9e0234059c41306c6027e2a7858b024201a400986c500ba071c067806f005e21ac196409d81860c8c45a812e811b20643c183cb020e1d4413c809f013a18e4329866d0d1e05a407c808d025a02ca046c2ed0c9a023418d40f988820682059c62d0de220643c182ed020e1d4439287d10b161f9418e8907078202c429d83b50b42167c21c83df01f2028c0b980b30d8a01a41b140b380ba071c05940a3860e1174122838a813b09e440c809f0f060f2c17681070ea220d4375864d0636027434d86910d26190c416865702d20234220817705e604ac3de831d02421f92046c7250fa21fc408480f10bc6179c2f285b10c9e07840f185bb05a20cec0c084e70f7a0c1c090808d0fca0c741a5409d906a0c6c32686eb04f2206404f8109013a048a04fc0c3064604bc42083c8813b20d43268a0b06361bac3c182ed020e1d4439287d10b16027c05b80a302d2102c33b82d10c4e1ef444a812100d2068c362805d019e02cc0b9845d013a06ee121838a8247282c06e83cb0e4a1f443f881230376078c1d2881d1142)) (q (ReplayFast.packedGroup 6 0x6c417682ef05e20c042c185bd0b6e000c2d986510bce18144d580f302fa0e941d080870bd60cdc50381e7040228d200bc3bb0016007404d80090776002c00e872d02fe1e2c38080c10a92005c3cd40c18776002c00e82ed0f0e0b9c154804500121cb4060875503e21e740eb841b0a922a443cd40c185da1e1c17382ab01ba0aa40eb82f105de1e443c587010b060c0423080878836069c03d8a730baa05f402585ed0be220e42e2858f08f2083a03dc41b01b5007607c817f0a9a007403d85750fa2155c40c80178836160c00b8a030dbe021a03dc0ef0a9a047c17680c1056201ea08fc0f90a9a155c18088e30242206207cc0090a9a238c39a40ef808a068c2a682e305c20b5c14885750f7a03ae3c1809f0ea1036e48685ed105a24d423d83c8808b0eec022801b8016006c2a687a10836002406d82e705da1e1c07582b90a920aa43cd81d703e22a443ce40eb8f421cb43aa8ad90242118206dc7a10836160c004872d02fe21b421d84410147028c3d085830f221e2c380869b0d22190c41c82750d0e163a051c7a10e5a106c0bf878b0e02021c00b8460813f04f406640458012002c00d809b01d6011404f82ed05ce01542ba87830f5a071415882910cc20334077404581b605fc00e80550b06106c47185571032011408f8690808b1f4420d858308ba011400bc58310da10ec05184f7002e22ec2c740eb8012002c00d809b01d6036c07c809f85c2027a07cc07b01f20b8c02a40f981f215d42ab881906020482022c4ff008a252a090c41b0b0613dc25d858f10be1b9c2cd869714ed03e600e82ef05e20ba417687f50e561e143a987af0f7e0b9431a80b90bb103ae004801b01b6046c0bf801d12e609b43e888211086160c20d86390c7621b405186eb107210ec501801681b715d439a40bb90660c1a057c54304cd028e13783a912420c1a026ca170e45006e2a9801a808b0dd41bc8122803b15d4392401b8a8e002c0cd40178b3e02bc2d0400b8016028c15140118c7218ec375882711ca0a32005c0a30c06028c22b801105da028c00582e705e20bbc00b82dd0f5e16b414380090602006c2a482b901f2206c15582a9017603740eb851304362a3c30c85f080370b741438ac9044e0b743fa87290faa05fc05f8549103612ec48c8045009617542dd86ed051a189431185c7106226f44df4017801222ca008c0a308ae0194004800b014622cc05f82dd02fe1f543fa80db01d6074c13c862900221bdc32186270b9218cc00d889480230b7413c8a15101a02fc0bf862901ca03843fa87290faa004444a8549103628640d485b10b6616f43258601002e207c02686390c7620d44168297033e07943f3801d1322241a026c60102fe290402685d4802f128c48480170b0a161c19b865f132200541cf868f08b9005e1d18513095a24242fa853b0b0a161c132826f10ce10643e989da802302fc0bf862901ca09e431286210b8e1a5c31e89bd0022106400b40eb850e002445980db159222c42d682dd017e152415c881b01f202ec28984a308d603ac37b86f30b92186448682f7091903e615c854903e2133c534823706aa0a72075c2dd10361fd439487d502fe02fc484853b01f20fa4139812103461c3441e822d09e2142c1b98a3d01d619d45204121921214f42518513051a188409082651375036e16e87290faa02fc143826d04ea18e431d863d0dd6209c41685ef0f9a089c06d41218a26128c4848a3d073e161429c85a30bfe17ec29341158a0a08b411d407588562aca026c07502fe139c08c85eb0bde0134349899102f103e609e817f010609bc1f48307001a001401f863d057217bc3e68698810f10641cf845c803729041838119052e021c00d40eb8a2628f42d1826508a214aa06dc9bd051a222429e88e50832167c057c4410f85028e2a3800a811b28ec43387c308da175a03bc26d09760c1c31d88270d3e2602005c00b01b501562ba8820802302fc4de817f156e03e429d80a2801715d400487351002204c0bf80110a9e206420a8419017e1c943e887f100160bb413c862901ca038400b8895126204bc0d485bd000616cc4c88605003a16ec02685eb0c72139c08c404d8b0a20d437582970b3e145c0f2401d8b0a0bb428c859f0dee190c3198943060d005e176861d0c4a188441a86eb0be618f414b8119060e090c27381b2801715d400487351002204c0bf82d10f7a0044209841d0ea20b643c1854f1032105420c87270e4a1f443f882870f5a235c1f4808300160b9c00b81a311be0a243b68121087205ac1ca8055003a19b433b86710dd6190c02640558bd617bc375863d009b1a4c0c9401d836a02fc0bf8119003a18e43758823011900760bf80bf023224340da81a9060e290400e86f50d2e293c41f805501be172a00ec1b510462704046868e802f15d400487351002204c0bf82d10f7a0044209841d0ea20b643c187ad00160b9c39383e9010602fc39287d10fe2005c33686770dd6190c31385c9060e0a34486827d11ca1104057400b8b1601a4385897105961b140a3886b0015005e2ba88131002004420e87510e4e0b643c180090e6a05fc16887bd0f5a0fa4041854f103202fc39287d10fe2005c2f585ed0bde1bac413863d051a0c1c29e854311ca167c47f8441048a0c8c26d40178aea204c4008011083a1d4439382d90f06) (q (ReplayFast.packedGroup 6 0x18e431d88350d3e09dc4f785b301c20a0c14c40358dba1ba441a86430c260c1c4fd817502f601342ea40218036008c02c8549006a13dc010403585260b5c52a858305c609b42448003089e15343c58701109a1cf43cd84bb136a143c28a80351406163c20b80a10eb606c400440a18f1616bc33287010e0609b405c8867075605d42978a1f060d00d625d826d0dd21b8c32186a1060e27bc0ba817b00f2084c01a40098b0609b425d89b50a2a143c027831d0eb629c40d3839d074e02842c784170cbe219c2d981750011028636e86e90dc61bac321865712920c1c1a6896d02ea1c5202cc02300360bb402c80a111360ba452a830305c20bc417782ed05ce160c171826d0912000c22784bb0a9a1e2c3818701109a1cf4049c0411406163c20b80b90079010625d86e90dc600d42e486a103ae27bc15781e701ba18043028a7300f2012c088403589761ba437186e50c2619c4350861b13f6083c4f7852f0096024c2ea8421064229cc2d883b7078d00ce019810f13c6024a011c58300461d7c1368031808212ec2a487ec804706f4001844f004600c416e82e105ae0b8c52a80a1006a06342a68771027a011405184130076014c35d84bb098a0084013878e814704f40ab815100de051435d40a189ee226a043c14500760542029c5830b1e09b44da85150dba1ba437286eb0c86184c30d83070a5e05740458183006600dc107403185ba228a011c01b00060b9c176802300621be4382840105760aac15480fb01ee07d40f986370102062402b813b019e0b8c37d402385da006c16e82e100b20b9c136858311460aec01f82ab0552152407d81d703ea020404189ab0b9e008427b80530976008c21084170079014e2a6878a807b0bbc17885d50c2a0ba41368a630f8626e423686bf0d82176c34f8a3e804713dc2c786e90dc6184c33886a113d6083c5088052804315343cd401b8006113c00d80210ede1ca43ea87f50e56207c136803d095e144c3d782b5057628743d0873714aa02fc42682db00ca008c04383e90106028429c853b014a07740518175060e17d431f837914d9029624686ab105a276a051c26d095e028429d853d06c202fc28985d50bba16ec2fb868d027e028c14681ad034a2924052837d06ee0dec29489f50d82111c4168882814b02fc28980a5088e168c377882d156d02964ae80e3014e19da051c61d0c4a1bac2e380c88143144c4848a6f0de60de40b3408785b202fc289826d010e14e42c2858707d216bc32e80830d72028c0ee85d502ea02840b080ba814712bc052848d0a021aa2043c2d90a2612bc1368003089e242453786f70de6190c309861b060e14b40ba817b014606bc0d681a50512021c33385d507560774027820e810f1a0c2d88501076e057a011c02100361dbc40f803d0f5e0ad43d087290faa1fd415d8737143a2954032884d0e560eec17382ef05e225c4055803906e6008c05c8a3a80732ab44f84023868a1ca43fa803d0f5e287452a806505b602fc39580b905e20bbc28984af04da000c22789ab0baa177432486450d1a19ac1d5852d0d7e1b2c36088370dd6184c41689c5004610241da8443078e20bc23589de804710944ae8446804307242a682310036153401182bb04da160c001844f095e144c170803900820b74396878b010e24244428a6f0dee1bbc37984f509fa16343218613105a186430d83070a5a05d40bd80a3015227dc10781dd0baa219c2fe8a73076a06e401083c68153043c0ff83c30a7e1232051c4af04da2aa410881dd0125021e16e872d0b0609b428983030a92021a049c04b009e249a043c4af0f36070c27b846b0a521afc36586c1106e172434f8839151e01fe23e858f03fe0efc08c404193a221744f24039807200cc01b8041041d00ee214842f0195009601e87ae8037072400d854d004708c401e803a8037072400d854d0461006e00d80030776021c2a687a1017e15243fa87d50e5209b450e8a550a2612bc084803f089e206c264829f08d608d40d787e70f0a13c427c80650126008c05281d703ba05b415482e705f2061c04088ab01061b1c4328019079626b433485bb075605d42fa402381261a8c1fe80a90d8e00ac0118025005208fc120822900fe061c040810507620f541af857b08d1021e2a68549010d006e2a4801a813710bc0ab401b8a9a2b242a6803f0006026c39b87a1103e206c20081af04da144c1688a550146024456885690fce006c17c82a903ae02965478663144d028e14f878500ca04f4308409b8a9a08c42a6808784da2a04562407b8ea2033436c82e101d501460c4813b026a018407a8080808b031c446401d839a0704362401b87fe062409a813b01f6112200bc74d01861dfa005c17b0ba9000e00188b70776002c09c80038776002c001809b0776006a004c0b501be02ea001c0030a9a154c02a40038776002c00e809b003a0eec005841b0b060024396817f000621b421d84410b16028a001c3bb001600740cd801d0776002c1768787002e0024396804505721d5423082ed05d205fc3c8878b0e02106c2c181b1034e01442db82850006042c1d9843d08e6116434b85448007069c0d8858300a216cc4d585b70bce0bc417680030d3603cc2e4817c80a3106c05a83b7156a01ec3368671014a1b8c36684730b1d000e53b859b083605fc22e8051034e) (ReplayFast.packedGroup 6 0x3a4042891d07a100d62a6829507de126c25e87968063133c2a68703057202b40f882a902da125c12e851d05fa02041b884ed05c21dc400fc40704e608f200ac00f0a9a15bc001851300621e8405f8035002a1ebc176827900f2007c2d186d10dee1bcc40686330c321b5453e8928802b000c007854d0f4202fc01a829f0f0a1cac3fa87d508d6128c28981090036113c15c806502de233c46b83e9030e09cc01b82e7009624242d1853d0a7616142c38439002a1874336869d0d7e0a3424e81a30726028200ac4a3106e00544c5833303ae0f6c4d088ab10c9012e3fa87d50e52128c379806b0c321f9c4c584d9129900de39583e904e6233c0c38407141e25c455683af0db500d62b7844f07fa081408e87e68063006c02582b9006d003e2a6801b0006003c018872b0e6e1e8440f8401057e22c4032816f03d60634308813b00ba1b1c096805080630b742a6800f0036000c396879d08020afc171884d0e7a294c0c681eb0061003e00d8003091200d439b87a105a2100415f829f14aa1e140078064806b006c001804b14a60ae401a408d84f202fc18e84b9093a027433686770ce620d4313883105320a3423e80e10352156a039c2790036133c00180730fce023437b86331132067c406408d84f202fc001844f0b3e1684286850f131220341d9889905b618ac416826680e709e405f87f50faa1ca41a2831d097201ac2cf85a10a1a10e40468073014a18ac06a889910190296413882d1259023624a8295067e0e1c06a401f8b0e161429d827908d6128c2898489017e1fd43ea8003089e10e40458205101a02341a2801f0c3a19b434e86bf051a028416d84f908f616bc34283c6814311f42948527064209bc500401f906a005400f8298811b1f9c1a0849d07ba1134336408b84f202fc44c82db0c5620b4062407984f2128c3fa87d50e52242437b86f300d618cc30c87e70532226449483fd01ba29ec406406b863a02fc37b86ef0c4e20b434f849d1506150c496406380f2023430b82250502066414b405988fa144423781950cba18040f240218a1e1f0c32e80e50c02008414c405785ba1e1c176801b00961e7426782e30e7a1e44380878b05c213dc2c1859f12921434287851508720164501858f0826105c32e864b0016015c13785230a4a045c4b681610f2e0cec03189890f1d018e18e89a506921504414865280af0bb43ce801b00060c1c31c863f03aa186c03184b90f1e0ce402b4063899e1c0c29780730732118c0c381ef092d002e0ba800a80b310e428a850d0f0e0bb400d879d099e1c043c581fd00061b7437486e30c86195c33886a100d60c1c13785230a4a01cc023878f00b2018c2228796808f0c74488834f08fa2a0c023846f016a06da039c295092901ae37186a10ce21b743c382ed0f3a1e44380878b000605d40bd80590baa0c7425c847d150611bc539405983aa1c043c3878f071a015e1fe806304a21e5a025c4f70b06006c0018513094611ac16e878705da242437786f30d3e186430d891508fa24a4293878f062e0ccc1cc84d907fa0d5a01bc4f70b06006c24484a308d60b7401b888515960c1437b86ef0de6190c2e4869f10721864549847d0b1e262c0d183bf03ae02ca01bc2dd05da0c045408786801f003c308818d0276017404386c6806b122416e82e3109a1cb439e8401001e0634018c0450276028c02e803b0d75006e2a3801a804705cc2334021810a0a040f2401b803600843b78031004600dc2a480bf05b21e14136872b0fea1f5439480030776206c26484bb0fce0b4452a8065009a24f44fd8043009600d401c87af04f224c437f8722809b06bc25d80bf04da1824305860d0dd6209c34f8a85051a14f42a0827b0b3e01ac2d98515153e05d44fe403987620fa201bc023006200843b7801b0a920ba452a82e7017e09b400183bb1036132425d87e711620194181897100720eb401a8043123100d60ce8317136100c6010876f0fea1f54394801b00061cdc2008023050e00c416d88b100ca05bc0c680690c2200d43d7821904f209b4001844f00ae00dc27c84f3009a161c1b38059144e24f40ec80430266037436a862b104e24c40978adc80b309e4304860b106a209c3698931025e076456e404d8006113c01b84f904da0c1c0d784bb04f2013403984e7127a182430588350dd6209c34f86d30daa1684498812f077a076405b86cd0b6e281c2f3844301e1015e31c863d106a183436a8967127900de0d784bb04da0c1c01b804d0a7211fc34e88350da617e436a404d84f21f140c1815d02b6053a01bc26d060e12ec273808b0e3224f201ac0690c220634200872b057619f409d803b0d8e015c1f4403188021cac17382ed0f5e0aec15482ab03ea07cc07d80f703121b1c040805702760b6c067875280471c84010c1c90b0609b401882dd0046006c24480590042152413685830a9a1e2c380879b09ee12ec01a8033936a0c1c28a817502f600cc08b84170b1d00d625d86390c7620d434f80a1001206ac382400984da12ec31f861b0a5e18ec34f89ef04ee18f43068583136a1454019858f082e280c2878003089e00241b3865d0cbe181c333804d139e0eaa019c4bb04da000c22786e90dc61b9432186130ce21a8430d830713de14bc0ba817b0066083c01b80790c0a079c01a80a186160c4423e404d8976)))) (q (q (ReplayFast.packedGroup 6 0x1a9435083a70c8619643618307069a14a40ba85150e29002e004855d0ace002c2a687ac801700242ae85630a6a14c42a68821136e2074005876d03e20ac448d871f004a0ac40f880370292132c26888190fca1b84211807b0521002e004855d0a9a2084012854d00121574002853110420b8c3a8826d0fa21c9c39289b7000214d4299800b05c21e0c00f80eb027a206456f84bb01fe1b1400e806f119e0fa4041800d0fca016c017831708fa1a9c35086430dc61b0c183858f0a5205d420b8116801b0b8c3a887270f4a1b844098413030e055a005c0090aba000400f800504da00242ae88210ac6206456f812100a1001600280010aba002c006800f8a8e1e7a006c5530017002c002855d0ace15942b18001001e1e7c00687ac801f002c00285670ac600042a687a10f0e1e7419782bb01fa0fdc22f8091001e215a005c0050aba002a006c54d104226dc40e814107e221bc40987e507ce230a005c00111461cd2002c0050012001c4e18553001a002c1688014801b002400380050cb6270a002c003000e0024002800d11c61cd43a8818d0862154c02f8013027a1904018400d85b60032002c005001a0b4400b87bc802b1ef425b89ec801b002400385530f3e15cc005c4b71199001600180070012006c010800b004e003416c8573056e12ac25b84c1000a1dfc3bb873b0f020ffc03381290299003600180070012006c010800b004e005417d82f90aa61c0c0408061001a1284255879d11162292005c023001600242a980e7098615cc011c00b0012001c4e1400b8012001c005800c8037001c39a80090046006a01bc03f053900d600086d4801f0344022400d804200240038003003615cc01340058b16213c21880690a9e00141f48945018e003a002c00d0009009e2c587510862154c3cf82690e4e01a41f486411289006e003801a80430024003803505b6008446880d70aa612ac16a879c8043008406b4023896e009a005c02300161db201ac009000e0b6c2b980d6804f153c398401591a20adc48189230029001600286ae8047130c4ff4021898621d200bc5730ac212ac3da87b30f7500562b9856109562022005c4bb040d0026003805505ba15d4012802705c2001c3c1879f002a0b8c3a88009038a1c9c08485a700060b140758017003e0ac440c8adf006600dc00584a109462074010818703de097424b402182a2055c428806f011d002e003879f05621eb400f88190046160c2c784171406001c3d687f10e4a1f4417081fd001609bc13283050076008437b86ef0b9218cc34f8063006a0162010c81d0b06163c20b8a030f5a1fc439287d103fa25242cf81b3088a00840ac880b0c560bfc416869f03de012c19287e48077105c2c1890908d61bdc37785c90c661a7c031847d006b03941df81128017105c00387f10e4a1f442c18a6f136a143c28a865d00160c1c31c863b0c7a18fc41a869f0bde186c02c80210a5e0efc04481188047001c39287d105c2160c0fe80030dba1ba437186e5106a075437586430cae19c4350861b129224242cf8439103a14340118525008e00d2011c307004614ba01bc13d085210bc01d87430d8a08b403782cf15aa08e2019c13d0e4e2ab4164870b045208b4362818700661d0a01ac7e509a2262401b880a804f00242ba8026806701bc04d402785da0ba4003879f0f7a1eb415882e305c2005e3c180eb01d9005600482e3006a0b8400a82d702de076c0698740802b0b84001800705c6005401984a1096e130400b87030e7a1dc43cd878f031a04f41ff8067004e0114449803b0145005e15e8557002d00d600482e30e5a001c00a8033096e2202019c2e3000e15cc00ac0150e69009616b87bc802b04040584009800e002400a876e80130b74004876f000e00564aa882080130024003811a801300d400a802512aa09b42c180070006113c3e887250fe2206456f84bb00a2002401940518976160c17187510fe21c943e8872704da0b9c17482ed05de0bc43de87ad05c20c0c0498782806b001c01a876d0eaa155c43f4035804a25540038003089e1fc43cf881915be1cd425d82e105ae0b8c3c187bd0ea2027c0e8818d027a1eb417680530826253c018c15700de1b12012c00712aa007a00ac01510f2001c2578573003f155c3cf4015802a00942448ac1000e007a012c4891582001c01285731031009600381fb09ee11ac289858304da2214294807d06061afc36586c1106e172434f883900fe262a00ac015006200943b7403189122b040038031006a09b42b9876c806b221417685730f5900c640c84b30ed100562448ac1000e005400fc573104100562448ac1000e006c00a85730f3d00561598014803715cc39a4015802a2a0404b401584da25bc3b640078a92151c2a6800715c9003e06786ae800f153400d8003089e0eec0078109002a00c439487d50fea1e8440f84cf003e1ebc17680730a7214ec2c28587011a1f9c1fe8035101a040c0038580806b09e4176808b0da1007e267854d0f421cac15c80ad03e20aa40b6849704ba020428e82fd09d613b400f88b080630b7427b8583002a003c084854d0036000c1dd878b0e021e443ce84cf00621e1c17680570dee1bbc37a8633105a1a7c41c86811406163c20b8035006e1e5c025878f000e096c2c0404b863a12e4541847d016a02f450340378766) (ReplayFast.packedGroup 4 0xc006875108620014005879f00261db416c87830a9e206425d826d0e4a1f443f8804d127a26c418b8173144e075c02183d70fca0424161872707d200e40368157055a1bf44d040138012002c00980178002003a009c2ed05ce0034004800b000a042400180070f3e1d443d680bf11ae1c2c164854f002609a400acaad0e161c9c1f4813d006625c413986c509ca1192009c81905da1eb43f887d10e4e1c943cf82e70eda0b0c13688df09760aa40eb88c904a6258421b808104f609f400c808313ad003647180090a8e041c005c5530013002429885350002158c2b3855d00161e843cf87870f3a0cbc0068755099e0ae452d82b903e2246c05684cf0e06221c156803702920254545820909361e6c11b833d07b2061c3c7846308261b82006c00b02de002c00480010aba1e7c2a4800b001200043d082e30e7a004c1708771027a0cbc2b1879d0e06159c3c3855d0f3e0eec3cd84f7001a1ee43c783f3067a283435d83e900b60d74016835b076202640158048801b12ec002826d0aca158c299804f0019004e0048001001615743cf846105de0bc4004859705ce0014136800100161c043c8878b0ace1e1c3d085630a6614c427b812109760b8429483030d961b0402085c90d3e280c2c7847d082e0efc4ec803c801b0c7423e8a710d4e)) (q (ReplayFast.packedGroup 3 0x3c004400391c6002c0048017001a002c004800502120eec00180070f3e1d44008826908621c9c09e801300321b14037801504e609c404081870286054a00cc727028a1c2c1678255045a061c17f8153010e05c40388a870e85005639381c700de045411c8241045214240c380750e85004e218872707d200540c7806d04e6054c0ab8145058e0364014870c80230024001800d000e0014005879f017e113c009858b0eda09b42a7881911be006418380770c7600442798827105a02bc1464019800e1db4005879f04da002400280bf0026153c40c87250fa21fc4026893d021a00643d680350dfe24c200cc0070012) (q (ReplayFast.packedGroup 1 0x154400280010495000e0008003100100062a580090002001c2a382a2801300140018794800b000c184828714cd000e471800500060d8a002c8e30016) (ReplayFast.packedGroup 0 0x8e30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1910247 : (runProg 6 (evenMask 217) (s1910247,get4 s1910247 0) p1910247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h63 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1910247 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4137,(R u1 Z15 1),(R u1 Z15 1)⟩,Z974,Z2268,Z3500⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1250 57),(R Z2565 u58 58),Z3722⟩,⟨Z538,(R u32 (R u30 Z1608 30) 32),Z2778,Z3903⟩,⟨(R u32 Z778 32),(R u101 Z1936 101),(R Z3103 u123 123),Z4012⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,Z2346,Z3566⟩,⟨(R u1 Z389 1),Z1373,Z2647,Z3778⟩,⟨Z579,Z1729,(R u56 Z2862 56),Z3928⟩,⟨(R (R Z859 u89 89) u113 113),Z2026,(R (R u63 Z3234 63) u64 64),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1128 u94 94),(R u63 Z2392 63),Z3618⟩,⟨Z459,(R Z1442 u96 96),(R u56 Z2664 56),Z3827⟩,⟨Z626,Z1814,(R u57 Z2927 57),Z3964⟩,⟨Z895,(R (R Z2138 u44 44) u58 58),Z3331,Z4080⟩⟩,⟨⟨Z184,(R u32 Z1187 32),Z2481,Z3666⟩,⟨Z496,(R u32 (R u30 Z1515 30) 32),Z2700,Z3875⟩,⟨(R u7 Z723 7),(R u37 Z1875 37),(R u57 Z3002 57),Z3989⟩,⟨Z928,(R (R Z2220 u105 105) u123 123),Z3417,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R u37 Z2278 37),Z3508⟩,⟨(R u7 Z341 7),(R u30 Z1293 30),Z2594,Z3746⟩,⟨Z546,Z1659,Z2799,Z3908⟩,⟨Z791,Z1957,(R u63 (R u57 Z3118 57) 63),Z4018⟩⟩,⟨⟨(R u65 Z69 65),Z1051,Z2359,Z3572⟩,⟨(R u65 Z415 65),(R (R Z1389 u89 89) u123 123),Z2651,Z3784⟩,⟨Z587,Z1751,(R (R u56 Z2881 56) u64 64),Z3935⟩,⟨Z873,(R u56 Z2031 56),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4040⟩⟩,⟨⟨Z157,Z1151,Z2415,Z3635⟩,⟨Z469,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2676,Z3831⟩,⟨(R Z647 u69 69),(R Z1839 u44 44),(R u122 (R u121 Z2974 121) 122),Z3972⟩,⟨Z904,(R (R Z2143 u44 44) u58 58),Z3339,Z4089⟩⟩,⟨⟨Z190,(R u56 (R u32 Z1197 32) 56),Z2486,Z3691⟩,⟨Z503,(R u63 (R u32 Z1557 32) 63),Z2722,Z3879⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R u57 Z3013 57),Z3993⟩,⟨Z945,Z2251,Z3430,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z996 u28 28),(R (R Z2325 u105 105) u125 125),Z3514⟩,⟨(R u71 Z365 71),(R (R Z1335 u89 89) u94 94),Z2619,Z3759⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1678 1) 37),(R u56 Z2810 56),Z3916⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),(R u122 Z3201 122),Z4023⟩⟩,⟨⟨Z88,Z1064,Z2371,Z3578⟩,⟨Z440,Z1422,Z2655,Z3791⟩,⟨Z593,Z1763,(R u57 Z2919 57),Z3954⟩,⟨Z880,Z2055,Z3319,Z4052⟩⟩,⟨⟨Z162,(R u71 Z1165 71),Z2437,Z3651⟩,⟨Z478,(R u32 (R u30 Z1501 30) 32),Z2683,Z3837⟩,⟨(R Z701 u94 94),Z1849,(R u122 (R u121 Z2978 121) 122),Z3977⟩,⟨Z912,(R Z2194 u44 44),Z3359,Z4097⟩⟩,⟨⟨Z293,Z1209,(R u57 Z2499 57),Z3710⟩,⟨Z515,(R u63 (R u32 Z1563 32) 63),Z2753,Z3883⟩,⟨(R u71 Z751 71),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3999⟩,⟨Z952,Z2256,Z3436,Z4126⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,Z1018,Z2340,Z3540⟩,⟨(R u71 Z369 71),(R Z1364 u28 28),(R Z2643 u113 113),Z3763⟩,⟨(R (R Z572 u28 28) u44 44),Z1723,(R u63 Z2821 63),Z3924⟩,⟨(R u1 Z823 1),Z2011,(R u63 Z3230 63),Z4027⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1123 u94 94),Z2382,Z3614⟩,⟨Z452,Z1429,(R u56 Z2659 56),Z3810⟩,⟨Z597,Z1788,(R u57 Z2923 57),Z3960⟩,⟨Z889,(R u57 Z2076 57),Z3324,Z4059⟩⟩,⟨⟨Z179,(R u71 Z1172 71),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z490,(R u32 (R u30 Z1511 30) 32),Z2693,Z3866⟩,⟨Z705,Z1866,(R u122 (R u121 Z2982 121) 122),Z3983⟩,⟨Z919,Z2214,Z3386,Z4103⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1239 57),Z2554,Z3716⟩,⟨Z523,Z1590,(R u56 Z2765 56),Z3895⟩,⟨(R u32 Z774 32),(R u37 Z1908 37),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z4008⟩,⟨Z966,Z2264,Z3469,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,Z2269,Z3501⟩,⟨Z334,(R u57 Z1251 57),(R Z2566 u58 58),Z3733⟩,⟨Z540,(R u32 (R u30 Z1609 30) 32),Z2786,Z3904⟩,⟨Z780,(R u101 Z1937 101),(R u63 (R u57 Z3106 57) 63),Z4014⟩⟩,⟨⟨(R u65 Z63 65),Z1023,Z2348,Z3568⟩,⟨(R u1 Z398 1),Z1375,(R u56 Z2648 56),Z3780⟩,⟨Z580,Z1732,(R u56 Z2866 56),Z3930⟩,⟨Z864,(R u56 Z2028 56),(R (R u63 Z3235 63) u64 64),Z4034⟩⟩,⟨⟨Z141,(R u7 Z1135 7),(R u63 Z2394 63),Z3619⟩,⟨Z460,(R Z1446 u96 96),(R u56 Z2665 56),Z3828⟩,⟨Z628,Z1817,(R u57 Z2928 57),Z3967⟩,⟨Z897,(R (R Z2140 u44 44) u58 58),Z3333,Z4083⟩⟩,⟨⟨Z185,(R u56 Z1189 56),Z2483,Z3670⟩,⟨Z497,(R u32 (R u30 Z1516 30) 32),(R u37 Z2703 37),Z3876⟩,⟨(R u71 Z736 71),(R u37 Z1882 37),(R u63 (R u57 Z3010 57) 63),Z3990⟩,⟨Z932,(R Z2221 u123 123),Z3424,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z992 u28 28),Z2299,Z3509⟩,⟨(R u7 Z343 7),(R u30 Z1305 30),Z2615,Z3756⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R Z2800 u120 120),Z3912⟩,⟨Z795,(R u37 (R u7 Z1962 7) 37),Z3158,Z4020⟩⟩,⟨⟨(R u65 Z70 65),Z1054,Z2365,Z3574⟩,⟨(R u65 Z418 65),(R (R Z1390 u89 89) u123 123),(R u56 Z2652 56),Z3786⟩,⟨Z588,Z1754,(R (R u56 Z2883 56) u64 64),Z3936⟩,⟨Z877,Z2033,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4044⟩⟩,⟨⟨Z158,(R u71 Z1158 71),(R Z2432 u127 127),Z3644⟩,⟨Z470,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2677,Z3832⟩,⟨Z652,(R Z1840 u44 44),(R u122 (R u121 Z2975 121) 122),Z3973⟩,⟨Z906,Z2170,Z3351,Z4090⟩⟩,⟨⟨Z284,(R u32 Z1199 32),(R u57 Z2490 57),Z3696⟩,⟨Z509,(R u32 Z1559 32),(R u101 Z2729 101),Z3880⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R u57 Z3014 57),Z3994⟩,⟨Z947,Z2253,Z3432,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4150,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z2329,Z3515⟩,⟨(R u71 Z366 71),Z1341,Z2630,Z3760⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R u63 (R u56 Z2811 56) 63),Z3919⟩,⟨(R Z808 u96 96),(R u101 (R u71 Z1997 71) 101),(R (R Z3208 u94 94) u125 125),Z4024⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1067,Z2374,Z3579⟩,⟨Z443,Z1423,Z2656,Z3801⟩,⟨Z594,Z1765,(R u57 Z2920 57),Z3955⟩,⟨Z882,(R u57 Z2067 57),Z3321,Z4053⟩⟩,⟨⟨Z163,(R u71 Z1167 71),Z2444,Z3652⟩,⟨Z480,(R u32 (R u30 Z1502 30) 32),Z2687,Z3840⟩,⟨(R Z702 u94 94),Z1852,(R u122 (R u121 Z2979 121) 122),Z3978⟩,⟨Z915,(R Z2195 u44 44),Z3382,Z4098⟩⟩,⟨⟨(R u7 Z304 7),Z1220,Z2548,Z3712⟩,⟨Z519,(R u63 Z1569 63),(R u56 Z2754 56),Z3884⟩,⟨Z758,Z1905,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4000⟩,⟨Z958,Z2257,Z3437,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,Z2341,Z3559⟩,⟨(R u71 Z370 71),(R Z1365 u28 28),(R (R Z2644 u113 113) u123 123),Z3764⟩,⟨Z574,Z1724,(R u63 Z2824 63),Z3925⟩,⟨Z833,Z2022,(R u63 Z3231 63),Z4028⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1124 u94 94),(R u63 Z2385 63),Z3615⟩,⟨Z454,Z1430,(R u56 Z2660 56),Z3811⟩,⟨Z598,Z1791,(R u57 Z2924 57),Z3961⟩,⟨Z891,Z2117,Z3325,Z4060⟩⟩,⟨⟨Z180,(R u71 Z1174 71),(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨Z491,(R u32 (R u30 Z1512 30) 32),(R Z2695 u120 120),Z3868⟩,⟨(R u7 Z710 7),Z1868,(R u122 Z2998 122),Z3986⟩,⟨Z922,(R (R Z2217 u105 105) u123 123),Z3388,Z4105⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1244 57),Z2560,Z3718⟩,⟨Z525,Z1591,(R u56 Z2766 56),Z3897⟩,⟨(R u32 Z775 32),(R u37 Z1910 37),(R u122 Z3089 122),Z4009⟩,⟨Z968,Z2265,Z3479,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,Z2270,Z3505⟩,⟨(R u7 Z339 7),Z1256,(R Z2567 u58 58),Z3742⟩,⟨Z541,(R u32 (R u30 Z1620 30) 32),Z2788,Z3905⟩,⟨Z785,(R u101 Z1939 101),(R u63 (R u57 Z3116 57) 63),Z4015⟩⟩,⟨⟨(R u65 Z66 65),(R Z1044 u5 5),Z2353,Z3569⟩,⟨(R u1 Z401 1),Z1384,Z2649,Z3782⟩,⟨Z581,Z1734,(R u56 Z2869 56),Z3933⟩,⟨Z866,Z2029,(R (R u63 Z3236 63) u64 64),Z4037⟩⟩,⟨⟨Z155,(R u7 Z1139 7),(R u63 Z2401 63),Z3620⟩,⟨Z461,Z1447,(R u56 Z2666 56),Z3829⟩,⟨Z631,Z1818,(R (R u57 Z2929 57) u58 58),Z3968⟩,⟨Z901,(R (R Z2141 u44 44) u58 58),Z3335,Z4086⟩⟩,⟨⟨Z186,(R u56 (R u32 Z1191 32) 56),Z2484,Z3689⟩,⟨Z499,(R u30 Z1525 30),(R u37 Z2710 37),Z3877⟩,⟨(R u71 Z739 71),(R u37 Z1885 37),(R u63 (R u57 Z3011 57) 63),Z3991⟩,⟨Z940,(R (R Z2222 u105 105) u123 123),Z3425,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z994 u28 28),(R u101 Z2311 101),Z3510⟩,⟨(R u7 Z344 7),(R (R Z1312 u28 28) u58 58),Z2616,Z3757⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),Z2806,Z3913⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),(R u30 Z3178 30),Z4021⟩⟩,⟨⟨(R u65 Z71 65),Z1058,Z2368,Z3575⟩,⟨(R u65 Z424 65),(R (R Z1391 u89 89) u123 123),(R u56 Z2653 56),Z3787⟩,⟨Z591,Z1759,(R (R u56 Z2884 56) u64 64),Z3942⟩,⟨Z878,Z2048,Z3317,Z4047⟩⟩,⟨⟨Z160,(R u71 Z1161 71),(R Z2434 u127 127),Z3645⟩,⟨Z472,(R (R Z1497 u94 94) u125 125),Z2681,Z3833⟩,⟨Z685,(R Z1842 u44 44),(R u122 (R u121 Z2976 121) 122),Z3974⟩,⟨Z907,(R Z2191 u44 44),Z3352,Z4092⟩⟩,⟨⟨Z287,(R u56 (R u32 Z1200 32) 56),(R u57 Z2493 57),Z3707⟩,⟨Z512,(R u63 (R u32 Z1560 32) 63),(R u101 Z2742 101),Z3881⟩,⟨(R u71 Z748 71),(R u101 Z1898 101),(R u57 Z3015 57),Z3996⟩,⟨Z948,Z2254,Z3433,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1014,Z2330,Z3519⟩,⟨(R u71 Z367 71),(R Z1362 u28 28),(R (R Z2641 u113 113) u123 123),Z3761⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),(R u63 (R u56 Z2815 56) 63),Z3922⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),(R u63 Z3225 63),Z4025⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1115,Z2375,Z3602⟩,⟨Z444,Z1424,Z2657,Z3803⟩,⟨Z595,Z1773,(R u57 Z2921 57),Z3957⟩,⟨Z884,(R u57 Z2070 57),Z3322,Z4057⟩⟩,⟨⟨Z164,(R u71 Z1169 71),Z2450,Z3653⟩,⟨Z481,(R u32 (R u30 Z1503 30) 32),Z2688,Z3854⟩,⟨(R Z703 u94 94),Z1853,(R u122 (R u121 Z2980 121) 122),Z3981⟩,⟨Z916,Z2203,Z3384,Z4099⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1232 u96 96) u120 120),Z2551,Z3713⟩,⟨Z520,(R u63 Z1571 63),(R u56 Z2755 56),Z3885⟩,⟨(R u32 Z764 32),(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z4001⟩,⟨Z961,Z2258,Z3439,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,Z2342,Z3563⟩,⟨Z386,(R Z1366 u28 28),(R Z2645 u123 123),Z3775⟩,⟨Z576,Z1726,(R (R Z2856 u120 120) u127 127),Z3926⟩,⟨(R u65 Z840 65),(R u56 Z2023 56),(R (R u63 Z3232 63) u64 64),Z4029⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1126 u94 94),(R u63 Z2388 63),Z3616⟩,⟨Z455,Z1434,Z2662,Z3823⟩,⟨Z599,Z1799,(R u57 Z2925 57),Z3962⟩,⟨Z892,Z2126,Z3327,Z4062⟩⟩,⟨⟨Z181,(R u71 Z1175 71),(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z493,(R u32 (R u30 Z1513 30) 32),(R Z2696 u120 120),Z3873⟩,⟨(R u7 Z713 7),Z1869,(R u63 (R u57 Z3000 57) 63),Z3987⟩,⟨Z924,(R Z2218 u105 105),Z3390,Z4106⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),(R Z2562 u58 58),Z3719⟩,⟨Z529,(R (R Z1603 u96 96) u127 127),(R u56 Z2767 56),Z3898⟩,⟨Z776,(R u37 Z1913 37),(R u122 Z3092 122),Z4010⟩,⟨Z970,Z2266,Z3489,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4141,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,Z2275,Z3506⟩,⟨(R u7 Z340 7),Z1288,(R Z2590 u113 113),Z3743⟩,⟨Z545,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2798,Z3906⟩,⟨Z788,(R u101 Z1940 101),(R u63 (R u57 Z3117 57) 63),Z4017⟩⟩,⟨⟨(R u65 Z67 65),(R Z1047 u5 5),Z2354,Z3570⟩,⟨Z410,(R Z1388 u89 89),Z2650,Z3783⟩,⟨Z582,Z1735,(R (R u56 Z2880 56) u64 64),Z3934⟩,⟨Z868,(R u56 Z2030 56),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4038⟩⟩,⟨⟨Z156,(R u7 Z1148 7),Z2404,Z3632⟩,⟨Z467,Z1487,Z2667,Z3830⟩,⟨Z635,Z1819,(R u122 (R u121 Z2973 121) 122),Z3971⟩,⟨Z902,(R Z2142 u58 58),Z3337,Z4088⟩⟩,⟨⟨Z187,(R u56 Z1195 56),Z2485,Z3690⟩,⟨Z500,Z1553,(R u37 Z2712 37),Z3878⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3012 57) 63),Z3992⟩,⟨Z943,Z2250,Z3427,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z995 u28 28),(R u101 Z2317 101),Z3512⟩,⟨(R u71 Z361 71),(R u122 Z1329 122),Z2618,Z3758⟩,⟨Z557,(R u37 (R u1 Z1677 1) 37),(R u63 (R u56 Z2808 56) 63),Z3915⟩,⟨Z799,(R u37 (R u7 Z1973 7) 37),(R (R Z3179 u58 58) u64 64),Z4022⟩⟩,⟨⟨Z87,Z1060,Z2370,Z3577⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1393 u89 89) u123 123),(R u56 Z2654 56),Z3789⟩,⟨Z592,Z1762,(R (R u56 Z2885 56) u64 64),Z3952⟩,⟨Z879,Z2052,Z3318,Z4048⟩⟩,⟨⟨Z161,(R u71 Z1163 71),Z2435,Z3647⟩,⟨Z477,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2682,Z3835⟩,⟨(R Z699 u94 94),(R Z1844 u44 44),(R u122 (R u121 Z2977 121) 122),Z3975⟩,⟨Z909,(R Z2193 u44 44),Z3353,Z4094⟩⟩,⟨⟨Z290,(R u56 (R u32 Z1202 32) 56),(R u57 Z2497 57),Z3708⟩,⟨Z514,(R u63 (R u32 Z1562 32) 63),(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3052,Z3997⟩,⟨Z950,Z2255,Z3434,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4153,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1017,Z2335,Z3524⟩,⟨(R u71 Z368 71),(R Z1363 u28 28),(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨(R (R Z571 u28 28) u44 44),Z1712,(R u63 Z2817 63),Z3923⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z2000 71) 101),(R u63 Z3229 63),Z4026⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1121,Z2376,Z3613⟩,⟨Z450,Z1428,(R u56 Z2658 56),Z3808⟩,⟨Z596,Z1787,(R u57 Z2922 57),Z3958⟩,⟨Z885,(R u57 Z2074 57),Z3323,Z4058⟩⟩,⟨⟨Z178,(R u71 Z1171 71),(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z483,(R u32 (R u30 Z1504 30) 32),Z2689,Z3861⟩,⟨(R Z704 u94 94),Z1865,(R u122 (R u121 Z2981 121) 122),Z3982⟩,⟨Z917,Z2205,Z3385,Z4100⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1233 u96 96) u120 120),Z2553,Z3715⟩,⟨Z522,(R u63 Z1572 63),(R u56 Z2764 56),Z3886⟩,⟨(R u32 Z768 32),(R u37 Z1907 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z4005⟩,⟨Z964,Z2259,Z3443,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4160,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,Z2345,Z3564⟩,⟨Z387,Z1372,(R (R Z2646 u113 113) u123 123),Z3776⟩,⟨Z578,Z1728,(R (R Z2857 u120 120) u127 127),Z3927⟩,⟨(R u65 Z849 65),(R u56 Z2025 56),(R (R u63 Z3233 63) u64 64),Z4031⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1127 u94 94),Z2389,Z3617⟩,⟨Z456,Z1440,Z2663,Z3826⟩,⟨(R Z623 u5 5),Z1813,(R u57 Z2926 57),Z3963⟩,⟨Z894,Z2135,Z3328,Z4063⟩⟩,⟨⟨Z182,Z1182,Z2469,Z3665⟩,⟨Z494,(R u32 (R u30 Z1514 30) 32),(R Z2699 u120 120),Z3874⟩,⟨(R u7 Z714 7),Z1870,(R u57 Z3001 57),Z3988⟩,⟨Z926,(R (R Z2219 u105 105) u123 123),Z3410,Z4107⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R Z2563 u58 58),Z3721⟩,⟨Z535,(R (R Z1604 u96 96) u127 127),Z2770,Z3900⟩,⟨(R u32 Z777 32),(R u101 Z1932 101),(R u122 Z3094 122),Z4011⟩,⟨Z973,Z2267,Z3495,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1910247 ok1910247)
