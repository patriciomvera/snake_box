import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144052859925168320) (lf 155653) (lf 155653)) (node (lf 87650737709102135901454371) (lf 1597632) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187765) (lf 123709890863261)) (node (node (lf 95117487743109) (lf 3195179) (lf 95117487743109) (lf 95117487743109)) (lf 57727112224777) (lf 125908377215173) (lf 61029942616103)) (node (node (lf 46732801122309) (lf 3490133) (lf 46732801122309) (lf 46732801122309)) (lf 7449600047) (lf 13758931085) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 12214919222) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 8191327264458147414166) (lf 16712130775))) (node (node (node (lf 4630585349) (lf 3522821) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 1966275) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 105785658223678075989245982)) (node (node (lf 2214731789) (lf 3359031) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 117110136283269) (lf 3539297) (lf 117110136283269) (lf 117110136283269)) (lf 106114751783085) (lf 53331750363153) (lf 1957999)) (node (node (lf 121506572230797) (lf 12886147096) (lf 121506572230797) (lf 121506572230797)) (lf 16711688375) (lf 119311441764553) (lf 2056315))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 125905424130181) (lf 2031823) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866551) (lf 7181475939)) (node (node (lf 14027202705) (lf 3547567) (lf 14027202705) (lf 14027202705)) (lf 59926672416805) (lf 119310502125705) (lf 136905372803273)) (node (node (lf 100615985488019) (lf 3359083) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 104576584825608357357961242) (lf 68726792364093))) (node (node (node (lf 110512261111941) (lf 3490077) (lf 110512261111941) (lf 110512261111941)) (node (lf 56628540137507) (lf 16107995236) (lf 56628540137507) (lf 56628540137507)) (lf 1614019) (lf 59930430971941)) (node (node (lf 7748434236364146507923) (lf 3244363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6936768500368374268044) (lf 1053962173398220994) (lf 15906726059)) (node (node (lf 10330573015638421438472) (lf 3219847) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387141674136125476) (lf 121510330785989) (lf 2056419)) (node (node (lf 53328528777241) (lf 12886392886) (lf 53328528777241) (lf 53328528777241)) (lf 9224227824150620029082) (lf 68725718605853) (lf 17114718399)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 14228652116) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 139103053652125)) (node (node (lf 112711552966797) (lf 3375405) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 117111747289221) (lf 108203214755541699262988326)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 8707854109071898083468) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 1695879) (lf 120409073868947) (lf 120409073868947)) (lf 11437512780695877238806) (lf 9076798001593970114710) (lf 17114783927))) (node (node (node (lf 78582687194285503361908741) (lf 3326217) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 29140078338053) (lf 17046683715) (lf 29140078338053) (lf 29140078338053)) (lf 69823216672799) (lf 1843297)) (node (node (lf 5435957257) (lf 3506487) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 132506252353737) (lf 13503516619794991923246)) (node (node (lf 8117414157133615939732) (lf 16644243480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953493657) (lf 119311441666201) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 126458065109076) (lf 125906229436549) (lf 125906229436549)) (lf 12953575601) (lf 15772459235)) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307651620) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 6715326495144419672198) (lf 3244399) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840803) (lf 14430134419) (lf 974899)) (node (node (lf 14966595743) (lf 16644407340) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 14832853147) (lf 14020088513050138345532))) (node (node (node (lf 6198790635083801870468) (lf 3359011) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 16108011622) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 46730922074131) (lf 3457357) (lf 46730922074131) (lf 46730922074131)) (lf 8707709974640019669132) (lf 5436448781) (lf 16846250155)) (node (node (lf 119307280490633) (lf 3441021) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136010772) (lf 990910679573217428) (lf 1859763)) (node (node (lf 10625756950164884652048) (lf 123157516910646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1548349) (lf 68725987057741) (lf 17114800321)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 15436611686) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 9298167940976408625308)) (node (node (lf 1302673) (lf 3309873) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 8412634141899923931268) (lf 9076870068535266394278)) (node (node (lf 86321931657349) (lf 3359067) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 909391) (lf 139104127590605)) (node (node (lf 1286173) (lf 1966215) (lf 1286173) (lf 1286173)) (lf 12819292327) (lf 53332287348809) (lf 9372063017957162926262))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552483) (lf 16107765832) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 53332555735073)) (node (node (lf 82209907429036952849055752) (lf 3440955) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167022243) (lf 99135754527527676485877828) (lf 136904835915977)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 8265082710607389065360) (lf 9372026984762366017742)) (node (node (lf 2214846487) (lf 16107405340) (lf 2214846487) (lf 2214846487)) (lf 12953395353) (lf 136903762026697) (lf 16980598971))) (node (node (node (lf 40134925950981) (lf 3490073) (lf 40134925950981) (lf 40134925950981)) (node (lf 8412526037914533249156) (lf 139652204838996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581245) (lf 15772442787)) (node (node (lf 5570256915) (lf 3375433) (lf 5570256915) (lf 5570256915)) (lf 97318390292621) (lf 876621) (lf 7315742819)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 51132995624981) (lf 811091)) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 14698569883) (lf 69827243663455))) (node (node (node (lf 1155085) (lf 3506467) (lf 1155085) (lf 1155085)) (node (lf 6715398561535624495238) (lf 2031856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715013) (lf 130307766132901)) (node (node (lf 15944596496389) (lf 3342673) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 7315628109) (lf 59930565189677)) (node (node (lf 32437539397651) (lf 3359103) (lf 32437539397651) (lf 32437539397651)) (lf 12685058213) (lf 1761367) (lf 8523800679)) (node (node (lf 106113677893777) (lf 16644489270) (lf 106113677893777) (lf 106113677893777)) (lf 33539064438813) (lf 68725718556701) (lf 16980582625)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 17047224446) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808193998979228) (lf 69825498701911)) (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (lf 58827831877675) (lf 98530627489893313900199942) (lf 9076870067985174806694)) (node (node (lf 117110136316053) (lf 3408225) (lf 117110136316053) (lf 117110136316053)) (lf 26941189365801) (lf 1958095) (lf 9298240007368016167084)) (node (node (lf 88521223397517) (lf 17046683655) (lf 88521223397517) (lf 88521223397517)) (lf 12953510069) (lf 53332287332377) (lf 16712130777))) (node (node (node (lf 13221798021) (lf 3326223) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 14228774996) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372703) (lf 12986944727638820388896)) (node (node (lf 11879456905) (lf 3277117) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 99135754527527676485861384) (lf 132506789388457)) (node (node (lf 84023517546408279781031942) (lf 3539303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 6107603027) (lf 16175194349)) (node (node (lf 6375596059) (lf 100066832859176) (lf 6375596059) (lf 6375596059)) (lf 864791196094234776) (lf 9150593986187843141784) (lf 16846119099))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239321546787) (lf 139652339056726) (lf 30239321546787) (lf 30239321546787)) (lf 565315) (lf 59930162520133)) (node (node (lf 12013707411) (lf 3490121) (lf 12013707411) (lf 12013707411)) (lf 130303739125901) (lf 1925325) (lf 109412288176133265261609002)) (node (node (lf 84628054144109948558278664) (lf 3539315) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12550824099) (lf 12544182333624451366932) (lf 2056439)) (node (node (lf 1318945) (lf 16107601972) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 53332555817045) (lf 14093884496544902398014))) (node (node (node (lf 42334217805837) (lf 3424553) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241189) (lf 17047683198) (lf 57727112241189) (lf 57727112241189)) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 46730922074117) (lf 3375445) (lf 46730922074117) (lf 46730922074117)) (lf 4228243499) (lf 14832771277) (lf 59930162339885)) (node (node (lf 10404369013426501156891) (lf 3473791) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 103367511405016791359471638) (lf 7986798647)) (node (node (lf 2617548835) (lf 16107651130) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 139103053766869) (lf 16712081601))))) (node (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 13423345736) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 139103053717709)) (node (node (lf 95118293082253) (lf 3244331) (lf 95118293082253) (lf 95118293082253)) (lf 10920688686960707141640) (lf 117111478853765) (lf 61029808365639)) (node (node (lf 83418980732527781374738436) (lf 3539285) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91277957943850287122169894) (lf 15906611405) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 1572871) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 9076798002144061571222) (lf 16712130743))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902597) (lf 2031683) (lf 29139809902597) (lf 29139809902597)) (lf 69823216705583) (lf 122610245099679)) (node (node (lf 5435957261) (lf 3408183) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 8486430125394151096454) (lf 1621353597059760200)) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849709) (lf 12396576851988690042896) (lf 69826438324327)) (node (node (lf 121506572181645) (lf 10201096216) (lf 121506572181645) (lf 121506572181645)) (lf 16711606441) (lf 136903762043093) (lf 8523849851))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 16913129596) (lf 99517413499013) (lf 99517413499013)) (lf 140200551866543) (lf 6778806307)) (node (node (lf 7674638256168252833928) (lf 3178821) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59927477755949) (lf 128106595147913) (lf 136905372803241)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 14698586323) (lf 1007735)) (node (node (lf 10805829787) (lf 139649252048936) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 14967087323) (lf 1711436586065690716))) (node (node (node (lf 110511187435657) (lf 3522845) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 16644866148) (lf 56628540203047) (lf 56628540203047)) (lf 1630403) (lf 57731139018789)) (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 1679437) (lf 16846282987)) (node (node (lf 10268893333) (lf 3375485) (lf 10268893333) (lf 10268893333)) (lf 1387141674136125460) (lf 117112149942421) (lf 2056403)) (node (node (lf 53328528777233) (lf 13087719478) (lf 53328528777233) (lf 53328528777233)) (lf 9224227824150619963546) (lf 53332555767885) (lf 17114833145)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 14362869846) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 9298167940976811344076)) (node (node (lf 918820095555379332) (lf 3457325) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331913224) (lf 125907840311429) (lf 108203214782563297027211302)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 663631) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 14227767303) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 1777753) (lf 16577781975))) (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 17047249022) (lf 55528894341157) (lf 55528894341157)) (lf 11732412989545260630046) (lf 53332690051161)) (node (node (lf 3288604689) (lf 3522871) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 30238247673875) (lf 3506533) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 123709085524113) (lf 132507192090855)) (node (node (lf 8117414157133615939724) (lf 138548666662936) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16711688373) (lf 136903762043033) (lf 8523833451))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 16107864148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575585) (lf 15369789603)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 90673421238057828838834188) (lf 8560262138234951729288) (lf 9150666052578913616040)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 14698569875) (lf 1007715)) (node (node (lf 10671579287) (lf 139649520484396) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 14967070931) (lf 1711436585126035516))) (node (node (node (lf 7379382255801213173892) (lf 3391779) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 16644882534) (lf 100617059360931) (lf 100617059360931)) (lf 55530505183301) (lf 13134550210374361710628)) (node (node (lf 29139004465171) (lf 3178833) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 6241755205) (lf 9224444023324234498218)) (node (node (lf 7969714099905612644488) (lf 3473789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170917) (lf 972894631594852500) (lf 1728691)) (node (node (lf 106113677910173) (lf 125356540198966) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504365) (lf 53332555702301) (lf 17114734817)))) (node (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 1966272) (lf 24741763391523) (lf 24741763391523)) (lf 106115557073053) (lf 1826911)) (node (node (lf 1433745) (lf 3326257) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 8412670172895966150788) (lf 8781695141208057757862)) (node (node (lf 117108525703317) (lf 3211615) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 1712335) (lf 130307497500845)) (node (node (lf 85837127663781805736280084) (lf 2031623) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819292311) (lf 53332287348761) (lf 2040055))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 16644636744) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 12986944728738600517712)) (node (node (lf 10805715085) (lf 3522875) (lf 10805715085) (lf 10805715085)) (lf 1053937981860438178) (lf 99135164195684672269221896) (lf 128108608430249)) (node (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 4228128799) (lf 16644276252) (lf 4228128799) (lf 4228128799)) (lf 16711688361) (lf 119311307448473) (lf 17114816747))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 16107880534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953460897) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3408201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915460059301) (lf 12175328519692063703106) (lf 7315742763)) (node (node (lf 18143619768341) (lf 3391859) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 46734814781461) (lf 811059)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 16846119067) (lf 69827243663423))) (node (node (node (lf 15944059559941) (lf 3178789) (lf 15944059559941) (lf 15944059559941)) (node (lf 8486285992611741450374) (lf 16913399932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 3195219) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 7315496973) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (lf 12685058197) (lf 47834326425623) (lf 8523800663)) (node (node (lf 123708011454621) (lf 138550679928886) (lf 123708011454621) (lf 123708011454621)) (lf 68723570860077) (lf 68725718491165) (lf 16980582593)))) (node (node (node (node (lf 1089541) (lf 3457285) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 14227767363) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747488291) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 99516339626117) (lf 3440993) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 121506840682651) (lf 17046757502) (lf 121506840682651) (lf 121506840682651)) (lf 16711606453) (lf 48933972287513) (lf 2040041))) (node (node (node (lf 7231862348606289805445) (lf 3440913) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 1966159) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117047) (lf 8302034753247350751392)) (node (node (lf 14026940553) (lf 3326269) (lf 14026940553) (lf 14026940553)) (lf 26941055131685) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 118207768879251) (lf 3178857) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 5704933395) (lf 132507192107217)) (node (node (lf 4228112407) (lf 12886278184) (lf 4228112407) (lf 4228112407)) (lf 1116992775226982552) (lf 9150593986187708924056) (lf 9372081034554964132026))) (node (node (node (lf 79791760605864921497911300) (lf 3277083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 16107962464) (lf 30239724216359) (lf 30239724216359)) (lf 581699) (lf 59930162520101)) (node (node (lf 14161191059) (lf 3539273) (lf 14161191059) (lf 14161191059)) (lf 103915728511141) (lf 1794243) (lf 16040960235)) (node (node (lf 10330573015638421454868) (lf 3252619) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550824083) (lf 12544200348022960848916) (lf 2023651)) (node (node (lf 18144022470681) (lf 16644472884) (lf 18144022470681) (lf 18144022470681)) (lf 138001260044443) (lf 68725987057755) (lf 14093884496544365527102))) (node (node (node (lf 9887797121270329483268) (lf 3457321) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57727649128487) (lf 139654889193596) (lf 57727649128487) (lf 57727649128487)) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 15906513101) (lf 68726792233005)) (node (node (lf 10404369013426501148690) (lf 3506559) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307680295) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 2885984291) (lf 16644522042) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 121510733455517) (lf 16711950529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 1572943) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 121510330736797)) (node (node (lf 112710479126669) (lf 3309867) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929636) (lf 125907571875973) (lf 108203214782563847118798918)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 14832738445) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 1572999) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578662) (lf 9076770979996205891734) (lf 17114783975))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 2031811) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 9371954918371161129118)) (node (node (lf 2214731785) (lf 3424567) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 8486466157489704943750) (lf 132506789404901)) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 132505178579145) (lf 61030076833839)) (node (node (lf 121508719730829) (lf 116558433779736) (lf 121508719730829) (lf 121508719730829)) (lf 16711606425) (lf 119311441764505) (lf 8389615723))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 17046683727) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 6913024035)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (lf 59927477723173) (lf 8560262142083443769540) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 3162479) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 14295916691) (lf 974947)) (node (node (lf 10805829783) (lf 12886310956) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 14832853203) (lf 1711436586065690684))) (node (node (node (lf 110512261177481) (lf 3522847) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218610196643) (lf 138553766936676) (lf 96218610196643) (lf 96218610196643)) (lf 1728707) (lf 59930162274341)) (node (node (lf 15944596496403) (lf 3293515) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 5436448837) (lf 16040943787)) (node (node (lf 10805780631) (lf 3391869) (lf 10805780631) (lf 10805780631)) (lf 1387137825643986964) (lf 119311307415701) (lf 2056371)) (node (node (lf 53328528744465) (lf 116560447045686) (lf 53328528744465) (lf 53328528744465)) (lf 9224218816401005428890) (lf 68725987057749) (lf 17114833089)))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 15033958496) (lf 15235113123) (lf 15235113123)) (lf 103916399599773) (lf 9298167940976811344028)) (node (node (lf 918828891648401540) (lf 3522861) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653543) (lf 125908377182341) (lf 131407143297191)) (node (node (lf 117108525670547) (lf 3490135) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 647239) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 14228185172) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104730988573316399126) (lf 53332287348821) (lf 16577781943))) (node (node (node (lf 11074084997) (lf 3326221) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 117661166649416) (lf 55528894275589) (lf 55528894275589)) (lf 11732696719070832476190) (lf 53332690051153)) (node (node (lf 5436088337) (lf 3359035) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 44535120453641) (lf 136905372803303)) (node (node (lf 47830433718291) (lf 3539301) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 132505178546321) (lf 132507192058031)) (node (node (lf 8117414155484147122316) (lf 139648178307096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711590057) (lf 123709622493385) (lf 8523833435))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 16644735060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1581247) (lf 15772475619)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307602444) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 7896026202252887867526) (lf 3342703) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550840499) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (lf 94905178115550791936065562) (lf 16846151899) (lf 1139548160517701820))) (node (node (node (lf 7379454313395251101828) (lf 3424547) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 13134568224772871192612)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 7315497029) (lf 1941613)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 12148170901) (lf 990909030104334484) (lf 1126035161941164210)) (node (node (lf 88521223381137) (lf 126456051843126) (lf 88521223381137) (lf 88521223381137)) (lf 33539064504349) (lf 68725987057693) (lf 17114734785)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 2031808) (lf 29139809902627) (lf 29139809902627)) (lf 103915996946589) (lf 53332690034775)) (node (node (lf 1302663) (lf 3375413) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715651750) (lf 1695943) (lf 139104127393965)) (node (node (lf 85837127663781805736230924) (lf 2031751) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282290327) (lf 48934106505241) (lf 136905775456473))) (node (node (node (lf 11074183301) (lf 3260687) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 138551887888456) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 12986944728738600517664)) (node (node (lf 14026940557) (lf 3195197) (lf 14026940557) (lf 14026940557)) (lf 1053944578930204834) (lf 99135754527523827993837576) (lf 136905372803301)) (node (node (lf 47832447049751) (lf 3457383) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 1728595) (lf 9372026984762097385646)) (node (node (lf 6375612447) (lf 139648446742556) (lf 6375612447) (lf 6375612447)) (lf 16711688345) (lf 136903762026649) (lf 17114816699))) (node (node (node (lf 40133852274697) (lf 3162395) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113757855876) (lf 16644751446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581233) (lf 59930430972003)) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (lf 95119232770189) (lf 1679555) (lf 7449960547)) (node (node (lf 13745439023113) (lf 3424627) (lf 13745439023113) (lf 13745439023113)) (lf 12282388643) (lf 12544200349672429731908) (lf 679987)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 138001528610987) (lf 9224371956933029675162) (lf 14093884496544902529118))) (node (node (node (lf 24740957921293) (lf 3375401) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 17047617662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412128261) (lf 1062977070778040516)) (node (node (lf 46731190542357) (lf 3227987) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 100344827939109294114897932) (lf 68726792429645)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148056213) (lf 103367511432038939215151174) (lf 8523800631)) (node (node (lf 8265006124671624741008) (lf 139650191573046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 123709890978005) (lf 16980517057)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148527) (lf 69825498701855)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 98531217821735768159698950) (lf 57731273498665)) (node (node (lf 117108525670533) (lf 3490145) (lf 117108525670533) (lf 117108525670533)) (lf 1369121227842879504) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 86322065875085) (lf 92369177608216) (lf 86322065875085) (lf 86322065875085)) (lf 12953510057) (lf 53332287234073) (lf 2040025))) (node (node (node (lf 73735) (lf 3490065) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 1966287) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 1859683)) (node (node (lf 11879587985) (lf 3277119) (lf 11879587985) (lf 11879587985)) (lf 59927477723179) (lf 119311039013063) (lf 136904835899561)) (node (node (lf 118208171548823) (lf 3211625) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 6107619411) (lf 16175194321)) (node (node (lf 6375596055) (lf 16107503656) (lf 6375596055) (lf 6375596055)) (lf 1116998272919339160) (lf 1794139) (lf 2072701))) (node (node (node (lf 110510650499205) (lf 3326235) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628003282983) (lf 16644833376) (lf 56628003282983) (lf 56628003282983)) (lf 680003) (lf 55531981545509)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 97318390243469) (lf 1925315) (lf 15906726115)) (node (node (lf 10330573011789929414664) (lf 3449251) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1482805) (lf 12544200349672429617172) (lf 2023635)) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 7010609527555859234970) (lf 53332555816989) (lf 14093884494345342271550))) (node (node (node (lf 9887797121271134814221) (lf 3506473) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 57727112241161) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 29139004465157) (lf 3424597) (lf 29139004465157) (lf 29139004465157)) (lf 4228243495) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 87421711769747) (lf 3539327) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 119311441649815) (lf 17114800375)) (node (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (lf 68723570745373) (lf 139103053766813) (lf 16175079617))))) (node (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 1695936) (lf 12013838499) (lf 12013838499)) (lf 139101174472891) (lf 139103053717661)) (node (node (lf 95118293049477) (lf 3326251) (lf 95118293049477) (lf 95118293049477)) (lf 10920940888539839889416) (lf 125908377247941) (lf 108203214782563847118798886)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 15906480269) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 1597575) (lf 102815008776339) (lf 102815008776339)) (lf 11437512784544503578646) (lf 9076798002144061472918) (lf 17114783959))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969221) (lf 16913031292) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672815) (lf 9371950412022486253726)) (node (node (lf 3288473609) (lf 3473719) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 1646665) (lf 136904835916005)) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 6936696433977169445004) (lf 16107372568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953493673) (lf 136903762043081) (lf 8389615707))) (node (node (node (lf 1237127) (lf 3326231) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 17047347326) (lf 125905692565637) (lf 125905692565637)) (lf 9371810785588483047582) (lf 15504023779)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 59927477723149) (lf 7969930299079227113608) (lf 136904835670185)) (node (node (lf 118209782210711) (lf 3211631) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 14698602707) (lf 974931)) (node (node (lf 12819112095) (lf 16107536428) (lf 12819112095) (lf 12819112095)) (lf 67624193466427) (lf 16846135515) (lf 1711436586065559612))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 139653278580836) (lf 127004935774371) (lf 127004935774371)) (lf 1859779) (lf 13134568226422340206660)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486540) (lf 6241787981) (lf 15772442795)) (node (node (lf 10268876937) (lf 3416479) (lf 10268876937) (lf 10268876937)) (lf 11363464594523139899412) (lf 990910679573217476) (lf 1859795)) (node (node (lf 10625473221738958618640) (lf 117659958689846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227823600260169882) (lf 53332555767837) (lf 17114800369)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15302393956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 9298167940976811278492)) (node (node (lf 9961593105864873607174) (lf 3457327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560081976655523119240) (lf 7822338331541218279556) (lf 9076870068535266394310)) (node (node (lf 117110136283283) (lf 3539287) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 778319) (lf 132507057627309)) (node (node (lf 981886983952621714) (lf 1966087) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388647) (lf 48934106603545) (lf 16577650871))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 126457259802696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 53332690051105)) (node (node (lf 5436219409) (lf 3391803) (lf 5436219409) (lf 5436219409)) (lf 129205167055019) (lf 44535120437257) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 3359079) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 8855446076609906966728) (lf 140203773485287)) (node (node (lf 8117414157133615890572) (lf 12886179868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16711590041) (lf 136904298930389) (lf 8523833403))) (node (node (node (lf 22541666164741) (lf 3473689) (lf 22541666164741) (lf 22541666164741)) (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575585) (lf 15504007331)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (lf 97318390292645) (lf 8560262142083443753096) (lf 7449976939)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 1744981) (lf 1007667)) (node (node (lf 14966579355) (lf 12886376500) (lf 14966579355) (lf 14966579355)) (lf 94905178124557991190806554) (lf 14967070875) (lf 2089087))) (node (node (node (lf 7379454317793297612932) (lf 3457315) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 46734143692805) (lf 13134568226422339960868)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 5167947789) (lf 68726792478821)) (node (node (lf 32437673631771) (lf 3539325) (lf 32437673631771) (lf 32437673631771)) (lf 99517816152213) (lf 990910679573102740) (lf 2023543)) (node (node (lf 106113677893785) (lf 16107618358) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860085) (lf 68725718556749) (lf 16980582641)))) (node (node (node (node (lf 1597603) (lf 3391749) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 16913006716) (lf 55528088969251) (lf 55528088969251)) (lf 139100905906333) (lf 69825498701915)) (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (lf 58826892337187) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 117108257235077) (lf 3375457) (lf 117108257235077) (lf 117108257235077)) (lf 1450033) (lf 1827023) (lf 9298240007368016167116)) (node (node (lf 88521223397525) (lf 16912539772) (lf 88521223397525) (lf 88521223397525)) (lf 9076653868811560468630) (lf 53332287332425) (lf 16712130793))) (node (node (node (lf 13221666949) (lf 3293455) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372719) (lf 12986944728738332016672)) (node (node (lf 10805715081) (lf 3244349) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 99135754527527676485877768) (lf 132506789388489)) (node (node (lf 84023517438318590189256710) (lf 3506535) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497287824) (lf 5839167571) (lf 9372022478413690945710)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 16711491737) (lf 136903761928345) (lf 16846250171))) (node (node (node (lf 40134926016521) (lf 3195163) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 1581217) (lf 57731139264581)) (node (node (lf 10403094675) (lf 3457353) (lf 10403094675) (lf 10403094675)) (lf 130303739125925) (lf 1794253) (lf 7449960491)) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 12544200349672429731860) (lf 13651140118577370775602)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138001528610971) (lf 1810525) (lf 14093884496544902529086))) (node (node (node (lf 24740957888517) (lf 3408169) (lf 24740957888517) (lf 24740957888517)) (node (lf 1384489) (lf 16913465468) (lf 1384489) (lf 1384489)) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 29138736029701) (lf 3277139) (lf 29138736029701) (lf 29138736029701)) (lf 3154468903) (lf 14027432133) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 103367511432038939215151126) (lf 7986798679)) (node (node (lf 1335331) (lf 12886425658) (lf 1335331) (lf 1335331)) (lf 33538661785629) (lf 123709890977949) (lf 16712081633)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391493) (lf 1966147) (lf 24741763391493) (lf 24741763391493)) (lf 34638576148511) (lf 105784551419033653416149022)) (node (node (lf 1140957193) (lf 3522869) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318609451) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 53331750395921) (lf 9298240007367613317292)) (node (node (lf 121506572230805) (lf 100065759117336) (lf 121506572230805) (lf 121506572230805)) (lf 12953510041) (lf 123709622509781) (lf 16712016089))) (node (node (node (lf 188423) (lf 3358995) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 2031695) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 6913040483)) (node (node (lf 14027071633) (lf 3350935) (lf 14027071633) (lf 14027071633)) (lf 33538393350181) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 118209782161559) (lf 3228009) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 102157552558725185994768402) (lf 16175194289)) (node (node (lf 6375858207) (lf 16644374568) (lf 6375858207) (lf 6375858207)) (lf 1116998272785121432) (lf 6376087579) (lf 68727731888189))) (node (node (node (lf 110511187370117) (lf 3375389) (lf 110511187370117) (lf 110511187370117)) (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (lf 811075) (lf 59930430971973)) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 1925339) (lf 16846266603)) (node (node (lf 10330573015638421454856) (lf 3187075) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 33538661834789) (lf 119311307530437) (lf 2023603)) (node (node (lf 18143888220177) (lf 139650057355316) (lf 18143888220177) (lf 18143888220177)) (lf 9224227824150620029098) (lf 68725718605909) (lf 115457101795695841518534718))) (node (node (node (lf 86321394720901) (lf 3522857) (lf 86321394720901) (lf 86321394720901)) (lf 26940786647049) (lf 125907840344261) (lf 1892455)) (node (node (lf 46732801187861) (lf 3473749) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 15906480325) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 10200743943) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 6644097059) (lf 1572931) (lf 6644097059) (lf 6644097059)) (lf 11658617006051033448476) (lf 123709890928797) (lf 1144052860462170336))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x302619d8ab4980f0d4c20283e0980b1d342aa4c038a6e15e2600c4df0c15184635b86748c1b184426b860c97ff1d243a38be496bf0d8c44cc89916be1f1a5fec1290c26160a5fdc6e505652fe611882a905c12fde154820e97eb06040d44bf3867a0fbc1b346158a7a18542ba4bf18f461f62401c95f10060012462c95b11892fbe098815c91f7259c23488fb0aa92fb6095815c97d712c42ba890511a12c2e31a8909961624225f4c5850b0e151c3124be78b46160a5f2c36317c72b042ab4be188da299a5efc56d0ade15042dc4bdd8f522f6e2f687c691cf239c2694bd986c62b240ab4bd78b3203ec5ea4ac7869a10241bb48978b3203ec2f28161158e225a5cec63f0d3a2de45ce866897ab0584564836297a70cec1c44bd18a8216842b44bcf8a4212da260c5830982162240fcbc5103e1f1a5e6c3ef16552f2e3a787530f922f264948668978f019c2654bc58bca155a5e1c74d0aad2f0619d8b72977f04bc0958a94977b08945ddc33b06c92a8e1f78aa2912f225c47d8bb986ca2c463aa855690f72c4443d4bb78f922ed640f8556976704c43bd8386976310cc0bf83dc975f1af433c4b9186560c8404d4b2383c218e258ac7c312532c8c49448538b3a2e42428cb1510a121364ae884c9047208c42948319062023a5d6cac902c12a0e1d98a18904b20943bd813115052eae04482e8903b207443d4ba98ec21e6c33b487992ba21e25d3c24506ed2e963528676974703d45c84ba187562862470c8e109a52e7e56388fa973b249443b4b9b8cd61d442ac4b998b2e11b42ae4b97876a26b25c8c1e117212e56234855c9727166c5c8c05902c12e3e3558676971b03ec2ac48e3890e19ea407c4d3101e238a5c5c2570d112e2604482ea970f096c20e8384970b1d8c23e85a10acd2e0e48f885097030fac19e8ab496ff191c3c5849f0d521a525adc77f0d622d6a5bec77904be0e125bdc6690e961f125bcc69d04be0a125bbc25f0d3e0a1a5bac0fb06d124164b9890484ab0d4c21783e0849b0934005825496e70fe41b048bd906a252c45e4841817a026a081c0050206200c4af884096e3191c24086a90cf12dbe120848d0cf12db6395864d0d1d2b0e56188ac96d72a9c5b1497192e225cc44a4b699536258a5b3c6ff0c9219d246ec1170ad5201640288dd09a52d9609f849f0b092d8e3d187c496c30cf41f78367154e1f125afc95d12d12d7636d873306260c341ef4b5b893e2cbc3b3869496b3073c2e786248fbb14dc2bb47db8fba1d0c3ed4b578f5e0f22480c7490e9e1f6247ec9db044a298a40fc9691033257447e455b9132227440c881f12d224042ad4b558eea10841c34b538e9e1f1a5a8c861013605fc21f83e090c30a944304b4f890219d25a6c49f0b112d2e32586769693237c2694b4788120f82430c43d07bd111640f88608887110c222809a968b1ec43da87fe96870aa41f24b1988622c625a0c6190fb12cfe0e18b3587c20f940e38b34863f0c7c04d43c58b66044c0b54175878a05d259ecadf12c52cee560855896730aa41714b3786b60d6400c4b358616026a599c6470ce92cc611a8376965f127c3c58584965b1e8c37b87c496571ea43e3455b8ab61d343e34b298efe1e042524b278eb619da592c75907c12c3e1668b0f0f892c8e4a7896a9643120433c426584620c7c132828e963f006458ec46108c6132a58dc365152219aa58cc43301352c5e494894f11fd2c5648f896c96270c1c0e3809a9623207444d48639046218a587c96b1117253c445492592ce2492586c5430ad113de26684cb09ee124a585c81912352bf63b3864b15fa15aa584c5370ab1215e4b08856960f043c57d4b05876626a2581cb03064a0ca45094b03938a0cc44e34b01876a26fa440c9611101287650e801895ff2bfc4df83b513752bfe1db83b1142916de2db85b314992bf6084801895f71514070492792ba249a57cc5b70b52295257bcadf122d2bd654d887495e7192c33c4af188421f62450c8a112e62122577c08f09a620c44b088de95db137c3074aeb88d215aa2afc7670abe19e2574c5ff0ad1247648f891c95cf18d44b2c96512ce2462572c5410b0924ce4ae893295c712342b648ab904622aa570c6bd0ced2b7e4b9897095bb072c06e814895b7186441289050aed2b6630c863495af25dc452c95d11492b564bb8ad392ba2422568c5430ed92b3e12f8686913f208c44f4acd8a8215fa565c15d1593225c563c96710952b1637687c4958725cc4b14ac1954a227255fc5f10f8d25464a88756904f023c02d882f12be209a55ec11f06ed2aee04182ea9073233c40ac08f102a20e255cc08301352ade2f68634956b08741b04ab38106030a558c3f904560d82557c20b04e92aae35a8aaa955b1c34122867695571c3433b4a2d844a0d822d5c5ab14592aa619e87c906c62a9e5438968954b207c4804aa3867a0d8a15bc2eb05ce081415b4aa192ce259254fc54b0ed92a763bc863f0442097c3348687124624be4b9892e953725cc4504a998012004c1274a97832a064c03b817102de2a56002808f100e2584418480b800a20264058808952719a4548c89b151f253c4944a8d86760d8a545c96711f52a2600284d31012256c4704a8790322262542c7a90f892a0e45083869503259c44b4a7f881a0f4c17344dd89ba006253ec4810acd) (q (ReplayFast.packedGroup 6 0x1645ad4ba3802e00544794b6185262a525aec25916a12d6e0ae88a1155d2d56237855c96932e844ef4b3f94260eac4ec421384b2084c1434b378d4e191c592c6790cee13fc247482f80ea14844174a2b8eea0e120a7c1cb01ba053a513c40d01060b82512c7630ad128862068aba8e5f1cbc32686ea943b0aa461d801694030d6c617801493c70d6c60d8605030200543db83e08a5714ac06149979502228a4c8c7b90ba926362c085830f16128a4c4c6490ed9261e1ad835909b526060c287b916a925ce19f83411015259e4b08c3705ce14042b649618a0613fc2b6495f8f7225041f0443f82fe10fc1ee444186a611044aec7b507bd0c8620183210656255a4adc75f1649256630b861911ce203c43288130c8625424abcb19013605fc1ee46978b921ee434b895586b20f924a9c7630ad5253e3b5856c92970cec1c3494586760e1234bc7b909b625041ad83e48d271a4c3ad86969283062426d493f802a1f8249ac76b06b221ce230856c845f200c405887311c21bd4117491f85ce0b84380870d002e00341284915940e0ab40068a0705520ab400a88be9223103459b490d881a2cfa04cc7a916c1025604a809891ef1dec5ad40199322006247ac99711ed23ce4ca88f491d3260447948bf930a23a23f0c98d143918964cd88be89c3262427044638096118a298c3130fc1145628a85308093012431244a58a2a1292250c5150941128e28a84a2893b143424e449b8a1a126a24cc50d0931127622d849c8937116c24d449988b61262270c98709c1005e00b84e0801b00342704015802a138200cca21003123de513801891eb289400c48f393c60062474ca01003122fe515801889b7136c00c446388c60062232c4650031135626a801888c3118400c446788ce0062409c8bf102522ee45f88ba912722fc4494887917e221a42ec8bf10b9211e45f8846905b22fc4164829917e20a2269c91509a5023e48a808e800b2454002480d9296203229fc95b0a7d23964ad893e9087256c42148cd92b6233241fc961107d23664b08b48900f258440348b592c222d2415c961105520864af88209193257c4a2485592be2152460c95f1191070646081c080532304014487f918221fa446c8c1111921ae4ae886a9077257441d48d592ba2352434c96710d120ce4b388329023259c40848af92ce22ba417c91f105d235e48f890c911f247c46c44f5929e13d2181c94f060520de4a78836902f253c40b4871929e24d2437c94f11ad1b664b986d88b8325cc2e0483d92e620f2069c97301a51d5e4ab875690db25643ab486b92aa1d5a434c9530ead1b664a086d88b8324442e0453f91ea14fa432c8f70a7d20fe479853e89eb23a427a44d391ca134a181c88f060508064388200907b21a4100483b90da080241bc86f040120ce4358200838321940e040d3907e034a058c83b016120be41e80b0811f20dc0474821905e023a40dc833011d00a64108028902f206c0144811902e00a2002c8110009203640680049027204c00247e18fc21b6c39c8732952f0fc454b44a98b2212a259bc4db166d2d4601f8bbe967f0d4c5a848df8a22237a58ec5971745146628c8b5c8133026459f4afd88ce2bf227bcb1d09ed2a7634e8a9c904f00f44134b5b8b1e2f1a5aac42f180d2ca62d38b5a90c30d4c4304aaf86862d5229fc45d0a7d148e285852288f7116423d47298a221ca2310c50f0c41187e287861e88f3116423c405b807a016a24ec0430939126e021849a8933010c24c4139807e04e209bc03f026d14c62318b28891f1184247406d808a01b2034c04500d101ae022806a8a27144c29845338a2614ca297c5130a5d052e023814a829f011c0a74149808e0522312c309155d09ce024827284e301241384275809209d228bc5170c491536232854c8923118424847318a321cc2399c5190e651cd628c87348c4f145c31344a588c61292250c46309411cde28c87368947118c251414d808e0532037c04500dd2fee1868bfa96b3145c5ac4add808e2b72626c63f0d0d312e5e187c698931e2c24f868e978f14dc0988576917b127c5e34835906a023a2c3c5f10b0d10ae45e842a988f1d6c33d4807900e0012622c25f050d2c4e15582e29167230445948ad92e622b205ec0bd1625310e325820e98831d4c1b24c3f941e08944dd495192e62542191c32f0646026a61ec2a907bd30ee3db83de9567018c559480982ee0014404885891bf134c39488df12c2251a61cc5830ece1a42588cb1106c530de281850505cd2ed65da87c6986b1d9c3b186ea98670d4c2068c2e98630d4c617c7b7055a0f7a616c22514c130ae386867c985330542aa486790ce023a254c633095215d20f3c08f03ce219e417895f10cd309e386823d0cf9161e1fd80ff16bd16062c0875d0b0d30963d187c698471e2c24f8586885b10b445ec8bd011d20d64a5883487c71f0c10886ed05d50f761f1876507b9308619681f11565307e281860a983b0cec5be4b378b92306c0d38087166d306e2e385c907c12ace2968ab29833020c0d34c178f460cec5af449388c2124a43dcb7910f60d9260ac7510aa619aa609c13b0b053046376867c981f14dc2ab4c0b892a302a44cc7a311312b6e56d8962976310145d84c0d8e421f5a2e2c5c50b8615fa21cc4fd09f2131221bc439086e026a605c4690989) (ReplayFast.packedGroup 6 0x25a444f881916212f8e07d8b530f8e31643a68be29b6b1bbc4704db388da2cea40fc5370bca207a573cae70f8d25964b287c69b63078455b486f90de12e26d7c91d095215526d6c7c312ca18ca484c9090ae92bce35a8af29b570d543c6826f072d36a62c2857f03a6369e06a81489b4b22ac4904d939152229446b89771b25368e25285a70945362e6c586749b4314dc2ba4d9f8a82159a6cec7ad0fa9366e24188dc9b3304c42c98bb30eaa15da6cbc7510cd932de07d8cb69b2b03cc4294ca9844a32a26c9c5770e9a2d026c8c4950af5363e3aa874719e532462ec85e3192136361018d449b1700e424749379026231a499c33b14591a1634289371266235c4bb85750e9a352a450c389114205726c4c5e70a6e155c2ba8a8b120d361e46b889c967703ec59d4d85891a00d433e4d838c9608e45904d8183c2056a6bfc7610ce935f627e867c9af708dc12384dc9af324bc3444d778252184c4c64d758ed615a26b9c5b30ad535c643589689adf0e241c2880d0376211409b4d6d8b320cec07d8bc515820d8a6b5c9f7073634226b4c7810b462b326b3c5250a112c5e23686a117322c5c3374cbb861232ea6b2c22d06c930f61ac8c3c9ac70d6c0c083e09977082c1594b3b844a32ec3a9875116760d926b0c499119a238265dc2251975357e5c1891d02b62ff431a4839907212626aec871114d356e02780f102c135663a787d69aaf0d541ab84609aab0d141a388069aa7120433c8d518ece15aa585c599161623da6a7c84d123535366a386f7151e25ac3e24d4b8ee618643ea4d25954e0d82658c773120a2b7c2ba8cb10fa933462cb85e50f8e25a4493881912c611b43508b991a8234942aa86f50dde1d543a3853b182a239c66882271025349e07a85f11a4e2afa670c3ef19c235265538bcc9a8f1bdc6524d458efe1a543478b9f862209c22acc559173e05726a1c2451855350623686a11a7f199c3a885549a7b0f2c06683c907961b4c0bb885d11cd349629c85df1a4a1f1a69dc5370b1e17943e1896312d225b44828819123a155c69680fb13bd34e60a28549165d2c262c78b089a6f105408583769a6b16642f28d270f8521be43788fe9a670d441a788f29a63163c6074d2f8daa2542696c5e50a6e1dcc30c8bc50aee054c31a4d2b88420d0c64e8ad71765235646a8968883f16645e2441d883e107440d4d2986a21db2693c96910321572692c96910321552691c64715592aee1958aba9a43020c0d74d1f8c262fc268ec1b702ed06f60d881bd0c6922064408947928e1ca268dc2f11285346617f82f505092afe3d483f5157d345e0d8815c9a2b28c45298b7f14d12e1e1a18b8694870d0c0978a429a271d443444d1191c2190c4054d0f8d5e34363c6864f04de1a425cdc925151611dc1138b9a9a1704e40af4d0987de273a683c4210fad341621083ce9287023c448c89106391bf637e84d31285340e29c85549a03263c50f8aee99ff0774097815e99fb06dc1e54cfb80b212da285c50b0a1e18ca66ec64319b933e637687c1172a19ea67bc6470d5219da659ccb319aa2bba5a6c78b169933d60bb83ca99e70e145ae838699e3192c2334cef8c9619ea676c4a7091d33ae0278227051533a6043803a9487107c1c34a398e421baa47aca43002e003400a88f4927f28e449f4ce786360a2a672c05303be0582671ca3d002e003400a801899c30cf462c4cdf8852109c4184cdd842e19a266dc4e709ca157266cc46508ce1db2275c55709d6156266bc53912a1335622e84590ab1324e3c586a91925219e30c81388b8314e42ec86170b8106d60d981b50fb107a643381e899a7117422f895099871ebc30e8cc299a3085c3218c1512a1333e390869092f325e44388684999b0e844dd4ccb874227ca664c7f51429331e29c85d90aad33162268396998710943ec461188fe1842660c399142932fe23f86a90ce932f63b98a548bab05b430985d4927f003449f4cbb8cd624b4495889f154a0d943aa8b8c99730e844f74c63940e318a65bcb7515922e4a65ac77d0f0627d2659c03f007a0572650cca10b0932c624a87210d1d32be06b81aa995b23344b9849906ca1a14655c871113532a631f869d0cd12016291880511d5329e07a85e7163a212c5458b98994b08843344ca3920a2122650c1470a2e15fa64fc59901ea179c2ab4c9d8f5e2d0264dc6470d4e19da64ccb4113cd325e347869506221cca64ac4690cd5324e24f864716fe1a3c188873304e21b6c1018676992303bc0808a88991f1f54646cad50ae9322e2ec85e311cd3226290851d18e12d063b98b40990f31e463e4c859036233424d4c818ef2097c34e8c809907097c640c63f0d1131fe350846d173531f653b8a170ff229ca63dc6b10d2131e66308c74974700345d14c77932e0d9263aca1518e71fd45384c718c2e18745774c6f80a607940b04c6d809e0a1a069c53b0256034a635c31b00ea0b32634c3790771319e29d855698cb1fcc3f18a1898c7005c00a800d117d30be24f86b1185d31863f987ef1425317e56b87d698bb1fcc4d04c5b8236042c4794c5981f60d8a427c86f109d315e3b3868e98ab04a45574c5390de12d2628c4950b01313e36b8005800a221414e4c2f8d1e301e3b3857e978f10843ba8343155e2d741c24bbf893e131a49fc017127d2d7612d8b5c96b7))) (q (q (ReplayFast.packedGroup 6 0x4c429b8559171a007c47c8903153624144118bb3071223dc6e8815b04c61e5e0df80a5104d1e56216877d003a294407d8cb5067608443c08a5902621dfc537876f0eb6097c112838914ce228c33c8a8b161110b63be8c64826b14840f284b7014f213c0af401d8efa2a0c3be801d014e299a00ec01d0efa1e0452c877f14de32d43ae848d026a090401a89c31cfe15aa09ac01d091a1df43c08a590efe29bc65a875d0eb610b433c8a370d7a1e544e1856b022e39f200ec77d0f0229643bf8a6f196a1d743ad8b971ce2270c00e813514ce39fc2168a371ce626b4089856b0ad213f42fd8e6f13321e5c33b49998dfe29d2216c75b0d762c8209ac77d1ce2270c053cb970f0229643bf8a6f148a266465a876f0eba2bac4d685b5022615ac2b484690c0e29ec05383af13bd029e34e863f04be0cec112866b124624b454d892f113e21fc1c489450d0e0d841428287026a0c041f780a708592bae3be877f14de39c44e1869d0c7e32d412f878114b21dbc3ae81311cfe39d44ef833b044a0e244518a81124a2ef433580e315d500763be877f14de32d473889c304be153c3c08a590ede39e4533863f0d3a00744d681311ce62e840814e05855a0f92081c9c314ce08444cc8a2913be094419d81f70712228c5408925177a36d4335866901ee381200ec77d0efe29bc73889c31cf2299c34e863f042232d412f8b970322153c3b7875d02a216d4089856b08d219ac491892d1536227c43f83af050e299c4e189991452277c128833b177a07dc1c480c7003a040a73cce830efa1dfc5378cb51ce2270c5cb878114b21d7411b8625021a39fc2b58481146e39cc73c89ac9d071df473889c3133614543c08a590efe29bc65a8e831cf226b47398e7f146e1aec24084c509963a1605d80689d0739c473a824c9d0312042b54e778262164c6c04b979ce22e5a632ce7713592e5e3be8e7513be270c50c8cb50efe29bc3c08a5904be0cec3b78c65112a2a6c1c48131172d31963be89b518ca39d44ef8a19196a0cec1b180f3172d39fe2d885b5146e39f673989ac9cf724a43e44c658efa2d243be83fb18ca29ea739c25f1ce52a5637687ca80a3015c0288a9495072a0c4e14e798efa39de1da8a189ceb1df45d04e738d3e242a738c77d150539be5238017002a1892736ca4d0a822952169c081001200e401682d3059e0b5c1f080c30a12066c0c54e6b88620f9410282b29c5b06241ad80130012137c4af8e2d07c939a64ad83e508620aca733c35711e5399608e88f29ac3186430b8d609cc707842f683fb15cd128602584a09cc311a43768d349cbf159c2b4803701aa119a437c86f0aa927465a089d09cbb193c13386909c37386c4ba4e5b8f4627844e28421165a2cf45a04e5995421f2a72bc72305321b6272ac549028a1622729c40d030206b2728cd111b85393e29084b89c9b11ac2388a889c971e8c3ea4d3f8f9225a440c89271a7d391e5b7848d1c8e192430285fb001939262b5856909fa1242723cb6f023a1d9c2b641cb8a36013426440dd81ba072a722c4fb0a6532762108c9c9c8703d42f88bb4961311a45844e4189fe124a71fce3b1c7b1fe43f98a729c77284c3f78a169c731fdc3fd8a129c6f283c3fc8a609c6b1fe44e74e3394121fcc5274e31917e1fe400c4e2f8ad2159c08784609c5b0c2c1594e2b8eea337c4188e298c3a1f62713ce23142638963f38a189c471fa43fc8a749c4328343fc8a5a9c3f282470ec7f91495214642881589c372a845964e1981c634d20e5c1cb0295385e326872b0d31385644e8a87154a25a46254e138be234c26d9c59b0d4236ca708c009002609424d2c0ff01e62692707c5ed15cd2f6e1fd8a16968f1e8c5ed4711869a2d1a342c4970ee6164430c86850e961d44647470394821c0c3888ba29083070c4204e0d80b216740b0430f86160c3c1074e0b87e20f2a704c70116250ef61bb840f0779381e5e187c29b8b105455e4db5844a0d0407383649a231e9437787c485df0a14177829e8bbb177430b86348bc3190468840fd8bc23712075c3fb06d20d8407580fd0e9e0cfc5a9880b0f8a17842f98db49c0b13b4401c803118611e2701c21b1015348e3528d229bf707c46fd4e018e5619346244dff8e5619343484dfd86522e226fdc1eb013537e60d481a70a0a02326fbc64716fe2e7c6244df58c8e1c3411e86769be714042474df18152029431b49fb9bbe27ea689cd130ae937be2a085a30ad137b63d286f30f8937ae2c78131067603ec5658c589bd3024c0354de784b6096454a4de59a9e057a6f1c1d3029136f61b18dbd0f8d378654d892f07121a2409484950b09377e4fb87f913f1242e3bc81310b2a125c48585790eaa1d441c48d5d0d11242e3bc890f121622ac43883890ea61a226eec5990bca18d26edcd55106137663aa857895ef1f6457b86349baf15042d187811ad22b946d481d30ad237562e185169ba71bbc10b8a889ba31de409884971805373e07181609b9b05746e5c0e901f2201a6e0cd5507113636358849f16fe191c6c68c9a8c2b1e9c30a8dc10f8d37263ae856a9b8f176c6e2c7a70f8d370e3e387c509e2176c4704d7992c61d446bc4dc19542241a484c9090c6536fe3908d4a9b7b038c2eb85689b7703dc4b94db99062206c403897301ce0d8a6dbc74b0f852f8e07d8be312de) (ReplayFast.packedGroup 6 0xcec5d94265944e27ac1ac89d3055200440058b43081a0994297806f05ce0b8448f8671040608243648c99002e181422184fb0126030c6fd8a1288872c642218bab07ae06ac0e381f497571db428c8baa9cfb128434c4c998f6e1b6c3b68bab8d3215042504a27855200440058b43081a0d640448083002e2c64221865112aa1edc0e6890d088e0c3c18982df0dd514be154801100162d0c206835904622fe45138089002e19444aa830f15d10996154801100162d0c206852f04622fe4513808900d6005c132895515d3073404d452f8e2a0d644e982a90022002c5a1840d0a5e110421f842f087a026c041891f100114be005806f06b2274c1548011168610341dc844b1632020c173891f0a5e030a38ac01100162d0c20687b10c0e1f34383c7150e0e005a297c4fb0a5d27ae3ae87990ef927a60ce856c923f0b9c387891e93a708d46e249d18e26005a3bec2a90022002c5a1840d06b22ae47378017143a19444aa87b7083607343b687830efa2eac73a8e871cfa0b9c10882350e0e1c045fc8e8705ce1bb40cf84690f021dfc00e87831d06274457480e30ff626ec507866f125a227c4ec8bbd13c1274674182e70dda27ac2eb856901c626f473f87a314c219bc491892d15be227c4f48bbd13a2274a4f4cc9913d13a1e0d0819d0ad139d61838e7493d70b9c48f86ed13d63a0e4de8a610d3a29a24f5c9bd1cfe1e8c3e1896312d22a6c493866f13aa27ac60e8a5e9cff277453289f314da19bc644c33b19122df273ec2a9081a0d64008830f05c239d61908446833f159c0cf856a9757120473e4ab9855200440058b43081a0d6473a8bab046e192c1878e7d090e005c382895505d2073455c4e7d8c9608dc2b3867b0c0a1c1400b4bab9cea0aa4008800b168610347248bab0ace18140cf8e7992aa005a5d5c2a9081a0d64008800b092213fc27e850117560b9c10480bd060e0c840d583d7039a1db43c1877d088d39d6154801100162d0c2068a1d07ba1814044817f0ace13fc17383231722284a738ca610d4228c2737c47d0c0a159a734c483023a15aa5e7c057179d02360d481ad01660232515c4211455300626c8c0096a72a045508b5306c52bb626c8aec80db145c04881c900da05aa5a1c40d030a1ee44c38b429cbf16c453e4b9b81f22e6a633c0e918cd257621a895c9cab10c41ee4ce18bca3382726c48d129d38b66928b629c430ed44f84e018bca1572587c6f704422c3a6fec23906ed37de04382ea9beb1f6418087d49bd70794029815e9bcf1edc157c431055e0f7a6edc2110e020b8a6e8c7690dd5368e5458aa11c0d36663fc89f09b1f2a2c5dc49558f6e25526b0c6ff0ced34de3dc8d2d830a0f8261dc6e1187534060f8807f035d334e1d589f09827152460943e786a61e3c2a08ae51ad220bc0238b590f722b442e183e7041a2c22667c6f50bd21f2a65fc7a31a222d8c3e386f50bb62bba65ac223042a202a655c90116f92fde1ac864f04622fda650c541159a36a40e98e4900120522647c40d07c131de34e8c76991322ac4964c778c7e1de412f8bbd19561a22638c257199d23d6387870111e931960c281ac97c30ab4380872b0dd52c4e2f380ff0a6e16345f24a83830a26424cdc7670ce925666a8867491d72d3c24085b31aa1143e669850e826b015409a47dd8eb22f8222dc45b16251c7e3c78a8281a703a406944a9801e266a01fc5e50f461f1c4b18adf1a96163448285370ee618644b488190aaa25b448e84a916820c043ee81bb0a2200fc31a8633015a139441088eb0a451c6638c84d90e3d143e28789588d7b1634696403d807a1af209ac59d02692f863af8e6897bb11647264ba58a1e32225d1c0411bcd2e8622e8d8e972f1dec6cc4b658ee6323a5a4c50f18e12c4e2878d6096131d9c72f481f8b1a207a575c6a51be9200e22c8802957728ec680482f8f1e32820f1c1e3105d255e2028956943b0d6450e4a838b522d92523c3f517b929163878dfc93871aa46fb40d3868e034a49ac35b12691e56382879493371ee471649998c8e2e924afc3511a6d17063d685c090db191c65f46118e161842427c413157502560488094904f1e3c72a48259c7238823d9c6af1c011cbe3d9872e8f7f29045d147978096368a28ac04b0a29129602584a48947012c2514795846e2c4a363c40d035e06a404381810c4914ae523800d1cdd10b6041852a803f082c139401d8efa286400e83b3138500763be8a19003e0074528878114b210b465a81310efe29bc3b7825f0ab20eac4ef46bd80a6013c6ed4559867603ec63b8388878f22ac436401f8efa2d24216877d003a29443c08a590efe29bc65a876f078e007c7398225146e1aec533401f948a270c00f86c70d7a2f8451b43c7885a1df400e8a5101f632d419d82110f0229642c78131133614543bf8a6f148a1dbc3ad8795003e11a4013867914ce08ac23689cb146e0f1c450804d0f2d0f1e3be8a370efe29bc3ad867914ce18fc4e1842d003a294407d8cb506761e0452c858f026214dc4cd85150ede098c3cb804d00c205746f5884912a220941f4842d0efa007452880fb0f0229644cd8a45196a1d643af841b0ab234c42eb83c70f7e377c53d83df0f9a1c1c154871512be39ba3cbc7990995156607d858f026223e44818905104623dc0ad879702b9007e07d833b0b1e)) (q (ReplayFast.packedGroup 6 0x193c137820f046a0c3c18f891f05ce1e3421f8441098e1c1c05c849f0d3214643b1871f077d02e605c816306b20aa4327826f041e08d43c6840d087e037418f801100162d0c009854d0eda052c21e83d7013606b40f681268297004c6d581650295058e154801100162d0c2068c37033639e205cc2a9063e1034173878d04de193c05c87bd01ba00440058b4302c630dc3be80170f6e1b6c4868d0d0d3212fc261842c897f0d64206801100162d0c154831f07260c3c137864f041e08d448f80dd02c630dc00b82e70db6343436584bf0552103417383590c9e09bc10782350f1a0c3c4ea8531136d12fe187840d0022002c5a182a9063e0e4c1738163186e005c36d8d0d06b2193c137820f046a247c36580dd098e26ec53086c91495058e206801100162d0c15483590c9e09bc1078235061e0c7c48f82e70f1a10fc22080dd0726004c0d581af024e058c21e83d7013614646868699074a059c36584bf0185058e0b18daa898f131c206801100162d0c1548321061e0c7c1708235123e1fec5384967934e23d61da8a708e2b38844cf44c7898e004406e800b0552103418f832105c208d45a180b90f7a1df41ac895d061e247c38a87fe8fc71dfc63d477d986e182a263c40d0022002c5a182a906420c3c18f82e1046a247c1c980dd05ce3904376835912ba02e40f981ef1bf607c47228069086230f43d084c68e7f03ec2f285990f8625bc4b4889f10322ee2263ca61149627644de8a5b134e34ec6d98a531462131c538472f9592056a38ac00b002606bc1da81268a630aa42068441087e0e8438389cf074a14c4504470780261ac434886950db6127c39983131b560e940a546c99a1a1ac451883a51b66269a104c2a9063e1034173801106420824509462785520c7c20682e70022002c5a18017143a1cbc73a43278bae2c52104c2090d5a1cfc34840b9863e0aa4008800b1686103405c832705d20b9c11a83210a5e1ec450b40b981ba1034008800b16860aa418f839306b2004c05c86ed0e0e293c5328a770d922fe417089c10406082411a89dd0e2a25745d88a7b074227cc3ba86270eb21dfc1ef8a6d08361df2313c6ed076a189a3becc891951189e4f989ab029203ec6d98bbd146a225444d8905151e32a453686b116521a5452b84950b1e189a38ac01100162d0c05c8707142d1b26005801116860aa405c87070642285a31dc5030355189e29b81310af102e6206801105520c7c17383210172285a19bc7b70f6a1cca060cbfd0fb102e61548011063e1034173832105d208c411a820901ba002c5a1839306b2004c3d883df07ca0c1c0e683370172030450a89cf1376283c50487cd0fc618242238493002e1e0c375876d0e6a15341d284c70a6326846d98a02898f169c5df43c581f626a21c8cb7915ea3072193c70711e90c7e008800b168610340448a2714390c3e1338bf681bb0aa4008800b168610341878a1d07ba02240bf839102060c7c206801100162d0c1878a1d01120aa41ee817f02060e4461e876312ce044c06e89ba863f0c844dd410380222fe4193831e81bb040c1ac89d301ba0eea1c8c2a9081a0c3c61e801100162d0c50e876302060f141c88966878b040c1ac89d304ee044c1e28a1501bb0aa420683dd02fe00440058b43143a022461e87590ec6040c1ac89d317220b9c170891f168a13fc101819f072e167c06e43c584ee0eea187ca27061e1034008800b16860aa4081835913a60f1448f8a70878b0044154810307230c8450a430f944e10340088bf9064e02f41838ae90d910a364de8c2d13b1053e3028508820710341ac82a904ca16c43be876307ca27ac3b383df061e080c513801113a2073426382e7029e040c4e9852f089e284a0a7c6b10a621a42081c2a906b2103413285b10efa1d8c1ef89d30a5e3a1c13285b10022002c5a1835913a61c544e8877d0ec60aa420683df0a5e0f940e68a2707261d9c146830f098e0b9c0a783910c4e0f1474186ed0836129c2a78a13085e2c640318102878b17fc31d439181763a2a0a7c40d04ca16c43be835905521d8c1ef8a27157200444e883e5039a131c17386ed061e080c4f58767051a002c5a1839313a614bc38a839109f6005c36d8e8909961a6434d8e8b085a053c2178a12829f106c253854f029e0f147438103937a040c4eb8a72820727d45338a59135a29bc3bd825f0c7e04c408149d794a6296c3d18b4112fa25d444f892515421f0c2eb81af01c6275c4ec8ca914c1275e52f89d7177a27b2745ce391c893a2625f86910949131e2d880bd060e026c05c80c115720e4626784c70d621292187c40d04ca16c43be876706b20aa43b183df144e0a341f281cd13a2274c00882e1061e083c05e8321013602e41c84ab98ac615840d743918722053c1e283b8851b0aa41ac823117f20a3410742659c7209921c9c2370ce20ba2132c71506b2274c154840d04ca16d455c876307be14bc1c98e87886a284a1c9c3b5100105ae0e680bd060e026c05c816b0726053a297c359055210341ef83e5039a289c008800b16860c8c297891e84cb10341328c3d0ec61e743be48e3846e1c4c4714e7f8646284a64cca7514e62eae3d18b4084cb00441328a27017a1b240e6832305520c8450949d18a82168c3be46c9855200440058b43081a06ac4aa8605002d19c638289d08887) (ReplayFast.packedGroup 6 0xfbc1ca85d714e235243a48b8106c2272410886c8872b0b6c50a887b05b61dc4535871f05b60f8c3b98a550a9e39b41c78a33066a0b744fd877114d6191c50a83e708ae0e521f3c59d066a016416e89fb07de1dc416d8a6b0c8e264c5118a3f07c609dc3b9835d0e861d244e4821d16e62274543888f12d22f346f687c50bd2176c6e186ed11ce233433a8677093a11a4246824b096607dc3188bd50c0e039c409439594e20fbc5118a3f0ca61d0c3a482b90e1a19d433b848d042208dc4798361112a2a1c4568969179a291c3e285e90bb626cc37e8413021a1b4c0d4816d07990e3e2d08a7c866b0b6c53b82db18e90b763b882db14d6191c3b983e30a9e39b43ba89f114aa28543a187490ede10bc1a9876d0f621edc3dc8a770f7e0b742eb860513660fec0798b5e85bb121c32387490ace2e142b6858b0b3e28cc0718a5d00b20b744d9811d021a23cc4718dab139204a410e8acb16e50b763a483fb03c22f5216dc3e30ee61dd43b8876f12ae28444f08a0b0c8e1a9c2d189d5093e1dc44ab8a1107c61dcc50586a70a82191c3ba89e10ede275c16d876d06aa0d5c1c78e310d22123439c867485b7255c50183e30ee6282c2d189d70ede1dc4508877513c2191c35389d50fee28342ce8e3f0fde0164025854104ee1f3c3a18765072a26343098b590b9a398c28b89af012e02440ea81c9072e36ac34683e709b21bfc2898c9b0cea1d0401c833505b60b7445f810d034d0f9e2d187bb18c618141f343959c7e1a9c32387490ede04a40a283950d2237fc39c8c9b0cea084401c8487117e318c11b85c7138a37bc5b980e31595275e4ab8a1293ab2b941ca869492af0e843ba895693a31fcc4f947478fe6332a1f1c3e30ee227445088a0901f6284c3a387490fde285c4ea8a0f104a16642f2841f17fe240c1fc889f138a0d9438682111935275607d87470e9208941b2889d0fee2a9420f8a0c93a31dd41f189b78742255a4aecac106c9255e3fc89ee92ab31cc53b43e3949a0f8c474cc7514ed0f8e50a88e907d20fbc1fd83f913f626cc4e483e3065a29c21f1c77513e2255c2178c3313021efc04480fb0e8e1d0c3a4895514ba107c4818819113e25a41f1836492ab0c4c2178c3313021efc04480b903e618040d781ab01ae23cc0038035005625524abc313085e30cc4c087bf011202e42eb85e514ba07cc0d781ab01ae05fc4798007006a00ac5c8895585c20bac1ed84fb0186243205bc0b700d11cd652e8735142923a650a874701f61d2462c889d154a107c43dca5d0e6b1ff4538473194d61c7e3528a708e0f2dfc1ca8c228d97166c51943e79bde043408e88e908c60f9a364c70d133118ee5358a5514662dfc5314627890215ba303c749009e03dc0b08ac906c914c652689b30c0e29da273c63509ce18da297c64f0ece127c2d08b2f159a20bc02385c31611146630c8d92898f040440344c39026233a25fc0e701ee204a220c5e517c510fe73583e0887b32d4470442d847209242a2846487af08741b443bf848a2b1a1c9cc070d310e4612f820e871708ec6fb4383868628aa18fc0c707110c4e1898a3c82d305a40158068862f0d1c0958388862729043fc8a0682c722bc451414b8c9608cc570413f81720044005809b02fe37e205ec6b1189102e605c80bd0296058c387813e8297052c05e41038376056a05ec40d00220aa418f80b9017a10fc081816786461c3c1734103881a0aa405e8441017213643988a13085e040a05ec0b909b20374206801100162d0c154831f07260d6400980bd064225745fc82e705c230dc376870f09f6084411a87310206106c58c81f1018606bc071812700c627bc4de8e8314c227645de889511362a6c5478c1d0cde29242368a2e82070aa4206831f00220c841708235040602e417384fb186e03740058013062a255c6fd80c3035e059c09340bd8172103400882a9063e0c4c18b8383017a0e2c118810305d205fc31d438b862626ea1c1cbf913750c5e189840d05520c7c1ee817f07050c4e154840d00220c4c18b83dd02fe39fa189c0b9081a0aa418f831305cd0c5e05c840d05520c7c18b831305d10c5e00880bd062e106c206800b16860aa418f8393042208d41c8852f07ae069c07189cf141e28444f0833b10f50c4e3878a12860f39cc51840b9881a00440058b4305520c7c1c98017143a19444aa87b7083605fc18982e905ce1bac1088235062e0c8c183838b01721cd4220839194d227bc530839113b102e618982a9081a00440058b43002e25540bf80b90c4d0e2e154840d0022002c5a1801712aa05fc18f831305ce0c841c1c10313750c4e008800b1686005c38086ed081a0c7c154895502fe040c50e841b0726298450989bd0642131c21782e11d0629a44f78211046a18fc4ec8c890cd1083e1c587490705082644d8a87151e25a45bd41638efe0c7c154840d05d2080c104414b898e285205cc40d055210fc00880b9064604fe2638a1281730d64154864f04de083c11a840d0882131c18780dd0022002c5a1831f07260b9c48f80b902c612840a586cb1a1a146419b83131b5604fc1df416381720aa418f840d0022002c5a183590c9e09bc1078235061e247c06e83930f1a131c34a86cb02970c3c20682a906b2193c137820f046a0b9c4dd878d0a62283a05cc40d0022002c5a182a906b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a5274dc3af139d3a6607f8a8c9d2f2d0c2b64491806612426c4c77f0d4e3622304c6350c1218ca420c0b9130a3a5445f8247010e0ba417581af035a0a944204e9586b604ec6c644c38986126a749c35b1b19071e0e38446826f1a7c5194001800204da5cfc6950d1e080c5cf4e918f3a28526d7c6190bca36bc5d54d898c8e351434a800b04062cda055c0ab1b113a3e17682709a1311dc335403b810e06bc0d3803b0b923422746c1811ac61d8c0704cab95362b7c6554e639cc60dda6c6c5491b193a2e72480390ad53226242824719113a262c68a4c9d0f019c73fc4810d7e132a73cc11711e527ae3a7874b13d5353650b89c5119e353273ac52d099915362e8854c9cdf17b45a94e6b8c7e1a746a34e6589021adc2624dfb8c3215da475c6b711d53626057863680c70d4c031487381fe36223e8c46510e51a1e3a587d10d0d2c4e2f88dfa903f03fc589874f103d2c46386832305d5242630a85751212241c28e8aa10f8e1f2c3d286fc86132a045458b10803f0c2400f4609815a079a105c6090a55018e1058e64808b01140314c19801e060460c809a9ccf1c2435b867684170e5c10583de9ccb0e5c1ef830904e5398e11c8249117d368630c8a56981f179c07f8c0e990b18646d0450d8a1a3212723c217101532466fa8aee98ff11b44928a8b044a19ac7228c7f0c82190c6484e4588da24945458c2917310456083811511e50e961d28a148fab37d446f87d49b5f14dc4ba897b1516235c6d74e418f46383a71dc543150538860c081a69bf703fc3d185870eaa2ed26fbc61d17e134f60ec81a699fb33f469e4be98c9e2fa26f1c02d00721322515ca2b0b02073c0e481a69b27043c0908cd8997b32f453c4d8d830203825eac0370cf1237624688dc97930e7c4d44ae987f626ca3f4cbc90f890b6e3f48bd515d20b6a68dc48f011213f40d74d0989fa182a674c48d199b091c33d42db85b61fa44d48bd514f21dd45efc39f13e11fa65ea82db0fd20ed41d08bde97ab2f5450a4cb593921c3c38087be99531c2c37f87be994339b42b54c89822233a263dc241046623ca616c7130e0a1efa611c5d70bda37bc08989ae980f1f3c7134bff891a22fa5fbc5fb16852f565ea87e714252ace088810511e507b619781ed15652f6e2b885e5149a39b42d28bda97d309bc34a406380c6026a5eacbd517c328643ba89e0817b3634323873901792f7e4d68775133d2f565ea8a1497b7175c2f68569022626ca5eac2db074a2682537ca6f12dd2efe0868e6493bb0d744ee4bb9968619e25d8c1a9035a071405981f4972315042d08e6e970b15243b64b7b88c219e25bcc211050d2d7e2f487c2968b148c3194b43891a121c59ac4e11597005400b846094832ba453c42db948229c416d8a4114f21fb45654b1b8c961db258cc6110f7d2c562fd86050f7d224e302889295d31fb4538420984120d82570c3551ccd2b2e5208a148097011c0258584959306ec0af4ab98c8e08f433c4a93840609c2537c89f156929b62eb856e94bf038c52f49e78ef21ddc4f34a658a8232842c24a5f8bae37ba524cde30afd290616d8e26871f12044cd8e5e862715041c7413f862604fa05cc3130171059e18981668ce30c4c338491f8626247a0b5c31302d50996189826481bb0c4c06e48418626210251ec3131c8d28d61898dfa801b0c4c0064015862600524f1c31313c528061898a00945f0c4c5c8432186260c8200bc313002d10de189843686470c4c1914a2b86262fa2513c31316692436189890c943b0c4c58c409b8626026a503c969158927b6323870d169d27ae549836093bb27ec6848a1693af0ecc50949d593c21dec50549cb93960fe453d495781120b8461b8035035d233e50b83f913892266389874891270474244856e8e93091c245867c8e3f2f6c4d7468d8626306c00a800d09c2336216ec9af07da27ea16dc2dd0eea27c416d83e7873a26fa1f1c567006e15a21cec39d14290b763ba82db05ba26e41d989e0863b0e8c4dd42dd85b60e8c66642db8ee60f8c16e8a55063a167c2d08a5d05b628ca18ec31d05ba29c43b983e314aa1dc45358a150ede0e5451982db0ffa297216dc31d0bae1c7c16d82dd14c60d7447e877513e228544c98a3f07c616744ab868d01e60fbc1fc89b313f627242fd8605085e30cc3df43958f661abc24f8acd0872170c3df431d85b60b74531876f07c61dc4535877314aa1dd44f8854f1cda29c444c8a330d42016438f835d11fa264c51f81510e8a1d241ca858b0b3e29744ab80e30ada11a4335892d12560f9c44f887f111e14845b9828b050e12d4178849d063a224c46749578d4201643a2874906ca227444d8b83103a2a3c637815d02c20a2c1438d470362346a44cc5a10f6634e424f8b2f159a011c2b48567006e11f46ab88f30f7e193c3a3c5cd0ed91c7e16e88e88da72854364c7f514ed0f9e2538749125a24ac44f888f06ca12e4071846917bd0e563a287490ace0e542b442dd85b60f8c16e89570ee61dd43b887cf0ede28444f08a0b141e284c2d182250d5a1fdc19a8a030d420f9c2eb868d0c0e35aa346c7490c6322641b0460787f60fe44d789c50bf61814631852f8c9a1edc5f043e78b4615043a287491bde159c1cac0e308d22c6a19ac52f093e275216ec7750e8e38ea16dc77105b629ac16e89fb066a) (ReplayFast.packedGroup 6 0x24341978a209457013c0b049a38a7625424a5c4fd0359250e481889f17752426239855c90e3192433b47ad9502363a075c34101d5025604a81f488bb1eb430b87d888b3117422c8a1b171a268a080c1011431210635d867d0cee1214678468d88d2084460846098ec61ee43db8e968c0f12045b8842d0ad515ce08b8afc8ac308c4133828e874b2ac45538b2c8393072428b426592d205ae49388191b2e1552080ca15076e00ea036c10108ee01b4560855c81d703bc5f2406d8202359201dc03b1419015e0d381a901120b5434b860a80773a441d2803b13c226ec50a8b11142e1e8c02b83af139e0cec34680eb0ad2175c537806d141e089450986310c0e2772036c56b0ad21dfc46e86a70c8e1204400870d19362e7c11b84a1117e01b42e18c1281d70e944f083af139e1a3450b833b0cfe1e8c4ff85350a82282c30c80eb141e08940b58adf0c12254420d84210c8227dc13285e90bb61f52132ca170f46261453786870e3e18c20b5c541142e0cec4c2889512c62ac449989c50e3e05ac4ee40eb8a8a150c3bf89850d4e20044a18561168612343e886ff1bfe080c64d4057942a3a6c4dd83a513c2284412f8b11142e00ec50a8e91067603ac02b8a0b1082106c21089f70d1a15ac2348573141e2374132468d942e044c34685ed135d09965078619142e1e8c4ff8a050ad215ac2eb848114de280c15c85910d3e125c132871f184a35e4484426584ca10344f188be80af03ac50b83a513c20cec5088c230d1a15ac2b18469141e089434e863f0cd6248c4968927113e25a41b080570e3d1a3607181130e3e305a2b1c7811bde15ac24084a31ad216140e98dd481d7285c1d289e1067628443d185411416210421089f701d6283c400894b0d6a044c2b189af133617b443840eb884227dc20d8535142e0cec3d18985130627fc50282250d3a18fc3468d4d112a258c34380eb135d252e2a08a0b0a8a150c3b187671422285c3d1898510021ad44a18561091a12045a187d114061bfc158869f14721a124a1c56f1336175c438c70d14dd21065d58ad7183915ce112869d0c7e19ac4918a9b125e1a341c4857319051f8e2c8869f092e344a346c69d0c7e24bc4a887d3189918263ae876715362b7c4a287db04ae1c84304406d8a82237424088bf027601b460940c195362b7c060894a81bb35dc3ec40578a82285c3d1833b00ae10844fb8541142e044c2b4856b1b7a175c30285fb07d2233c3e1891501ba1bb434640578676261454d8adf017a307402b8a1081bb3a5406e88be8d1b021c01c82e882d7037420681130ed61d8c2a185450d0e11944498087001a0ab41f2816b14fe0b84376803914da1f0a343c0dd081a1dac3b185430a8a11941ef8893055a0032304c7e31cf907361ef81cd07c912c654d8cab17fa0e421c9c6bb169d044639488df129a147c40a40bd95362b7c1c38d7717e1015e597849f072500ee50a8e9b142628245888a170bca1e8c1d289e1017a109c2148983140a28540a8833b0b0e00ec50586190b1a14dc3048917120a2b7c4a88c851c9618f43418a110efe1ab4658403b874a278419d8a091622285c3d18587135e02f421089f713761794537840d01720ae450984270852106c4c189ff140a285474881510f023a5445f801b0222021c3468a0f044a1a1c50886ad0076280c2cb86a108da31fc420887711a6184c02b8871092a12c45e78ba517461bbc0778b1690e31e044384057850a0a1c02b89428077021c0888781007521062cb8c7f12321822343c33b04be1a7434388a312620e246418129092a28aa343c69d0c7e089419d8a81124a1a1c434468d9d2a02e445f81110f02103435a870d048e1d24420867718021d843b4868c94df285c4e288cf14de1f1a343cc15177913de242867c817b282450a8e911622285c2f28a13017a282c30c858d0a6e2eac6d7897512f6280c54588d7123a1b0427b40bd942628245888a151d220e9474d8781142e17943d189bb13c2260c4ff8a0502a20cec59486130c2e304c34386ad017a283c11288fb150224945508bbd0f8603bc08086f50bc221a429a8c150afe1a8424f8a0291f7228c4ba894b128a1f5c09482570e4230e205ec6ad142e1e8c4f0833b0b0e26bc3c085e5017a280c2cb88fb11462a8461287c3119e277437680b91936091c45f48fb8c8e252c4a2812904ae160c34885350e421ce43eb8b3311f625d2343c613142e1e8c19d8587135e26145088c1d0d0e228c5078aa1184a0fa446789dd01722a7c45f4b298f460cec2c385e5130628145f8897d12f622ac48e894b183a25140948a1104ae096c5948a030b2e3a92588cc61142907360e6818a953f021c1238c891622128c09e858089ef18cc2aa8c850a36302a0b2c7af07062b5c3ec405f86b62a7a01dc49f00be28ac27b8165007531fe2cb8c7e90e315fc3b38d448d0f089419d825f183a1a7431f88a3114e2a044928871177a1a1c60a88689b1312846c44ea986b606047028014838f0c2c0e34be58a762f92626c25f18993a9e12f83829d4b06f43044d5985e20bd46ac8384967308d459c44f789ee00e42654d09844e3422751c3771d4308e412488f2872704a41c94e9f84860dda1c9c78b041e0e1c12b874f12021f5c30987210725322602f8c889d3b02a431c4e67893e1e2c354864719262e7c7334e95820a)) (q (ReplayFast.packedGroup 6 0x177c29c8bb495cb10341a98c331a6e1efa55ec40b1579235623586f5096a23543e2482f8e1619d2025c7830a82012c5728d69105e05142e185cd1b3e0f8c2308d57163534b63c1854100960d4c251856315ca35a441780d50b861ee46cf83e30eda192c2304d1f9686344e3dc8ad099e31ee43b6483f8f722d0a3f1c6190fc5187e30f883f1225328e0988ca2906f1dd441b4ca395362414651402985b600a2642cc850ad132b608e81ae9957175c3184ca58ad20f8c086801881bb2b7c54d87af01ba2aba651cdd9176532261f18e2e990b159c1f1810d08c12a06090810f003114463d182db112a2a0456f8d1f0a21320e3248d6098ff042473c4c7189021afc2b9cb210ae6354a634c6470d4a266433a8be918c300e42304c5b8ec61edc3dc8b430acd316644a89631b790f1e31f83c716f931363a48c398c0a17ec5584c0b8f06302a617c6f50ccd153606f854c9847003400b8cd897ab0ddc5ea8b24836306c40da874f070d2f965598be488eb11d42ae4c178f16191c5c28ea092032b7c54d81b9036e24041c3478d89523a82288c7750a210b4e26b82d2866b1e3419a43958b420e520b2c77502c921ce16d887298231de460b4c0f8b1a303a2acc58d1821142e359855885eb142c17a48fb85b632b2288c78b11f5030616d80c085a7024416941118a22044219ac5a1066918562ed86148fc71ddc3f14b1387f639021cac78b072905962108164903f0fec58945e187f6207a22fc45f0bc121ce2c688729833103460c46c781721b1a60bc69d189930463b98c84917b0d6c74645598b5222f2286c2db0ab105061ab81408087010c2864b398b66366a584c40916712ac62068ab0871f1aec1c74ab98d562ae24f6c6a513d9238e32588e2808f011c584494585b6251217ec78f05f92fa63c68be893a70d3c4e944918a021242605c78d14d50d061a08362828f011c0a3809a98030a9418a4be5835e021c4794bcf8bde1bd43e14b8b867631625a5c6ed16c52d161218ac696531ee46b14b1780b20a2256acaa706d12ac675487b7002905060a0817d01c106360c680e09507090c11a88f294731a7c4df4a2b892a2e2a510c239049200624a1c5df0f8d225e31f869d194920de54d8adf070631c43eb482984722d2a3a4c1811762394c07080890ec6152c7544725906e229a247c033091d1c1e62d89b28db3272417c89b2887b2b5448043d3974e1da4556435f81f228aa17ec549028a160a17cc0b918b50bce0298aee85db11b4132c2650f8509ce6018ca302b908be3508e4483470c3439b40298202268450289ff130628344c28a0901f616645888a170bca2f8c1f4871f119e27741fc802904220d7c0d1841b142628541178a0f044a086c11689bb1606291413986ed05c60bac48a80870f7206144c383e084e717943d185991a6a1f0c6d1865d08e6258c4b4884b1232254440c805b05da14e429d81e5100e204c41888e706020be436c422f81721ad438686770ec21da432483e11ac6061445f874918c507562cc80fb04e5068e2cc8a170bca2f8c1af82110e3e277446780b907f20fa407d898313fe28141ae8a13142a0bf44dd8b03148a068c507821b045a075437686ef05c60bac48a80870b7a22fc062822e83ab17943d18599130627fc5028d3b1a6a1f0c6d18a0b0cba11cc236896312d2212c48c89750f02280c4a8881900b61f5c3ec85a70a6a14e429d81e503ba184c2bf8813100e127c47388310e4a28420d1ca450d8602e44c2870d185619dc17182eb14420bcc3b38769054a2454043809b03a207541e98a8308c2068c07042fd84222774467871f130a089450786b50e1a26646158677142211a43b0855d147223e44f08a9b183909ce6638c67087900a60808a0d1342166450b85e517c61c7c4ee88cf07f20fbc1f487a301f6260c4ff8a050e7e1eb450a86ed114624644ba80291376284c581827308360bb41798a0f0dde1bd41b2882905f90d9607d85990bca1eb448c81e51d3a225a17ecaef0856250c66342f38d8608f433b8a450ec21da43248d2d18c509ce36186ed0f46260c4ff87d70fb22d0439086cf0c26282c3a0851b0c7207941398a0f0dea2d2417f8ab084e71b0c05c8985047a19dc52282e305d628843b387690c92318c152808701362a0c26d814303463632014c101134203ec5068599142e17943d68975123221dc42587a30e7e1bb450a8be30e3e277446780b907de260c4ff8a0518de00a41768273141e36cc37786f505ea0bcc17e8df505060a1430b804f0cbe23842ae897312b90bd640a8b4911e22d12139c9a101f616643d6897510ee09cc17a42ed8c3a06cc6ee4273883609dc4c282ed084e0bcc17e83011bea27841418d4b0c260d4c3c180591416280c2d3870704e60e5c0a28841048e38c217ac9a101f616643d6884b18de09dc4c18a0506ba31a4215402981f616642f287ad109631bc4ba8a150f461cfc5f183f9130627fc50287d70fb22d0439086cf0c26185c30e8a0b0f0200a46d986f514062d242d38727185e2842014c6cf01f61eb443b86fd09da13cc2ae8903113e0d9419f8341005225cc403881b127a0bd468c872705fe1a8c02c82828053013c0144829884e2a7a054c6191415016e2cc855d0c7205840548cdb095e148c02d882911e12ac64a28a9f87462782537c0d5024d29b66f8815e9473) (ReplayFast.packedGroup 6 0x2b56208811f035d285e05c80890106021c50e87d1126a34dc5004425884a0f2c0dc87d885db1bdc17643eb867a08ac1f583608fef287461d47f1855a0c8417347cd881a28d41528e548bf31bdc596896f12d2227c4938daf06c111062cc8440882f02e4626811d117d0e3e07a8e7685bb0ac41ef4253849222fc2a28d28849b39cc505403b80762852118c38f16c500ee1268a0f046200ec1f48375139e038c1088a130d6a094c1b48a8712d238fc71387cd184a280c2eb87b11cbd094e1268a0f00760dd44e782db006a042408988bf0fce08dc08087f108310936118803b06ea273c16d80350422194c12682511c220b743e780991c72040204cc9cf0246105c04c8a12846328541298013046608c450744f18fee284a129c035117e28545888a1706ea273c01d83e9021a26bc71387cf1d5100ee1ba89cf0bf2283c50982db006a0844129824d04a2384416e87cf162202640918ad50075026650b81f7057226ec0718983140a27fc0c88113017226844fb89dd17e6225454388ad15be25a45ec8c251a2202642788a1897b3283456ac7f71429286616d87a3067a0edc66185db101e134c473885b110a0a7440a83cd00a607940bb80cd17b10ede21183c905f61f5a16ece271429094e50a83b7142628642fc8a0f1c4e26841ba89cf006a08441188013021a094c4d782dd176638fa118ce2706ea273c01a80e3042222fc11889c51c7e1bdc1fc8ad516c517e65098375139e00d407182110bf208f411989c5117e04344d783f706d22a1c4b48a151c4e1fbc50b8b47143117e65098a150fde3ab450b8375139e0b6c071821106d22a1c4b485f914061f343f387f702011f364dd89a10f9a28663fb8a0c8f9b038c1ba89cf04220da444e8b8305b600d44c18a0513fe1674706885318de07744d7810d117e08dc4e28e25150e25a444a8adf0f462d8c6128ded09e2176c3178c908bf3284c50a87ef142e3ab42fc87b11cbe1f9c2eb8c2514311ec624087670a86266c30886ff18c5180e42989ae8bf3284c35a8a14856b1d8432482b505660c2c1f042dd86ea273c01a8231117e035c06c810d0e3e0b743d883e505ae1f342fc860312293ac606b80d91b793abe4298a029d5b0dd44e780350e3e233c0868237117d367e2d18d9e952f07842f683f10dee1ea43e4896f10c622346358a9705260c641644eab8f6e07326fbc4d709be1c7255ac33b0b0d1b0e08082db139d054e08e8a131c7e1e8c1fc815312de2cb45b187c7141e1bb42eb86b5091a266c2b641538d8626ec10e83f90f46047400d82db130628144ff889f156a25cc1b487551b86258c4b68df7120a247450185b1090639a42b785410bae282c56c86190b26054c2bb4dc39bda370a6fbc0590b3a087444f8bc113c21e0c1fc8ab5067e1d4c19c887f1046006c16d8983140a27fc4b1896915be249c51e8a0f091a344c508869f050e0a2c12e831b1b7229146fb4d138d6a191c5998a9f8dfe1c2c6898c62947b1a846a346c387f21b0c51e8a0f165a08ac4b7889f17822a7a626c10d18993aa616d8a19104a38e45a3810112de268444f80f3151a2a7a752c10f158d3a765078a17138a27dc37b8a849d37283c4e2822113753a5e1248e969a4310546904e97847211920c7c1c3031d3a4650b89c507e627da6c9cb71047209242314ac98d6e39d2522c1b315911b9e373876c847708ec043838b148a3194380800c989b10341ad8c4c98cb17ec6324bf78ad62fdc2b448718e0a21c25bdc23d147a119c5bd41c595ba05240e281a6841b10241a68ac70eda0f941068d928e5f1cbc54646c58d8a08f42408c2a905f2d0c4174e8d979a2a9c5514bfd82b62ff46d84e7d8a061c6a701c5fb19c525ce4b98e02895b12b42914e0386c6039c68142298296321210ccbc104322f041148db89bbb3774546422d845a380a73cc11b021618920e3c1811ac6071c1f242b7856e020c04d40b3835a02cc0d44db79b6e19a2729c8d10969384e07a8e1289e7065427987c89213097c3bc87550ea22df46ae868a8bc7178c4844ca38ef6328a722cb7d1aba3202053c0a7096938160c181ac89c313847024e418a72155a702c015184537c62f38192820706cc08141ff9b9635540ff88689bbb04c43974c2d985a27226ecc11b1d3d32ee08d824906ed1d163728cba83ff1d140ff838888eb03e423a49438f4e250a6eac45f0cd5374e1a4829516ad0bfe17f87d6981b30343a0426384c6117c3358dd30ccd36f63db8e04917b042c45e448f8a02123a6c5cd8b0ced359611483689a07202c4b9821916e50e1e23f8d6484c7177c6814261870a0e1c131826116a136be3a9866c89cf139c2914ad98b262b626cdc56d0c962efa1cac39514d52e460878ea089ef20a475084f711e510f609885930c3210f259ac5b10d7602ea1f1c3e30ace11f459a404b8a82169c7348b910626012c2b188010bf60434231864b002e1bfc1c94d97893e15042d384810ac62004090810f06ea2bcc2314d8f893e2cbc2bf8da915ba074c6ea8bb08177120426584c5017601a4016802b1aa536363b3864f191135e6358833497672d1c0798ad4972f038c546438f984a1bb42eb838e887b14645d9843d172d35de3ce85689ad303cc5d6cbad06d13596385867c957b0d3455e4d618242043c4794d4d8bb634ee37d86f311cd26263db89889867))) (q (q (ReplayFast.packedGroup 6 0xebc4d08101138a389c71f87a3104a0de409a8a0f0dee2cb44b48927043226bc2058229141212b450583ad0f021f9c1d789a10b32179449389c5141e1bdc4c18a0513fe26ec74d889719a205ac5088a0308d21ab424f85a7056313146c7873d18ad08a650789c5023e2af41d687930f361e744dd83711d16225c73485691422093c2fd8605040637fc6314219965a25b448e8969124e25bc4118963125e0de41d789a10f46260c50281590bda07845048ad91416375c1d6849513763204508849f14061674350805910a628f42ee8d5b11aa057c063845e826b0de471c8a130fce0ebc4d0804b104a38fc35a8219046226bc11480e3007604840878135117e25bc1d6864b104626ec5908eae8463047c114c79d04a5086650986b51c721f9c1d789a10202012c1a68e27104a1fbc71f8a090bca16640ac84ad184a26bc5058969081632ec40c81531cc622fc0718375172a2bca0a9c40b069a042c2548e9303022ec43058c1f09fa141433a81a70ec2071a09ac11f0242043c4d788bf0bda2a54414404b938a38e450987e7075e26847138e3f0f4620943f78985139e233c014804b13c20cec1d28a0f0d6a04d450585a30a820ee475489af02a62a1c4b487c716c6175c376822882a72a345e080e30422320c5fb41358d6a04d42d8823109021ec44b7856b113e2e5a09ac1310ae20cec16d87a3130628144ff8a03094204d4508877f0c8e1a3c34a872104ae352c56b8388826b0b6c21e8427085204c42c9861906761e8c24b857b121e2b4c44f88ab12ee08641c48d4b0d0204d2025ce3914261f9c71389cf00520ebc41287ef119e38fc4d08101138a1e8c02582b50832054c19a8a0b0c32180c50184a109e2283c2bc8a11092e0ac43b3864b0c9222fc086879d17ed0cd601483c9074635e431089ba809700a41d789a10b3a164c5018a0b0d820e8c19a89bb142208745d9804b135d0ad671c8a130fce389c01483af104a1fbc46789a10202271471f82b50d820e8c4dd821d176626bc3018a0b066a1886508804b8096283c59689291cd5180e2d883a31376087436087830f4615c430c8603141e1bdc59685f912c625bc4b48469113e249c1b08369112e1d540718a111aa232c2301c3a30f060d4c59a84811a26129215ace3914261f9c1d789a102020d4c713882500521fbc46789c51c7e1e8c50183c91416128430c84f1141e15e4508849705621d8432585bf135e054c45f8181056a0f922dfc1e116250ac635a878306a60ac454f867485631e0c1a9848d09d21db456885350a8a2d0c5b288bf0dfe0ac43908c348af31ad43c183531a26191c5b68d1e8793280c01483c9141e13c6596822b12de25a41d1889f124e26ec1b0875314790f262a085a30f060d4c6968d130c8e13a43b643af875e1b0a080c10106f2284c3f78e9113ee27147138e3f0f4620944c18a0513fe0e8c4dd83c90736273c16d821d17020cf43188895113a226c54385e90bb622b456f8b83103a25a466183b71d3a370c6f6884315de079418d823100a60a2c501869f0b3a38343ea8deb01ce219a1e4ce2714261f9c71c80290736273a080ca130fde3a444fb8e271c7e1e8c3f388251c7227840808343084226842b18a0b0f020f242bc89cf0052168c23ac541018231621e4c8251c4e27dc50987e71c7204044d0856314161e044f0842117c21fbc74889c51c7e1e8c1e48a090b46150423a89cf018222545c043c9930627fc0ac83c888eb04044d089f70ac6282c4f0842106862f84748898509e2168c6eb8541141e365c1298a03017a038c08f88490c050f2621083430f4617942cc8c2512c625a454d88ad15be20645218b8716fa0f2c1e48dd30fae2fc463385bf0532202423a88de8af30eb44dd45639a562782278c9e1084227145968e5b12c6282c54d8adf0f02168c2a08bf10c2631542c144e98f6e20fa256c825007e389a1b8c2531c7e13c450685350a82282c1b8856f0bae12b4257c39b13c112b61d789a10b26283c1ae8983140a27fc098877b1c4e1e8c30c8d2b087a15dc2148427121e241c48288231542245c6f58cbf0f8636c466f86f7085b22d41ff4371875e26842788a0d0a82094c5078e3f073627844ea8e270a82282c09885930a8a1d8c29a876b130a260c50289ff0c3234ac21e857713ee106c2148427121e241c48288231542245c6f58db1197e26bc1f48abd07be081463042539c7e1e4c71387bd09e226143e788010d6a0e6c1d689e11376094c1b8856b1aa210b433c437189e20ebc4d0848d09022d0c50185430ad2171c1b8864715a20d441a78e3086e328442b1824c84a71ad41d689bb0f9e0e6c5f089e109e228341d789a1130a192464186ff06e20dac11c839312b2398c1298a0308d215143db86e300b216744fb8d2b068610845058dd70ac602f424a8dff11a212cc138851b060a1d02080cbe1020106e63d286ef0f8505660f085990be203d450289ff1896241c42589190c722adc25789031032218c4b48df1032a2afc5a389430f8e06e405184e90e861d343d288e711b22174476891302f618840668159095a15e2257c0f50b3217c42ae8c4b193e384c50a81e10b32246455b86130be2212c07a84af0252056a257ca0b0f0214d42cc86390b06169c50184af02c1312e5458aa118952fce3db876c97b31e2c2a0876d069e3222588c6190af5) (ReplayFast.packedGroup 6 0xa1c214842705e504d615c89a1075a26ec3c085990bca27844c18a0513fe05640f080f507ea27dc56383bf042208d4507879d117e03142a48d5f12da21f43e18bcf037204d420f8cc70aba1d543a884d311c211dc32f8885101609641778200826b078448188191046246c5fe412587d210540ac89ae815327fc50289831c7e20947138e3914261f9c1d789a10132278401d8a0903fe282c01489cf0b3217945f0804b0f46038c3ce80950a6a15245e28125117e23e44818819017208d41d6822915362b7c411896913ee26ec5078c6f179e06e42108b8716922fc204ac0e313fe28144c18e3f104a389c71c8a130fce0ebc4d0809913c200ec50481ff14161e0401489cf0bca012c15c87a3130a36a424a8095075a127c4dd8a1106e60db41ba80a908361084214842713ee02f4507870d17522104080c0d707c102f62cc85e5190224e4498882315162a846378cc7179e06e457740a98b3217943d184b111f2258c20f8cc70aba1f0c3aa890909da1b3c72286fc812b12541d789a10b32280c2518d23141e0eb45cc846d137623fc02c86a118a500ee71c8a130fce0ebc4d0809917c227840258e27104a38fc4c28095139e02a44fb85630686108450585a31bae15041d68495137602f4080803b023e043c4d788bf0452283c7228a471422258c24f80dc820312542a085a304a63924507849f1c8a284205ec5410b4610844c2812104a615ac50784690906280c06e859d00b21a8472940a98fce1fbc204834d015202f40908e9e81531f9c1d780a9069a102400982a9046a1e4c3ce8101039a3aac3b18c630e1e0ba428085050acd040611a840917c227844d089850a861ee41068c3d16b22b7420d8583087a282a05ec3af01520d342048985117e043c2a2879d1c5e15ac57684fd18c6062434b8c1b15f60a940e8844681530d3420489d31bb2313445f4095809638e450987e7075e1fbc05483e913ba1c7c05c8c4d082e22fc0438c65017a003424486050e1e14244a7856d035e149c3b18094817b20947138e3914261f9c1d789a1009602644f08be10fde02a44ee871f0172313445f80bd14060fa429787011422128c0a98dd7049a26ea05ec9850b6239a42a086871416106c21e40a98132278419d8e3914261f9c1d789a11c4e38fc3d18825015216c405e89f70ac61084505878108e902f65098e3901320d743f383af026a0ee2054ca131c7e38e44128e27009602640808a0f13c20cec3f383af13422f843d189ff140602f44fb813513760894350805912662ecc3188209112a226c4d785d70bd2176c3778adf103a105c5bb8def01521f5209ac04b057238e450987e7075e38fc5818ea9026a26ba05ec9e106761e8c4c285630842282c2d18541017a316209ac0b9081a313420b823b117d04061ae87e7075e26844f089850d6a1c3408081351d52052c57589af09462dec6eb8c4d141634ac4fb4135875e0ee2080c6c5077102660258e3914261f9c1d789a11c4e209471f8135013226bc0ac85ed03c228241cd89cf1d5203cc5d989bb16a60844112884b141e383435a8c2b0902280a04cc79d142638fc71c88251c4e012c0b581410736273c3f38029020227dc19e83af05b604d415c87a3140a27fc1d189bb034a18c41b085e90bb6225454388ad15be25a41db809916c614d42a0895114161b446a586fd0c7e237a04cc9cf067a26ec0d286310bae26140c7803b023a321404c8229141d06961088225141e1ad4615822917fd05063f3839b139e00a408089f7026a1e0c4c2854506ae04340a08323031e08443ce85690bf606943028c630e020b9437486e6831f0cf431885d71aed05ae025839b139e284c71c87e71c4e00a408083af104a38fc09a89a1031e1e741cd89cf13ee0cf40c882b9130628144ff816b01c600ec0868e8d06c622fc2f48895150e07dc4568adf12d208a45078d1114320c72114c64b155505ae1cd89cf13ee0cf40b58089010608a445f823118c6150c2fd856884631e8c1558701046218c41b085d7112a37bc2b48adf141636fc61a42318ca208447048aab065230fa114c9850a8a15a40a085d70bf60c8c04d863118c60a9c6ed416b93ee0cf44c2816b0a8a15a40a085d70bf61814191863118c6084438082ea82d727dc19e88bf02d6175c2fd86050c62318c10882ab0e020ba20c7c04b0736273c5098e390fce389c014810113ee0cf471f813500120474043879d11260e8c3cd89bb02d6175c2fd863118c608441128871141d05ae2b481af035a150c0c7415385722c0c1c541018fce0ebc05c840d189a105c08041358fce0ebc3f783e91ad60e6c4e780290e3e105c05c8c4d020322fc0438c6502021e744494101930a318c48a87b70e020b9c197890c809738e450987e7075e26847138e3f104a2714080804b026a0fa41fe89af075a12bc4e287a31376054c118811f141e1e7437b837104520c9c2b4415393761f9c1d789a106f227143d187ef130628144ff8a090bca16640ff8a0b02a61e045078e9b0dee0bb43e18a0312d2169c360892702d6225c2348a11093e0ac20a9ca09069a0ebc4d086b51976054c73188bf01c60dd44148e6115e508662348d3483ff17943ba87a30c3214dc21e8131161623dc214842703ca243c483883111562a2c20f80f903fd04d610c813513c108661cd804a826b012c71c8a130fce)) (q (ReplayFast.packedGroup 6 0x10642bc867887af0fdc1eb43d984ce12aa169c007081a13e4281808702fe066c517895705d629fc15283db07b20b4c04d414f8912053a3d8c9e11b3227ba0dac61d036a18d23cbc5b10ad51e4e2d0857e8f2303cc6c0478b81e61e161fd8a8c8cff29242c242ef8f460bba1b3c5f101fe0fec33f8367113a2a1c552896917861f2233fc74f0eaa2eda114cb770f5a21da0d1c67f0345063e0c782288f072f64114477f9b2608a23bec83704511d266c682288e872db411445118a2208a239bcc1704511cb663482288e57397411446078c0e08a22b0c5610451018e33f80628e4b2e7c114471f9b1208a2385ce6704511bf655c82288dcf2fa4114450b8a1608a200fc67f003d1b464f682288d8719fc741452f8a5e08a2360cb4d04510c3e18782288d6b385c11446b3966e08a2358cd2304511abe33f87968d5b312411446ab992e08a2354cb3304511a9e6d582288d4b270c11446998f6608a234acdff04511a4e4cc82288d233514114468f9a7208a2343c86d0451194667b82288c9f326c114464d9a1e08a2323cd0d0451191664982288c432dc4114460396fe08a22fccb2f045109b6136822884d309a4114426784ce08a2137c26f0451127e24f82288bbf1cb411445c18e5608a22d2c64f045115e635382288ae71e1411445638f1608a2293c77f04511426355822889e31acc11444c38d6208a2258c6a9045112be3578228809319fc02442758cfe09d2256c699045112ae3498228894b1a4411444a38d2a08a223ac68f0451111e32682288833191c11444178cfe129220ac67f0e6d102633f84a280231a94114400f8cfe1e42003c9950022001c0078e3087a7177c72043cd87da3a621d7c80b075d0f2602c8c44877f079453643b983ca18e21d7c8b707fd0eb61088c9485df0fe41774307934e26f4529830713dd0e9611585f8800b0d843d78004874711341f0439b8ed2261c01b8ccc871f10bc1a983de8717385454643738bca2caa1b8c5b31d0d065e0cb87cc86db1e9c6194229845229a21b1c89f154508a61148a1086830cf41f78360866b0fec5d9432f987206a2194cdbb06d10c9e51a87cd054a066417343238a8216942b4431d842218c2179c33d07990bbe6e1897301ee359208bc0e3022e0da457e8a870cea25a454a42e5890216cc2b942b58b3a01646b442b18d6e2d3a155c351160d0a9e3d385db0f85094e01680c2849b1ebc578423b8e52253430b861d0222237c2f4863903ca205211ac1311bf508c609781db02b508be2f38b2284531fe4535404b9032012a106c221152d08261e58ac30f890806440829c83f7021c65641f9881a1f340d541f58dfe1c2c00641c98ce233ba0e3c7c71a9a1f12096c5770aea04b426141c58d6e0f4a057c1e500a618e4057828a834b039c1a0418f8c8e2e3a0bac2db067a1ebc4a8416f8a9204ec2c2414d829a39aa064c0c90fbe1d44646416b8f5e0f2c5ab816f02e22d820accc1d16d22f320a9ce1b1755053637b8e7a819325e43ef4005876e008c5ab83cb0fae1b5c0fd80c90009052e1db802308422abc1c18b570fae031c0fc8c4e828703540a64141890611f45654135876226fa099c20913d61d4c3f441258842037205fc7af1a0d02f62f887c312da03d4552855c816f0fe41d240a98052285204cc0f916a9025629b838f10962a2c64f40578d3e2c5a028c4970d3e097c19d82db06c2225444d8a9b125e20745be83890d122ddc214842702661914028404b92362b6201dcbbd11362a3c40e86a1044a18fc63b8b77095619aa014ca13130628144ff8e3f1c72209471387e7075e2684025809913c200ec504802903fe273c505812500ae0024054811b005600dc4d7815907ea27dc1a683ad13761e6c3ce8d43012a283c3b18547194e073450189150a4a133a054c243075e268409289ff140a260c4f081ff14161e042cc85e517c21e8c563837713ee1e743b58421015226bc1fa81588153002404381c50b06184c5ac8d3d15ed015e71f88251c72284c3f383af1342012c01d8a091c4e00a44e78125013202a405388bf0f3a015a053c34f1661015e3d187e7075e282401489cf13fe28144c189a113c207fc5058135135e04941d689bb0f0216642f28be10fde2614062835112be15245d382110f36283c05e80f9014e052c4fb81810e923a4c05b8057028605040e381f5064622943dc80bf12ee307c606414b934216645f089e1140a27fc0a5861315ee05940ee81e51745052e4f08343134216642c1857f025212545578e45114628441178d8f140502de10880c503021d2474980570252050c0ec81c7064607d457b87b90efa027430e861715620a445d1881b1062138c107880b1aaa117c39240a78052273c1a88ba7141e15244dd8a091342261420d842113ee06043a48e931a6e015c305812903b202dc0e484fd09f215fc26784951406016423686a1014d02f64ff8a05130626844f081ff1416152406289af0b3217945f087a3017a23e4481881915362b7c411896918de1f1c5e781b902822d245f8842915de20d42e0885b02e90506213825b170e083c4fb81291d2502f64ff8a05130626844f081ff141616642f28be10f46107c6638b990aba1d54501847308ee363c50881411706357c63781dd017a1c9c2138c111aba098205ec8390179050634e825f115225b443e8b7d0372) (ReplayFast.packedGroup 6 0x108e545841e847f17442e9876c823312c42d684230902188430384cb098a08fc12481191d091e4e2588419169d1dde24f879284c31de413040dd8eea0372261c4c30f310f1e3bc83c681931ddc06442098f5208221d2c3f907490ede3d783b683cf06cc0f344258f5e10920d8c1b303610f2634f83c8905f135c417443d8ef610f23b9c775120114663b98518821316cc084494d8ee62c420b7c5a902dd02fe3ba80be849b1dd412649438bf638ea3ffc6b9184d1c6e3fa80a88c5318a43ff45bb8c5216ea307c6290c1d182e314860a8b7318a42dc45138c52144a299c6290a65145e31485168c1b18a430645f78bee1c6a2fac5f50e35167e2cf871a8a5314a438d46018c021c6a3f5c7eb0e3517fe2ff871a8ffb1ff438d47fb8ff61c6a0f9c1f30e3516b62d6871a9283140c6be49398ac6127c251418f847a063a494c593125124d63fc80a89263281451f87f9147524a6098857a922b1adc3fb8b4e829f053c128491386720cf43b687b913f524460c28c8e91a311d435586db0d5118e628e85e90c71040e0818e288efb10843be47f7890216cc3f747e98f1e035406c8397145616123f3c12116891f7e758889710e10c86201832105c11e7e16783208f331e0424f8691002619fa3bfc563093e36a2197c181065d1c6e4128a5c82970cf41f787a905b62f34746863112c62a6c4568adf029502ce059883503511c6635b8b2086e31c842564305860a2a4a120c4fd09f2133a084c48100ce23441b882330482105c41f8541021215aa34bc64b08cd157e2408d530abe15b22e4c32110ce0b440bf81f88b7f0fec2f887ca8b6b0fbc54245af8a4e169456881cc88931514486855e88471dfc087860682df127c0b743f18b4217e20efc16102ba077c5a8439b90020f82191c03502450afe08c832281931ebc21187270191067e1fd8b4682930fbc1cd89f881af38fc220882480ff0a1c15f828880671f7c4fc819f142600cc03f8b3f14e101fe03f8a73029229d41cd8a7107420ed41d989ef07e2035c2d185b10f321e7c25083070b4a1aaa1f8c6ed1225035e06b854319c6140c27f856e81af25842b48ce30e360aa434b407f94e6052403f80190a8a035c1f88ce30f720e8a1f8c5450a0613fc4b0856701c6043408781090b1626c44ec89a707f629c41d08d9f0b5e27bc5298a5b03c237720e6c013055202e40e6439b87f60fe44d880b9138d0c2e30c85be81af006444080d70fcd0bfe6058396856715042b1876c83170eac538414980fe04462268c3a80ff0d641ad801880671bb4509818b00fe137c36f838f13de04441f283dd0ebe1dac1a6843313b2067c53982b3083627bc0048a1314e2259c0a8814905fe296c2d7856b0892123401c803305c21c6217fca750eea18a428b843d17ce294a088ca130316044403f419f8f7a38fc538411185fe1b7c1c789ef0dda29cc1cd89d906760444234848d007200cc2418a610e320b841908325136226f414683fb1ce20d84548866e82231bb436f838f13de29cc1cd89d9056629d43d186cd00120c2c1f885d70bfe296c3e1896312da241456f891d0b921dac0cf8a7114ea1dd453987a30b1606d44c78a1f0b4616c42da8a531462269c0988c990c322c446a584270aee18cc24b853d0221172653986dd0dbe30ec20d8bab14a6150453887810ed90fc64a78d010fed0c2e26f8eab0ed6253c2b58aed0b5e29c2159ca75023a26c41fd891280ff062c50982ff00fe0e6c4ec82b307e229cc08e89b107f61bb448a42b387ba0acc185876b129e25842e48ce286170f7c3b187e880ff0e6c4ec8801085e0c2c4d8811d00fe3404632850319c50e6e0058009069a2a041bb8a2104861c62185c9ef14e629d437683fb12ce03cc5b58a8c8317284c0c582ff8fe629c216bc2ff1289062e3708a1307e2062c16b85031c050b5e08e8a7507e227bc3ba86e1056629cc3768d01129e15bc4008d370b16338c28381af116e07bc0f982a5134e296c4e38719197615b44ec85350a820fe45298b6302622b6a159c48d09fe1c5a0c5c9b114e61b8400580090dda284c4f78a710736123416b89c71cfa1c6c15983fd09ae025c185818b1222245648a812113b124564f78a7512272dac5cb49118c12253c1f042d7891a27bc53a86e10dda0b5c38983ab0f66338c4ec854307f62d8c4b7889f172e1e5c2b585a30b6a0ecc183439b94e229cc53a86ed14c20eac4ec83fb16d624cc1d989bc800f001c1cd4197800e065a193c007064d045e003811685cb001c17241f9800e07e23f8c0070fe124360038e968fef001c3fb47cd800e1f32484c007142d1e0e00387828283001c0a04125800e049247fc00718c10ade00382b691db001c61148d5800e321206ec00701b91d26003874891a3001c638472d800e1cb2467c0071911181e00386068fa3001c3e84167800e059a45fc0071c5d22de0038a34916b001c6ab4897800e35ea449c00719b12206003894090db001c4c34867800e28ba420c00712691186003846088cf001c23344db800e136a41fc007163d137600384dc88cb001c2324697800e1a5a190c0070641135600384d49073001c4c64437800e10da41bc007122120d60038a269003001c50e47ef800e2bf204dc00701351fa64b08ce30e2e306c57147e792c2338a3efc7cf1c4e29c21f8c3a114e105ae1f8816a8f67))))) (q (q (q (ReplayFast.packedGroup 6 0x10a44c1803d1b992afe3b587630a8e15241ef8c3d11260ab444c800c82cf179454589251542319c153816685db1e8c2cb85e504420bb2092c54102492ae630b8d9c8bb317642aa4ab78aaa14ec558c53913c104962cf8124804f08cc0134aab8b620f8a554c45715a92a7e0178126952f0e845264a958b3a26a253fc56d14fe15ba548c61902c927e63c789f89513113469b4a8587ce27c2540c7af0ef929fe2a085b885bb1edc1ac82dc94db077421486d68bab0d0c21087af079617541264a6b8bda2c8a1beca9b120a0df41c44a698a821fb4533c77f093e26b42b185c517a1120e24181210ad526b62b189ac9407201c5014a5d883218845a782110dda38b2528c5410b3e15a22fac5ad0be91b5e09787730c3a0702100c1f7120107f61a180bf076e2d5c36b81fd040127fe0e789fe947f06e43e186f511cd28ee32583590ed924364868376862b177c18a47a78f4a1e9c4704a378ea214ec6178262863f0d1c18f43af868a0eba4d1c3471345280e4c1898493fb084467c49ad8a8216844d649f986aa2c6a4fac4810a820c4c2b585d701c63a32357c6af0add277e13785a5095e24e2133c4f104cd009e32580269397302c4e349c98a5216b408c84171cc926b624f85f9135a2b324e3c44717e527162b48a250ade151450183de8fa71f4c4e349bb81ce26824dac41908ea1aac39286db0c9d1a362f2889511f2258c5dd8e010d1a381a4d6c1d30a2d255e12f8a34922315e435447d393921fe44e2453f819e04c429f416b80ee01d41a1816a8f570e9c4df479b899e168420b430b8b260c2a375c4470dd51ca639084a48b572be42d58a3282d7374c0b54115822a1c5c55989db15d200fa38bcc7f14991b562f88c4a8abf1afc2af46cf90ae05ea232c54508c91b1e44f83408d5f1514241846484cf169413389388d03095c34d87210d02158c51d4683863607a22e4c9b1138e17244fc462595be1eac6978d4a87ab2b7c1ea849b1a96232c3d588d887ab1f4c4a883d50daa180624d88cd11c116262d98a7c8a5706a401781aa8203036408040ad815a18d227dc2570702364425544c1883219da249c6cf0e510df63aa837d0aed0f5656f89050c321d442ba874b0d06352a056c0ad0c650f463b484a4814b056c052815c85ab109c3eb420b8dee28fa00ec7bd07de0fec4e589fd003a26d20efc3511709076e11180f71775070e12c81df12ce03940af81db1341061e1ad839b030e026a0cdc80b08be085c1a282591065059e0dc8cdd0f861d2c3338d0908e62782061c32b01020baa037c19b0f99007605c801d09b2137c5588625010e100c3f8870114e90076201801d0b9201bc0cb80c30a561ee40c281f90106021c082c86d0735030e05c8089035606040bf8625006a255c01582eb054a13ec061809a80df007420186c70f9a070c45b8199030a0a94295816714e9007600e85030a56082c53c806f0e1a29d2037c7f90e2d0076201801d109e200452e832d14e900763cd87cd14d229442eb80b9080608443cf82d5083600744008433085e29e404189f505ce069c1e883d501c639e401a89df0c4a041406d80d5135a2eec44a889d15362a942218a59092614ac30084f90a2e030c2608a3700de2e6411e8a668927175c2fb85c30b0616242d386af146e2e64533841913750b563cd840307ba0b54249479b830a29ac295449388061e7c1938a69034e1e6c01a84fd092624442954a6b8172060416986248f3702e40d38375006a29e431283b30f36358c6bf8e1092231ee4003891094d318142fd852a94bb02e45c482eb05c6021c1568625165214aa52dc5990bca03ec39f874f12ba2f0a524c3f90881290e1138c6c947f08ac0994a3d8af228ee20c84a4946b0b6c5e945fd8ed60d4433f420b8bfa082a00ec01d14f1009e35f8b20804b009c01283688817102c5fa4a099412292a517c80107bd12b631e84ac94570fcc542471789ae137c38b4a09949a1fe45044a278ac6127c2e24a218bba201250ec25f00b20f2402b8213043e0c6418d89009433024c2894a1784be0d0c1e48af5070928463d48aa8941f01941474a0d87f63772505c3fb0bda18c24a4c9490e5128160f88d2081671ee40c280b2927f1edc3dc893e9407081447f49ff8b9e145a4fbcc83177117d62a185f514f927b60b880e5032526ee00e876c86970d2c605876c811b20bc00a81830bf602323c1c02502b91dde2b185410eed1d263a48782814b02940f44931875626ea0efc93103bd071e49881c6847724c411d42ef92620bba028c93100a107fe49881fe83cf24c40f3420d926208320b5c93102d52016498880484c724c413149eb926234ea4f0c931151127764988dd484c324c413041d59262075222fc93108bd10ae498842a807b24c401e49d5926239424e7c93117b9270e4988c8a935f24c471549a192622e8a4ccc931174126564988db8931b24c467e49879262334220ec931083907a649881e8930b24c467949839262337a4bcc93115dd25ce4988cb289a724c4269480f9262203a46cc93111b1239e49888e6902b24c440a4831926220c2047c931011d2086498882092cf24c45ae48e19262238240dc9311035257e4988bc6920324c45a843c5878a29323ccc0090026092a3a3c39913e1048e0c881228d131fcc639460795be32722e8c75306fe1a222e5c5cb0e8d) (q (ReplayFast.packedGroup 6 0xcbc479407595e229e450a807114c629c43fa8a770f461ff401887d30d4228cc3ba8a2304f21a6c12f825904b6095c02089fb0686108403b813f13b601d42eb82910caa1bbc37a815711be239c05f885d110e25f44ba829d115622cc43483cf155e033c68e415786861dd430b824d12fa25d44558869155e14d429e8539025229541f88a4c827f0d040a585db098d01de2108775148e0fd44b188ad15be07f203aca1513f61ff412f825700ea29546958b0280eb26cc207832d1272127c34c87690b4a12ac6ec87070bbe1ce457588b7056e05f40d4403180e2298c3508a3314e22bc453c8a1504fa1a6c12f8257008209dc15c81df13b6070c3fe87f514ee1bdc18a89a900ea00c44fd8421036e28aa03ac25704be1a6c5788a7900e2298c3508a3303be276c13d827d14e228543fe87f514ee0c544d486f70f461dd451183fd0bda07845968b0f052225bc03b807508520e0441189a101ca055a018c34d142a10044d9803114aa24e424f85a509561c1c39e83771bc6093a018c34d14f2285420087f514ee1ff4511843d03fe106c526811f157a04fc22b81af08160f7c018820511e50c561d48a1484e710841f98152836f06dc4b141e38f46078430c85931c1d058e3d1834308420fcc5578163079504fe53c8a1508221dd43b087650eb20ea449c84a3094a1a544d48a55092a177c09888b703c606a41bb81af0ba62a6401887bb0f7e1354042813e83c7038c08f82731499070e0ef89db00e2298c3508a3314e22bc450a869b04be070c4d986c914f2285420885d714c6095c1bc87a30dee0c5420d842113f60d343fe87c312c6241456f837b13fe0ea44d48add08a629540f1893888a71dd430c85931a961c8427d437b87c2256c3b084a512721c846a58a54862b298c37b85d70eea0a463d18a150ffa1f0c4b18adf17561f5c52a8721093e12aa0dbca9b155e04a456f83f30f461dd40a98bf1036e295430981e38ece1b020e1ca71142a070c1fe86c88387077c4ed8af114f228540c885d700e2298c3508a3314e2288c13e827b04be096c3fe87f514ee18343d186f70f922c3c1d4839512de01dc03a89a914aa208c2c981c283bf01c45388af114f228540ef86c8808f16943b385a107e20e5402341df94c605ae19d80b680e301c453841058676282a077c4030f7207cc2fb8185035614ac041810480e3285403887fc811b10043c6407195e229e447487a303be16f426f84d704be10643298a15144609f413d82790d36096412d8257008203bc55687d306f627ec1f9816b1366104404681b71112258c16482cd0f960a4403885d70bca293456a844b08a60c5445b41b795be1df464e856314a902364d984190d362ab43e9865314461bb437986fb10521aa426088e10e0e00e475088e5011a33b4351416b88420d0c3d187750bda05ac4f586f30df6238446f88e50fae25f44bd88ab11661a8c0f18aaf1c1606dc40a416b87e610843e5896312de22b4446816b05990dee3e9841908020d342548ea1098219e41d483770dda11a44d480e31a6a293408f8621136628cc42983fd0bda396442540ef88322854511869b04ae276c19d8a0b136603bc2fd837b16e60d045dd83610fa627ec07183e9121231921bdc5bd0eea225456f84c713f610141bd44c7950e25a444a88ad15360cec3d1842107de2f342da8aaf0bd226321bdc943030a184c5f88e4b08361c844ad84a481df276c19d85bd09ae1064329869b04ae010452685e50c620fe43e9870d01de129c6c540ef949a288c31d86a31d1224f41bd80ef098d0dee19d85370eea2eec44a889d120a1894552855909d618020efc69b04be095c0ef8a71058b10646548b4f15f9077e538825f04f22bc453c8735149a23a41bd8a1514461a6c02081df03fe00fc4d483a913b617841f783f9136627ec3e981ef0a5e02e43df8ab3113202240d3818109a9077e654825f04f22bc453c8735149a23a41bd85e50f461ef420c8653142a1dd4511869b04ae01041bc827714aa18ec2b186030d02165c25286950f7e2c1c55688290fa61aa42608bfb11fe15240ef83a90f7626a42dd82c515be392c3eb8613083620e456e83dc960f29342f2837913b60cec505863113660fbc1fc89fb0fa6226405c84d51d2a0eea1bdc5e50f46106450a87750d360fa401f87c714aa258c2b1868115be1df43eb89fb06f6100431889da96070ea44d44afd8d522d0c34a85c10ac6128425548ed8a8629f211bc2370fa5189e74086270ed615142a1850311d926ee13e815d1bd603dc4dd46b38012004c00a86b304961c4c04484130d5213f46578d1a95f70d04553caa70b69005e00b800d002a118a57cc9fb15eb35241a04af39722276a578cc0714e22bbe3f68a1484e7163c1394aed955a1f4a575c5a508cd1f6e3bc8de0847b08f43e9474f875600a230dc4d509b6182a0d9c61b036618da1eac61915be24146a58ab90fb61d3c3a683d50ae92b8e4ec89da95b70d0c2108b5695af37d4056883093b338d44ec4ab798561f4a162c05910ea23e44b180990f861f1c37686f30df60b0c16286a9050611a412c8ab691a310644684ad18a4e15e44da48d38bca1f0a437c7750852260c4d08dc089730164350859b08da21bc25c88d3151624945cd8a3692cb25943194acd865a1f4a565c4030fa52b0e6f5825f0ef20e241c88345084e) (ReplayFast.packedGroup 6 0xfdc15a463593aa333c3d341e7832e2adc33a8959006a1fba056c5e50f46186401f8b410c6a02b46fa83fd03cd205e1f787ff8e9e27621e3c4210f5e0f1a3fcc0f31cdd1fc644e8aa51c011f9e1a089fa8fbf164c3eec0f31419032e06588648faf0adc4de45578d72320a076c53b01da155a025c04b1a611f4e4a7860d0ad91f360f08ad91a9e39da306c0a70c1a0dda357c6af0ad11836121846489ff183433b42b989fe140c2b3406f80de1f4a067c0cf0fa506de0db87d280ef01dc3e940ef81de1f4a046c2b901191e7e55f87d28f3333a43e94795940a1f4a061c0c30fa50ef61de87d28f1b1f7c3e947738fce1f4a2d7c5af0fa507360e687d28ecb1e7c3e9474585721e620c7c18f0fa51bf637e87d28ac315843e9430f861e1f4a003c0070fa50c9e19387d28a5f14bc3e946b18d621f4a368c6d10fa51cf615c8e7c85a70b4c3e941f983f21f4a38fc7f10fa51c7615c8df68e270ae46fc47119d4a1f4a053c0a70fa51c3e43887d28e1b1ffc3e946c58d8a1f4a382cdbd0fa51c0657287d28d570ae43a2469597ca1f4a340ca830fa519c660c87d283db07b43e940b981721f4a32acba70fa5189644c87d28c1b19c43e9460193a61f4a2fbc91f0fa5178e3ca87d28ba330f43e9443f857210fa2d2c2b90fb915ee47187d289530ae425445379b8a1f4a295c8970fa514466a187d289f728043e944eb90ce1f4a26fcc370fa5128e5fc87d288df20dc3e9445998621f4a229cc210fa5113e5c487d288272b1c3e9440f90c21f4a041c0830fa5020604087d285b30b643e942a385461f4a167c2cf0fa50b4616887d2855b0ab43e942df85be1f4a206c7050fa5100e15c871c810f021c3e942a985521f4a192c3250fa5092e15c824a85d30ba43e942e785ce1f4a044c0890fa50f4638987d285c70b8c3e942eb85d61f4a1e7c7010fa50e4638787d28487090c3e94247848e1f4a195c32b0fa50e0620987d286f710343e94371881e1f4a1b0c74f14e10cce5be8391025231442e8432f8bca2a2c4928c291c010cb60298ce68643097c02c83c9143a015c109821f07220c6c18c880b148a206a18fcdeb13420c36437820e85f303a45f642e196121f4a15bc9d714e10a9652981ff13dd0a4620d8baa84fb23d45094279854a1f4a084c6bf0211093e17087d28293052400c42058676081410a8360840b0cec1b08a8d04460812122c76716721fda0e4c1c90fa5023e0478890840b0c7c6b741c5838a1f4a0fec34f1bf907ee24f86aa83832a6c56f83830fae095c1b841bf868625420dec2450fa506c65508a8b08e630145e741978e1a1f4a0bec7590ebe1d6c29382b314a901be05c806f03e222dc3e68197054a06040cc832111fe253c2b68763145d01f656f8a9b0c3a10a40de87730362070203ace75013500be1998740803b00bc0be801d00830eac4ec401d837e05f403a802f15e209f413c825f04b601041bc82770ff21fcc3fd81fd177601f444a889d15be2e0c5528a4b0b3233540ae8cff18de0e0409589a1040a39c438f8a730d0211040fd801c840b208449d84a70d4507f6017817d037e077c03a41fb904224ec0fd846f0d4507ee16d8b8d0e9a1f5a03ec2791776226c547889d154a2e0c0df817d00ea0544017827d04b6010470e8599198e05840ae85e308b233fc63781e1025625cc41889a10c8220ac23b866d102e1bc403e41df81f638720dfc17d005e0eac4ec87fb1c4e00bc0be87f9143e097c0df817d005e1a6c0ef85a30ff239c420c8451089a15042b8833b00ea09e412b8e3f1a2a04144d881fb06c21674288838104be06fc0be802f0d36077c2d187f91ce21064228844d0a820cec03a82791c7e04144d881fb06c222742888b83085226ea0fdc3f907de05243e989fb0066235467489e30031077e0df802f02fa097c293869b04ae128425184190ff239c20dfc17d00ea00bc12f87f90fe61fec1d5844d08a227640ef8495093e06fc50f81fb14a506fe19d82db02fa01d45788279145229ec52c801d0262164c1b08895113a24146518b830af606fc4dd41fb8262164c21e894d0852243c41189ba83bf00bc0be87fb0ff2097c2938af104f21a6c12b804106f209dc25589b509461d843b484470e660c341ef8ddf067638fc7138e37143e02dc0e1c105027d05f6014802e80eb01d401789a702af0ed40144075805e00a43fc802e80e314dc3d186190b1a2d92018c151077500be13c8af114f201c45318a71142a1ff43fa8a7704ee095c12f869b0eea1a8451980310fa601d406789b3020a276c0ab832d04fa05f40178a79142a0de422683a9135207840e18a550b2604c46f28ad8838724e42a487610e222b744ff86c0805f100c541802f158d05f650a87f514ee1e8c3fe877504ae1bb439c87c3052212ac4b1849f120a2b7c1d48a5508a626a2017ca8316120bac01788f2819f2854201852f065a02e4067817d036e1efc0c287b9038623cc04382eb006a069a0e1c40306b6358c1cd84330862213c60c82f91c2106de201832d01122e240db8e11021638820dbc32d08062e2404480b911e623fc01a8d6705a6069a0beca1502ae100c29787f514ee1bb4387873905221efc20d81851a6e256c1e840cf88060cb4067415788061fd453b87fd065a175c2f685e51366293403b80cf864e22dc2278739180101de05c8bbf03f6))) (q (q (ReplayFast.packedGroup 6 0x2b8c4ea8105185a0b7c0b2872913f617ec0c281f8822f1d743ad80b5142a00d434d869d14c629c42408b4f1642065c3848ca9042229dc1a583a90b1216cc6b98ae30bae0fe408b434b8bea1d6c5908211169e1bb43ae886704ee26a41a58e8114fa02ec2fd84170e521e3c4f8810515e50d2e43385f50422168452a800f07322b8c1fc830b16c61ca44b7818d9302227c3f340b582ae00d42d889350d3609dc0548e3f104a2cfc1d08451089a27bc00e80b50d862cd420b88e513ea27ec01983931b0a1d843258101003102d649a89ef02ae269c2538867016a294c2c9843d0262109c51a88a91706235c48e83be816b055c2d8854114cd00d601a8a71016a1fec50940b5806a26f4538852702ae273420c8867190e1e8c34d8277015228c44d383a1167e27bc568833b09421144226879d0a8202d41fc8c09056a087431888950e52175c3be8567194a22644fd40b5931e287c2938419016a06344fd803309821aa43cc8237090e13ec23042fd881a1e620c6c541016a27ec3dc876d10da12341238678816b15040a58a5f12e500d643389cd190e1e8c34d8277126a02a409b8419006a1304354821108d212341a58ae30ffa02d439085c11686150c0c6891305fa22d44da89fb094a08dc230823f14aa352c255c6c712f9129649a8ae3042228cc13b87450e5a125425083ef05b6264c51183410c62225444e8a8717b622b456f888f12d226a454a83b71c9637b402c8ba509650bf60c689cd0d3624d409b80350d5209dc054834b016a17045a185bd0bbe1ff457184c1042210645118c8710ce27c4392810509421ca42fd88b700ee250c5e082b3098e13a44fd4077820a1ca44c98a23027e0e0403b89fa831b273434d8935026e00d4354827701520d2c05a85c11686177c3908867190e1ff457184c104221e8c605817d13e218646a5801d020a05944be872913f6227c20285fb116e2f0403b40b58ffa1aa424384c1016a158c60584a1060a12aa05ac6a9090e1234260841908ea12942508203060a1504230824b116a051456682b30e8213a428980b5012208fc5a185170dd20bf42fb85650702063211fc1450a8208fc2e580e10aca0bf21a5c0a90ffa219c4e68935026e1a6c01a84c104723584354848d08ca34cc750841915da02a413b834b011a27ec1cc89f1003a181c548817c8c0f1db411f87250b8e0aac250857d0ad10d2e49a84c10d52121c5a182c50b820e64182c30510c22a4a01ac9cd126a04dc20c80a910ce321c3d1869b0dda065c654872b0e7200d433c89430696181c33982b3057e1ee441cc3f313f519ce20c89350942295423a84ab1816095c42842bf8a8628cc2b182b30b96171c15f89a9152a016441c46078cf2159422883768697150c20c893515c60fe410e84e712de227c60489f1181626d44e989fa806b150c376841904ee0844339824915c60fe45b1896f113e30244f88c0b0c8e244c01a42498a8610641248239011a34cc6b089fb0ada0fcc2eb85c70f961db41a5896302fa181c4f849d593e22b8c1fc8b6b1781214649a89f110ce1ff430c816513f62af41d484010e5226a41bb85ed01c61f3241cc5691072038c08f81290e5217b40f088510f95274e19e8d2509cd00d62a18ae304960fe401a8cab0ad9250e19c89cd190e219c24688b51a6621b44f88ae3128627ec00e842107f230244cb8384939b39c449a8a330d42298a4dec69f1461253649a86d289cf099c34983f9158907ee2b181fa805f14b401743bf8c3225341df849b008623340ee81b311de139a4ddc6050112359a4dac35319e126ce2fd872883831d743b387af038126c61fc8c0892e72a8c44a80dd8842037247bca4f1382295c4d589f301f6087447b8d87177525661fc81a506d203dc681472b926a1ff450a43d98e560f642b184a08de31904378866892931da433a848b1b15250e16d8775139924c64df891f926a1f5a42ec11f0e5105de3d183430842341422e817710ba28fa484c80107b923d61f9837291cb15042d08e8091c724c44df4169893e131426485a902d201a46f1837691ab37d44a4427d84fa1c6c4338157142a29dc3fe87a30dee0fe4469896f113e0e7c4f88c09026922662748a3a912f0fe410e86308227044c39448918e52119446a486794f224d453a483587021ca2102c96312de2a6c44f82048ce30074102450b890a142a2ffc0b90e51019e2d4856300cd0a8e2ff872884d709ac1518c42865f249454585e5065e15541138a3683e707cc39441d18302358c41a83e501c209e40e886708e53219c4d942f384ae1ca214ec29d05e522265658cef05520d642748a2f06560b8a278c34f16350fc6116863484cf065c349416f8a820fc2033c4f100ce099c0b7883e90e322ec473458183ba25e2190c05905f20c82219c5850b021dac3b1854713fe0f84219851690cf24d44d8471f926a2ba234ac3f907de0fa4169c935135227ec0f780b90d2a2acc23788f3010e069c0c282d3001a0f3c38f446f86b6060438281a701060224400846f0f7d1a5605c8ab317ea1a52215c45d0c2e37d4215442d885a260a430ca190e81072611b81c890af04843cc87690ca9213e1a8810f0ca920de25385b8906305dc42b883090570cec3d8482187f611023f7c90f120e227c55082ee8f4f03ec2f883fb0aba2b045c543f787fa078a15ac21d03c2) (ReplayFast.packedGroup 6 0xf434e8a630d3600d42408a7116ce219c0378a150a3614a429287bf0a86011c3fa851114ee1e8c6c18d6111ca3a042b68a550b16175c2fd86190e520ff44b2404789022d9c29287bf0a522b8c38d8a7700ea065c55b82b1042208dc12387690fee26a4023833507d20fbc39489fb0bf62efc059407595c6150c13b821d07f2011c4d4824505ca2ce403a8588808f2b8c2a18481066a1ca42fd856d01c62efc1b4864b150e2d3c4b48b4a807b02d439a80b5023229dc06f8867006a285401e804707522b8c1fc8323022a298c0888b2c822b32a43c940df90ce02d401a8047135a295430c803d0646046453b86d102a2219c05a8a1507520e7c57188fd13e200740b2810508a2047a023c03d0646219c05a811914ee01bc50a80350d3609dc0238a550c32037c08b811507522b8c47e839f13e200740b28105025b17fc4fd411f85a61ca208ac0b5142a00f41d480b50d3600d4191803d008e295408c8a7710ce045450a806f04ee037c08b86190a862b8c47e811f11e604b40f68729073e04144f8412d90ce28541cf89f1003a059408289fb0e522b2c43687b903a1047e2a18b38822f29dc53186f70f460ea457183f90f8a04464b7889f12662f7a06fc5430b66106431086d1075223b446e80758496171c103876c808f16cc24f8777008e1ab431185df008a01d201ec32300de02d401a869b04ee037c2a1803d093e16843bb80470d5a24e431185df013614b4266805d0222004c34782708223127c33f89df11e500f606f85bd016a1a6c4338035142a01bc08c8a77064626a41248a630f46288c65e8a55007a186408b8ae311fa0dbc18586ef0dea1ca43ea85fb12fa063403b40df81be02d44d48323023229dc0378a15006a219c34d8277135a32f452a803d159a047c48b891915be2a8456687a31a961c843a085250f7e1b3430c824914c6288c088853d0faa1bd45af411f8b2618646d88729023e1efc2e0852f0e861d044fd84bd0976146c695863313e2175c3238bbf0add047e23e89ba82232b3408885930c3209245318a23094e15dc2ba8131092a126c4f887430dce23343df863509c614941f487410e420f5448b8db10e520e64044814f089d04462c986190f46264c511890515a6245c4bb87d91bea352c39087410a36149431b863303661efc0f285db0bd21b344bc403d816a29542c988670c3232f408c8a770d3600d450a806f0646092453187a31326288c25386f7044204441cc89f1003a10f4098842708520df442489171246258c6f583bf0f860a9c40a890f0bd2239c4558641062e0e2418f866d007a1e0a088c6f70b2618643d189931446044206fc0b5023229dc34d8867006a285403783231352092453187a31326288c25386ed023e26b465e8a550c32164c65a80df02232b8c05b83f9074a1fbc3aa833f0f8a04b44b7889f0049037e53b8a63196a0fdc39481e313f60d34148840101be100c2838aa881bf111c36f86e107ca1db408880df1d55078e1398746823f1bb434d8867006a02d450a806f023229dc19189a904921c741b78117816a285408c8a770d36219c01a806f0646092408b811f13f5045e2a18323016a046453b8a15006a219c1a687b9022e0e6465e8a5513e2007415c411f8a8626a408f83950bf6295439483f503c5047e4d4811f0e520fd40f18a550b4229a44ef88ce823f047c1cc8bd113e234ac52a436f95c623f419a87290bf601dc4c08afb13f5092624084190c421e4c36886ed195209242a18ae307f2244c52e4323816a29c20a9c207177e054a08cc0b5023229c20a9c0d906de0c8a08cc0b51991045e02382b280df02d450a803510ce1a6c08b8c0b13e2007408c8a710ffa1b245388a63181627c40be87590eba1d7c4c98a230f46054c03782730dee27ec1c987290bda0ff416f87c3135225bc44f8c0906950e4e22684051a6e0f840bf83930b820abc017809a87271efc0a0860513d2359a037ca7102a605f430c8c0b13e21dbc3ac875d0ebe09dc15c83930e520e0420689a91a5627ec297806f036e1efa206c38113e205440b282d287271e8c4c98a2305be26a459c839312c62b7c64e8bab1a9627ec20d87210a5e2b2c0e683df005e1efc26a8279030d0e4e0cf834b87522b8a16fc5ed0c32164c09887cd087a36c407880e50852245c4908a9b10460c7a15cca630f4618644f88a230b7a0b7c39482b90dde1bd43ea897512f62a8448e819f15c60ea44d485931b610b7e4f88191070217ec03b86011ac202cc0b289fa82a71ef460589f102fa1d643ae875f0dda054c38e82b90e520e042fd80770c0214dc6b0868105be381203bc729070227c44c98a2315c623f409f807700de27ea15cc7a30bda1f0c4b18adf193a2eac4fd841b159617441f0888116721dcc4d4830b15c5054e65a86ed14c61ef460589f102fa1d643ae875f0a9e08840a98403057225844ea85b7023e26a41fb872882a709cc4fd86ed0f461b8408887290bda0ff43e1815312de106c44f83df181210045714111880a0442148c6ed0f461ef42eb85030c1e1f0c3df840512c630ec56f82908233302c43386210f260844376834b023217d43818c2d13aa29da1a5ca1510ce23a43c986ed0c42120460589f102fa1d743af87bd06960ea40de8239049226a46b08ca91a5610f42b689fb08361cf42008c3a86971864376821113e2)) (q (ReplayFast.packedGroup 6 0x8dc1238df308c213f409f89fb008b06040fc403d8e52219c3fa8a77149a00f4571804513f60e0c4518aa111ea1ff2022c419069a2f5465d8ea1011a042c0c08ca90d52362c6f9894a807b29343fa8a770676225c2f287fc8027007450a8867007a2b8c0228729080a0e0400989fa808b00f4571802d07d200745268a71142a219c0228e9913f62a1c203896900e229da01ec3e914e2285443387f50822100453b872913f600f44b78071968e1ff201ec01d11560e0a004c03d001229c2022c383132e0f3201acacb07bd004e1c189971701002601e807113e2007450a80090832129c329802d10ce1a6c13b86a31276230424d8013006a295431d85ab093e1ab434c831115260e1c3df85470bf204f40228ac9013500d60a889f10eea29344c987fd0b1a15644828ad3122e25dc0528ae30fea00d435840a58ab22b4c4bb8905122e243c45586190b1a27c43ba899310e60e0c39489fb080a1fd41698035815a29da009c4a70012194c351893b1182126c49e8867007a01c44f88775003a00b45268a151326288c34d89a9002629542c7813118061fd4487890714ee208c4558a8b03fe0e241078e13068a10a42138dcb0149004e4d489931446106443382770ac6127c352870b0e4a004c0fb8a770ffa372c3d1803515c613dc7308678806b26a401a8a49104204b2042caa7154501c606080b50d36002401e8085142a129c329802d10ce1a8c49d88c10936106452a8a4d00e2065c3848a77020e19e47508ae307f200fc3fe4107890a23cc39c864c80e3130435488ff0c9a1ff438d872100e229da05ac03d0d3600240428a55181600b45268a150832129c329886706ae02d424a80c10d4624ec46481170a961db408387fc822f10643088ca9002a1aa42e084bb08aa1d02083c55915a625dc4838aa10f4231e453b80710bca2eac18084930f85030601e8a70816b00f434d8009010a2954605802d149a285443380b514e102ee1cc8ae2816b1a6c20c84750e42129c32986a31276230424d8c7914ee01c43fe40859816106424f86ad0dce02144798ae10a92209c3b685cb0dc62c640fd408588321ab424f848511a21aa433c873b1bc500f601e802880df106448886790dda084439f403d8012055c49a802d04ee38744d3874f15c60b6c1d089ef0c8a021452940098152002449a8cb9007a002449a80a9005a38740ab89a70d361d3c57187f314e6219c3b8801d010a294c06b881708a201bc4fd40858676007407d81310b1e143414088a080df219c3d1893502ae269c07d898f143e1dc43c085a70ff6113452485e50b32107c3cf8e410aba1a343a880c1153624bc2148427146a04a42198583092a184c345872300de2aec0ea836480df13b42728dac807b02a4004802d1c3a24d40ab89a70e9e2b8c07d8a1f10ce23e44818a9b113e208c1d089ef003a28d44a281db1776109c10a89010ff6166463740098152219c253802d14462934538803d0fea29dc03787fd00121bb40cb8ca90b7a021475080bb020e02d4581410790ce00b45268a7101521fd453b87a311a6258c54d8771073227c400e8ea7073227c401f8a550a8e264c4fd834d07521ee41bb89a909e20c5c059870681770fa41fe83f30e5227ec1a68a88810b02141f483f3095227ea042c54b10ce1e8c4698963153616f4511803f14aa02144d480b5095227ec7538746816b16643d188d312da24744b4881912de218c4b185e50822100439489fb03c203d4721822f032a336c3a880a31cae2012042c3510b56041c09d8c1313fe0382004c86714e202a401e869b005a1ff422884f71052113422b83a913521fd453b8a4d1326288c1cc89f1016a00241fe83f515da07144fd8761020100261a8800914ee1ca438381c507e627ec0c08d3708161c4c0d380850c1502d62cc80c50bca1e8c3e3896312de2a6c4118ea713f602cc39488bd02522b0a059c7a30bca1f1c4b6891d12c625bc536886310462a6c2cc81e101ea390c2ee8d5b19ca37c44cc80758d9e260a037ca7101521ff401e80a90732219c53880a9007a1fd453b869b0eb62bb43af87a3005a29344f8806f0dda1bfc65488d312c62a6c03a8ea10cf211a40598ea713f502ce20083a906ee38644d44075802601d44fd840103121692037c75b0c222bb43ac875f0fea29dc59384f700ea27ec046840100de1efc01786e5089a0f7a03ac3f306e6258c54d8ea680df023420087bf055e061a01ecae3005a29c45268993144602a443387710da61e8c01e81510ffa1794023803f0f8e258c4b7839f1536227c33889f0808f054434a871e807b00b45388a4d01521a6c5718277135200d44fd83bb085e1ff45248821032e2b34565872908b21c0429280890e82068c1734035935233843fe402d8d3600d405a8a1500de00f434e8a6314e2011c3698481022e219c0598ae30a9e00b4189841714aa39942db85ad13520c2c39480750562266c6cd4075832e01d4654402d90ce02cc2408277023200b403485b3122a079c65480bb0be900b6240802b005a2adc6a980bb0b59046643380b309022d9c04984150e5600bc05d8196822f1e6c26440bb95c612045b3821d00ea32a43df82b10c0a09143948335135102ce2408b6704ee0ea43fa8d83135229dc6b088e5082e29544e480bb089215b405980df962a1ca2059c99314460b7c3a34047816a) (ReplayFast.packedGroup 6 0x5be0b781d30eed01e637c85eb00f211ac27a43e5884222b456f83b715b6374c05f8299100e251a1efc7ab15c50f5604181aa879b184c09486c085a306ac16883dc878f125c2ca84b4878326cc5864065899613140328532877f030415481b7030a0f921dec59517dd0e562048a64872716140e9c1d306450e1e5458da313fa1eb21c0c59b00b2345c5c9437d83021c121bdc76d0a9a0f820c8c1910c1d022e0c8808a834f069c39441ab83561ca20d6c1ad0e5106a60d4872883d707ac394408381061ca2043c0870e51047608e87288237046c39441f183e21ca20f7c1ef0e510dce202872886971044394410d821a1ca2085c10b0e5102260448728869318143944185830a1ca20cec19d0e5106860d0872882ff05fc394419983321ca20c1c1830e5106060c0872886671f3c31443278f9e1eea007c7cf001d0c8e3e7851686431f3c20a431f8f9e1cca18ac43510cd0c1e21d886686031fb443342fd8fca219a172c57310cd0b4e3c3886685731e2443342af8f6a219a14ac59b06410a460da8ad6851b1de4199407d8eea01f206dc0db0fd10a060ee86d6824b1dd4092427f8d3e287213ec77b06f908fe1ab823e84f70d0c1e342738e9e0ef2138cd75138909ae2138d588493169c261422f87f61fe20d8c5ef0361082e1ac85ae840b0fbc50842018ef2285a08bc5e7022d023649a808c83f708dc44441f9846e13fa0f6c5390bb1079e3bc8ace83c71dac48641df8ebe17f20eacacd0b9107461fc820a839b166411741cb856e0c1a02fc7b900bd02f63db80bc838b08dc13541b786b207320d9c353139502662cd8098835f1d3c36c41a388ca22fa0cac64905f9063649a8cb483131adc1c34177926a32a20b4c74f0d0105862938a3c82a71d3c18a414f847a2eba09fc2db040904f617d8c4e827728cc49a8a30826f17cc279412d932624d44c7411f935224d44d34119944624d450f400595be22b419e83ef05b60014551411781ea07840ca4107873e0ea41d889f115c626c44df40ef840e153c38b81528013002453840cf89b220ba060c37b0e5102f615686ea8173084413f8dcf06ed02d63f58866814b35c43e24095876e20c41e5406f95c62a344f8405d8442190c14a834919ba20f413d82c8809b1dac30640459a6e1ca2016c9a10509004e0d7872880132bbc0098a15008a26a41a5804d0e52004c02289a90012298c538802d149a285443380ff073e27c45de8a8712d21ff40cf86c8809b01744fd8191002601144d4800914c629c40168a4d142a264c51188670e561fd453b804d073e27c41d48ae311fa04fa02ec013008a26a450a800914c629c40168a4d07821014169804d875209f4571404584ee00240098a6314e21a7450a89cd005a0114571806f069a100404a86c90f7a013429780a50f7203bc0c2805d073502965668cb50f7e0c9c0db405d83221b6405c840103e21e54229846f00ba186a026c867002628540048a6314e2011404a86c90f461a6c01689cd0d3a01bc05289f10eea00745718401149a264c51186f7044202d452a87fd0b32023413287c308d2195c23b896312de268c54d882310fe29b418f844d02521a6424f834d144609dc69b88bd0f7e14942648169009a017404e828311e60c6410040b593e2264c511886703fe1ff204ac013005a29c402280a513e2293450a8729016a295404a87fc816b00240098a6314e21a7450a89cd093e1ff44338013142a00245318a710d3600b44e686c90f46293439480f51446129c2cc808d03c202b437786f50167197c70089031032208c48d8ce5144229aa056c1e10b3203d405e8da308d2212c48c8161039629aa052ccc115c501be0228ae3002628543a38013142a00b4526800914c629c4037808d0b3227ec34e8867003a0e0c45188a9114a2a2c550891d12ee01c42ae865f0fea381c53b408d8bca1b22038caa1151622bc21083430eea16643d78993144603d407c80e900e221a42a886c917e2330c05f81b902ee0bec11d40718ea2190c32086571026270c2aa406f80261cd2022c01314e228543fe80090026298c538869b10ce273450a802d149a1a740a883c50da600f66708a49007a14bc4fd403d8b32298c112827705b6264c51184a70f4617946708a49104211041b28a5b0f5a27ec566872907d21bb437786f5123225d405c8327036e06d43df80cf05ea26047474013801200b413b893502ae284c3a78ae3134e077c70e8a61051a1fec2cc8e3f0742296c4f7865f0fe22ef2004c013126a055c50987fb134e01040168009002624d452580fb06ba26f420c88670d3609dc01e87a319c22924410844100de27ec39483e908d202e469a86ed0c9e362c47f876509ae136419386b2807b38fc009c01313e200b40048a71142a04dc433869b0fea29dc5268a33073e0e644d48ae30b361064395881f14923384394819704ce27ec3548d8b046e091c27e88ff1be60112009c00914e2285409b802d0d36007400987f514ee00f443380a507fa29342f887a3083201c43768ca90f92258c4b78a9b113e0e0c60489fb15c60d340468bd480e3219c01e87f514ee02941fe8a4d132628cc03883a90d261aa44d48ea108d2166c062872b1a4e02ca038c7a300e102963d18a4d0d6201c655a8ae2807b1fd453b89931446219c01e86b115c6065c394841904ce1aa46c5872b0422)))) (q (q (q (ReplayFast.packedGroup 6 0x1b426080251326288c0a587a30b0e0f141ae87751a6a380437786f511f2240c44f8a6d0966086c32d8cd700b9016e2f2843b0b320cec03684c10eea1e8c106821b0cca19744698da312c625bc4b488a3109624644ba89a314da206402d822d100e079440d898305ad08362cc84c10eea17943d1843b14b61eb43778659114625d4106842705ad08362f2843b0b320cec03684c10eea1e8c239820904361994469896312a2268c55842098b3217943d183650f5a212c48c897502060bd20e0c599038234d4700866112b90706331865f14b5031e05481c1018e26fa0e0c0a90766140453b41bf84f20f720c5c45707a905e628c838c82d70e84054414d876602a2069c0bf13f50336356843512720c4418f40c78fe62702058c0a900870ecc26689b8804b010c1b080248087010c39540958f5e06fa03cc49f15be2a6c210824d155e07041e6405d901e278442d817901a5010e01280a9031602a4012822b126a02c408f894d008602541048a4d0bda10ec26087a307fa05341108b2d12d2249c4b7882312d6258c1fb8a5503c21bdc0968119015200941bc877500ba27ec20080cd02d62f2c378866f0276016454a885300f211c40af8ae7018e143a02ec43b09820ff4596896f111a1bdc1108c6b12d2249c4b18a9b00ba257c078820c841317b421d84c10f460ff40a68b2d12d2249c40c893507ee295437b854f07e612bc24f80ac812b24d405487ab0049010e260894d0f4610ec37b87bd126a02c408f812d023202a4012834b054208841328a4d10ba0e643d88297012a2d8c3e182a703a6175c2f48209008621d4491832d0de219bc46c8469130615b421e8e6c808724d4526885d06960d341bb84c10eea10ec11087a3120a2b7c11a892d10fe29b4196827d0ae2186421e89291bea106c021883704e109f649a8a4d10ba0d2c1cc84c114aa39b40b5856d0922115c009423584fa293421d82210dee13046a3866f0ea211a411a8e6d0ad909f6526858b0b2639b42b44209949a10ec11084c1139a1a84066816b1092248c52a8593087a04c421384291bd620544bc88c70c8219b423c804f0f050256526885d0876088426086f712c625a44828927012a0d340668d470cde18f43a88469041208d452a8e6d02fa0acc4e3856d0f72132a11ac77504690826526858b0b263282066c4c1139a00740b58a550b26186413e843c812b258c4b78a6d10fe2b7c4568a9b0eea1e8c3de89fb03a60d0c210820907062abc22e80cd003a0cb404a42978876088426087a30dee39ac54e8b9d124624b449387270e460c6c5368969102a1f0c15385e911cd099601280a9045624d4260843b054225341768a330dee1e8c4698969124e39ac40c80b1023e258c482896d123a1af452a8699095e166401280a9011a319c4b7887f15be2a6c110826508ee09dc1a587bd025a04643ba82cb061a0a5c66e80af14050a5e21d86f709821e8c46989630162047c2cc896d123a25bc03e88230442099423b847312d20bb40968119003a195c14b430d869a1dd41bc849f0ac616643d187551aaa107c14880e30c260ddc39287610ece0c3421f42978eea2a6c2cc838507122544213855318de0bd4480829710750b2e3ba812d023227ec0e9834307c90a86261802484570e643d840b181520ea4012405583ca015429080b083a305bc27c877682d715042b1849f0b4205bc254867e816f2b7c260843b0c82190c22f850f1016235455c402582d62b8c643850307f210ec37b822b025a04642608b2d12de227c4468505023e36d44ac80b7074a07441f58883067e0094350880309a213bc16682cb06320a82282c43b07f21304596896f113e26c43d8839f015105ae5718c87015205ac3fd80a914920ed408f416b95c6321c0548a7102d61ec43fe8a49179105ae21d816b0981140e571850118fa130448f8a85067602dc21d450181521fd43eb448990ba0d2424487d289ff293452a8e6d0b421dfa27cc9b30b9e06a227bc74f0c7e2df445189251542199c46987c308d229342eb885d0fa509f6098827c89eb11b4197419983320f72279c11d11e513c64d98ce289cb2a844928db689c71294582899c85fb0bf453b44df8b6218fc2a087db0f2e248c64a44cd87420f9a23ec47d1381132e1a487be899331f4262c7f50315130e25d80a8882307ac20844c1815212f6711841d948202a2130c343083a098225dc3a711c512ce5718a85078a2eea17ec2fd015112961d88b008937227c083424f8116093a249ca55126a294a23ec3b314ed11d61d38ae288df0ec44d443f3949a28cc1f98d4088d7332c53b44558e9e054c4d44453811206aa227c74b0fb5030606081a707c21414043886d0c15112604482e6887738dc53140818106004c0d381850302182c26f80810552186a168c17f05a110d636e86db0d590efe1ac83be87ab06141ea81ab10020b641ee439b83e20e6a186cadd0d8105562168289134205541864289934209ac144442d98de2f144af842d133109ae135808e880b10143e94433869202240094415873605fc04d441183e2026a0d6c5010359094e060817f07c101e628e80788103020428184f904a60baa061c24707a2030a206c3b514ed019e2858066881706041f044078b421d24513816e880b12440094403830206a21ebca8d07ae2a121f9c9350d96047a0e9c83914ed) (ReplayFast.packedGroup 6 0x1f603e8c5d135101f61da8c7280f7020c400407193260ed44bf403d881a26aa00ec01d1c7e23a400ec4c1043610ec3d185e502a60074014874f13b20b6c112803d0b3203ec6d9836514b61eb408c812d02061bbc4518975041237d430b88d9136e012e4c1825b128900f608f8157003b02a408881530436179426087a30876009451189931352166400e80f5020600f44c387c70daa25bc4b4891910c620640e681170aba028c29188f1105a11dc03d403d807a00741fd80ba807b04444d4821b0982007407a85e5087607840258a551326288c0a989f1194e28cc03e809500e20fd401e40958876054c10d8ca701ea040c0f085990bca13043d1869b0d3a127c05686ef016501f621d81530436329c07a81030b3217944be897512f6208c5458aa1123a339466381b9100a073201ec4c10eea03d4081821b0b32054c2f287a30876009401e8a8b15422e6c197816701da327c66381b9147e117c332875513c2221c12c8833053e0bec16a403d8876054c10d8ca709821dd407a810303c2166401288a3109621dc48c8ce50462056c1af81cd04d604ac4b38523050a391c477401d803a00f410d8111135216642f28be30175007610d85e509821e8c21d803d0f8e25bc44f89631536288c0a98993130e28cc01f8a55022226a413b89f117162b8c038869b003a1a7407440718436179426087a308761f1c4b789630b3225b448e815300fa1dd44b4881918ce208c56f8a9b154201c45da8c6f0aba1d5423b8985005a109c4378217120101c610d85e509821e8c21d87c712de227c5c58ae312c616644b6891d02a601f43ba89691032319c56f8aa104ee009407180f9041a00b469f82110cba154c052833904e500f610d84c10f7a0ccc0388095017610ec0a9869d139a1a6c08889a90a9e086c26083c5007902563de821b09820ccc1bc80950175040e10d84c10f4610ec37a84731a69025610d8111135216644c98a2302a6179426087a30a9e10ec16d8ce1044a0f146d98b3b06ca296c3d68a3308e611dc32c86ef109621dc4ba8209020610ac6fa8d1911c2186447d84af007901c610d84c1022226a42cc89931446054c2f28025087627c43ba80710d4213d402c84b90a42228c425887712ea33fc17c826b19d60a22038c21b098207045718993144604444d489f103fe29540a9859904ee179421d8a33012a1a6c00e869d00e203a44518a8b1b46197c2ae40e9804a13041c180e9035e27ea038ca23043604444d4859913e2054c26081c1132602540aa843b0d3a007434d8a3315c607fc52a827701c603a46d2807082ab054c00e821b0bca13043d1843b004a25f44ba88ab15162a840d8838302a901c6071843b02a6288c4c9811113521ef410d84c1066627c40e080950d3a007434d8a3315c607fc52a859904ee17943d1802501d2228c5458aa1036201c40aac8d303720ffc32f88b903da203a074c49f0ac613040128835070627ec1a6837702d21c9422681810ec20f8204ac153043616642608025087603a40cd8095122e248448c8a9b104605520cdc153043616642608025087625f44ba8823115605565458b9b08590256074843b012a1bd437781530982086c0ff87750b3217943d18025036a05545458aa11736319c20f8cc7147e1d5446c88e113c222ec465819b07fe12641e1829b017e391446f415589821dd410d80251146212c63782f5170e109c1ff845d10e103a604a815309821dd410d85990f4610ec01280f901d2098c48b89211232247454d8adf104621fc5368a8b065e055432c86650aa6014c6f5875706fe0a1a131c0e901f202540a984c10eea086c2cc85e50f4610ec012820d12fa25d44bb88ab10fe0cbc32c86650aa602bc435895f075d083607480f909821dd410d859902a617943d1843b036a08343218217068a00b443489251829083607480f908761bd4377821b0b32179426087a31b96278430b8290805b21dc45184c10eea086c01280af04d600b204ac15309821dd410d85990bca1e8c21d802502ce234c451884b10ee24644ba8969036a2064633820d01f202540aa851f0771083610d84c10f46234c4b4881902a61664012843b1a6a11dc216409582a610ec10d84c10f46234c4b4892719ba16642f2881918ce059c4ba8775123206d44b188771096228c01280f904c605544068553015e22e432e809507fd07060a98111135227c410d85991326288c26087a30a9e10ec112882b078a36cc0e0820d167504460a981111429054e2a7805b043504460a98ae302220a9e0238a708223054c571821b0bca13043d1843b02221f1a150c83505a213aa14bc013035202240438181030a1efc11688f284fb1f044c642438486046c1bb427182fe06aa10dc1250151068e3db821a8243068c09086ae84cb0fec49941b78ec6150c0db423588ca2aaa092c7fb10f501b656f8a9b07da1ebc16d854f08420e0c09280bf088601b412b84a10e4205f4256422d8f6e06da115c49105d108861c4820f068e21ba0b9ca25077e05ca10dc7630f720f8a0b9c0130ade06a4043818108c105c608684f2818f0efc25187b90f6e02243df406d915a2b7c4a8842507961f640b881730c3d01762e283930afd016e49880a9076602a423a8aff13522a1452689931446031c21d83c500ba11b402d405d818e29342f2843b15fe26a42cc8a850676)) (q (ReplayFast.packedGroup 6 0x139443b402d925e2a6c2d0834d087600943a780a90f561a741b88003043604846b0856b09fa06442e18c1b08360a32002c74f13e2001453b84c5015100162608775004a11543a780a90f56086c00181e1132617b416f8a55000a27ec1fa8a4712c625bc54d88ad15be01e4411886307062b6c05f8a3310a627b412c80f102790016012874f08aa264c26080a90f56086c00182df14aa17b40f08773000a28cc4e6859d00b229c401e8711042200b44248875122e356c0af8287015e259a01ec0a9004a2b341a687730e9e23cc57582e105661ee40c6402d95be130405480250e9e000c10d85ed087611544c98a71159a01642ce87a30eea078400e801912da21f449581b90f860a1c14586ed0dea096c12c82e111e6031401e866b005a1d4c4258d5b016d00f610d84c1087611c44e78807128e2ae2016cadf1536000c10d85ed09821e8c21d877503c20074012866b0ea602dc0788d5b10222134039891b036a09aa00ccadf00b2086c2ce80030bda13043d1843b0eea078400e8b83123a214c6ad8cff0c7217746d880e5005a249455089dd0372273c1a2850e800b086c26084070f7205ba001c0a902321a24002800306f211aa001c005007a10ec00c80a30732000c571822515ea27ec03e80a2800710ec00c800507322b8c112803d00861a74001813307de27ec1d080250732086c2608a7106de063401a4003825a0094002839915c6086c2f485db08760064021869d09821dc431f87a3007a1bb437787c1000601dc4fd400388762384026889b103a227448e889515be22b42698885101e089400e821b004a1304661833d076e05d44bc800310ca014c30c828b0b2602aa01ac835085e116401a4043800a01c402180190876001401e839915c6089457a89fb00fb00941cc88350436130403e86ed006624d41b7818c80fb009403bc835085e11641d08035815a20d45388035159a05c415483dd033a0b9a021c0050032086c01e8071008616742c9862b004a0e64571821b098204b409d807707420dbc0b78a5480e3007454b404388760064012800507322b8c112803d00e2086c2f485db181613043d18379025a01f409983ef13f60d4c21780950c8219a4491892d15be208c43f804302760164145828705e2095c1cb81291bd6057c0ee808e80870e6457182db0982010c72587210742009441a842f08b20e6410d84c114e20dbc326818d0f7e05c40568432812b04b421d822505b6130440788e711c2211446680950faa25f44ba889f124a337433484bf1881025610d84c10876186430e862d0c5e010c24e813b00b212dc46d889f104636d4685407d825a086c2f485db0876130437787c100ee238402686190c5a010c466889d027612744478cfa80e3086c2f485db0bae001400c84c10f4600f4012843b139a04b41cc8ae305b6089402183a114e201dc03886cd0a5e1f5425589fa80ef0b6c10d85e90bb613043d1843b0dde1f0447087d512e20132038c01d1412273410d8025098229c41b7818d0f7e05040448d66809b08941948a2c80870074504821b0982184c30c8777092500662668005803211f400c8005008627c2002c21b098210ec012803d0146006425d8ae3123e1f5c0968931000a2b3441a80c702e200ec0f581f1015a026c400818d04f206141ee403b959a20d414b8035079e0ab4173808303422422002c9fb08420fbc0e1814b0bb6131c00281a512c60fc201ac297086600c64d987be803331f401e80a302a2009441a801d0436130421d87a300621a7400c8ae30e9e334c12f8a71006a27ec21083431a5609ec0b28e4509ee185c37786f5101e238422d80cb0a7e2a545ad4035906a029c04a40198f6210ec112835d04361304012833b025a070c4fd804d126a00d4071811d021a00ec0a48019027618c41df85b10bae068a01ac0250436130421d8225007a070c41a8935006602b412f833b0d3a0544038803514a6168c3c084df072900d601282ad0f6e086c260843d00fa106c3908dd10069013613b8025106a086c260807714e20d244d98acd014900c601e80a3004a20d40188ae30e9e334c5388acd08ae0132053c1f103d6026c42e88350896029c3a78773015a09e4479818d03060f72026c02510ba1d3c10d84c1086602544fd8d2b14aa05f40e88a3300b210144e6802510ba029c026874f098226cc3df818d0166021c0d088f31a6639241558377025215f455786b5114e095c40e8b788167111c17382eb0dd20dac159409590ba10cc053874f0ee60d3414b88f313660df43df40318436130401e80a3004a20d421d8225006224d43d8882b025a070c4fd8033015a025408e810d02920064318820b0552175c3dc87b703aa11246714095812a01c2056c83503d607c42758801013609e40cc82e680e324d40128071086613c204ac93504ee05440128447055a02f4390807d14a6168c2a082490ad63a2c115407d843613043d1843b0b2610f40988d4b12fa227c41188ab03b636d46f5886e80e300940b981a9002616c40c0808709221f440db856c806300f41ae8277006100f601e80710129000e00180d1053901c61cf803d80fa047c05183b508aa00f438a8071026a086c2608ae3004a07bc41a811308660ed413b88fd00ee29c40e189b3159a27ec052c7bf031a0ab411682e30bee021c12840a3803a282204ac3a11351) (ReplayFast.packedGroup 6 0x1ff4051833b042218c42eb8a8712d2225456f87a305b606bc6e384c70faa27ec30c816914aa0acc077884080db002c00c83f913e226a4036878b150e25a45a3887a80db00640058a7113e20d741dd8011031a0684036873907b102ee1b98185035501b60d780110172028c0e889b30a860fe4230801d13f600443d181af048e258c4568adf15021d642ea401d86e612a2005ca7700320d74005822b0775002e00c89f1067626a40d781a11466002c1fd878b01e6225444e8a87170625a40cf8c2516c601b42eb86ed13f6063c10981fb137e23cc02c835b077a007452a400b834202ec00c835d017a0eec00581b1064a059c0c140bd80320d741dd81a1035e06c405e811111e5060e0d883d90ac237a418f4111821a07cc0d8816702220c940d780bd106a26cc0c181a903d607c4035809b04d20a3a05dc01914ee08e41068011035e01c404e88ff0ffa08444c989f1038604144fd810d015a00ea00cc7ff142a02ec00c40038d2e000a061c0c30005019e033800284930e1c00141898312000a123c4e7000506560ca8002848b27e4001423d9292000a0a7c14f000507ee0fd80028477155c001423984ce000a0fec1fd000508de42b80028467213c001423191ca000a0e2c1c5000508b61238002845708f40014227848a000a112c655000505de0bb8002843714ac00141bd837a000a10bcc2d0005063e0c7800284271e6400141f983f2000a106c2370005082e31380028413244400141f5858a000a0f9c6fd000507b663d800283cf1e7c00141e383c6000a013c0270005076e3c9800283ab27d400141d193ee000a0e7c55f000505860b08002839b1e3400141098212000a0e4cb6700050706158800283731c6400141b79282000a0d8c509000506be20c8002800f001c00141a58ca2000a0d1c4b1000506863108002833b1a94001419b8c06000a008c011000506663278002832f072400141918af2000a0c6c693000505f60fa800282eb1cb400141738f66000a0b7c687000505b6304800282d313a400141678e1e000a0b2c70d0005058e362800282b726240014155966a000a0a9cc830005052639b800282832f54001413d9d42000a09ac829000504ce73f8002824323ac0014115964a000a088cb430005040e312800281e3178c00140ed8af6000a074cb4f000503966c2800281a333e400140cf8c22000a065cab7000502fe6238002817b2dbc00140b98cf2000a05bc233000502ce11c800281631adc00140af890a000a002c00508f502ae2458002814f0f4400140a5890e000a051c48d0005027633a8002812b19dc001407d8cf6000a03cc67d000501de325800280e719240014071832e000a02dc6b90005014e23f8002809b120400140438d7e000a01ec6bb000500c60e78322804b150c4da401981522b8c5818a77142a0f7c5718a41003200941f48371080227ec092800313e2264c004827705be29540be8031146612c46c186a48063000c2f681e108421dd43d1899302a2106454a8af70c2e00c43988a80806301642f681e11092217c43a891712c600c2012c019024a000c4f8899302a210642a782df14aa00946b084ff04720d3c53880110d621a4c4fb867907fa1bb42b282be804b000c4c989f105be05f452a85ed03c21dd43d1800904ee054420c88e51466016454a802d07fa29c4008802513f610845408af71092217c43a891712c6185c018cd5b13da084c31c87cb0de62782016c0030d6229c200cca4100060d2c00d885d13e2006415181f314a206a452a816d0262058c4fd834d03023a8a00dc00310ba07f4427865511e60654726848900610066001885d03fa27c4004827702a2106453880110d6200940e989fb1a5629540be8019150228cc4248875122e016454a8cff0426006c45888af114a25d41c182f3017d006e0018421068629c435887a313262b6c1e582990526006c4528977017e08ec126401b800605b4008899307062abc12b812902560b1415585bd09b6006c40440258006004420c80cf0d620d341bb8ea109520b1408a87bf02ee1704182401d800610642cf8c5b05650066001816f13660c4a002c6530007046400280a9074202a44aa800501520e645718019179210ec112800304360cd42604019899a02a2002c01d000a000c2608a4d0e9e27644f2821b00b610ec11281051c6500160028ae3098202a4001821b0876006438a89f1004a089419a89d0804b02c44f84019800a2b8c05480191c7a001457180a912aa006621d84c10152000c10d819f12de227c132878b09c50016054874f13e200144aa874f098202a43d58003043600644fd8ea716d2291a00cc0250e9e02a43d5825f08aa086c00181e106e20d340168a330b3a00644248875079202e402b4019804a1d3c0168a330ee613040548003043610ec3d5825f14e22b343d1869d0c7e1dd422a899306e22a6c4978adf062e079c39380190422089c10b8711100e23cc4d782e1055202741c8824e8033016400c887d050d00b626080a9004a1d3c001821b0bda10ec3d58a71159a11544c982df14aa007473687a30d3a18fc2d0802d1246258c3e186ed05c2358420983ad0ad500b625384c1015200943a78003043617b421d87ab04be29c4566845513260b7c52a801d1cda1ef434e8775153624bc18b8c810932232c01681f705c2201c37682271486))) (q (q (ReplayFast.packedGroup 6 0x1184231809c80bf004429381af011e0df402f8014811f00440c881af011e1edc3dc81f9002e118404ec14f0d21023e0088527077e224a00cc1af0022064405c80d90016286c4c589e5149e00646ef80bd03861bb4108819880330044293800b035e24fc1df87e106b60df402f84e08023285400883990031004650a8c73142a02745718a7702ae023c0a483f900320f9c10e8a3300162934511899306f226a41e2859b00b232dc5ba8895113a226c4568b83154a2074445838102ba0f4c0948a71002202d43d180eb01560584141841b085e02844fd86fb067a2632075c3f916ea227455285f106ce384c07589eb108e04e20b0c01907ce264c00580ab0506095c17f80a115c21bb411e40a185920b3417b80a103d102ae18c8682813b285400c8ae314ee023c0b78bc8811f285443d8a15029228545208ae3142a006453b816113f610bc565845906a60f9c0ab8a331352016400583c5149a165c2f28c0b035e110440f8045042e1efc05680890492212c43b815d02521a9c1cb8257013a02ac27e808f08c1027604e807d0d362de2061cacb085e0d4c207825504a610540c084eb0102030c093415782ae052450a415794ee055c39a40b9815e08b405c41619352002c6708a4c82af2b8c0ba81570ec605820bac9a902df002c5248a4c82c326a40058a4d02c205a667089fa82c3006460581af136a06cc10b816f0f7d055e0d7801915c6002c0d183c5149a17940ab89a90b322854605876d0a6a2f14481889f154627ec0b083e906e60f5c5654161885e06bc605876d0346002c1c7837b0d5a066c35581e682af2b841a980af13f60274376820482930e7c00c400d820600320a0c357043601f208ac0af045a01e2022c353085e0dcc02241118f7210041a681850745006600c873481a3034462540d386a2042c11240c18216100a047c181035500e60388038806f002c0d780c0805b0cac40082a0803331d450a8a41022200dc4df800b149a29dc2f289f1005a045452a808f07fa30944b78823003228cc1d48b1d135100660058a4d0bca27c4016808f07fa30944b18adf035e068c00c86ad08021c84069408f93e200b41a58019011e29c208aca771446264c0ff8b02811f00440058a4d035e158c08a89fb011e23d208ac34d001606bc0088141016604f40a48707095206043db81770f7e027427e81ac80332c0c0d187a313e2002c5268a23132606bc0ff8a55033a006405981fd0dda02e407182188223290401b89bf13e22b8c19d800b149a29dc2f28157112e27c453b8037001629343d18ab50676179441a811102c229c2060c20d022901ee41a87b9030a030403d81a682c3002c0088071159a011c18e80388223288c4f88993001629342f2814b13f61e8c55a811114aa0a9c01f4157806e0eea088c1af03460674356819b041a0efc1368239066d00de1d38a77022200da033c1b70c1500de571800b149a17944f88157006e03fc1fd85e10716110452a85971352019c519415784ee002c52683f90882138a01bc00b149a17941d8883505ca2b8c00581af078a3a344fd8315031e0c3c10b818503e6017c1ee88f305b200dc22b81a6822329dc571800b149a04441fc844108dd04465718a770f46002c52685e5031e1bb43e18969076220644d483c50b32380423481f281b3029c0b7405380a601e2066c019035e068c06640398196009624782ea8033158c0d781a3093e1c940d2400b8032055c63c841d142a002c1cf80188017288c0054019803200a401287f30031009600c8029074200640148e230032009401c8c7d0dda1d3c4ec87a307f21f1404bc96f113e247c60487b08073009400c874f0a4e064449a81af03b606641048039029a092c3928203040e12840b0879d0a820acc0b486e3064e0c7c2e385cd161a025c6d38582806727cc6958a56804b00643a7802518fa1bb401489d9126a1ec405e89fb159600ca05ec527032206bc2da808f9502258a012c1910a4e1d3c01487fb13b206bc0ed8199031e0824108820d0e4a23fc250879d004a0acc0b489fb126a287c53987b1131e070a012c0d906b635d44fd85d715ea31f200cca151482288c63a80bd003229dc4d4808f0e6a0de4542821d07f2285460581af066a04443768b6312de227c5c089fb004a0dcc0bb803282230de454281db1466167402c8a7103b628cc1bc8a85043a002413b835d181606bc008818d013a1d14234803911e605d41378495094207d425a85411226236c44f8b72811f02f400c89a9142a29dc43d808f00e229c2047c08f14e103be2eb85c706922bd43df87b713f5023e1bc8a8503b628cc02c859d001228544c982db035e004411c809d042211a419a803513f60fbc19e8341112a227444d88ad15be223c40e8cc3076e393c047828a80630d5c2a080ef028a209c01880e0820b028c08e8a7e81df136c4d9810d047e29fa05eca23017a0bf463a800a817b288c3de80bc80b7016c15b40bd942a2904005c0a914ee29c400589f10ffa006419d87a305b602f41088105022607bc07783f9178218c444a8a8717b617a42ed8adf12d229546f686190fa903be0828993038600ec4fd40bd8472091c24d896e8017002c53b406d8a860dcc0c284f91321002e005801900da08444f88a71017a04143fe40bd87f208444f88bc1150e25a400881af16c637b437686fb013a) (ReplayFast.packedGroup 6 0x3cc2f6822f1d1a212c4fd8791055e04a42288062802f001c007827713522b8c5428a5503c21f7a007ca77001e0e640078017003226a44f889bf149a264c520800b000e03d42cc81e10bda1e8c1b0802107fa1b543e38e4306da2b9c451884b12de1d5429d861d1d4e31bc4318b7d00ea37c2010c1bd06e2002c0588153159a0624038811505d6022c0498321005d00661d3800e802f003c2a082310b42120c0878003027a004e0dc8a70801f001c0078ae307f626a42208a4c801f003c1bc800715c626a45428013043a0cd45204013800e003c5718379150a00244d48a7100160fec16d823101c6168402680b100e2032c07280e90422048c31e8369066a2254183892f01b5003e00580070bda129c0078ae307f626944c98a23135227c452681e11ada01bc19d85990f4e0c245eb874d0a7614e444e8a870e5e228c010844512d204bc08b81370326001404f88c3118a2154130817a8023067c4b7889f0f0a27c2007c3bb056e08c4071800702c62b8c18083fd033e25bc44f83d6800f003c1da800f0ff6003c1d5800f000e388a006c99f08822792003cc7d0016001c007800d082e00441d08046802300f449a804d0b6205540998065004e018426b84d9069208d2006c9d907f211441d9844d001a387c06b811e801b169c0268d9f046207540aa83491366047408689fb002e0b74231400798fa115c00783a1089a003c4ec8011008600344fd827700be001a006c00b009e10840ac85e51c3d001e005800f002220d401e8007082e00b400684390c16306c3b480b910d900360078011106a00f400981cd0032003409384fb0302114a00cc0330f720402009c0810352004c0c08185010e000c0fc8069107d001e0078011106a00f43c081e700ce001c01f80190b06170c30583230482040c0488068803300f449a802a800f20d41ee82a903ce00642c180070b09019e56e817f030a0c8c2c14007906a019c0e68007002e0c8c0448270800f20d41ea85cf0b9a001c1f040678352004c0c0808708c5017e3ce800e809f267c67089e4805b20d4275802d02fe00fc1ee8143059e075c2e18066808f24d470f811f131e287c1524043923e003a015c0d51b4e049c04880af0056040c29984ce807f20d40d3807b0112182a00cc1ab0352021c5374011807a24d402685b10032055400880648033002c026803d082e14546cf8231069226cc08e810d005207e4231400f90f6003c1d4800f14ee2b8c1cf80191446264c4f8803f09490066526801914e100fe5388301006f002c2f2825f02a21e8c023803f027e1f1a00cc0b1009a16cc08981210392254c6e4820a801f29c40078019069629dc02189a9006e27ec47a89631536002c1cc8cd30f563a9c18040378732334c3d584a7069a017c059813d0e0e0604180800b018a1de412f85991446264c0ff8a550a920384094803701f2013c0ae88a110961d54211403780161e8c3bc825f0b32179403c87c3006e23e4039890280f3002c3bc825f12c625bc039ca9b104637ac110403780161e8c3bc825f0b32179437986fb006e0e2445188a7115222945508b83123a25dc3e38deb036a0b0c15e82f50e4e109c18140378eaa0d1401b855480bf02c40a9818902221efa021c0d3008629c2029c0d30ed201dc1218466808706f403880b1026a01e408a8460806f24dc00240198032003c53b89a902d22b8a00cc00f003229dc5718a49135100ce0c2837301762a7c0d4401986e6003c2a78019085e011422c82170f7e02b40618761055e033c199401987760dcc02183250456004406381670f7e1ee40c28019086206fa00cc00b008609d4507828f030e0184479400f801e2932008c22b0086029c029400f8016013400883990696217411889e7003215b42eb8349136614c43df89a90f5627c400d8a5504be04c400789fb03a61ea41a1838911462a843e3400f80160d2c42e801907320d340ad87b706ee003c09e8315081500662a281e28023004453b8ae307ce006403b8033043a017c01b89fa80bf0d0454389690f520fe43e28a710dda070201bc01900ee011402f87bf019e29c200cc3e70032087401b85d7069226cc3df8af900bf01cc1a9842f06e630ec0e08a70806f05c4026856d0ece150c232803714e100660b8804d106a00642eb83491366085c3df8073032a137403e814106fa084457c403782fa0702008c011077500ce03b804d106a08340cb807d0a8626cc376818b0ada27ec071808480531d843b4807309c100662b6875d0ada253c3b387630a8611941098195014e1382008c043009a00440e48a708023009c0b880df009a073c2b6854503d9002e008802900221fcc008802900220eac005803318fa00443fd801913b20fec08f844113b1002e005816b0021002e008800b00520eac008400b802200a400c800b0ff500661da8010801700440148e23001600cc63e801113b217943d183f9012e1f1a005c00b0066047c63e80110052276407d87a3013a27ec00c822d02e639840cc4019906a00440c8805f006e029c04484d5041202b40c084fd0355002e00889d9126a002c00c8033011e033408f8a491b4223da047c14d002100ce00889350016292a00cc011005227640c88935035e036405c88350032017c6ef808f019a047c07d8033013b1794746408f8766004202fc011032206bc02f835b06b2)) (q (ReplayFast.packedGroup 6 0xf2402b827f043e0b0403c87ca800721dc5508b468003002c004800d000e001400084090e9e06f41b88455023204b43d88a7105be01c45668a5505c60bac00185bb091e077c05f807d044a1d9c6d44003800a11541b881bd0e9e000411982370a82000c69988f300fa0894154856501c627ec42980dd10910026003800d0f62047c005825f0d3e242c02c859d025a0464004800506961e8c3de8771075629c452a8011069a003c526808d00262a2c5508099002a234c612813d06ea0b1c03f82c30a92060443a887901c22a6c02a812904410056545837701c6042c08d800301a2368a009c00b0d3e228c425887705290046005825f13f6074c75384211146229c10088af103a2b6c15d8056801f002c002885d04be1a7c4858a550a8201641a5834d06ee084409e8b77003a060443a887d05562a6c5c1812902be083c0ec841b0182256c1a4815b00290026002834b00021d3c0de805314e2006c0388acd0011003625d8004800f000409d4005800a388c00283b5000d0026012807c800f001c3fd8004800f001c00289d9126a000470f891f134e28c42cc80fb0fe631f42f280090742002c00289d90fe631f43d1891f126a0004518805901f6287c4c782db13de20ac12f82291142088c10a812b100e24044c1872718be012a004cc6f1a9e0022003c0050742002c0008005126a10240e587810a82168c02e8da90ad100160928a71060231cc0028a7715c6001c2f283f9184a25bc44f80011466165c0838be31351001e0028a7715c6001c1cf8a711446264c1d889f1006e26fa003c00b14e22b340388005000228cc2cb8a770bca2b8c2a789a9078a2f8c4108e8d07d227ec00380ad077610bc1a9804508b21efc04480c305d60b9c3ac83db045a083400f81a711e6035466240098a420ee2003c001056e0cc4004400598e62934002839f000a0de40008ae3001e001c4d48a33056a2a12003c00b000e00141bc87710002264c5118a77135228cc54287a307f2167402c8a39002e038c07380f7001a16e452a84970c321a1430a87270e4600442eb896515ce147429085808023002c24b856914fe004c29a846903ee2fac28e89e0801b0de4542821d07f215043c7800d0bae0d244d980ef0c6200a419c876c801b15044c98a2313520de454287a31466167402c801701c600340088244802f002c10e83f906d22eb444d8a8703ca077440e8969050e071c12e88148023002c10e8a33135201642ce83f91446264c3b88a7f02da11a44fd833d17022bd444a889d150e176c2f488ad15be223c4b483b7084a393c6f68978801b05c4006400f94e2002c003800515c60de40008a77135228cc5428a39001e08bc4258d94801f002c1bc8a851352000451980590b3a29dc3d18a23132601c45668035106a27ec1f7800f0b72295424b86190192004400985d7179a3a3457a896515ce25bc01182150a42077444f8994802704144484011801601dc10680ed01e201f43df846907820f1c071836311b5003e0058835000210243c7801102e200341a489b3001e1efa008c78f0a8201c4566807706aa07ec106824501e2071417583270822020c2e985cb086e026c0a381d6801f00a40ca803109b90036005878f0a8210240828a7f0fa2029445a8031028a209c01485cf01c1001e1ce800598f2002c0008005001e05440038993144629dc5718a3313e226fc1fd819f04be258c09f8905125e1f8a003c00b001e00140008a7715c628cc52689f1137e097c006800714e10036005833b1446264c1fc821d00a200443184007867600045198a23132600344fd83ef0296001c008cbdb14a9003e00283ba801b01c405681fb02e200ea002c0051499002611582b700b600e2002c3b10009001e0058421002e1e8c3b88591168205e44be897511662a846128b630bd209f2002cae3000a29dc4d480f30021001602d82b715c609dc415800714ee27c43d183f9001a003c00289fb06e60022002c3f91352288c4c98421002e131c0098004802f002c3b8845d167a371a009c0e701ee10841fc87a3098e0bbc681896312de2164456828119e9003e2eb8349136618c43df82110475003613b80e302e2001403b80b7150e281c04a40098002041453f8841014a00243df823b1bce07b42088402801305b40c2839b00d9001e0058331000220d4038816504560bac05182e301060124035828e8003001c3f98000800f29c43fa800180020492002c3e700dd000600083b518fa00040208007000200144d283fb0bda388c1d08c2512de227c3c2800c800b002c1fd85ed000a105c11883a11c46038c612896f113e1e143d8400587660552000ca77001e001c0008a5507522b8c1fd8005149a303c07f8903113e2a345ef4005873e2b8c11383fb0bda27c419d8a410c620844009400194ee003c1d48007001e2b8c00b89bf17be002c0048a4d01fe0fec51189930bda15c40a884a704be2a3409f88951536255c60e81bb01fe0fec2df87c701fa156c3d284ed11c2231442180010009005e1d8800e8013002c2d4815102120ea44df8ae3073e002c1fd80090462038c2a08a23132617b42b889f104be04fc19d8a8d033e1f1c44a82d3089d003e53b8019002e003c00389a9137e29543a3899314460b7c5204019874e005e53b800f000e005c4d48ae314aa07842c9830b0fba27c400583070572) (ReplayFast.packedGroup 1 0x15200141cc84bd000213240024001824a00141d4800b001217b4006800700020ff408c812d0f62047c12f859d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h56 h58 h60 h92 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3314 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z833,(R Z4066 u32 32),Z833,Z833⟩,Z1527,Z2370⟩,⟨⟨Z285,Z3519,Z285,Z285⟩,Z986,Z1752,Z2601⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,(R u7 Z1149 7),(R u101 Z1938 101),Z2783⟩,⟨⟨Z631,Z3906,Z631,Z631⟩,Z1358,Z2218,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3338,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z877,(R Z4096 u56 56),Z877,Z877⟩,Z1566,Z2408⟩,⟨⟨(R u7 Z336 7),Z3572,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),Z1813,Z2663⟩,⟨⟨Z486,Z3764,Z486,Z486⟩,Z1210,Z2029,Z2806⟩,⟨⟨Z687,(R Z3945 u32 32),Z687,Z687⟩,(R u92 Z1427 92),Z2251,Z3105⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z906,(R Z4127 u60 60),Z906,Z906⟩,Z1592,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z370 71),Z3620,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1089,Z1853,Z2690⟩,⟨⟨Z531,Z3801,Z531,Z531⟩,(R u57 Z1245 57),(R u121 Z2093 121),Z2908⟩,⟨⟨Z728,Z3997,Z728,Z728⟩,Z1447,Z2299,Z3178⟩⟩,⟨⟨⟨Z183,Z3456,Z183,Z183⟩,⟨Z932,(R Z4154 u56 56),Z932,Z932⟩,(R u101 (R u65 Z1692 65) 101),Z2554⟩,⟨⟨Z436,Z3665,Z436,Z436⟩,Z1123,(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101)⟩,⟨⟨(R Z572 u28 28),Z3868,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1310 u28 28) u58 58),Z2148,(R u121 Z2939 121)⟩,⟨⟨Z771,(R Z4035 u32 32),Z771,Z771⟩,Z1496,Z2339,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4070 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1531,Z2375⟩,⟨⟨Z293,Z3527,Z293,Z293⟩,(R Z995 u28 28),Z1756,Z2618⟩,⟨⟨Z470,Z3719,Z470,Z470⟩,(R u71 Z1167 71),Z1957,Z2790⟩,⟨⟨Z644,Z3920,Z644,Z644⟩,(R Z1365 u28 28),Z2222,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z61,Z3359,Z61,Z61⟩,⟨Z881,Z4101,Z881,Z881⟩,Z1572,Z2435⟩,⟨⟨(R u7 Z341 7),Z3578,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,Z1819,Z2676⟩,⟨⟨Z493,Z3780,Z493,Z493⟩,Z1221,Z2054,(R Z2829 u56 56)⟩,⟨⟨Z701,(R Z3957 u60 60),Z701,Z701⟩,(R u92 Z1432 92),Z2258,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z4135,Z910,Z910⟩,(R u92 Z1637 92),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z392 1),Z3642,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1098,Z1867,Z2696⟩,⟨⟨Z540,Z3821,Z540,Z540⟩,(R u57 Z1253 57),(R u121 Z2106 121),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z740 71),(R Z4014 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1469,(R u101 Z2311 101),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z188,Z3477,Z188,Z188⟩,⟨Z950,(R Z4158 u56 56),Z950,Z950⟩,Z1712,(R Z2563 u58 58)⟩,⟨⟨Z444,Z3675,Z444,Z444⟩,Z1127,(R u37 Z1909 37),(R u101 Z2746 101)⟩,⟨⟨Z587,Z3876,Z587,Z587⟩,(R (R Z1314 u28 28) u58 58),(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R Z782 u32 32),Z4043,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1500,Z2343,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z4074 u32 32),Z864,Z864⟩,Z1538,Z2381⟩,⟨⟨(R u71 Z320 71),Z3550,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z1761,Z2642⟩,⟨⟨Z477,Z3733,Z477,Z477⟩,(R u71 Z1174 71),(R u37 (R u7 Z1974 7) 37),Z2796⟩,⟨⟨Z652,(R Z3932 u56 56),Z652,Z652⟩,(R u92 Z1372 92),Z2228,Z3050⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z891,(R Z4110 u56 56),Z891,Z891⟩,Z1581,Z2450⟩,⟨⟨Z360,Z3593,Z360,Z360⟩,Z1067,Z1839,Z2681⟩,⟨⟨Z503,Z3786,Z503,Z503⟩,Z1226,Z2059,Z2853⟩,⟨⟨(R u7 Z710 7),(R Z3976 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1437 92),Z2263,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z157,Z3437,Z157,Z157⟩,⟨Z914,Z4139,Z914,Z914⟩,(R u128 (R u92 Z1645 92) 128),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z405 1),Z3652,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1105,(R u37 Z1876 37),(R u37 Z2706 37)⟩,⟨⟨Z546,Z3833,Z546,Z546⟩,(R u121 Z1271 121),Z2124,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z748 71),Z4026,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1484,(R u101 Z2320 101),Z3225⟩⟩,⟨⟨⟨Z247,Z3485,Z247,Z247⟩,⟨Z964,(R (R Z4162 u56 56) u60 60),Z964,Z964⟩,Z1728,Z2580⟩,⟨⟨Z451,Z3696,Z451,Z451⟩,(R u7 Z1135 7),(R u37 Z1913 37),Z2760⟩,⟨⟨Z605,Z3880,Z605,Z605⟩,(R u92 Z1325 92),Z2170,(R u57 Z3010 57)⟩,⟨⟨Z798,(R Z4047 u60 60),Z798,Z798⟩,Z1508,Z2348,(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3333,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z869,(R Z4078 u32 32),Z869,Z869⟩,Z1552,Z2388⟩,⟨⟨(R u71 Z331 71),Z3566,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1032,Z1787,Z2646⟩,⟨⟨Z482,Z3759,Z482,Z482⟩,Z1183,(R u101 (R u71 Z2000 71) 101),Z2801⟩,⟨⟨Z680,Z3937,Z680,Z680⟩,(R u92 Z1421 92),Z2236,(R u92 Z3088 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z4115,Z899,Z899⟩,Z1585,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z366 71),Z3602,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,Z1844,Z2686⟩,⟨⟨Z519,Z3792,Z519,Z519⟩,Z1235,(R u57 Z2070 57),(R u128 Z2887 128)⟩,⟨⟨(R u7 Z720 7),Z3982,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u92 Z1441 92),Z2274,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z919,Z4146,Z919,Z919⟩,(R u37 (R u1 Z1666 1) 37),Z2547⟩,⟨⟨(R u65 Z421 65),Z3658,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1112,(R u101 Z1892 101),Z2722⟩,⟨⟨Z568,Z3841,Z568,Z568⟩,(R u121 Z1279 121),(R Z2141 u58 58),(R u121 Z2935 121)⟩,⟨⟨Z758,(R Z4030 u56 56),Z758,Z758⟩,Z1490,Z2330,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z267,Z3510,Z267,Z267⟩,⟨Z974,(R Z4166 u60 60),Z974,Z974⟩,Z1734,(R Z2591 u122 122)⟩,⟨⟨Z455,Z3707,Z455,Z455⟩,(R u7 Z1143 7),(R u101 Z1933 101),Z2772⟩,⟨⟨(R Z623 u5 5),Z3884,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1341,Z2194,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z814 1),(R Z4061 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1518,Z2361,(R u128 Z3308 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4067 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1528,Z2372⟩,⟨⟨Z287,Z3521,Z287,Z287⟩,(R Z991 u28 28),Z1753,Z2606⟩,⟨⟨Z462,Z3715,Z462,Z462⟩,Z1151,(R u101 Z1939 101),Z2784⟩,⟨⟨Z632,(R Z3909 u32 32),Z632,Z632⟩,(R Z1362 u28 28),Z2219,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z878,(R Z4097 u60 60),Z878,Z878⟩,Z1568,Z2421⟩,⟨⟨(R u7 Z338 7),Z3574,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,Z1814,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z487,Z3775,Z487,Z487⟩,Z1212,(R Z2034 u56 56),Z2817⟩,⟨⟨Z696,Z3946,Z696,Z696⟩,(R u92 Z1429 92),Z2252,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4129,Z907,Z907⟩,Z1594,(R u57 Z2497 57)⟩,⟨⟨Z386,Z3632,Z386,Z386⟩,Z1091,Z1854,Z2691⟩,⟨⟨Z532,Z3816,Z532,Z532⟩,(R u57 Z1248 57),(R u121 Z2096 121),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z733 71),Z3998,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1449,(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z185,Z3458,Z185,Z185⟩,⟨Z935,(R Z4155 u60 60),Z935,Z935⟩,(R u101 (R u65 Z1698 65) 101),Z2557⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,Z1124,Z1905,(R u101 Z2740 101)⟩,⟨⟨(R u92 Z575 92),Z3873,(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R Z1311 u28 28) u58 58),Z2152,(R u121 Z2940 121)⟩,⟨⟨Z773,Z4037,Z773,Z773⟩,Z1497,Z2340,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4071 u32 32),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1532,Z2376⟩,⟨⟨(R Z295 u69 69),Z3531,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z996 u28 28),Z1757,Z2620⟩,⟨⟨Z472,Z3721,Z472,Z472⟩,(R u71 Z1169 71),(R u37 (R u7 Z1962 7) 37),Z2791⟩,⟨⟨(R Z647 u69 69),Z3921,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),Z2223,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,Z4102,Z882,Z882⟩,(R Z1574 u32 32),Z2436⟩,⟨⟨(R u7 Z342 7),Z3579,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,Z1822,Z2677⟩,⟨⟨Z496,Z3782,Z496,Z496⟩,Z1222,Z2055,Z2833⟩,⟨⟨Z702,Z3958,Z702,Z702⟩,(R u92 Z1433 92),Z2259,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,(R Z4136 u56 56),Z911,Z911⟩,(R u92 Z1638 92),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z396 1),Z3644,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1101,Z1868,Z2699⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,(R u121 Z1265 121),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z742 71),Z4016,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1470,(R u101 Z2313 101),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z189,Z3479,Z189,Z189⟩,⟨Z954,(R Z4159 u60 60),Z954,Z954⟩,Z1724,(R Z2565 u58 58)⟩,⟨⟨Z446,Z3689,Z446,Z446⟩,Z1128,(R u37 Z1910 37),Z2748⟩,⟨⟨Z594,Z3877,Z594,Z594⟩,(R u92 Z1316 92),(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z787,Z4044,Z787,Z787⟩,Z1505,Z2344,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z865,(R (R Z4075 u32 32) u56 56),Z865,Z865⟩,Z1540,Z2382⟩,⟨⟨(R u71 Z321 71),Z3551,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,Z1763,Z2643⟩,⟨⟨Z479,Z3752,Z479,Z479⟩,(R u71 Z1175 71),(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨Z675,(R Z3933 u60 60),Z675,Z675⟩,(R u92 Z1373 92),Z2230,(R u128 (R u92 Z3085 92) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,(R Z4111 u60 60),Z894,Z894⟩,Z1582,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z362 71),Z3596,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1072 u69 69),Z1840,Z2683⟩,⟨⟨Z509,Z3787,Z509,Z509⟩,Z1228,Z2061,Z2856⟩,⟨⟨(R u7 Z713 7),(R Z3977 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 Z1438 92),Z2264,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z915,(R Z4143 u56 56),Z915,Z915⟩,(R u92 Z1649 92),Z2541⟩,⟨⟨Z410,Z3653,Z410,Z410⟩,Z1107,(R u37 (R Z1888 u5 5) 37),(R u37 Z2710 37)⟩,⟨⟨Z547,Z3835,Z547,Z547⟩,(R u121 Z1274 121),Z2126,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z749 71),Z4027,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1487,(R u101 Z2322 101),Z3226⟩⟩,⟨⟨⟨Z258,Z3488,Z258,Z258⟩,⟨Z966,(R Z4163 u56 56),Z966,Z966⟩,Z1729,Z2586⟩,⟨⟨Z452,Z3699,Z452,Z452⟩,(R u7 Z1137 7),(R u37 Z1915 37),Z2762⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R u92 Z1326 92),Z2185,(R u57 Z3011 57)⟩,⟨⟨Z800,Z4048,Z800,Z800⟩,Z1509,Z2349,(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3334,Z35,Z35⟩,⟨Z873,Z4085,Z873,Z873⟩,Z1553,Z2389⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3568,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1034,Z1788,Z2647⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,Z1194,Z2011,Z2803⟩,⟨⟨Z682,Z3938,Z682,Z682⟩,(R u92 Z1424 92),Z2238,(R u128 (R u92 Z3096 92) 128)⟩⟩,⟨⟨⟨Z87,Z3394,Z87,Z87⟩,⟨Z902,(R Z4124 u56 56),Z902,Z902⟩,Z1586,Z2483⟩,⟨⟨(R u71 Z367 71),Z3604,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1077,Z1845,Z2687⟩,⟨⟨Z523,Z3793,Z523,Z523⟩,(R u57 Z1239 57),(R u57 Z2074 57),Z2888⟩,⟨⟨(R u7 Z722 7),(R Z3984 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 Z1444 92),Z2275,Z3155⟩⟩,⟨⟨⟨Z164,Z3446,Z164,Z164⟩,⟨Z922,(R Z4149 u56 56),Z922,Z922⟩,(R u37 (R u1 Z1672 1) 37),Z2548⟩,⟨⟨(R u65 Z422 65),Z3660,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1113,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R Z569 u28 28),Z3854,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1280 121),(R Z2142 u58 58),(R u121 Z2936 121)⟩,⟨⟨Z759,(R Z4031 u60 60),Z759,Z759⟩,Z1493,Z2332,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3512,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z977,Z4167,Z977,Z977⟩,Z1735,(R Z2592 u122 122)⟩,⟨⟨Z456,Z3708,Z456,Z456⟩,(R u7 Z1145 7),(R u101 Z1934 101),Z2773⟩,⟨⟨(R Z625 u5 5),Z3885,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1352,Z2195,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z817 1),(R Z4062 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1519,Z2362,(R u128 Z3309 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z843 65),(R Z4068 u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1529,Z2373⟩,⟨⟨Z288,Z3524,Z288,Z288⟩,(R Z992 u28 28),Z1754,Z2615⟩,⟨⟨Z467,Z3716,Z467,Z467⟩,(R u71 Z1161 71),(R u101 Z1940 101),Z2786⟩,⟨⟨Z635,(R Z3910 u32 32),Z635,Z635⟩,(R Z1363 u28 28),Z2220,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R Z4098 u60 60),Z879,Z879⟩,Z1569,Z2432⟩,⟨⟨(R u7 Z339 7),Z3575,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,Z1817,Z2674⟩,⟨⟨Z488,Z3776,Z488,Z488⟩,Z1219,Z2049,Z2819⟩,⟨⟨Z698,Z3951,Z698,Z698⟩,(R u92 Z1430 92),Z2253,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z4130,Z908,Z908⟩,Z1595,(R u57 Z2503 57)⟩,⟨⟨Z387,Z3635,Z387,Z387⟩,Z1094,Z1865,Z2692⟩,⟨⟨Z535,Z3818,Z535,Z535⟩,(R u57 Z1250 57),(R u121 Z2100 121),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z736 71),(R Z4002 u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1450,(R u101 Z2307 101),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z186,Z3467,Z186,Z186⟩,⟨Z944,Z4156,Z944,Z944⟩,(R u101 (R u65 Z1703 65) 101),Z2560⟩,⟨⟨Z441,Z3668,Z441,Z441⟩,Z1125,(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨(R u92 Z578 92),Z3874,(R u92 Z578 92),(R u92 Z578 92)⟩,(R (R Z1312 u28 28) u58 58),Z2158,(R u121 Z2941 121)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1498,Z2341,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4072 u32 32),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1534,Z2378⟩,⟨⟨(R Z296 u69 69),Z3534,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1001 92),Z1758,Z2639⟩,⟨⟨Z473,Z3722,Z473,Z473⟩,(R u71 Z1171 71),(R u37 (R u7 Z1971 7) 37),Z2792⟩,⟨⟨(R Z649 u69 69),Z3922,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1367,Z2224,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,Z4106,Z884,Z884⟩,(R Z1577 u32 32),Z2437⟩,⟨⟨(R u7 Z343 7),Z3589,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,Z1825,Z2678⟩,⟨⟨Z497,Z3783,Z497,Z497⟩,Z1223,Z2056,Z2839⟩,⟨⟨Z703,Z3959,Z703,Z703⟩,(R u92 Z1435 92),Z2260,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨Z912,(R Z4137 u60 60),Z912,Z912⟩,(R u128 (R u92 Z1639 92) 128),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z398 1),Z3645,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1102,Z1869,Z2700⟩,⟨⟨Z543,Z3825,Z543,Z543⟩,(R u121 Z1268 121),Z2112,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z745 71),Z4017,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1472,(R u101 Z2316 101),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z190,Z3481,Z190,Z190⟩,⟨Z956,Z4160,Z956,Z956⟩,Z1726,(R Z2566 u58 58)⟩,⟨⟨Z447,Z3690,Z447,Z447⟩,Z1129,(R u37 Z1911 37),Z2753⟩,⟨⟨Z599,Z3878,Z599,Z599⟩,(R u92 Z1317 92),(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z795,Z4045,Z795,Z795⟩,Z1506,Z2345,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,(R (R Z4076 u32 32) u60 60),Z866,Z866⟩,Z1543,Z2383⟩,⟨⟨(R u71 Z327 71),Z3563,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,Z1765,Z2644⟩,⟨⟨Z480,Z3756,Z480,Z480⟩,Z1177,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z678,(R Z3934 u60 60),Z678,Z678⟩,(R u92 Z1375 92),Z2232,Z3086⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3386,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,Z4112,Z895,Z895⟩,Z1583,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z364 71),Z3599,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1074 u69 69),Z1842,Z2684⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,Z1229,Z2064,Z2857⟩,⟨⟨(R u7 Z714 7),Z3979,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 Z1439 92),Z2265,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z159,Z3441,Z159,Z159⟩,⟨Z916,(R Z4144 u60 60),Z916,Z916⟩,(R u128 (R u92 Z1650 92) 128),Z2542⟩,⟨⟨(R u65 Z415 65),Z3654,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1108,(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨Z548,Z3837,Z548,Z548⟩,(R u121 Z1276 121),(R Z2138 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z751 71),Z4028,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1488,Z2325,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z261,Z3508,Z261,Z261⟩,⟨Z969,(R Z4164 u56 56),Z969,Z969⟩,Z1730,(R Z2588 u122 122)⟩,⟨⟨Z453,Z3701,Z453,Z453⟩,(R u7 Z1139 7),Z1931,Z2770⟩,⟨⟨(R Z620 u5 5),Z3882,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 Z1328 92),Z2191,(R u57 Z3012 57)⟩,⟨⟨Z809,Z4049,Z809,Z809⟩,Z1510,Z2356,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3335,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z875,Z4086,Z875,Z875⟩,Z1564,Z2392⟩,⟨⟨Z334,Z3569,Z334,Z334⟩,(R Z1046 u5 5),Z1791,Z2651⟩,⟨⟨Z484,Z3762,Z484,Z484⟩,(R (R Z1206 u32 32) u56 56),Z2022,Z2804⟩,⟨⟨Z683,Z3940,Z683,Z683⟩,(R u92 Z1425 92),Z2241,(R u128 (R u92 Z3097 92) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3397,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,(R Z4125 u56 56),Z903,Z903⟩,Z1590,Z2488⟩,⟨⟨(R u71 Z368 71),Z3610,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1085,Z1849,Z2688⟩,⟨⟨Z526,Z3794,Z526,Z526⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u128 Z2893 128)⟩,⟨⟨(R u7 Z723 7),(R Z3995 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 Z1445 92),Z2276,Z3158⟩⟩,⟨⟨⟨Z180,Z3449,Z180,Z180⟩,⟨Z924,(R Z4150 u60 60),Z924,Z924⟩,(R u37 (R u1 Z1677 1) 37),Z2551⟩,⟨⟨(R u65 Z424 65),Z3661,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1114,(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨(R Z570 u28 28),Z3861,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1288,(R Z2143 u58 58),(R u121 Z2937 121)⟩,⟨⟨Z765,Z4032,Z765,Z765⟩,Z1494,Z2333,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3514,(R Z271 u5 5),(R Z271 u5 5)⟩,Z980,Z1749,(R Z2593 u122 122)⟩,⟨⟨Z457,Z3710,Z457,Z457⟩,(R u7 Z1146 7),(R u101 Z1936 101),(R Z2776 u56 56)⟩,⟨⟨Z626,Z3886,Z626,Z626⟩,Z1353,Z2205,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z823 1),Z4064,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1520,Z2365,(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4069 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1530,Z2374⟩,⟨⟨Z290,Z3525,Z290,Z290⟩,(R Z994 u28 28),Z1755,Z2616⟩,⟨⟨Z469,Z3718,Z469,Z469⟩,(R u71 Z1163 71),(R u101 Z1941 101),Z2788⟩,⟨⟨Z637,Z3914,Z637,Z637⟩,(R Z1364 u28 28),Z2221,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z880,Z4100,Z880,Z880⟩,Z1571,Z2434⟩,⟨⟨(R u7 Z340 7),Z3577,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,Z1818,Z2675⟩,⟨⟨Z490,Z3778,Z490,Z490⟩,Z1220,Z2053,Z2824⟩,⟨⟨Z699,(R Z3956 u56 56),Z699,Z699⟩,(R u92 Z1431 92),Z2257,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3430,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4131,Z909,Z909⟩,Z1604,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z389 1),Z3641,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1096,Z1866,Z2693⟩,⟨⟨Z538,Z3820,Z538,Z538⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z739 71),(R Z4013 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1451,(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3469,Z187,Z187⟩,⟨Z947,Z4157,Z947,Z947⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58)⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,Z1126,(R u37 Z1907 37),(R u101 Z2745 101)⟩,⟨⟨(R u92 Z586 92),Z3875,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1313 u58 58),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R Z779 u32 32),Z4042,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1499,Z2342,(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z4073 u32 32),Z859,Z859⟩,Z1537,Z2379⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3540,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1019,Z1760,Z2641⟩,⟨⟨Z476,Z3724,Z476,Z476⟩,(R u71 Z1172 71),(R u37 (R u7 Z1973 7) 37),Z2795⟩,⟨⟨(R Z651 u69 69),(R Z3931 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1369 92),Z2227,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,Z4109,Z887,Z887⟩,Z1580,Z2439⟩,⟨⟨(R u7 Z344 7),Z3591,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1064,Z1831,Z2679⟩,⟨⟨Z499,Z3784,Z499,Z499⟩,Z1224,Z2058,Z2843⟩,⟨⟨Z704,(R Z3965 u32 32),Z704,Z704⟩,(R u92 Z1436 92),Z2261,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z155,Z3436,Z155,Z155⟩,⟨Z913,Z4138,Z913,Z913⟩,(R u128 Z1642 128),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z402 1),Z3651,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1103,Z1870,(R u37 Z2703 37)⟩,⟨⟨Z545,Z3830,Z545,Z545⟩,(R u121 Z1270 121),Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z746 71),(R Z4019 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1473,(R u101 Z2317 101),Z3211⟩⟩,⟨⟨⟨Z191,Z3483,Z191,Z191⟩,⟨Z958,Z4161,Z958,Z958⟩,Z1727,(R Z2567 u58 58)⟩,⟨⟨Z450,Z3691,Z450,Z450⟩,(R u7 Z1132 7),(R u37 Z1912 37),Z2758⟩,⟨⟨Z602,Z3879,Z602,Z602⟩,Z1322,(R Z2169 u122 122),Z2999⟩,⟨⟨Z796,(R Z4046 u56 56),Z796,Z796⟩,Z1507,Z2346,(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3330,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,(R Z4077 u32 32),Z868,Z868⟩,Z1546,Z2385⟩,⟨⟨(R u71 Z330 71),Z3564,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1030,Z1773,Z2645⟩,⟨⟨Z481,Z3758,Z481,Z481⟩,Z1182,(R u101 (R u71 Z1999 71) 101),Z2800⟩,⟨⟨Z679,Z3936,Z679,Z679⟩,Z1393,Z2234,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z4113,Z897,Z897⟩,Z1584,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3601,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),Z1843,Z2685⟩,⟨⟨Z515,Z3791,Z515,Z515⟩,Z1233,(R u57 Z2067 57),Z2858⟩,⟨⟨(R u7 Z716 7),Z3981,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 Z1440 92),Z2269,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z160,Z3443,Z160,Z160⟩,⟨Z917,Z4145,Z917,Z917⟩,(R u128 (R u92 Z1651 92) 128),Z2544⟩,⟨⟨(R u65 Z418 65),Z3656,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1109,(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨⟨(R Z567 u28 28),Z3840,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1277 121),(R Z2140 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z754,Z4029,Z754,Z754⟩,Z1489,Z2329,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z264,Z3509,Z264,Z264⟩,⟨Z970,(R Z4165 u60 60),Z970,Z970⟩,Z1732,(R Z2589 u122 122)⟩,⟨⟨Z454,Z3703,Z454,Z454⟩,(R u7 Z1141 7),(R u101 Z1932 101),Z2771⟩,⟨⟨(R Z621 u5 5),Z3883,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1339 u122 122),Z2193,(R u57 Z3013 57)⟩,⟨⟨Z811,(R Z4050 u32 32),Z811,Z811⟩,Z1517,Z2359,(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z876,(R Z4095 u56 56),Z876,Z876⟩,Z1565,Z2404⟩,⟨⟨(R u7 Z335 7),Z3570,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1047 u5 5),Z1799,Z2657⟩,⟨⟨Z485,Z3763,Z485,Z485⟩,Z1209,Z2026,Z2805⟩,⟨⟨Z685,Z3943,Z685,Z685⟩,(R u92 Z1426 92),Z2250,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3401,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,(R Z4126 u60 60),Z905,Z905⟩,Z1591,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z369 71),Z3613,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1087,Z1850,Z2689⟩,⟨⟨Z529,Z3795,Z529,Z529⟩,(R u57 Z1244 57),Z2086,(R u128 Z2894 128)⟩,⟨⟨(R u7 Z725 7),(R Z3996 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 Z1446 92),(R u37 Z2291 37),Z3168⟩⟩,⟨⟨⟨Z182,Z3451,Z182,Z182⟩,⟨Z926,Z4153,Z926,Z926⟩,(R u37 (R u1 Z1678 1) 37),Z2553⟩,⟨⟨(R u65 Z431 65),Z3663,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u101 Z1901 101),(R u101 Z2734 101)⟩,⟨⟨(R Z571 u28 28),Z3866,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1293,Z2145,(R u121 Z2938 121)⟩,⟨⟨Z769,Z4033,Z769,Z769⟩,Z1495,Z2335,Z3237⟩⟩,⟨⟨⟨Z284,Z3515,Z284,Z284⟩,Z982,Z1750,Z2594⟩,⟨⟨Z459,Z3712,Z459,Z459⟩,(R u7 Z1148 7),(R u101 Z1937 101),Z2780⟩,⟨⟨Z628,Z3895,Z628,Z628⟩,Z1355,Z2217,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z827 1),(R Z4065 u32 32),(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1521 u32 32),Z2368,(R u128 Z3311 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
