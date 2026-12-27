import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055131685) (lf 104576584825608357357961242) (lf 3252619)) (node (lf 14027071633) (lf 11363716797751741415444) (lf 15772475619) (lf 3227975)) (node (lf 32437539397651) (lf 4228309023) (lf 15906726115) (lf 12483354682)) (node (lf 55528894275589) (lf 778319) (lf 2023651) (lf 131952670539816))) (node (node (node (lf 11074084997) (lf 15034081376) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 53332555767837) (lf 3490067)) (node (lf 15944596496389) (lf 1107989974220161190) (lf 1892455) (lf 3490135)) (node (lf 10805829783) (lf 811075) (lf 59930162339885) (lf 16912449543)) (node (lf 1368103) (lf 5839167571) (lf 2023543) (lf 102266661453876))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 139103053652125) (lf 3408169)) (node (lf 6641530511650192507012) (lf 9224227823600260169882) (lf 9076843046387410583718) (lf 3539301)) (node (lf 53330676293661) (lf 125908377182341) (lf 62129856929895) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 14832804051) (lf 8389615675) (lf 116560447045686))) (node (node (node (lf 9961593105864873607174) (lf 16644964464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 1843297) (lf 3408183)) (node (lf 100615985488019) (lf 16979959965) (lf 15638257833) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 128104984289447) (lf 1761433) (lf 1007679) (lf 126456320278586)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 14832853147) (lf 3350935)) (node (lf 1812127763) (lf 1499191) (lf 107598678076773038304280612) (lf 3244363)) (node (lf 1286173) (lf 864796144299262110) (lf 9224444023324234498218) (lf 1695879)) (node (lf 125905692565667) (lf 1827023) (lf 2056403) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 2031695) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 68725718556701) (lf 3375385)) (node (lf 46732801155093) (lf 35737953558581) (lf 56631493189671) (lf 3342685)) (node (lf 12819095707) (lf 1859779) (lf 132507057873069) (lf 94568200896536)) (node (lf 56628003282983) (lf 14698586323) (lf 7986798679) (lf 13893009460))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 6510338139) (lf 3375405)) (node (lf 7822230220957885309060) (lf 16980123835) (lf 57731273498665) (lf 3228009)) (node (lf 87046201075363972919820304) (lf 12027736546106338197510) (lf 132507192090855) (lf 94568469331996)) (node (lf 57727112241189) (lf 12618104422856248672326) (lf 8255266875) (lf 126456051843126))) (node (node (lf 1695889) (lf 12148170915) (lf 6510321697) (lf 3359035)) (node (lf 7895918115861830975622) (lf 1564735) (lf 16712016101) (lf 3416479)) (node (lf 24741763391523) (lf 1925339) (lf 958547) (lf 98967321215016)) (node (lf 1044928033423917192) (lf 15101239449) (lf 1024097) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 2031811) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 9224371956933029675162) (lf 3547567)) (node (lf 10403094675) (lf 93696104730989123407855638) (lf 130307497681061) (lf 3227987)) (node (lf 10478164982626875768844) (lf 4362592289) (lf 59930565189677) (lf 15033171975)) (node (lf 125905692598437) (lf 14027432081) (lf 1728691) (lf 116559775957036))) (node (node (node (lf 73735) (lf 117661971955796) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 123709890977949) (lf 3522841)) (node (lf 86321931657363) (lf 35737953558553) (lf 131407143526599) (lf 3318163)) (node (lf 14966841503) (lf 11953940561512599404548) (lf 132507057823917) (lf 105563317338136)) (node (lf 100616656707747) (lf 14698569875) (lf 16712130775) (lf 126455917625396))) (node (node (node (lf 11342585993) (lf 138553498501216) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 6376054815) (lf 3408175)) (node (lf 47830433718291) (lf 12953493677) (lf 132506789404901) (lf 3211631)) (node (lf 123708011454621) (lf 1712327) (lf 1076488969238724782) (lf 105563585773596)) (node (lf 57727112241161) (lf 9076798001593970114710) (lf 16980598971) (lf 105565599039546))) (node (node (lf 1695919) (lf 12282388627) (lf 6913040483) (lf 3375425)) (node (lf 10330428896601853558792) (lf 4362592303) (lf 136905372803241) (lf 3383707)) (node (lf 29140078370853) (lf 14832738501) (lf 1007715) (lf 13087604776)) (node (lf 32438747504683) (lf 2040033) (lf 794689) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 14228774996) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 68725718605909) (lf 3244303)) (node (lf 7748434236364146507923) (lf 105015642841255) (lf 1062977070778040484) (lf 3490133)) (node (lf 4228128799) (lf 106115624206496) (lf 68727060930605) (lf 16107044871)) (node (lf 125906229502117) (lf 16174948497) (lf 8389566517) (lf 131952938975276))) (node (node (node (lf 1122439) (lf 16644735060) (lf 1122439) (lf 1122439)) (lf 35737416605713) (lf 139103322218701) (lf 3490077)) (node (lf 117110136283283) (lf 31339638497305) (lf 131407143297191) (lf 3391845)) (node (lf 35736342749209) (lf 15369674949) (lf 139104127590573) (lf 116558433779736)) (node (lf 127005875314855) (lf 12544308438262509879316) (lf 16577650871) (lf 102266795671606))) (node (node (node (lf 24740957888517) (lf 138553766936676) (lf 24740957888517) (lf 24740957888517)) (lf 3959857203) (lf 122610245099679) (lf 3473717)) (node (lf 84023517546408279781031942) (lf 16980123821) (lf 16175145191) (lf 3391859)) (node (lf 7084274890716363292816) (lf 1908873) (lf 132507192107185) (lf 116558702215196)) (node (lf 97318121824421) (lf 1843415) (lf 16980599005) (lf 116560715481146))) (node (node (lf 3288473609) (lf 11363716797751741530148) (lf 6913024035) (lf 3178821)) (node (lf 10268876937) (lf 4228341815) (lf 7315742763) (lf 11275395112)) (node (lf 55528894308389) (lf 14832738445) (lf 811059) (lf 117659019165736)) (node (lf 837765199746654370) (lf 1117015867253227672) (lf 3162371) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 59926403964965) (lf 14967087323) (lf 3285391)) (node (lf 7674638256168252833928) (lf 12148170917) (lf 15504007331) (lf 3342663)) (node (lf 50031738724379) (lf 106115691405495) (lf 16846266603) (lf 12885426183)) (node (lf 95119098552483) (lf 909391) (lf 2023635) (lf 16644374568))) (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 16040452267) (lf 53332555702301) (lf 3178773)) (node (lf 29139004497941) (lf 1107989974220161174) (lf 57731273482311) (lf 3539287)) (node (lf 12819112095) (lf 1614019) (lf 68726792233005) (lf 16912539772)) (node (lf 30239321546787) (lf 6107603027) (lf 974951) (lf 105565196386356))) (node (node (node (lf 22541666164741) (lf 131955757547606) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607919) (lf 8265136760400524181660) (lf 3457321)) (node (lf 7822122132367603810436) (lf 12953542837) (lf 9076870068535266164902) (lf 3359079)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 7584211047) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 14295802005) (lf 1007723) (lf 117659958689846))) (node (node (node (lf 1187975) (lf 138554572243056) (lf 1187975) (lf 1187975)) (lf 3691405331) (lf 6510338141) (lf 3473719)) (node (lf 118209782145171) (lf 864793395117523100) (lf 136905372803301) (lf 3219847)) (node (lf 11208532131) (lf 1925325) (lf 974965) (lf 131951865233436)) (node (lf 97318121808009) (lf 16711868569) (lf 778303) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14967070931) (lf 3449251)) (node (lf 5570224147) (lf 34638307680279) (lf 107598678058756990325784612) (lf 3260747)) (node (lf 51129237069845) (lf 860289795624386718) (lf 1941613) (lf 14228185172)) (node (lf 125906229436579) (lf 1958095) (lf 2056371) (lf 102266124582956))) (node (node (node (lf 11074183301) (lf 2031823) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715651750) (lf 105181121531399715726917660) (lf 3408153)) (node (lf 46732801187861) (lf 31339772813353) (lf 108203214782563847118798886) (lf 3211615)) (node (lf 14966579355) (lf 1613893) (lf 139104127639781) (lf 98966247473176)) (node (lf 56628540153895) (lf 14295916691) (lf 7986798647) (lf 116560312827956))) (node (node (node (lf 11342520453) (lf 126458870415456) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 6510338135) (lf 3440941)) (node (lf 1237015) (lf 16980074677) (lf 62129454243881) (lf 3359083)) (node (lf 106113677910169) (lf 15503909063) (lf 132507192058031) (lf 98966515908636)) (node (lf 26940786663433) (lf 12618104422856248672278) (lf 8255135803) (lf 131953610063926))) (node (node (lf 1302663) (lf 12148170899) (lf 12986944728738600452128) (lf 3391803)) (node (lf 1253401) (lf 35738356244535) (lf 136904835899561) (lf 3441021)) (node (lf 29139809902627) (lf 1053962173398220994) (lf 958515) (lf 100066832859176)) (node (lf 1044931881915957384) (lf 2040021) (lf 1024065) (lf 13087801408)))) (node (node (node (node (lf 1597603) (lf 16912449603) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 1810525) (lf 3178761)) (node (lf 12013707411) (lf 93696104703966975552176150) (lf 130307766132901) (lf 3375445)) (node (lf 8117288054694580748428) (lf 11806208975238511067168) (lf 68726792478765) (lf 15033491552)) (node (lf 99517145063557) (lf 132506252353741) (lf 1126035161941164210) (lf 117659287601196))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 139103053766869) (lf 3244315)) (node (lf 99516071190675) (lf 31339772715033) (lf 131407143526567) (lf 3408225)) (node (lf 8191210140627843104918) (lf 14295867589) (lf 139104396091597) (lf 13087473688)) (node (lf 127004935774371) (lf 8043744303020015894674) (lf 16712130743) (lf 131953475846196))) (node (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (lf 7084346957107568115856) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 30238650343447) (lf 12953493661) (lf 136904835916005) (lf 3285391)) (node (lf 106113677861009) (lf 1630345) (lf 1974385) (lf 10469531676)) (node (lf 89464347826477860678582308) (lf 15101255893) (lf 2072701) (lf 13087752250))) (node (node (lf 927837191354318982) (lf 6863008549520194945170) (lf 7181475939) (lf 3408193)) (node (lf 10330428900450345598984) (lf 4362592287) (lf 16175145129) (lf 10201653272)) (node (lf 24741763391493) (lf 15906480325) (lf 1007699) (lf 11274936360)) (node (lf 32438613270563) (lf 1843353) (lf 8389533793) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 14362001487) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 51133398294557) (lf 3260687)) (node (lf 1220629) (lf 105015642742935) (lf 1044961022799544484) (lf 3539285)) (node (lf 2080595991) (lf 565315) (lf 62129722466349) (lf 16107233392)) (node (lf 125906229436549) (lf 132506252353681) (lf 7852564565) (lf 16644407340))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 139103322218653) (lf 3522845)) (node (lf 86321931657349) (lf 35737953443865) (lf 9076870068535266394310) (lf 3424613)) (node (lf 18143888220177) (lf 14295801989) (lf 9298240007368015970476) (lf 117657945423896)) (node (lf 127005875298467) (lf 12544308434414017740820) (lf 16712122600) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 131956831289446) (lf 42334217805837) (lf 42334217805837)) (lf 3557187619) (lf 1008928926708908190) (lf 3506485)) (node (lf 100615582834835) (lf 16980123805) (lf 132506789404841) (lf 3506547)) (node (lf 8264866511433774596240) (lf 1044949476048404616) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 92919941079177) (lf 16711950551) (lf 16980484317) (lf 117660227125306))) (node (node (lf 11879456905) (lf 11363716797751741530132) (lf 15504023779) (lf 3227973)) (node (lf 720660063086346376) (lf 4228341807) (lf 7449960491) (lf 12080701492)) (node (lf 55528088969221) (lf 15906480269) (lf 679987) (lf 123156577386536)) (node (lf 1053937981860438178) (lf 1794139) (lf 3187075) (lf 131954281152576))))) (node (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 11068532859376786292772) (lf 14832853203) (lf 3293443)) (node (lf 1204243) (lf 12148056213) (lf 1876069) (lf 3162443)) (node (lf 10404368998033204142098) (lf 106115691372719) (lf 16040943843) (lf 12886007872)) (node (lf 99517145063587) (lf 1712335) (lf 2023603) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 15436734566) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 68725987057693) (lf 3211543)) (node (lf 46731190542357) (lf 1107986125593821334) (lf 57731273252903) (lf 3359067)) (node (lf 14966595743) (lf 1630403) (lf 132507057873125) (lf 85772107743256)) (node (lf 56627600613411) (lf 5704933395) (lf 974935) (lf 13087703092))) (node (node (node (lf 22541666230281) (lf 16644751446) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766697) (lf 9298154428528259072156) (lf 3522857)) (node (lf 7822230220957885309074) (lf 12953542829) (lf 1908841) (lf 3408231)) (node (lf 53328528744465) (lf 1630279) (lf 7449960495) (lf 16644243480)) (node (lf 1384489) (lf 990909030104334484) (lf 1007707) (lf 123157516910646))) (node (node (node (lf 1302673) (lf 16913465468) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 53332690051105) (lf 3506487)) (node (lf 118209782210711) (lf 1135012671697289372) (lf 16175145189) (lf 3375485)) (node (lf 11476983971) (lf 1794255) (lf 1007733) (lf 16644276252)) (node (lf 792726454291169416) (lf 1843413) (lf 14093861976347205419070) (lf 16644522042)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 16846151899) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 93694038668630720082395158) (lf 130307766132963) (lf 3293515)) (node (lf 51129505521677) (lf 1581121) (lf 62129722712109) (lf 14362001415)) (node (lf 99517413531813) (lf 1712209) (lf 1859795) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 16912449615) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 123709890978005) (lf 3424537)) (node (lf 46732801122309) (lf 31339772813337) (lf 108203214755541699262988326) (lf 3244383)) (node (lf 12819095703) (lf 55531042086981) (lf 139104396091621) (lf 100065759117336)) (node (lf 56628540137507) (lf 14698602707) (lf 7986667575) (lf 117659824472116))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607913) (lf 6510338079) (lf 3457325)) (node (lf 17044108140563) (lf 16980074669) (lf 62129454227497) (lf 3391851)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 1080995317913796814) (lf 100066027552796)) (node (lf 57727649128487) (lf 12618104419007622332438) (lf 16980599019) (lf 16644489270))) (node (node (lf 1433735) (lf 12550856883) (lf 123709890896033) (lf 3440955)) (node (lf 10330320810210796666888) (lf 4362592315) (lf 15638241449) (lf 3473789)) (node (lf 55528088969251) (lf 1679437) (lf 974931) (lf 102265856147496)) (node (lf 1044931881915941000) (lf 1745049) (lf 925793) (lf 12885549120)))) (node (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154468903) (lf 53332555817045) (lf 3162383)) (node (lf 14161191059) (lf 93696104730989123407757334) (lf 128108474179749) (lf 3391829)) (node (lf 1302559) (lf 12953575601) (lf 68727060930661) (lf 15301640199)) (node (lf 125906229469349) (lf 16175079633) (lf 8389566565) (lf 123156845821996))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 26941055115281) (lf 139103053766813) (lf 3277083)) (node (lf 99516339626131) (lf 35737953542185) (lf 135805726941383) (lf 3514795)) (node (lf 1318945) (lf 15369609413) (lf 139104396091565) (lf 10201194520)) (node (lf 100617059377319) (lf 1744981) (lf 16577781975) (lf 16644472884))) (node (node (node (lf 6198790635083801870468) (lf 131956697071716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466419) (lf 123710025195735) (lf 3391797)) (node (lf 47830836387863) (lf 16980123829) (lf 15638257893) (lf 3482023)) (node (lf 123708011454617) (lf 1712325) (lf 132507192107241) (lf 13087506460)) (node (lf 89464347826474012186542088) (lf 1761493) (lf 14020088513050675347548) (lf 12482895930))) (node (node (lf 1187857) (lf 1482805) (lf 6778806307) (lf 3440961)) (node (lf 10330428900450345582600) (lf 34638576148527) (lf 16712016041) (lf 10469212167)) (node (lf 55528357437477) (lf 13758931085) (lf 1007667) (lf 13892911144)) (node (lf 58827831877675) (lf 16711950489) (lf 8389402689) (lf 123158187999296)))) (node (node (node (node (lf 9463472261) (lf 14362992726) (lf 9463472261) (lf 9463472261)) (lf 91277957943850287122169894) (lf 53332555767885) (lf 3326223)) (node (lf 46730922074131) (lf 135802505322663) (lf 1062975421309026468) (lf 3359063)) (node (lf 4228112407) (lf 581699) (lf 68726792429645) (lf 2031623)) (node (lf 6641602578041397330052) (lf 8855446076609906966672) (lf 7852564533) (lf 138550008840236))) (node (node (node (lf 1368199) (lf 123159664394326) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 139103053717709) (lf 3178785)) (node (lf 99516071190661) (lf 11585104751532957909034) (lf 9076870068535266394278) (lf 3457381)) (node (lf 35736342732825) (lf 15369543813) (lf 9298226494919463764140) (lf 123155503644696)) (node (lf 127005875364007) (lf 102762974726246480931749908) (lf 2056315) (lf 12214460470))) (node (node (node (lf 774704907479523460) (lf 16644882534) (lf 774704907479523460) (lf 774704907479523460)) (lf 3557187603) (lf 1008928926440472734) (lf 3522869)) (node (lf 100615985504407) (lf 16980025517) (lf 16712016103) (lf 3252619)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 1085498367919587504) (lf 123155772080156)) (node (lf 128104447402149) (lf 15101255833) (lf 139105000063196) (lf 123157785346106))) (node (node (lf 14026940553) (lf 93091568007182266614972436) (lf 15772459235) (lf 3342661)) (node (lf 1269787) (lf 4228341791) (lf 109412288176133265261609002) (lf 12214255623)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 111830139851395718072385586) (lf 125355600674856)) (node (lf 1053944578930204834) (lf 6376104027) (lf 3195139) (lf 16644571200))))) (node (node (node (node (node (lf 1335429) (lf 15301640259) (lf 1335429) (lf 1335429)) (lf 11068532859376786243596) (lf 16846135515) (lf 3326211)) (node (lf 1812111379) (lf 99517749035156) (lf 59930430971973) (lf 3195211)) (node (lf 120407194820755) (lf 106115691372703) (lf 16040943787) (lf 1597575)) (node (lf 125905424130211) (lf 1695943) (lf 2056419) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 16107823216) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 68725718556749) (lf 3277079)) (node (lf 46730922074117) (lf 1107989974220062870) (lf 61029808365639) (lf 3277149)) (node (lf 10671579287) (lf 1728707) (lf 139104396091627) (lf 92369177608216)) (node (lf 30239724216359) (lf 102157552558725185994768402) (lf 974903) (lf 12080242740))) (node (node (node (lf 9740061023700435124228) (lf 138552827412566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030833321) (lf 1826911) (lf 3309867)) (node (lf 7822230220957683957892) (lf 12953542813) (lf 62129454243941) (lf 3457383)) (node (lf 53330676293657) (lf 12027664488512300269574) (lf 110620845065368920025317422) (lf 138548666662936)) (node (lf 22542605918217) (lf 1761367) (lf 1007675) (lf 125356540198966))) (node (node (lf 1433745) (lf 12282405043) (lf 6510338081) (lf 3522871)) (node (lf 6715326495144419672198) (lf 1135009372759752860) (lf 132506789388457) (lf 3391869)) (node (lf 1351717) (lf 1925327) (lf 958563) (lf 138548935098396)) (node (lf 1044931881915957412) (lf 16711950549) (lf 1024113) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 2031683) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 14967070875) (lf 3514795)) (node (lf 10134659219) (lf 93696104730989123407855654) (lf 128108474425509) (lf 3342667)) (node (lf 10478164982626875818004) (lf 4362592305) (lf 68726792478821) (lf 14362402902)) (node (lf 95119098552453) (lf 16174948557) (lf 1859763) (lf 13892943916))) (node (node (node (lf 13221798021) (lf 16913129596) (lf 13221798021) (lf 13221798021)) (lf 26941189365801) (lf 139103322218715) (lf 3490073)) (node (lf 83418980732527781374738436) (lf 35737953558569) (lf 108203214782563847118569510) (lf 3277151)) (node (lf 14966579351) (lf 55531042021381) (lf 132507057823949) (lf 102264782405656)) (node (lf 56628540203047) (lf 14430134419) (lf 16712130791) (lf 123157382692916))) (node (node (node (lf 10268844169) (lf 16644833376) (lf 10268844169) (lf 10268844169)) (lf 132503030800529) (lf 6376087639) (lf 3359023)) (node (lf 30238247673875) (lf 16980074653) (lf 1621357445551800420) (lf 3441003)) (node (lf 106113677893785) (lf 1630405) (lf 1080995317913600174) (lf 102265050841116)) (node (lf 57728185999399) (lf 12618104422856248573974) (lf 16980599003) (lf 138550679928886))) (node (node (lf 1433759) (lf 12282388643) (lf 1013431976714698912) (lf 3350935)) (node (lf 10330428900450345598996) (lf 4362592311) (lf 16712081641) (lf 3359103)) (node (lf 29140078338083) (lf 6241755205) (lf 974899) (lf 105564391079976)) (node (lf 25841543503907) (lf 16711852185) (lf 925761) (lf 13893107776)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 53332555816989) (lf 3211535)) (node (lf 10403111059) (lf 93696104730988573316399126) (lf 1062977070778040516) (lf 3424597)) (node (lf 2214846491) (lf 12953575585) (lf 62129722662957) (lf 15301927012)) (node (lf 125905424130181) (lf 15101206673) (lf 8389566549) (lf 125355869110316))) (node (node (node (lf 581639) (lf 131955623329876) (lf 581639) (lf 581639)) (lf 62125695672361) (lf 139103322218709) (lf 3326235)) (node (lf 117108525670547) (lf 35737953542169) (lf 135805726941351) (lf 3375461)) (node (lf 18144022470681) (lf 13758931077) (lf 139104127590605) (lf 13892780056)) (node (lf 127005338443943) (lf 12544200348022960848916) (lf 16577781943) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 16644866148) (lf 24740957921293) (lf 24740957921293)) (lf 3691421747) (lf 123710025195679) (lf 3424565)) (node (lf 47832447000599) (lf 12953428125) (lf 136905372803303) (lf 3359091)) (node (lf 123708011454609) (lf 1712265) (lf 132507192107217) (lf 13892812828)) (node (lf 89464347826477860678565896) (lf 16711868629) (lf 16980599021) (lf 13893058618))) (node (node (lf 2214731785) (lf 11363446580124630417428) (lf 7181492323) (lf 3547567)) (node (lf 88520954929289) (lf 34638576148511) (lf 1925227) (lf 10470088732)) (node (lf 29139809902597) (lf 15906611405) (lf 811091) (lf 116559507521576)) (node (lf 10994736874783114616866) (lf 2039961) (lf 7584096321) (lf 125357211287616)))) (node (node (node (node (lf 10000343173) (lf 15033172047) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 68725987057749) (lf 3358995)) (node (lf 46732801122323) (lf 855784546461073558) (lf 1062977070777794724) (lf 3408215)) (node (lf 10805829787) (lf 680003) (lf 68726792429613) (lf 2031751)) (node (lf 8412526040113556504708) (lf 1728595) (lf 7852433461) (lf 100067638165556))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 106114751783081) (lf 139103053717661) (lf 3359011)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 8781695141208057757862) (lf 3506533)) (node (lf 53328528777241) (lf 125908377247941) (lf 1957999) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 12544308438262509764628) (lf 1024123) (lf 13893025846))) (node (node (node (lf 918828892453707908) (lf 138553901154406) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 1004422578034032798) (lf 3359031)) (node (lf 118209782161559) (lf 16980025501) (lf 136904835915945) (lf 3449251)) (node (lf 6644129827) (lf 1695949) (lf 1085498367650955440) (lf 125354795368476)) (node (lf 97318121824393) (lf 2040023) (lf 1007711) (lf 125356808634426))) (node (node (lf 11879587985) (lf 11363716796102272647188) (lf 15369789603) (lf 3211591)) (node (lf 32437673631771) (lf 4228309039) (lf 16040960235) (lf 12214919222)) (node (lf 55528894341157) (lf 647239) (lf 2056439) (lf 126455112319016)) (node (lf 1417261) (lf 6241869851) (lf 3227907) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a0636e86c88cef1b7434046398dc618e22fec6e30bf9018637080608c8b19dc322463f8dd218fa30fc6e90c3d19ae374866a8c2b1ad430a46518d6a1a82327c6d50d8d1886378862088031bc420046198de218620b0c6f102c10236378808c8afb1b6c2be463f8db215f227ec6cf09f9188636584fc8c3f1b3427e44018d4a10021d3c691074d0d76346835c843b194410e46198c9e08720b0c63f02c1023630f808c8c2b188404640618c2a0182302c61900c1000630280008c0f181c00048af806624d22a3c59b115d0e0e1c1854692770c8449d45718b2a15c2023c031008d195e194865691a70aa4469494f8b2a222a4a0c4f3129d23de1d4894091031664440455184be23da1d3c31f074d0cc618d833088a70e042294349806e0d221a3c037068d036601980d888b70e2c4a84055807201521cec385073903a601d80e8838300f40e041bf807a06fa0e1c03d03850e261c4845a87670c9c1d9454d871615322a7c38b0a9d117e1c4845e88bb0e2422e434d864a0d32111c38b0aa107ee11181fa91ff0e2447f40e78076039a4b5c5b5069612ea480c3a10da3035c1e5461b8c360182312c001120218922fec5fd00011a1e15f86530cd31bc4334463381c60a8a30ec6f10c3917fe08280010bfe18ca2a3c35d0a8e1a1c37186d08dbf16e407282a28da71b7c13d463d80c21854370863c8c371b4c30d496984ae245a4b3c7dd08961f6a1a1c32306851116084844492cb09f432181d292c70e841dc4961836a0a82063c02b018d257e183830500e52576163874c92b705fc0b8877c92b3095c44648bd849622f24abc38b070a157a4aac3a10799254e27284968bf3012c2fc495188f611f42a841fb8a0e07ea4a7c24f129b01440f5494b84b209fa33dc6dd0cf5252602981ea928f15fc4a2c5330bb919562cf8654922b09ec447c6d707711a3e347835c8cab02a44a1441f8b3202a420f80f5111e1952320c471099224543208488928703d4448827a9243167c490494188661042462c2a505460894462493f853e076c143493d8b2a15d42bc85d50c62122249dc47708f221aa43fc597083e0ee2175c2b105d6097c189887f0d7924e62b983b8926f095c311493581a6033c43b493382f2230612b827c8d2b0adc14046558caa1a54376c27d0dbf15ec1dc46439182190a34bc5970baa1a5c1dc46bd81ae16b414846318dda1af2316c6df0c59184630886308c2f185c0304931912203d2306c60d0c8524be0dc82a0925b134424c492b8afe16ea494c413076d249e07182a48d131a241ae4925911e1a52320c6b90c81119623280ee924706840e948af915e122a490c0a90775247e126856081ef03dc0f2486d89e61582012c337004a0df2345c1b1054105ce0b981d68c070d74301868a8c5f1ad431746578b0e11f443685dc8c170cf424d45718cae1964305860d0dd61af42ea85710911247612c888c9237037c152491988f616d41a584d50981245e2d581ab051d245626481ab03a5244e27185ba921f10cc48749118b3e02a4140469d8de21a72311c59904f117e60cb81e8815f000405785f90dc2188a487c3a9078924360cb83410935242e293855a921303740394907848201ca482c52508fa125a342c251048601ca2fdc5fb0d0a0d72481c25904f1240637185fc91ff04ac207845a91fb0e841e548fb8b8e0af243ac87504f123e63da817910ad1a5e37586df0d2d23de2d382f9052123d619c849691e70d2c1e848f191ae1d12477c47f093118e6343835c8c1f183c31c48ed8fee14b43fd48eb83d6058c0f648e986060a8a473c6d7077523962f5886491c717c442748e18b3e166441d48df8dae09fa46ec7b50b3e20e246dc47b092d236629684988a6b091c29a856086e30dcc1b885dc91af0fc446ac5f10e79234e175831291a3160424c46ed8daa1bb2467c3390935233624588cb8d7a183432c827e918706d446183051193161415348c7836209bc14f48c5824601ca461c305053d23063068658917f0fdc427463b8c2218ea326c6d50c9922f611f80728d731ba435c48bb83da07ac0b1819e91730fdc38f48b785aa219245ac5ef10c122ce21485d491630d2c26048ab9156195a457c577077522b61fb87fc91571b7c32548a9877e19ca453c3eb0e7122961f8873c91470fdc1f9884e8e171c2c40c807291430fdc1f688388fa70e841dd46bb8dbe1aea380c7d30e02005244fc24d03d522761fb889b87c2211244cc24d0abd197e32f86f10c51225e030835d0c2e1b8c343489585420a9409680e889a716bc26985ba8ccf184433346ef8de21bba073c127012e039a32ec6110cb9129614984a50799224e07888918caa223e374862a8daf1a6432d461d8dae15f2309c24d02960c62023c061008e185437086128c130184304861c911b05c413c488b82fe09e2444c53103321262443c17904f1221612c85d504f6220e43486ea8d33183c34c488184b209ea373c6e90dcd1b0e37886c2855f16ac157823303560c4c147887f8ce221f6378865e80fb139c12781ed00fa158243dc4f10b7521e6088810f00b2040407f8877800201842fe86e30c2d180600085ff8c0217fa43ac65910e71b5435e487184ae09ea437c6e90d2921b6217843906d521ae000835d0bfe1b7434448698c16195a1dfc6e90ca90ede1db8569077d219e15482b10e55) (q (ReplayFast.packedGroup 6 0x194a05bc7e507e202dc14187e2891f13a424b40b7816e1f92141c5ed0fb902de27780b70e5e0fdc3f240b7816e1f920a0c3cb100203ba05bc0b70eda15ac2b185bb0b6616bc2d887b90fc21f6c15980d703560a4c33283f10ca2123a05bc7e5016e13ac27887df0fc616542ce87e70f420b540a040b7816e1f7c2cd82830fb10abe2f887dc816f16ec2c080b70fb2165c2cf87e70f42065417282d50fc605062f787d0816f16ec2d887db0b661ee42c0814101360f9c1e183ef121a1f7424d872f032a061c06b848f0f421c0435182ad016e18443a78147827e03ba0a0c1410fb2167c2cd87e50f421f7c0a385f30ed9051e3f283f7092a05043ec85970fce1f942cf87a10b361f7c16a87d10bea1f742b5872f028e23dc3dc85f705ba1e2c26982af0fc117de47b82ef0f7112560a087d90b2e1f9c3f2859f0f42166c3ef82d50fa217d43ee84e3092917d63f285f507ea1cba2fac1410fb21f942cf87a10b361f7c2cb87e70be61db416a87d1057613a42cf87a10b2e1f9c3f282df0e9e0b543e8813d014a15ac47b83db0f721f6c06b80ef0c5221f417786bc8be7065427582870b0a16ea24ac5f70fc505063f281410fbe0a0e2ca87e707ce1f742ce87a105aa17c43e84141867205043d085990fce1f941f3890f0fba0a0c24a849709c617b43f14495921e1f5c2c6847d092a0f12141c7d70a5614dc37c41418fca0f9c3ee81410fca17cc3e8828705aa16143f38913050517ce0a0828704d609a438083410da217d43f3414182821f9c3f283e703310a0e2f987e2833317a43ee414183321f9416a83e70fa21f7416f874f02820a0a368c58f0b22176c24e4495887a1be2247c5690ac61f6c4b386d085cb139c46c42838316066c38083ab032a1db4141878b0ad61f441728495091e16cc2d787b90fc20bbc157448f8b26123c2dd44959256176424a83c4931f0e3c1be41818b3a060413e401b8032006c4c749918d7a26164c286ce920f093c48348e984da23a2245c59b057205e424585790aee263e473827c8cc70fc4331498d81ae03ba245c59b02f2122a331c85109de17b4431464f8c9e198a050c043014203d2484c95f05420a8c0de890892f314444bc498b84de09c4191487781aa034443b498984c2098c2fe49878a3e2022492c92501e12616328866493071e5416b875c9303099c143497f85660aec3dd497d81fe04dc087497b876209ac2c94415820610524bcc473101125de13284750c7d086610c821303a50bde12f80d305ed25d634484750c0112f626c85b7090606ec25e416d88ea05b24b9c47b09aa1262479c5b511e50f3634e83cc82e7010c0b942f785ee0a424b8c82f0026002400886c88e1314b42ee4015802a1c2211ac23503ad25be022813b01e900562968537104e004c004801100291c2642a88230a66004c00487088db30e5423746a784b21c1233cc30105fe185a0b6c16d0911050e022814301e910061b784008c070b5416f875086530c9c19485928bf71a3c2fd86070cf2099436c833086df0ee41b783ba8803180c353842a87fb0e8c081841b07fa10023b8c31f06360eea224c5b509aa1dc21fec3a307fa0ee220ac3a3082a1124200463d87420e94312c62501b1018603086170cf217f41d283b907760dbc19841498c7a05224b6c31f06421872095c12b08bd254e2e3861c92a30e8c20a83b8926b0cd44a946bf866a135424b46158b4a2112245c48b0d821afc32e869904fa15ec49040cd82e20ae448886590c9a196c3878207040a016c02c80a904b207cc0f881f50d121a3c3008609074a0404066861492031e2447bc5b30b751bde00486f6902b00cc01880f09023193c32c42f385e20bcc302480d88e2132424447078a6e14ac3d48706901305d42444805828e04f43ae48018d3a18a23f5c0a508420ee23d2c2270a9d1dc61a5847b123212ec113854f037e13fc0b184988eab105420e868e8cef181433b83488e6716ac0d584c90e65119606b83a10ca6196c34e862f0d321192399c47109591196367846507711be600486f8825304a409884108de7002437947238dba09f2226c449089a225a38bc045028a03d2389c1f308f20582086c04303a9033e1d080d707720434077408d874a033c046470f846a015c103470980221a32383c0130022002435247058b3e02a413d40018002191c0fb46fb89ae16ea37cc01300221c0237bc01300221a42379c01300221ad2378c1f110ed1ba60f988fa8dc7169c14746e19006207c38888768dab095c36a827b0dbb0efc33040498092020a36dc4730c391b6623a861c8b2316441e246d584ae0a42261c257051d12fe25f858109851b3e2d68900802b1c6c00a46cb8e261b2a364c7230d911b1e37986c68d6b1c7c35a46b18e0a1ac2352c6fb0d491a8638786a08d231bdc348468d8e2e1a32337c6f90cdd1b362e788f686d71c241b54325807e0c921a6c38706990d261bf8348868f0dfc1a34349863a0d221a3c31d068d0dae383836a8027004c1b5400980120daa008c01106d5005640680148d97201400a46c9902a0052363c73300291ad640880148d631fac00a46a58f4a0052350c80100291a463aa80148d1b202400a466f8ee20052192c32500290c9e193801486470c8c00a432986520052303c66f0c0d18de337863686bb1ac41ae40018d6200021d3c6dd074d) (ReplayFast.packedGroup 6 0x5fc3434145828a011407946ed90de1bb2313c51f0b7e17520bbc5250931036630d862701b105ae0bb816b0c0124ce297852512e120462f788628cbf197c14844ad899211c42d581ab0ee220442564877884202ac1d089148e5f10cc2ee404d809a03ea2f9c2ad0be5006e2cf801a8c7b0ab4397431f863e18f2157c59d055d032615580c88ee31674499409d856e1a9a046c09d011917ee1c3838b097d0c6e18d85fa80c31dc403041c78566071a067c0a5019d00c601889928fbf16dc3ef46ed8b3e1bb22f9c59f0be5172e0198876803702b400d43fd8b960ff2226c38108991c8e1568722918b002c4d645f78b3617da397c59f0e5d18f6019863c8a0f141c46246fd8b321bf2449c2ad112503262ce80c8930f16544c34933855624ca0a1c2bb028510562e584148e270994389408d84c6023237cc4ed0df126c60758224925b11ec49646bf88f61afa49ac52f126926962d989a48eaf16e43ab48d78b72235a4cbc9b10f05265626c89948de714b44cb434d90561bca01fc03f0699264e022804313251c8e12b859f01521c8c149488f81561084447827e93871b7435e49c181ae051a318c6310ba90a06225899084ef09dc2b582808bf317e415089bf84e21ad24dec5b910561c7c27689b9135a268c35a858f0c1526e612589a6935316e404b48b189c216dc0dc834b0fbe1304125823f13511f7e0dc84e10fbe22c22fcc4ed0bf11f7e2c78581037213843ef49b789da125a4d8c2b90f6926be16c87909353163c4d148958a0e22524d1c95f0dbe01ca263c59d02fe145c26348d98f6a0ab43e6476991b21e7c159876891b30ab415c876a8c4307d431048d7875e038c1e84541854a04b415044fd8a8207d427e48cb874210a4052869690cf1f1415887f48fb70d8c46b47bd804607921d9c3b30b251d2e28b817f1196131a37ec17f04fd1a2e484861c8a0f00ec01e82a489eb079c01081ea894f09bc34542978a0e0b02112c4a7044a0a5c2df85c7016e13d43db874b0592219a27ac4a709ea0ab447b82970b8e02dc2df84a7044a219c16487ce852f129c11287db0e96219c14b82ad0dfa0f7c3e146fd855a1bf43de84f50b4a112c1f589bf074217a4054859f0f9e16ec2d787c905920b6c05b874d04b20b6409f84210fd61e24349869b0d3a105430e865d0c7623f413f811101a205f402d893a852f129c112874b10ce1f6c3cf85a70bd21edc2f689b9049a0b6c14b48a583720a9204bc09713451f7e3ef82a103d601444af47db89ea23dc253822507e226f2253c8a5044a129c39546f98096065c0f644a789ea0f7c39d83eb0e720e842cf85a50be2112c2f487310e8e16ec2d985af0e5a1d041648257016e171c17c82db0e4a02ac21083b90df21a4c377861d094e1792112c7db044a154c1f885ed0fea0b5449348d786d2110a3edc5ef044b13d411283f111ee235c15885f10f890d5e0ca88d8844b13d42dd858107e20fac47b83df13520d5c11287f30fea1ffc3f887bb08961b3c34f886f0fb6166c4d747db8fee23b43ed49af87421fac3014225844a0b5443149a98e860894398435787e20d5c4d7822589ea0fc426f88f704490d5e1f885e91099089612689a9030a08940f5894106ae157c2b084ff044601bc11489b0844b26dc0e1839900de08944d8c31905a6056a4d4c24d09ea16ec2c283f107d6137c47b87e7135207b402589b086e70dcc1a147e388961f8c36888fc937f1f0415687aa937b1ebc15687c49377147c34b49af8bd21fd23efc039007a07aa3a5c4f511ed0a5e15684f507be0fc41f587ab0f5a1ebc3a583a101ae112c16480a5027e0f2c05b86a305f2097c3088667052e03b40d087de898f11c42638488935b09c44af89ac90cf219c4d787ba90cf0adc43349ad935a01ca4dcc7cb055a1eca4dbc5610abe089c4dac4ff044526ce2f687f493630a1c16980c3001e070c037822502b60c624d7c7a3055a1cc24d6c0e10545219e433879e9357014c0f649a989ea269e02881ec8fcb0b2c16a87e505da1ff24d2c5b9089621124d1c12701d10ad615a876f056e1c9a15ac2b505721cc24d0c42912c5267e1378324924f21440f4c5e7109901ee0f3807b03d1232605580a30e711d5e13889268def1d5c37b429f91920a7a343c2590b821a1c311499d905614ac29b86f2933720ac29985270de5266648b86bd0e8125d6009897481230ec40488410922b167c48a4975802200241b582730651071e0e38292921311cc4ba42a7849608fc4af807301ba0a9a109c5b71211084610982110955265e26888da932b1524240896a8fcf09340f341998fca02de05b87e707e20662449c0d704ae02a44498704838f071c07849939312185a2fec0f1013a029c2fe496793120a4a486c2b7014604f44988694910f16cc406c4eb0b751f8e1d080a910fd1f7e02081ea8fb7065424c45f7856617da3dcc3a107911e862d9887a8f1715842ad822104451db62b0855b0442116a157c179101902de05b87d107e20aba397c2570ed9137e2d7828389be16ea064c257110d02de05b80c909de1f8a064c3f1050503160628005019102de47b87b905aa1e8412b83f10fba02dc1fb872f055a0f7c3ed83eb0fb21db605484650e091c0621086f987420ee41e486d190de1a7a2fbc0a908ca24ca2fac6990cc917ce05486d4891702a424544958c3a))) (q (q (ReplayFast.packedGroup 6 0x106c12d867b06631a2c19846a98152167c31a842b8ef61e842154635856e08cc0b8831311521a5209cc73d01520adc2cf8109059e1f7404e85c705da0964329865b10d219a431786990cea23ec15f81f1027210ae3e283650c8104e62e9884d0e22207c3d0877b0466050c18981390c12186c354863511ce10ac1dc48e787460e94082442b86de0ffc21546ed865a0eda12ec3bf0dd9027e12e809e8eab041431b875483030f7c3ad40ad815a0cbc473818093db02b419781810daf1b5c1db409f813e27b20c0c0ad030127be19e849e93db0e9448a49eb835601a24f4c0ab10e11bee2d786fa93cf0b7c47f436786ce0d224ebc9d7107127960cd818b0d6920ae0bf8276870f00ec01e806b00da20ac1c38308892b096424a49e38bda1e624c3c4710992261a380c59f01561c024f0c5ed0f65277e3f2886493bb17a443243af84e20eba462c82b118a0a7a4edc3b511b9275e2cd8856915b22b42f888be892b125448146d38b3e0efc43786d293ab00cc01b83ce809f00e402749c38a5a139424c49bf884202ac4b1467786fe19da386c033006e2554386438987120f424d4c5f10f5d267e2f5885092af17bc42648ff8bd21ffa46bc6d704ed0ebe1d780e3013223fc46b4933830a064c35a489b8906267a010c021005e0d6a448c00f1121168628d805b040d0a0e2d082830e8a169444d425184a21582153c1b9054e07aa0a5c153029601ca2d0c2830b42248e49989228b430a0c4ab83e307b61cf42d085bb09ae17b43a149578506255c2d085bb09ae0fd44d185a50bda210a4d1c5a5107914be29785250699061e0cb81870d6902ee05d80b10d69267e0dd84c0809f013c03949758b4e16943e149698b4e1cb24afc5a5108a17c41ee884e92af169439d493387c6168c2d288409247168c3a0463390ea18cc35a45f98372129c2fc4441886a11041a645a9908a16a442e48bd8b1e06e426084f51179241e1a783c4918b06d403948bd84e2267a1a0c00903390cfe1a0833f06d622c60088013064511fe23f8592912b24d41a648918376225243fc923053d21d613789be905f14cc1c7855a905700ec01e829e802b00544584827802a22f2153c015054d209600a8974904700544624821802a268a109c0150425207600a8906801300540044011802a0042009c01500251fbe00a895e8a0f00542834685802a1a1232bc0150cad01ce00a80728fbf1eec2d587f88ac71f3c2d6884685070a0c2d2884507b200542d382830f9a168c42e85630f061694422884f0fde21842f887fd049a1f7a2fdc5fb10711fbe14187ee903310cc21e834c85070a0c2d385a30f92158c26f876a8507168c14185a510820f6c42585630efe20642f68384903316842dd42838ac6169414183db09be1de2141c5a10506158c3bd85ed0be61e022b6c40d0b25158e2b685a50bf6158a3f7c5ed109d17ee1ea88448adb158c2d285a70b4617ec3f7856d09ae0f5c42147ef8b4a158c2f683d707ce20f22b6c3d70ad91ea62e685cf069917ee1eb88408adf0f7c3f945638b46169c2d285630ade0f7c42045f389ae23da2b7c4dd07be15b647b87c28ac717ec15c856d0ade158c3fe8839015217cc43287a9109e1fbc3cd817104fa196c34c87eb0ded1fbe41c85f310ca17ec16c87fc8faf133424447bf85b21e6a3d4c5a50f1f0f6442247758bda218237bc2db0ec917ce05485a5108a0ae42b6856f0e0a196c34c887f0be51b8e16381988c830f7c41e45fb8bf617c42d283df07e220f22fdc5a5108a17c42f9c3d9109d0e2e42e88451232215a1c3c26d05490e1642e84f110b50d9e303868286cb035c2f94015802a20aa1afc2a113520a7a175c0f111221dc2154c2c90331005600a85ed13b90056413882b07160e1400a84ef0ab5082e0b88276837f16e415040cf83560a32034c25f0dc50056415882706ca0d9c0348823002a24cc2f489dc80e3138c47b4069819e209c10584ef090a0d9c1af853d0f1e05d40e2850b00e201a41c2838b0abe08b412988f70f7e06fc41282a905aa1ea2154c59d055619020dfc38700e20e2c2d784bb0bf6120c0df420b8416209a0eac17905560752123c2ab12d1082e1058385071613bc2af40cf904e1dd4067824710e9033e3ba882b0f1e142c413836506ce0e141c584f10dee20bc00a88990fde137c41280cf0fae0aa417587a88def0d9c1af85d30dee14f239bc4e7032a1f9a37bc9db13ad0bae1af836506ce0b7c37b84f10f4221ec4ab87bf0b6208b440e82eb0e6e0fd42f8882085d704f417542a988e216740bf82a909121b0432e89d513be1efa154c17f0b3a0e141c584c5113220ac3f787a107ee0f7c3df82250e6e207412b89d505de270a067c4710a160d941b3835f05920b2c16787ef0f521bdc2ce817f13be1efc15489d50cb6196431786990c9a21cc244882b098a255c1fb83df07d608b439b881d1032033c10349df8f4220aa4eec3f110412566155895893b7139c126895693b303e400f805493af17ac3f7487590560e141c584f10abd0abe0bc8875055d275612b82a904f1047608e80ee852b06ac4b2428d852a15bc14643b386960eca4e9c2ab0f99274644880ee939f17c442849cd81521d124e5c5e710c1272643089c78bce21924e2c2570d7926b62f4885e924f17a449346e385f21b8a4c9c89104ed25c605483b88d0f) (ReplayFast.packedGroup 6 0xb2c16e82df03321e6c3b2813d01ea1e0c279802c81eb0d5c052813d07420adc414871d101e08cc18986710ce619d443789770c5a0eec1b783fd03c6050c07a80d10b960c6c19081f10a22151430f42ed856e20e42f8884f07b221141d086150bde21841ca807b017e0d5c1748311061e178c17687b50a6a02a448880e30282194c32d86590082032c34e86990c1a1ee4490834506560d6c26284f310fe1e0a176c2ed070e066229ac7b510ae23e40bf85350f0515be09c89e513de1ad203dc2b706ae0aec03d8782856f0f7c1f583f1056d0b36166879a870f0b2c05f42b78be2268c17888328483028c07140e78f821e8441b40e3926209da05fc38711c902e61e880e70821021605f80b90d6901ee2f78861038a0d5c15b80850f6a168c30a826710ba15bc0dc84db00f6038c120825b03cd01ee0e2856f0372136c071803b04b601ea107c30d0562083a04ec283013915ce05184aa870f17ac4e783e7070e15cc2d385a30bd6217c2f987ce8ae70bc42b945358f3613cc29a417788fa05da2d9c02f064516161a685cd0bb912562e384948ae717ac41d435786ae0c34478857310720fa4456457391e20c34143c3f5115908a62d98228817b02f40cd828686af0d5c2b9895f0e8915ce1ab85a70b4a17bc2b985850be6248a2c2c7430afb0f8c42145078132160c283457392d21f341f1897481b3046c04480d88adf16dc45245658562197c0f143298012004c19441598aca0562153c5b7054d1436141870089f7143427d44638b6e118a0acc5bf02b1125614184948a0b16dc2fc40ad8b3602b2190c321121113f62dc8632855f167415744fb8b9213f2261c5a50fc512ae14186d4893f167c4df446384de2242227c58511790d962d68364879b0a0c39142f38b3e25c2107c97f041d054e01b8676809b054c02642858506130a131c5b7113508f62e98926845316dc42e403b8076039403941e3827a029407741598b8617142b9823c824716e448d40ed84ae1c12061c65307420f3204ac57709550216050830d06ae0adc15d82b105e21ed43c187cd04ce118c24f84f3072a0b7c3b2813d005b00b42db81b91282098a016c2df0eca02942e989df072a1e0c279828d056a099c07583b5005a0a1c12d8193010a250413187570afe00fc27d835b0082078c2af856109be14fc2ed806f045223140ac80cb0db203b422386290dde1792042c1b503b2137a016c28d10ae217423882df0eca029416581990ba6277c1da89d7072a13cc15a82dd0f36099c414871d101e1c7c0758285085601bc01680c3010a023c04a857f0b72211401f83a109be13ec1ad81df053e04c409186d9082610e421785db12c600442ad86930d3613dc29f86ef0c3a18ec2f282650222113c17944fb86e20d0a26fc55f0ac2149c111402d805a137a04ac065072a023c04a82a30a0e04c436c8439085e17642ed80110b2614142ad44df872a13cc025835b07b200fa24fc2f1116911a600f81e488c70bc4472442b89e6207420081b503cd1006279881d134e01ca1f9c5b9094e18ca1c3c5eb10210d5e05082f107e61d12146c19505190cc62ee846f0b9e117a179c05900b621aa178c3f101410ad62e382cb03310a36296865705c9098e1c382a10a82207403982290abd096e4998782847316dc49740a1876a0c342f885eb0142214209cc18b11dd036601980d881eb029c09c40a1814203d42f888e304b60bcc11c8867057616cc198877a8473029409e82f108021f1415a85ef09be2134425887b09e216042d88357107a21241d080d70b3611c407781410c5218ac316862f0bbe114443e886f0cea15f414683bb0626098c13081af065e08e437044018b660cc643d895685e70bb416580b685e31dec052813d05e21f1416e879504660c4c33a862d07be263441e42f18bde23dc277884c856b0b743ca425b8be203d416f875c847b10040b5420f93621daa0b5c565127103d64d4809d813a1fd447f88ad013a1fd43f88731047a03d20afc217095503d6456809d0fea1cc43f8825b0ff603d43b782f10ff903d604e816b115a1fd410787f10b3e1cc405487030fd21fb415a8751059e1f442e3825905f60bf413e86530cb618bc34c871712a21ff4304867d02be107423480ef01ea010c1ef87f307421f4c0688330856b167c05484210ffa0f7c48887f30cb61a644b1416b915a02743fa820f0e621fc40b5823d84b608f43fd82b50ede0bc63d087bb0c7a15ba15ac7fb02ce05e43fb88ed09c6127c24c83550ed9096e04e89b2847b02743fe420f856a08943fe416b813a1fc42cf88ad0e621fd405487e90fda1ff448886530cb619a4377862f0d3225440b584690842118c0778751059e1f442e3825911f60afc2f284fb023602243aa416b915a1cc4488865b0d32057e2cf80a912c615ba04ec09d0be2267a09cc04301e9028645688d4813b02742f88832813b238c45685f10e7a0adc2f7884d02720b84166875d100a1f7404e85c705da096432988690cd219d447d82bf062603fc080842b041e1cf404e865b0c5e02a415b87111006207c2cf823d0c0a05ac1ef883d01de02841d085cb02be125209cc73d0bde213405482b70e22200c40f859f0f2a04e43ae88050d520bbc17887c50f421dec0b886950bc2194c32d83df0c5e1a6441e80a101de050c1d089630fa6172c06882f306de)) (q (ReplayFast.packedGroup 6 0x8b200ac015045916de479822c8b6b12844cc45af89421e2a2b9c96b045915ae46d822c8acb2654116454d925a08b22a5c6f30459084e109822c8a931afc116454592e608b225ec4bd04591126224822c8a6b246411641bd837a08b20dbc1b7045912e625c822c836706cc11641bb837608b21a5c34b045913f62a5822c89f3152411644b1896208b2241c483045906e60dc822c89c316d411644dd8b5e08b226dc4db04591366270822c89af137411644d589aa08b2269c4d90459070625081c0838712840e144bf897e08b2260c4c1045912ee25d822c89a312842a644b7896e08b225ac4b5045912ce259822c89031204116447b88f608b201fc4a1007d088e2508222892b134411643bb89ae08b2175c4d3045900f615982ea80730034001800b07761c7c278803d0072227a227c5250ab5078e20c81e2883b0034005800307921b2c37f85ed0e3e0a5c38d43c987e21c7a1dec3eb0e3d0eee01686b0870b16643da43678d320ef2116c22d10b90d0e21486d2845b0eec1b383430f620f24116877f02f2113c3f08259083a1d842ce838504f2196c317885d09de0fdc1ef88f70e82210418687c8870b08b41c2877e883b00b420e87f8889f00b43fc82c913590e161a187b10572113a116c85d07ee00b43fc885d049a0d0c1c2849506320ba43a083df07d608b441a44958f9204d41fb8741044a0d0c3d883df07d6210409c883480cf0e6403384f30abe26d414643858aa60e1427e43c990a60f2427c877f09ce12543e484fd91ee217227cc3430f620aac3e4807110b912561a187b1055a113e42e83f70e810f2601687f907921d8420ec2db13590f26429885d09ca0d0c3d888f707be1f24420825710ee0fac41a434387920d0a206c4e511e90d2611b8172811b040404641538692054c33f81a712cd0f3e069813701dd0f2642e82d510be17a41ddc3f110950dd62d8891286cf17b442d4343805a1fe213ec3cb079203441b34241827e09020e3c09d0ff903c627689ee805300a41ba83428033035c054825705061a4c34d887d0cba18444e2829304fa03c40778119042e071c00c8077008d0ece141825912a50ebe26d844f04710e1e0b8823704fe22ac10343718b2a0dc44c3437f8b8e0afc47d80ff02021bc21abc2d506ad0dc628f863086d717a443143578bd220ea199c33b066622c2198c8d901ae15ca187c5ed0139074e0b881d2850f1a641db409d8ff60a1c2788311013a1fca186c0a3138102763fd828709e20fc41fb83eb0fea1cc411287f1013a1e8c47b844b0f7617a418786ce850f0cc43fc876f0ff613bc1fb82870e620c3417743318df61fea194c59d11150c462d885ba850f0c443d188f70f7606ac25087df050e1cc41f583f107be1fc43fa87f30642279c3a843218742035c16f86290c5621f443782930ad61faa189c3eb07e21f6a188c3eb07e20272187c6a30ffe184416f8602861b0a5c3fd43098b3a2332177c9b112fe1dba176c3990abd0b8e22583ce85c3096444542df814a2702167c00f09060eca166c27f0d7615e43eb42cb8bce1ffa15bc36106d214f2074c12101d10ad613382a0856306e411c858f0981000627c815d042a000207ec0fd10e10a5e27788f68523103422f422d845a2102147c0a50b2e2682146c39910d9094e20e86ec846707c430c423180a20d6a116c7b106ca1f22110c9170c9e1cca107c259122908261b8853711b505a61b5816883c70e8c1dc416980220ca20acc1690287069438941418842043a08ec3c70e1a200440a41198232047209ec80f0e3a20a41a6836d112d04e605480ed01fb035c4e840f58742050206ac6530d3a1b3a05fc37f0f72206a05ac2b1041e1f32050c4470d9d01fe13286e880f7139c2ae4079851e0a440d781ad115d00b615b88e307ca02fc15b8357107217bc430802d0a5a139403c87cd05620bbc2d380a1072a195c03d856113861d941168167027a0c4c33983bf122203543da4079856e20e42f78861005a139405f852d00f21d9403d80a10506168c30a87b510ba15bc1a580b5075d01ee2968657087624d43d4870880f30adc47182b710720d5c052813d021201ec2f78861005a139405f852d0e3e0c341ca86570ac2156c4e18935092e08b40b38209005e262c03c87b505c624442e8865b10d21c243078675082610bc189810f069a0ba407e829680f302fc01682b7107217bc43084e50a5a195c24b832b138600bc1ca85610412156c110822d06ae029409e807b061a1f9409c828d05960c4c129867300ca01fc437830909fa24a4198402d856e20e405f8357005a1f3417785a7014201e43b282df0f6a0d943c74079856e1f342d380a105de0d5c06a87b504ae01e206ac357056e169c05080bf05de0b2c0cc825f00f30f642b280d7108900b615b883900f6275c42b85ef10c202fc414871d101e0d5c2f8884f072a0f64422861507420bb401687b50a6a02a448886530cb621a4334869d0c5e1a6433a82f312420dbc209832f01ea1d940ac82e10f3601e409a86d9088e0f2c06882cf0332096424a82bf07fe0c8203cc0e301de0c4c06a807881eb0e841ab89110cb61a64490832f05e602a41b788690cea18bc15b80bf10521c7409e890d03c6106c18980d101aa0c8424a8199059a01e603c86350462011a016c2b70bde21841ca807b017e0d5c1868267056a) (ReplayFast.packedGroup 6 0x2712076c2ad01d90f7623083f882b711840ad43db88c2110a1cec46107390f66230845c800311bc000415782ae00020a6c14d00010f5e22a800087a710c400043cd885e00021e4c42d000105560aa800087770f4c000439b87ba00021cbc3d900010e56236800087270e6c0004381872e00021a1c39500010bc622b800085d70e4c00042a788720002143c43b00010a161f48000847b10dc000422d87b6000210bc3e7000105460a8800084070f94000420189f2242a0f4c52b11e906ce270834b098105be1f8800082a7137426b85ba817f20a41fb80bf10521cd415c82250ee504561fa8000817f02fc08a85e9000104561f88828817f20b408a881705060e040a980bf0d46197441482f10fda0fdc39a82c90d4e1f520a9c3df105104561f5882881e7190c0e94095849a2522043c30f0ff9000600083eb109d00062a68001010e07fc0168152801b194c43e8068800305bc42784ef03d2003441981b301560f241a186c5117e1cf44278087005a1fd4124828300021dec08a88f70a621f142ae8257035614fc04a80f2822b20cc05583c90366000408a877a83d320cc0d980ab079222fc39e884f005a1fd4000877b010e0eec0f48115909205e413b865b07be1a64147883c801b20cc0d980ab07920d0c34f8661085222fc39e884f005a1fd4000877b010e131408a81e9109205e413b800d0cb6121c14341e9849214c42b583550ac104562628283036623dc1ef87c5107a095c08a41b380021dec427823d0f5e0ae417541a3927a13aa0a9c9830fe903de0a581b501ee230a000c84f07ee0004112884e800315340008849109e021c0c8853109ce2344489400182a61ebc0d1875d079206cc3ee85c1010e07fc40187110b2a07a43e2825f05f2213c100883301e610a44f483a513da194c434887d0cd21bac14282bd000215c2100c3ef0e7a028c25583d701ae20f20f4c54d0f42213a0d9c02d0fea0b1404341a3810e00b416b87f4830b089c0e14087810e05be3d78153847a213a0a7c1850366136c3f3411989da182a026c267118601340a580df127e03ea08bc4d900a60a9a043c0870a9a1f1442784ef11ee213a057c1b9049a250406f822c810f1e54043854d015e213a08ac3a101ae1292085c14f063103ce0558429122902be1fb82e90792166439e82ad015e03cc01687f505f209343ee837506320b1c41e81350eba028c07e40f3890a1cf415682570792166440f87110ef605c44ac865b0c5e1a641f5883301520f7c41e80d70742224c08c83cd0036011410b81a300c102be1f5884904ae1cf415683c9129e196443982e9015e1dec4c3865b0c5e194c34e887d106602a415682570792166414188030e220f7c08c883d01ae0e844aa80fd112602b403b8152815f0ab401687f5049a0c6409a83eb106604e43204087810e213c15682ea810f021c42783f707be1cf44e2883c810f142404387dd0cc20efc12b83c90b3209ec42782c70eba028c175408787921e5412b85990cc20efc13d888d0ef6188c0b7817d02ce0ca4424887d0ce2199431786e70cd6207c40187110b820af415f820303ea080404385d50c0e0ffc085868f0bfe109c08a811b022e02bc46987f5064e07a427380f3008207b22bac47b0b2515c62cc88b289d715c413f423d847a0bae1fb873c847b171442482eb0b8a212411e83eb106600b43fa80eb07920b0c16980b70eba15d4426837509c623dc41e87c5051e0acc12f82f90bea16d211ec77b0b8a21241f5802d0fea0f24169875d032a13ac2c0823c89d70f2441984eb0b7e126428583df119620f22e2c3c90b7e0fac419802d0fea0b4c3ae83df107a0b44465851f0f2908f643d823c8b6713742dd45758bce0f222a6c1e907930f24284c02d0fe90f2642883c905aa1eba250c52d0a9902f613380bc87930f2442744818b9a120427c8508891f0ef43de442b80fe0dfa20ec0df0631074e11b81d28803037414f43c987d620cc14182f107d621443fa88330b3e100442483f70e7a0b2416c80b70f2a0f7c41e83a1079223dc16484ef09ae02dc426847107661adc263440190661fd416480b709d20f7c1fb88f7107a1cf41e4c7c505f20d92108c335091d075616d836a81a706ac23882ab04ae167c14180a9079a2304256896501ae034c3298659068e1b0c306868304220754022860886670fdc3a1400380060cca1dec0030b650ebe00184008713000c215414b8006052a153c003054d00560018014864f000c413432380062082118c0031315084e001821282d7000c191414780060c9a06fc0030fdd01ce001868480db000c039403380661892035c0a3028d018e2dc80df07ba0e2201cc4f3073208c2006c4290b2e02ac005827f0cb621a434c86eb02d61752005c5750af61a5a001c00d0006002c1e486cb00c617b401c4063877a0034001800b00c622e436340638006003400580630d420f7c38f4063801a000c005841d0b5a018c036806b0e1600b4358866f05660f24365871f075e0bac0d583210bd21a4416d86c8875f0034001800b00c601b4035870b005a1ac420e866f07921b2c34685f70d4a17a416a86c8807300e438d40678942019a116c3af04590b3e167822c85630ac41164209841208b226fc4a109bd08e611c822c8b871bec116446388c608b22d4c4a10b511416282822c84c7098c11642a7854e)))) (q (q (q (ReplayFast.packedGroup 6 0xb2432e8401033106e6432824d139502160428980802b10ac14d8783009a0052061c8750b2200ac2344015875e1e6c11481b9002a1364422842d056a08e414f82b10f6a095406580c30a0a215a061c283068a05fc2ce84a7024620e4061827e894f154c217442d860e037c193894c88031ed42ce825904fe028c37b43cb85aa271a1d7c2d9138d0a6e3c18861005a02bc3fe4183893e02ac46f41638b1e046443a40bb8b3a02ea026c783009a10aa08bc5370a56004208ac29f054610b4114410b80ca047c283402f807200bc1d740f7820603fc1ae4049804e012206dc307080102ee12c874a809b0fdc02640b1893e0452026c3ed0162071407b804d04b61ed40c388570b3a045c23883e1108a20e41d080db0176058c0c180950f36218426386b702160c0c1d981988217045c0e280f7009a096c3da818710ae02c441c80db0176060c3cd8163012a218426386b70d3a0f8442283a10b52231c45184a7019626941e540db8162014c06d88a301ba0c9c08580df0536031e4a0877481630fb407b804d0eca071412d8053018e02c406dc8c3029603ea058c3e1108a20e41d081c501ee013412d87b5022e16a406588a30896127c36883ca809b0f84422805301ee059c02683ed01b61ed446e88391186052c45180fb0bd2026c05888650eca127c34d865d12960aa2252c5ed10a90de616c886481ef03dc451419780be0de417540f7822e03dc2f683f7032e0c641268860832f037c18a806710c103de0cb80f687570a1441c41478756051a22fc34300010bae1b082eb000204c422f407780ee011a243c3410001065e11f814a8233065c08c428b8af60a2c1e5446f83121c220c2c8eb030911b60aa831888cb1e7c169874c86f7020c2b0837b00bd05360a6831882f705ec086446189da233a22ec5b901be258419140b3832a05da026c0b301b6013222dc23d0bb9115e2f6816e88ab0c1c070829e889f12642ae822708b510c621888388887093c0334431886200b43f8844f088504060808103087110de21b844f8bce20da21bc8390863039c12343e5829a0d560ab806c848f00b43f8406380c61c22116c3550b5d039e2e183f706ae1ce421b82470e720d5c0738777052e1f0417c87d9058e1d64464822d058a1e42116c1ab04ae0a0c105865310fa0a4c06b843081cf0ba41ab8553049a0c6409a80e70e720be43ec82c705921d6441d88e1119203f441885e90459091e39c8357048e1ddc0b783df1062113c1f285e90cca20ec31782db061a1d62227c55301cd091e1ab873905720a0c27783df11ee20c43e0816f0896091c06b85e90cc2199441d83bf0c5e194416c830d07961e443ac8569058e24743ec43578f560d5c0b7444385aa20ea21dc5c1110910de11282b90eed0fbe27983ee87d313a447b87c107d210c61ef883087d31ce409f88c905060c3406b86290d3a112c1e5856901f90d060ab814d07d109ee13382290b25084627c844e83d30ce40f4890f00210526141859f04b209ec329887d05ee119435e813911260bd403b81488317125c24c832b02ce235c1db41898afe018c40684310312062c1084189868210c40c4821180c610dc21885cf0b9a161c2748211092e00441de43418862173c2e683410423018c21b85870421018e031842b805a1ff205fc0bf0855034e05f80d2803302fc00c4439817e21aa03cc0bf00f1036605f80d8806302fc0184391817e172a0a4c0bf0291018605f806086ff02fc33c40cd817e03321aec0bf112d0c6e05f831a867f02fc1ae4335817e18e218bc0bf0d1d0a4605f861a843f02fc30b41d7817e1a220e9c0bf1275011e05f804682e702fc43c4123939a20e2031c439038a0cfc16a88dd086e10c40b385cf0b9a174416d82d90682066441c87b50eca0964055827f0ca621f403189d30f9a27ac2a4406385aa10c416c85cd0b9e10e40e28341086e152419f82d511ba1ed42e8819904b210c40b382db0eca20e4055827f0cb61a6432986c30b9a173c21c81c505b20d042ec843702e60a0c2c48587066a24d424b8861098a150c09181a1085a12bc0378305043e0d140318319108a127c0aa41238afe162c2a081230542211414880df062e127c1c8800082e70cfc16a88dd0f6a17440cc82590862059c16d8765107202ac13f86590c1a194c33482d90f3617342e78439038a0d0421b857f0b16161c3a280bf0572096438e880f066a24d424b8861098a08dc0e9817303ae06840d2804505420ba41bf442d82c6070213cc27904ee0964216443988721e0a0cec005001e067221cc7a9086e161c19a89b6886f17342e78431092614dc00884370e0e24ac4f24437886215fc2e785cd0a6e0024009853904ea0674406899c886310dc2c385d7086110de2e78587133a1ea419a849c886313a424c442d8fb202ac3a7433f8b9a173c19f85870862125c1f5842c81830424060443189d21394217c775040510b62e7899c8683004c1a0440b881615b21ffc02d0f1902fe05f882887f3053403640bf817e20b41fac5e902dd0fc626a847b11e902fe1f880bf0f4e0b542f887ec87e305bc41443ef868615821f4c06d00e613f42af40d38992034a03cc5ab00f100661568018866309d419840fd855a03f2190c5ad06410c36156830c85c716941714139855a04e204ac4f301290f9e2cc890285c3167417043e5855a) (ReplayFast.packedGroup 6 0x20ec22588fd0d46184433382df0aa21b8c3b3415f8cc623da0adc25910ed055e47581c2829b11dc27d414582421ed209ec25f05f223ea090c02d0f460fdc1f583df02de1cac3d587ad089604843cf85e901ae1b3c3db86a30cce04942a882a8824b08943b4412182de23dc27789e0823f0b6c1ed410b84920122080c43d128903fe162804881d31a8c018c6110cce051401840cf8992112c06b81ab0526033c14586a30c2219140a2817b13120dfa018c1ab0b560a4c067826105fe0c041bf80310bf9039646e87b50eca20e40c1884481c313541b4847b01c211242b981b3036e153a070c2d508f6135424c8167059210cc1e68435033217b43b187cb0f6620dc421825f018f167c0c140c585b20122061c0a3105502ee28885210669026610d815e811f0a6c3e6407f8b8e0afc03f8100811716242e685cf00060f12040c08105b61fc2043c275132e1d12042c8d90e890206040821705b61ff2040c2db010d01f600287cc80f3011c17f807880f711ec24d849d092a14ea033c1890ae901460dd848309a606ca026c44b04050126024879d0bd20142024c3ff00ce1e6c0248901009a13bc3cc404d8bda0142024c04d0f3601241ef8792809301240518051027e01ec3cb859d01f901ee033804900f61e243cd82db0e92014407580a307d60fa41ef859f08421e4c00cc01912c501ee3cd805100e2278a033c2d50f0d01460b7879a809b0b6c3a440498f360fdc394403f8116035c1d3401580b2015c12f80be800b1e0c04c842b000a06d4007801507ca00fc0c681db03ba064c45b85e70632218406f82d307260dea01fc42b0f0600140da8015001e06c404c804d0e8a099c1f2803f108a117403282d510ca179c1c48860807f0b5443285bf010a20e416882d30f361d9408388cb10ae179c285831910c201f406f4015801e10ac2f488b6801f1e0c0268015013210ac002800f0e8a0144024800f10720ce403380df00720f5401f406783621be435a800f10720ce40da83f3007e00e44118581081a14b408c404990721ed40da81a10e3a203c42b859d0102219416d82d905921d943cd8199014605fc4a586530cb61c4c30784f300f6019c26f8049063201b41c7813f024a047c3d486cd13360d342ee84f708260444087805b80b2016a028c783009a005404c842b000a272c43282d9001e272c432886110721ed43a2879b0eea06d411e804905b60b2414e829901be1d940cc80a30176014442b81890bba26741d48593091a12440f6400f801e27240078865010306d42f4808e801f276c1da87b5036a1d1400782db018a0204047c07b0091020605482c903320b643cd84f305b61d940da807b09be0c64040806d0242049404788570a5a113c0c382710215023e12c847102fe252c0c18653108a0ecc2dc839f06a20f4203dc44301bd003e15481b5001e0ba403d400f8e8a06d4007407b8eea01260cb83f90631003e00780df00da1dd40a6400f8f6a02a44ed808f10ae13b437c85c704b201d402889b902ce06443cd877504fe055c1c0865305b6020c334876500be0afc47d836106c6040c07f81f103ea04f2002c42b01320054026878301c21ed4002883902462374024800f0606066403d81d9011e215c276842c811f21843da80bb0f7d01ee06f89411391003e3da8745053e0a8406585b9108a003c16281990b8e0b6443284c305ae1d94465850b0bce0fbc430400f854216e442283a10e8a0d7c3da871d101e1e6c0078319011e04d420982f305b60b24349869b0eca06641d9865d0c7611e423b894b0222043c0be805b80b60402007c2a110ca16fc14f80cb0f6a1d142dc8845098615fc1af83190f3621943a2884501d20544007876505ce232c08382c10a16146442b81fb00f62182047c5b90afe160c14f87b50632048407482c90bba023c03181b8811f0664007879b10c202ec42b81170a5610440fe84d107b208ac1aa404981c200143da804d02461e0c04c80490029012e0bf8308809321d427a826d0332058c02584f310ae0794430818f01761e6a002c0e10f0610ac04c8015009a1d14078886500920a7c063800504e209bc43a808f01ca123c0618319087e056c11e408f84e2077c14f4005853e117418c80e9000a079c1ac81e4800b0a7c047800f000a0a842c081e105b2067c47a853703d1078627682d9033d031e3a28049018e065e0ab8318809321943da80df018e0c0c0cc80df02ae0b6c16c87650f36028c02881e503d6012443080bb10ae0624249845a80930e4c04180490776065a0efc0e9063107664a080de83730a7c18c80e902420014007819f0711038621580e110720b5408cc86501e317a410140e18f0610ac070825b0eae21140ca8857031a1e6c026874507420b4c3b280a501e1041e28f88ca81e30b0c16a819910ca10a42e389ba81c310ac16a80990f06079c27989c8813310ac00a804d0e8a1e0c1268245064e08fc12588610f3606e415881b103be07640f082d50f6a08e442b816301e21ad441180e10b02160c4688461133a041c04c82db018903c618389bd02c6062419e80f1023200fc1ad8537133a16042c6839d05e20a8c1e683af824e1042158c783009a00540dc8327060e09143cd824d10c21d1422a829f025e049c16a87b50472215c27681630312061c2a0858311a226742ed8410847309d4263817f0d82)) (q (ReplayFast.packedGroup 6 0x13c40af8311108d00e605b80370aa600b404e80d30aa600b404e80c504ea170c2a9802d013a0fdc27783df11ee049401c804705b618f43a640478aa600b404e82db030100e60bf80a9027e108441580e30da6196c020862b0c1e1a6403581410222127c08d805900ae1de4023824d041a00e205bc0370aa600b404e83f70e8e1c9c16d822510f6031439285b10e7602dc2cd8421032e0e841dc869b05aa0b2432e812105c2066205bc3f7114d00de1fb80370e8e0fdc2a9802d013a0b6c39284ef07be23dc1f5873b0e5a1ce41d081970b3610841dc869b0cba1dc4069403787be02ec09082b90b3a05e42a9802d013a170c23884ef11ee0fac07080370f8624441d086530cb60ecc34c80b7093e257205dc3eb0176154c016809d0b8609d41ab80cf02ae06ac159832105aa211a0abc553005a027416a87ce819f23dc16a86628177154c016809d0b8606d413a83eb06ae02ec14b84648177166c2d184c908e20acc06782c70332171c4f582f904be198411082810c7e1ae418e83470746202405d867e819f0acc2d186f50ea61d6c067844b1309034e16a81208073055c0f54037815212b401b817901a500be032828d007200bc1b941e1844a001201ec5ed0079029e19780a70a8d06d60c1802d013a06d4165403d90c2218c16a803c80f707fc03d419d83fe06720efc1ff056d07760ff88ba80bf07fc02f41db83fe14f202ec1ff00b907560ff81f8839f07fc0fe418d83fe0b9a024c529009104ee0c68048826f218c2f481c881fb011411a40998d86086411781a9013208ca00dc3a1014a097c14480fd0662224c09d813705ea006c02341c390c200f4199816f06d6070c16a87b28387073c0ea816f07ea218c0e881c283ab1d8c0ea816e83b30b5c02441cf87d603820dcc5e9042d02c601688610ff606e443181cf0e860f8c0588842837307643a1828f0371076621480ab0b3e258c2be41d1805a1fec0e788550d3619742cf80a3059206644a5817f0189073e051886105b201240e7869b0cba03b43e588870f020ae410541cf90c2070c0e4c16f10c1070e24f81b987be210a079c2d9037203cc02441bb868613942b041b985b2223402441978156065a0d8c1b1052e1d120dac2dd009106c63a185ed0335069e11d8206833705bc3a2419785aa1caa0c8c34309a60d02025c2590095063e0cd84d50c1504d6298804881c3039c41b403d805a027201ac1ab098a16cc0e881c9039e00b43fe80e110ae133443080350092063c01e874505b2047e08f8864807b1ed401687fd06f200b43fe8197007a04d40c881a71089065e17c8196834f095c35e8661077e0f9c0cbc2c5033106461ea8839083e0e5a01ec8570b3a00b43fe824905120c6416c82d705d221943b285e9007a0cc42fd418f805a1ff401a818385a20122083c131061503961018838807b215c2ca83970852029401e8844806b038401a87b5005a1ff4072876505aa21940838745023f17a4451410790ae041c42285e9072d041e2df810701e303c441c40e58f6a00b416987fc810300b416a87fc809b1654313403d81ae24944b1403581c2215c2668861005a1ff440781cd0392073c26281ab034200d412b811f10ca00f442281b3069615942c384bf0a7e0f5441c8397009a104c2208765065202ac329865b0cd21bbc30782a90b4e0be42e380150bca119c088404d805a1ff440785dd05b60b2428580c90eca0664329865905f219a432680e4807b06ac26281cf01c2215c2668861023e219412b802d0ffa169c40781cd0392069c01a803d10720204026876505920ca40cc86530cb20be42e386690dde193415e85e5057e00540fa8103040e14841c1403d805a1ff40708857099a21840d584c5039e047c432825703a200f445188770ded00f61da87450246035c01e411f90ae167412b802d0ffa16fc28f894f0bd2194c43483430d3a1bac1a085d50826080c0008839072e228c22388450d9e1d12070c0e10ba62724070811f035600b43fe81c9039e060c0c7819901fe06642df802d0ffa0644101883905861ed412b862310d21bac2b88196833f0d042b0800105e201ca0cbc2c70ec906462a983fb090a203c2898196831f060c0d581cf0342064443e818f0aa106460c180e1035607240e781a10c92194c1f387b5031e1544330866b01c2097c17c81ab08f61314444804911f607d42a9811f07f607340e48035033e0644103419f890a203c0cbc52303ae1a042674193850a1d120c8c2f9005a1ff4407801505a61d920c7c18f0a6a21120c7c0d7030f228c3a241838bd20382072c015040d038608f8369035600b43fe81c90342219407082d500c61ed440c83cd086a095c29a80e481c3047c0e7842f107221844328189005a1ff440781ab006a0a2407082c905b20b54285819900921ed44ed82db04be0be448e87650ca602ac3348015070d047e0d5811f030621944ce83f0830717a40c1411f830617a40c1802d0ffa13140d588650312061c43080630412047a0c3c5ed0307121401687fd0392073c26281ab0342080c41c818307160e840c387b513b6179c4328189133a15ac2ee82c90656104c143876504f202ac1b3865a830f00b41e587fc830711ec2628861112a0d0c108417b80260024008832481c303842ee4163861a028c4c9415f878e057c2b187cf07ee1d1c11283eb01ae) (ReplayFast.packedGroup 6 0x20e40cc81450f0603dc06180ab00c609641418087019a04fc329865b077e19540e5869904a6029a014c0650296013c0148082808300c4007821905aa0d141a58839028a2114225850c807708b4119403580da00d41a584b90466036c1164035804a052c1f0841d0465009603683dd09c20eb422c803b0171003627c8013006200341a6801d8b9e1772006c4d3018a086400984f903d2087401284fd00da054423782d50592003c0188553128e01040458323003a01744c7832b07c2215c41c8199028a1e0c3e680f7091600d4006401d866e0df400e835a811708cc10983dc80830d2c25c8234804b17742e7808b000627641ad817b06fa009402e401389a600c42ed80410196004c10088188197090c0f24013808203141648031002607540ff881880270104219843d09a6004c27c81ff02ca0d4425f404185aa08641648031008212842a581670656237420988390332051405586d71295010616a803111ba104c10c80c50592134c007855304760d2c1f080f710ae20e40cc8145027e07840af86a704b205fc107894304ba196c1cf80410c561acc34c80ef076e032c19585b706b6111c087423b8062211416a8219018a0b24007803110ae20e40cc814504b205fc063423986a2157a11ac541046508b611681b08467056c3c189d3028908be0f58198807700ec2db422d932e056e41c88450332056c0a2422b90ae1e0c0cc800d0f99089642b878303321f3400681448443095c13f421f85aa051210ec4db123d063626982ec812f025c366812f07b1044e187816e821304240c6405f8212017a02ec10900b9011e089804684370f4c023421985b6011a10bc9d504f900be127802e806f00b401b41eb8b3e07aa0b1c2ad02c5029621080a4816f167405b4211935e091a0f9c2b903e5049609288d8831f11ec0c7420d892a0842059c4e70165078e2cb81e282bf09d40af4209806214ba0ffc527090107f6018899a816b02d40fe41b5836a07e2070c0e1048d07f617787fc82e7132c3e68839028a237405581fc82871c740188718821f0e3423540f78e8a00c43a14099901e00c440540638aee15e42b380c505b605fc447804680b709641418031001e0714407871d0e8a021c051813f03e6194c32d86590cd2050c307860d10e6016c0318857099211c42ce8979055e148407e80990a1605cc2ee84170b7a03dc1ae405b901e1c742098819021e044427b805a809b05fc49b8883009907f612b89d302e208dc14a40a5814a04fc08841fb8b320a0c2e0825912d907ce051820a839b05143e688d910e105b624f889c82c305d423a81f304ca05b40b081cd040907e601681830ff900a6014835a83ef011c16d8864814f1bbc2e381f703f20d7422680a683f308bc0f882fb043907de288862083d701a436e89e883a31b8c02340b180620b6c02381d1016107a61cc825080d71d14043806a818705144cb80c281930b4c023400d8556003406441d992f210e2074c2bd057e07dc08180e88347068c1f34071858e011a007c8a30336080c0188839001e0f340a482d5028a057c0ec81990d4e196c34c86530b8e048c031885711ba0fec1a18071032211c41d983a1030101c634e825905061c740008397088e21141d087d311fa03441b780ad00e20c6a0f2c4fd0ab9073e0e7822a83c3029405187aa83b30b240a4415f8062021c15c815e801f00c4007842a814f0bf42f2400f8062266c0ab80311336003c2628783014e0d0c101819103b20e5c2b08839069a211403982a7128e228c0a8800105d60b540cd8447025e1ed401c82a30f99029e26280310992215c1a182c905aa018c06285af0eda0b6c0cc8145082608f448280a7008e096441c88dd065602ac36b827e801f0b6c007804681ef0bf407b400f801e0aa20ecc34309a608020d1c6530cd204f20abc24d07dd003e00785270b9a0b540a2825908b600c441c80ab11ba1774062841302ae215c0bf827f0cb61a640cbc96303030e5c422415784b202ac23e80a704fe196c34c83b70656139448240a78062059c0b882e50f0501fe1dc83a107362112007c031069a228c01882a700c6215c16a81450b3a0b240cc8259018a05fc16d804706da1c74407819b014609fc329865b0cb219a4317869910e6055c1018839014e0ff403f833505f20bec17e87cd043e003c15c896e82bf078446c415788e6144424440f7857a0afc0f880f682a3162c2ee40d585b60354438400b81520e840058914829300c421540fb8062070a07ac35301f503b6039846c81d30cfc32340e783b2011a06bc3950abd0356051804681a7166421480ab0345033e11b81710b4102ee0a88046816f06640bc8902808f011c3b2409d84d211fa038c5c90db5011e01884570ec500e606a80ec806f02a4156814880630fd40b78553005a02741fb80370b86168c1f580e1006200e439f82db0ebe04fc05280470efa089443d87a10b621f1c41f80d7089603d2023c03707d600c401c8553005a027407083f70e7e201c38a85c309de0f7c47b883f0f8e112c06b82b301d21b3a01cc553005a02742e184e312260624384852d0b020b6c24b8313045900c62a9802d013a0fac07080370b86168c1fb874710b21c84409807106ea1f3c42380d70896057c47e87850d460acc01840378aa600b404e803707d6039a01bc0370aa600b404e80390f0a))) (q (q (ReplayFast.packedGroup 6 0x66401f88a100b500fe0a2804f005a071c02582c9033209642e3801710c2000c2388839001e01342ce8143013201f400282f907da03dc04280a301aa04fc25586530cb619a41d9860f027a005415f81f50222040c211803f03ad012e02780fb028a01340a18099005a071c430800f000601541548017099211c4055817f0b3a252c02586530cb20cb419781590766105443983a503b1015600b8861001e0514026802d038e000c21080ab02fe167404c807d000a095c11080c70ca6196c43e862f0c1e227407b8125079e02944f6824100ae01e2026c055009a018c0dc80e080c701340788054809b01541fa814500aa01340e285e900da019401681c70bd202ec2df80170a3e167403186530cb6196443486990c9a21cc37585d50826074434e8861076a005c2ce828301320584451839701ee048c422845f0fa60e84223832f042d01b601681c7028a013402a85e9002e07144c386c10cba018c032c8a3010d018e17081d080bf02844224055805a071c10c804e809b03ec02f80e500be051402a804f01f601f4002802f005a071c00b8099009a106421381d1002e05fc12b86230ca621f417c855103461a1c0fa80890236041431b831680bf015402ec5e9009d01560168219038d013e432803110c501263e680310f9500de0cc8845028a1f3401b8838803321140a287cd003220e2020c179099a14540694037850602a408e8036807700b401ac1130ff900a6076810901ba23a2011c50109fe15ca00cc0a90b3e0062010c1850ab9005e42b801702dd007e00a80a4803b173c397401780621292009c031001610aa006c871041601f2005c00f00622194006850b0826154c00981450406228c41c80f700160602009c203002614941bb850b001e080c2188017072e228c00440178062007a009c377001e060c0ef844501910046018842b006200443e6837709fe0d341e484310436101c00e800d0826061c16181990a16003c01888650b82232c2cb85d50dca21f412f84ff03b6121401182f900d21e0c48b81a1071500460078031003a0ddc27f834d04360f242188405080e100c0ed85550a16154c13380130292005c11180070022089c0df401d806207e2006c021001a0ddc27f801d00620d342038023806213fc1a685550ab2003c01481e7044e07b4111842b029e12dc259818303b601ec4bd802302d5007600e8031005f228c0424029832a076c09d4021801a0074018802511460082012c4f306862262010c0b50e89007e10d834c803b00340e280310009005e1bb800f030603242228369080e10240ef80bd00be004c00e80ed01ba005a00ec15501be0c5400883930106124c07c8980802f055409980ec802711ec13d400d9146142c0078031001a0da420384050792086c00989970f0620e415d82b30ffa1f3413381830012077c2dc809d0b2611ec2468011056a1b7c0e08073044e035c18c401380621d12008c0df060a0c541c982230abd00360188377001e0d3400684450e8a00c44cb878300620aec06487fc801b140402485030a4a00c40438413001e154c4328857028a1e0c07b82bb05661ff43e682c3033217041b883c104f500260188553000f219442280f70b7e232a001c4d30026000c4178007006207f42c240078006004c23782d5018a0b24269803106d2001c039818d0abe01b40048351097e06840db8224801306f425e8305039d001e2e7801305aa0864164800f006200340978127025a001c36683ad001208cc06e803a801b000c26980110b1a160c1d483ad0976003418a82388023173c009846f043203141648129003a00342ee850b002e00441a2890701360fb400780310aa6215c10f81990f0603dc0bf808704b209040218034802f184c01240118006134c25f81a10b9e004c094846f059200c410f80110455003600182d504320b24269800f006200340048016803b11642db40178466004611484bb0b1e0a8a006c2d500622374037801308de086406282c9001e0d2c00482330452003412a803b029603d404d821f12b609fc32d869902da20e2006c031001e0b2416a8219054608ca004c2d504320b240078031015e184c042815a800f04bc1d74003802613e4001838f0aae0074018834c800713e4009846f05aa086406284d3001e00c42a9800d0a66175c0108029005e0f5400380090022000c10f884512b603dc0b187cc800708a41318147078a000c11880970b2612cc152401187aa0f0c060835b0022024402a806507b1002619d800906b6007c4874007804200c4007821905aa004c27c800d0a66175c014802f07aa142c23780c505920d140bd84b509620d3c1d4890f0b26026c12a80930182001c00b82730362265c10f8035827e256c13b80e30ca61964407871d10ae06644228783008a19a434e864d10e6167405f82e302c20bec1c8402f87da0082014c02107da00961ea81c5002611bc10c80c5001e087c018855310ae211404780f702fe058a010c2d504320b240078031005202bc010834b0972056c04a8084804300a4057800d0ab2175c29984fd09f2004c23782d5018a0b24269800f006200bc01289ab00a600840ee402587ba0094270882480530b54018800d0ab2175c299850b09fa13e429f801308de086416484d3001e0d341fd803500ea010401482d504320314164800f0062154c407871d10ae) (ReplayFast.packedGroup 6 0x20e43a2802f001604dc1a1805100220e5c4228007051e142c349808b00c6156c34e824300e609ac1f2822306c60da4030844508be00040978131022a1f32008c00300ee01740128227044500362f38385002600bc005874510c2051441c81e10022057c006865b0d32019a009c02f0405002e005802f02dd002e4ee88a30192002a000c34300020e5c02f400b93ba21944e58013028a1d14005817105720a0c1c280bb04060d0c41c81231222194c32d86590d321834038819904b217040118413032d008e001869d0e3a00041cb844703c621143dc88fd0742034430e836f03a6128c254810c8017272c0a2807d055a00143c180bb04060d0c0ab800b011e00041eb8071006d004e4e5801180a20122004c5810b0e163c02581688007054c00180810856277445188650b7e000c0c180c913ba024c41c87450012146446581808013000c0448011019201944ee8093107208a403788610686016403c8397005a0d3400486b512f6101c285819e800710ac0148027002200140098003001e218411b8145012620e4407871d05920664011850b00b60fec06681868047004400281c5004e004c0118065000601ec114809300de01b42ee804d079a013c1de8875059e098a014c013043210aa001c42b028a0044002802702e2004c049883900060b240cc82590052031c44e4003804e004400280130006218411b814502e2024c46e81c510720a2403787450246021c01481f3084204fc12080650cb6196403a8045008618bc30786990c9a142c03581410fd6127c102811b063e07bc06c40298432004a013c42b018a004e08f88650bd205140088005038a021c04981230856019446e883900de00e443a8029009e104c21480550176009c01580470bce004c430403990ca051401c8745012620e40088005038a021c0b889110cb61a642f4803f00cf0a3c0c0403f8bd210ac2f38065002208a403788610686016403c834d0436102c24340398bd210ac0328049139500a643a826d009e0664026850b0875008e1148271033a019c03683b10105004e1a18065090e0e5c01f4011812210ac00882d5114605143a280910126004c209803880270194048842b0022003c03d87cd012620e403782c90bba066401182f906ca2112008c097005201943e6801303320be412f80110f061d1415988650856024c41c8091138e21841cb8343108a264435e84470cc2121c437828f043500a643285e7012201bc04c8860802710ac16180128023004c2158865012200444e5401390ca0514009807f03321e0c01480978122228a014c7cd05f20aac04988390e8a1a9c1b2865310fa01a40d0802880ff1e0c0a280931072165c21587cd0122025c07f89590cb61a640388429015601fa04cc34300f201641a640978856024404988390e8a01c42148039872e0062009c8650bce05142158861049a024426c87cd012620e41a1808b1146004c3a28487072e111c01c884480930d0c08580490ac1024604889dc81270fac1018119012310ac0018774802f02c400b408f8412005a045c1bb002d02260c780168107045c00b406780ce005a03dc189002d01e6106801680ef02cc00b40758316005a037c47b002d01b62a2801680cb135400b40638ade005a030c177002d00a6014838a80bb1cdc00b405b933a005a02cc935002d015e014806080ab126c00b405189ca005a027c33d002d013624b8016809711f400b4049826a005a020c52d002d00d619c80168053121400bc0290076031400b402f8bd217b40274017805e013c2f68016805f17a400b402d80a2118a00bc0290406005c0168211107500b600b8203086d005e0b788a3002e00b401a8029005e00140c18084805f228c3a28017005a00d401481c50306265a00bc8a3005200b401a80e7005200b401a80ff002e0664024802f0096051402080b701ee196c34c828f02de0602024c0170b3600bc214804b028a02ac440843b0ca61454287851d0cd207ec07d804900f9012e01481b4805f00bc025404984b2171c01482f903d604f410a8048809705bc432404982ba03a201fc40f025500be014802d018a00d2014c029007e05ba014c0290bce00b401a886505aa012c0a2802f10ca00b401a883905520124407871d0156005c014851702ea08dc026864b040e0164102870f019e19b42ce8259129607c40fa80bf0ca6196c17e869907fa0d72026c59d10d20b32017c02f009700fc101402f90ca00b401a82d5107200140a2803f005e01f445187450302095c00b83a100720d944498139015a114417f8076809300a42f3803f02de00b40fb8034804715cc01187a5036500fe2f68029805200fc0e44029807e00c4072803f009603ac0188049002e147c2e98029072e001a014c149019200a2025c0310e8a00fc4514011858609341a18191004a055c0578319002213f40838000809300b40e3802905aa013a01fc05d005a071c16a802981f600fc2df80170a3e05140268055038a17a401480f7018621a4375857101c900a601681c710c20514026803f00aa17a402b85bf0ba6005c014804904ae012c1d54029845200a4181810880af16fc00b898706e21b0421284290cba20e40f9819280ab00fc2df8017009a051403e825701e2012e28f80ab0ae2220c37e403f81f6012c0278145009a005c0bf802d038e218441c80030592)) (q (ReplayFast.packedGroup 4 0x24451800105aa1dd40018005028a0024000800704320f8406282c9107221140b8819904b2031a001c1450bda000c3e6800d10720024000800b0f06086416481ab13a608ba006c3ed0011002e0e1800300a200040208053049a008404a400980020b5400180090406000410c80c50336003c03d88dd03c21c74407814510c220e4164819904b2002c00282b902e2132c11b820b01e6196c32c81a9034a183c34c860d069203f402b897d0826106c2ee850b0199002e001814500020024164819904b208640628283040620e40078861101e1c740cd81e111ba02143e68173039a006c329865910d221f433486ef011a19340a6806905ee150c2e382f9035e06b42f28015057e040c22986ad0d561abc3008335052205f428d81a68013002416a800080130004004800b001a21143a281451072108424f80190d36001432e81f30189002e00483c700160a240d88145000a20e4091800d0006108409f82b9038a203c00080c50592082c0b881990da6027c07186530cb618ac02181590c1e01ac4be8032801b0864000400b810a002446e8001018a0b2410c871d101e1d140a287cd1072066406a82f90ca6196c334860f003d00263ba8007806a0004028807b00820404026801d00110006017816f10ca000401788a28003179c0018013001a) (ReplayFast.packedGroup 1 0xec00085d3000600c4002803d02dd0016001816f0006048400183eb0bda000c00083f70062038400b87428007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h100 h108 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1077,Z2299,Z3322⟩,⟨(R u71 Z369 71),(R Z1314 u30 30),(R u121 Z2525 121),Z3645⟩,⟨Z605,(R u63 Z1572 63),(R u101 Z2732 101),Z3908⟩,⟨Z884,(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1165 71),Z2342,Z3408⟩,⟨Z451,(R Z1389 u92 92),Z2594,Z3722⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z2772,Z3935⟩,⟨Z917,(R u57 Z2067 57),Z2999,Z4018⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,Z1215,Z2375,Z3509⟩,⟨Z487,Z1499,Z2644,Z3783⟩,⟨Z774,Z1758,Z2807,Z3955⟩,⟨Z966,(R u108 Z2144 108),(R u57 Z3112 57),Z4041⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4162 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1250 57),Z2435,Z3574⟩,⟨Z531,(R u94 Z1546 94),(R u100 Z2683 100),Z3866⟩,⟨Z833,(R u101 Z1891 101),(R Z2911 u128 128),Z3975⟩,⟨Z1003,(R u108 (R u100 Z2258 100) 108),(R u64 (R u63 Z3215 63) 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 Z1113 94),(R u101 Z2311 101),Z3328⟩,⟨(R u1 Z398 1),Z1341,Z2563,Z3665⟩,⟨Z652,(R Z1603 u127 127),Z2748,Z3920⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4126 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1175 71),Z2348,Z3432⟩,⟨Z456,Z1395,Z2610,Z3749⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),Z2783,Z3941⟩,⟨Z924,(R u121 Z2096 121),(R u57 Z3013 57),Z4024⟩⟩,⟨⟨⟨Z179,Z4147,Z179,Z179⟩,Z1223,(R u63 Z2385 63),Z3527⟩,⟨Z492,(R u94 Z1530 94),Z2651,Z3795⟩,⟨Z782,(R Z1788 u36 36),Z2833,Z3961⟩,⟨Z974,(R Z2191 u44 44),(R u57 Z3123 57),Z4045⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1270 121),(R u64 Z2451 64),Z3589⟩,⟨Z541,Z1553,(R u100 Z2687 100),Z3875⟩,⟨Z865,(R u101 Z1901 101),(R u57 Z2917 57),Z3981⟩,⟨(R Z1020 u92 92),(R u108 Z2262 108),(R u64 (R u63 Z3267 63) 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4098 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2325,Z3339⟩,⟨(R u65 Z418 65),Z1364,Z2574,Z3701⟩,⟨(R Z678 u30 30),(R u64 Z1616 64),Z2760,Z3925⟩,⟨Z903,(R u100 Z2050 100),(R u121 Z2944 121),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4132,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,Z2359,Z3439⟩,⟨Z467,Z1400,Z2632,Z3756⟩,⟨(R u71 Z751 71),(R Z1735 u36 36),Z2792,Z3945⟩,⟨Z945,(R u121 Z2109 121),(R u121 Z3028 121),Z4029⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4151,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1228,(R u63 Z2401 63),Z3538⟩,⟨Z497,(R u94 Z1537 94),Z2674,Z3820⟩,⟨Z800,(R u108 (R u100 Z1849 100) 108),(R Z2858 u127 127),Z3965⟩,⟨Z980,Z2222,(R u121 Z3138 121),Z4050⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1277 121),(R u57 Z2490 57),Z3614⟩,⟨(R Z570 u44 44),(R u63 Z1562 63),Z2691,Z3881⟩,⟨Z875,(R u101 Z1936 101),(R u57 Z2923 57),Z3986⟩,⟨Z1025,(R u108 (R u100 Z2266 100) 108),(R u64 (R u63 Z3274 63) 64),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2335,Z3385⟩,⟨Z436,Z1378,(R Z2589 u122 122),Z3713⟩,⟨(R u7 Z713 7),(R (R Z1657 u92 92) u128 128),Z2768,Z3931⟩,⟨Z908,(R u100 Z2056 100),(R u57 Z2953 57),Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,Z2369,Z3456⟩,⟨Z476,Z1408,Z2639,Z3776⟩,⟨Z764,(R u100 Z1752 100),Z2797,Z3951⟩,⟨Z952,(R Z2140 u44 44),(R u121 Z3041 121),Z4034⟩⟩,⟨⟨⟨Z264,Z4156,Z264,Z264⟩,(R u57 Z1242 57),Z2421,Z3568⟩,⟨Z519,(R u94 Z1541 94),(R u100 Z2679 100),Z3835⟩,⟨Z805,(R u108 (R u100 Z1864 100) 108),Z2889,Z3971⟩,⟨Z997,(R u108 (R u100 Z2254 100) 108),(R u94 Z3194 94),Z4056⟩⟩,⟨⟨(R u7 Z340 7),(R Z1310 u30 30),(R u57 Z2503 57),Z3632⟩,⟨(R u108 Z587 108),(R u63 Z1566 63),(R u37 Z2710 37),Z3900⟩,⟨Z879,(R u101 Z1940 101),(R u57 Z2927 57),Z3991⟩,⟨(R Z1070 u69 69),(R u108 Z2272 108),Z3317,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1083,(R u101 Z2304 101),Z3324⟩,⟨Z386,(R u94 Z1319 94),(R u121 Z2529 121),Z3651⟩,⟨Z609,Z1580,(R u101 Z2734 101),Z3909⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1171 71),Z2344,Z3412⟩,⟨Z452,(R Z1390 u92 92),Z2597,Z3724⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z2773,Z3936⟩,⟨Z919,(R u57 Z2070 57),(R u63 (R u57 Z3010 57) 63),Z4019⟩⟩,⟨⟨⟨Z155,Z4143,Z155,Z155⟩,Z1217,Z2377,Z3512⟩,⟨Z488,(R u94 Z1527 94),Z2645,Z3784⟩,⟨Z775,Z1763,(R u63 Z2811 63),Z3956⟩,⟨Z969,(R u108 Z2158 108),(R u63 (R u57 Z3116 57) 63),Z4042⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4163,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1251 57),(R u64 Z2438 64),Z3577⟩,⟨Z535,(R u94 Z1547 94),Z2684,Z3868⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u57 Z2914 57),Z3976⟩,⟨Z1008,(R u108 Z2259 108),(R u64 (R u63 Z3221 63) 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1117 94),(R u101 Z2313 101),Z3333⟩,⟨(R u1 Z402 1),Z1353,Z2565,Z3666⟩,⟨Z659,(R Z1605 u127 127),Z2753,Z3922⟩,⟨Z899,(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4127 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1177,Z2353,Z3433⟩,⟨Z459,Z1396,Z2616,Z3752⟩,⟨(R u71 Z746 71),Z1712,Z2784,Z3942⟩,⟨Z926,(R u121 Z2100 121),(R u57 Z3014 57),Z4025⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4148,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1225,(R u63 Z2388 63),Z3530⟩,⟨Z493,(R u94 Z1533 94),Z2654,Z3801⟩,⟨Z790,(R u100 Z1799 100),Z2839,Z3962⟩,⟨Z976,(R Z2193 u44 44),(R u57 Z3124 57),Z4046⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1271 121),(R Z2457 u44 44),Z3591⟩,⟨Z546,Z1554,Z2688,Z3876⟩,⟨Z866,(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57),Z3982⟩,⟨(R Z1021 u92 92),(R u108 (R u100 Z2263 100) 108),(R u64 (R u63 Z3268 63) 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4099,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),Z2329,Z3351⟩,⟨(R u65 Z421 65),Z1365,Z2580,Z3707⟩,⟨Z700,(R Z1627 u30 30),Z2762,Z3926⟩,⟨Z904,Z2051,(R (R u121 Z2945 121) u122 122),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4133,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,Z2361,Z3445⟩,⟨Z469,Z1402,Z2633,Z3759⟩,⟨Z754,(R u100 Z1749 100),Z2793,Z3947⟩,⟨Z947,Z2112,(R u121 Z3029 121),Z4030⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4153,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1229,Z2404,Z3563⟩,⟨Z499,(R u94 Z1538 94),Z2675,Z3823⟩,⟨Z801,(R u108 (R u100 Z1853 100) 108),Z2859,Z3966⟩,⟨Z992,(R u108 Z2250 108),Z3158,Z4052⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1282,(R u57 Z2493 57),Z3615⟩,⟨(R Z571 u44 44),(R u63 Z1563 63),(R u100 Z2692 100),Z3896⟩,⟨Z876,(R u101 Z1937 101),(R u57 Z2924 57),Z3988⟩,⟨Z1028,(R u108 (R u100 Z2267 100) 108),(R u64 Z3278 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2336,Z3386⟩,⟨Z440,Z1384,(R Z2591 u122 122),Z3715⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),Z2769,Z3932⟩,⟨Z910,Z2057,(R u57 Z2954 57),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2371,Z3458⟩,⟨Z477,Z1411,Z2641,Z3778⟩,⟨Z769,(R u100 Z1753 100),Z2803,Z3952⟩,⟨Z958,(R Z2141 u44 44),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4035⟩⟩,⟨⟨⟨Z267,Z4158,Z267,Z267⟩,(R u57 Z1244 57),(R Z2432 u127 127),Z3569⟩,⟨Z522,(R u94 Z1542 94),Z2680,Z3840⟩,⟨Z806,(R u100 Z1867 100),(R Z2906 u128 128),Z3972⟩,⟨Z999,(R u108 Z2255 108),(R u94 Z3204 94),Z4057⟩⟩,⟨⟨(R u71 Z366 71),(R Z1311 u30 30),(R u121 Z2516 121),Z3635⟩,⟨(R Z593 u92 92),(R u63 Z1568 63),(R u37 Z2716 37),Z3904⟩,⟨Z880,(R u101 Z1941 101),(R u57 Z2928 57),Z3992⟩,⟨(R Z1072 u69 69),Z2276,Z3318,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1098 u30 30),(R u101 Z2307 101),Z3325⟩,⟨Z387,(R u94 Z1331 94),Z2541,Z3661⟩,⟨(R Z621 u5 5),Z1584,(R u101 Z2738 101),Z3910⟩,⟨Z892,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),Z2345,Z3424⟩,⟨Z453,(R Z1391 u92 92),Z2604,Z3733⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z2780,Z3939⟩,⟨Z921,(R u57 Z2074 57),(R u63 (R u57 Z3011 57) 63),Z4021⟩⟩,⟨⟨⟨Z158,(R Z4144 u60 60),Z158,Z158⟩,Z1219,Z2380,Z3515⟩,⟨Z489,(R u94 Z1528 94),Z2647,Z3786⟩,⟨Z776,Z1765,(R u63 Z2821 63),(R Z3957 u60 60)⟩,⟨Z970,(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63),Z4043⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4165 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2439,Z3578⟩,⟨Z538,(R u94 Z1550 94),(R u100 Z2685 100),Z3873⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),(R u57 Z2915 57),(R Z3977 u60 60)⟩,⟨(R Z1017 u92 92),(R u108 (R u100 Z2260 100) 108),(R u63 Z3237 63),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u101 Z2316 101),Z3335⟩,⟨Z410,Z1362,Z2568,Z3668⟩,⟨Z667,Z1606,Z2757,Z3923⟩,⟨Z901,Z2011,(R u121 Z2942 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2356,Z3434⟩,⟨Z460,Z1397,Z2618,Z3753⟩,⟨(R u71 Z748 71),Z1729,Z2790,Z3943⟩,⟨Z932,(R u121 Z2102 121),(R u57 Z3015 57),Z4026⟩⟩,⟨⟨⟨Z184,Z4149,Z184,Z184⟩,Z1226,(R u63 Z2392 63),Z3531⟩,⟨Z494,(R u94 Z1535 94),Z2660,Z3803⟩,⟨Z794,Z1817,(R Z2853 u127 127),Z3963⟩,⟨Z977,(R Z2194 u44 44),(R u121 Z3136 121),(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1274 121),Z2476,Z3593⟩,⟨(R Z568 u44 44),(R u63 Z1557 63),(R u100 Z2689 100),Z3877⟩,⟨Z868,Z1905,(R u57 Z2921 57),Z3983⟩,⟨(R Z1022 u92 92),(R u108 (R u100 Z2264 100) 108),(R u64 (R u63 Z3272 63) 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1141 7),Z2330,Z3382⟩,⟨(R u65 Z422 65),Z1366,Z2583,Z3708⟩,⟨Z705,(R u94 Z1634 94),Z2764,Z3927⟩,⟨Z905,(R u100 Z2054 100),(R u57 Z2951 57),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1194,Z2365,Z3446⟩,⟨Z472,Z1405,Z2637,Z3763⟩,⟨Z758,(R u100 Z1750 100),Z2794,Z3949⟩,⟨Z948,Z2117,(R u121 Z3039 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z188,Z4154,Z188,Z188⟩,Z1235,Z2409,Z3564⟩,⟨Z500,(R u94 Z1539 94),(R u100 Z2676 100),Z3830⟩,⟨Z803,(R u108 (R u100 Z1855 100) 108),Z2886,Z3967⟩,⟨Z994,(R u108 (R u100 Z2251 100) 108),(R Z3183 u30 30),Z4054⟩⟩,⟨⟨Z334,Z1288,(R u57 Z2497 57),Z3616⟩,⟨(R Z572 u44 44),Z1564,(R u100 Z2693 100),Z3897⟩,⟨Z877,(R u101 Z1938 101),(R u57 Z2925 57),Z3989⟩,⟨Z1032,(R u108 Z2268 108),(R u64 Z3280 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4117,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1151,Z2340,Z3390⟩,⟨Z444,Z1385,(R Z2592 u122 122),Z3716⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z2770,(R Z3933 u60 60)⟩,⟨Z911,Z2061,(R u57 Z2955 57),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4140,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,Z2372,Z3469⟩,⟨Z480,(R Z1469 u30 30),Z2642,Z3780⟩,⟨Z770,(R u100 Z1754 100),Z2804,Z3953⟩,⟨Z961,Z2142,Z3105,Z4039⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4159 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1245 57),(R Z2433 u127 127),Z3570⟩,⟨Z525,(R u94 Z1544 94),(R u100 Z2681 100),Z3854⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),(R Z2907 u128 128),Z3973⟩,⟨Z1000,(R u108 Z2256 108),(R (R Z3205 u122 122) u128 128),Z4058⟩⟩,⟨⟨(R u71 Z367 71),Z1312,(R u121 Z2519 121),Z3641⟩,⟨Z599,(R u63 Z1569 63),Z2722,Z3905⟩,⟨Z881,Z1957,(R u57 Z2929 57),Z3993⟩,⟨(R Z1074 u69 69),(R u37 Z2278 37),Z3319,(R Z4076 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4091,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1102 u30 30),(R u101 Z2310 101),Z3327⟩,⟨(R u1 Z392 1),(R (R Z1338 u92 92) u122 122),Z2553,Z3663⟩,⟨Z638,Z1585,(R u101 Z2742 101),Z3914⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1174 71),Z2346,Z3427⟩,⟨Z455,(R Z1392 u92 92),Z2606,Z3746⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),Z2781,Z3940⟩,⟨Z922,Z2086,(R u63 (R u57 Z3012 57) 63),Z4023⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4145,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1221,Z2382,Z3524⟩,⟨Z491,(R u94 Z1529 94),Z2648,Z3789⟩,⟨Z777,(R Z1787 u36 36),Z2829,Z3958⟩,⟨Z973,Z2170,(R u63 (R u57 Z3118 57) 63),Z4044⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1265 121),(R u64 Z2445 64),Z3579⟩,⟨Z540,(R u94 Z1551 94),Z2686,Z3874⟩,⟨Z864,(R u101 Z1896 101),(R u57 Z2916 57),Z3978⟩,⟨(R Z1018 u92 92),(R u108 Z2261 108),(R u64 (R u63 Z3266 63) 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4097 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),(R u101 Z2317 101),Z3337⟩,⟨(R u65 Z415 65),Z1363,Z2571,Z3670⟩,⟨(R Z675 u30 30),(R u64 Z1615 64),Z2758,Z3924⟩,⟨Z902,(R u100 Z2049 100),(R u121 Z2943 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1183,Z2358,Z3437⟩,⟨Z462,Z1399,Z2619,Z3754⟩,⟨(R u71 Z749 71),Z1732,Z2791,Z3944⟩,⟨Z935,(R u121 Z2106 121),(R u121 Z3027 121),Z4027⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4150 u60 60),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1227,(R u63 Z2394 63),Z3536⟩,⟨Z496,(R u94 Z1536 94),(R (R Z2668 u36 36) u60 60),Z3805⟩,⟨Z796,(R u108 (R u100 Z1846 100) 108),(R Z2856 u127 127),Z3964⟩,⟨Z979,(R Z2195 u44 44),(R u121 Z3137 121),Z4048⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),(R Z2485 u128 128),Z3613⟩,⟨(R Z569 u44 44),(R u63 Z1560 63),(R u100 Z2690 100),Z3880⟩,⟨Z869,(R u37 Z1910 37),(R u57 Z2922 57),Z3984⟩,⟨Z1024,(R u108 Z2265 108),(R u64 (R u63 Z3273 63) 64),Z4069⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u7 Z1146 7),Z2333,Z3384⟩,⟨(R u65 Z424 65),Z1367,(R Z2588 u122 122),Z3710⟩,⟨(R u7 Z707 7),(R u94 Z1635 94),Z2766,Z3928⟩,⟨Z906,(R u100 Z2055 100),(R u57 Z2952 57),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1195,Z2367,Z3449⟩,⟨Z473,Z1406,Z2638,Z3775⟩,⟨Z759,(R u100 Z1751 100),Z2796,Z3950⟩,⟨Z950,(R Z2139 u44 44),(R u121 Z3040 121),Z4032⟩⟩,⟨⟨⟨Z261,(R Z4155 u60 60),Z261,Z261⟩,(R u57 Z1239 57),Z2412,Z3566⟩,⟨Z503,(R u94 Z1540 94),Z2678,Z3833⟩,⟨Z804,(R u108 (R u100 Z1862 100) 108),Z2888,Z3970⟩,⟨Z996,(R u108 Z2252 108),(R u94 Z3193 94),Z4055⟩⟩,⟨⟨(R u7 Z339 7),(R Z1309 u30 30),(R u57 Z2499 57),Z3620⟩,⟨Z577,Z1565,Z2700,Z3898⟩,⟨Z878,(R u101 Z1939 101),(R u57 Z2926 57),Z3990⟩,⟨(R Z1046 u5 5),(R u108 (R u100 Z2269 100) 108),(R u64 Z3284 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1161 71),Z2341,Z3401⟩,⟨Z450,(R Z1388 u92 92),(R Z2593 u122 122),Z3718⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z2771,(R Z3934 u60 60)⟩,⟨Z915,Z2064,(R u57 Z2956 57),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1213,Z2374,Z3477⟩,⟨Z486,(R Z1470 u30 30),Z2643,Z3782⟩,⟨Z771,Z1755,Z2806,Z3954⟩,⟨Z964,(R Z2143 u44 44),(R u63 (R u57 Z3106 57) 63),Z4040⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4160,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R Z2434 u127 127),Z3572⟩,⟨Z529,(R u94 Z1545 94),Z2682,Z3861⟩,⟨(R u1 Z830 1),(R u101 Z1889 101),(R Z2910 u128 128),Z3974⟩,⟨Z1002,(R u108 (R u100 Z2257 100) 108),(R u64 (R u63 Z3214 63) 64),Z4059⟩⟩,⟨⟨(R u71 Z368 71),(R Z1313 u30 30),(R u121 Z2523 121),Z3644⟩,⟨Z602,(R u63 Z1571 63),(R u101 Z2729 101),Z3906⟩,⟨Z882,(R u37 (R u7 Z1971 7) 37),(R u121 Z2935 121),Z3994⟩,⟨Z1076,(R u37 Z2285 37),Z3321,Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
