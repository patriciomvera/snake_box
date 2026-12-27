import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (lf 102816082649251) (lf 50583239802948) (lf 141303419363565)) (node (node (lf 385055) (lf 17047249022) (lf 385055) (lf 385055)) (lf 97318457409680) (lf 123709890977949) (lf 3162371)) (node (node (lf 13745371906056) (lf 17046683768) (lf 13745371906056) (lf 13745371906056)) (lf 1613893) (lf 486445941139210276) (lf 3162443)) (node (lf 10625756948515482959888) (lf 1679555) (lf 59930565189677) (lf 16107233392))) (node (node (node (lf 872488965) (lf 109963645616186) (lf 872488965) (lf 872488965)) (lf 95119232770189) (lf 531476438915366934) (lf 811059)) (node (node (lf 139273) (lf 15033172047) (lf 139273) (lf 139273)) (lf 279256166205636634) (lf 9298167940976408625308) (lf 3260687)) (node (lf 120409073868947) (lf 117111478853765) (lf 130857454854310) (lf 3244383)) (node (lf 55528088969251) (lf 7315628109) (lf 132507057873125) (lf 1695768))) (node (node (node (lf 73735) (lf 1695808) (lf 73735) (lf 73735)) (lf 7449468971) (lf 123159866687688) (lf 1925307)) (node (node (lf 3025491222364862709779) (lf 125358553464916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 68723570745373) (lf 140202833862815) (lf 3178789)) (node (lf 120956816408716) (lf 8486430125394151096454) (lf 62129454227529) (lf 196615)) (node (lf 25841275035683) (lf 909391) (lf 9298240007368016167116) (lf 109961632350236))) (node (node (node (lf 109960357789828) (lf 14228676692) (lf 109960357789828) (lf 109960357789828)) (lf 62125695688745) (lf 68725718605909) (lf 69826908110910)) (node (node (lf 117108525670533) (lf 15033368672) (lf 117108525670533) (lf 117108525670533)) (lf 17114325179) (lf 1153045214564909264) (lf 3195187)) (node (lf 999903581552459926) (lf 128107668971721) (lf 1925227) (lf 13422362631)) (node (lf 468400752277356552) (lf 123709085556937) (lf 132507192090855) (lf 1597480)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559775957036) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 50583239688212) (lf 141303419314353)) (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 1378133375235407890) (lf 123709890928845) (lf 3227907)) (node (lf 50031738707987) (lf 46734143692805) (lf 127558718357668) (lf 3293515)) (node (lf 2885984291) (lf 1925327) (lf 62129722662957) (lf 16912539772))) (node (node (node (lf 2483200005) (lf 117660227125306) (lf 2483200005) (lf 2483200005)) (lf 792728653582860428) (lf 122609976533143) (lf 8121147495)) (node (node (lf 663569) (lf 15435874383) (lf 663569) (lf 663569)) (lf 12819325099) (lf 53332690001951) (lf 3211543)) (node (lf 1286173) (lf 125908377182341) (lf 1908841) (lf 3195235)) (node (lf 55528088969221) (lf 15906513101) (lf 130307900350637) (lf 15301640216))) (node (node (node (lf 1122439) (lf 15301640256) (lf 1122439) (lf 1122439)) (lf 4058562945784431853606) (lf 6241869907) (lf 68726792364093)) (node (node (lf 84672462880915) (lf 138552693194836) (lf 84672462880915) (lf 84672462880915)) (lf 35738356244527) (lf 6510338141) (lf 3211559)) (node (lf 253979) (lf 44535120437257) (lf 57731139051561) (lf 327687)) (node (lf 10847144907794593103878) (lf 1958095) (lf 62129856929895) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 62125695672361) (lf 68725987057749) (lf 17114718431)) (node (node (lf 1237015) (lf 131956697071716) (lf 1237015) (lf 1237015)) (lf 35738356260913) (lf 6778806307) (lf 3178813)) (node (lf 4362330137) (lf 8560226109437932765320) (lf 7449960547) (lf 1695879)) (node (lf 58827831877675) (lf 123709085524113) (lf 132507192058031) (lf 14227767336)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (lf 59926672416805) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 1368215) (lf 123709890863261) (lf 3293443)) (node (lf 87421711769747) (lf 55531042021381) (lf 61029808365607) (lf 3244369)) (node (lf 6644129827) (lf 1053962173398220994) (lf 68726792429645) (lf 327704))) (node (node (node (lf 13221568645) (lf 131953878499386) (lf 13221568645) (lf 13221568645)) (lf 1062944631225090188) (lf 118761685827734) (lf 7986798679)) (node (node (lf 14026940553) (lf 983119) (lf 14026940553) (lf 14026940553)) (lf 35738222026797) (lf 69825364418591) (lf 3162395)) (node (lf 6241624093) (lf 8412670172895966150788) (lf 57731273498665) (lf 3342701)) (node (lf 125905692565667) (lf 15906611405) (lf 132507057823917) (lf 16912449560))) (node (node (node (lf 1122313) (lf 16912449600) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 14967087323) (lf 68726725247036)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956063) (lf 141302345490653) (lf 3162411)) (node (lf 4228112411) (lf 468418346611163144) (lf 66527500509225) (lf 12482723847)) (node (lf 1035923583015338118) (lf 62128917192781) (lf 62129856897071) (lf 131951865233436))) (node (node (node (lf 112711552835717) (lf 15436636262) (lf 112711552835717) (lf 112711552835717)) (lf 35737416572945) (lf 68725718556749) (lf 141304359002337)) (node (node (lf 10256777031044682629126) (lf 131956831289446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35738289143856) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 4362313753) (lf 745549) (lf 16040960235) (lf 14362402902)) (node (lf 10994736874783114616866) (lf 5704933395) (lf 1974385) (lf 15435874344)))) (node (node (node (node (lf 1597587) (lf 139649520484396) (lf 1597587) (lf 1597587)) (lf 3984766962290204688420) (lf 1761367) (lf 974947)) (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 34638710399027) (lf 139103053717661) (lf 3195149)) (node (lf 120407060603027) (lf 117111747322053) (lf 4353927054535982596134) (lf 3195229)) (node (lf 11476983971) (lf 7315529805) (lf 110016824881924623630630988) (lf 548888))) (node (node (node (lf 11074183301) (lf 548928) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 123709622509769) (lf 2072763)) (node (node (lf 3422724115) (lf 17046683727) (lf 3422724115) (lf 3422724115)) (lf 68723570860061) (lf 123710025195735) (lf 3326235)) (node (lf 121506572181645) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3342703)) (node (lf 125905692565637) (lf 1695823) (lf 139104127590605) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 1695811) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 1794203) (lf 140754468831452)) (node (node (lf 10537312403) (lf 139652339056726) (lf 10537312403) (lf 10537312403)) (lf 11732696719620923834398) (lf 9445746397716005191888) (lf 3326251)) (node (lf 10671579287) (lf 128107668906183) (lf 132506789388489) (lf 548871)) (node (lf 216195324652584968) (lf 62128917192721) (lf 69826438291503) (lf 11543085096))) (node (node (node (lf 253969) (lf 1597560) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 105180088500219139439820828) (lf 141304291885296)) (node (node (lf 963857191810515078) (lf 16107110512) (lf 963857191810515078) (lf 963857191810515078)) (lf 680003) (lf 59930162274341) (lf 3227973)) (node (lf 4362280977) (lf 876611) (lf 62129722712165) (lf 15301927012)) (node (lf 129204361732267) (lf 51132995625029) (lf 508967238281003056) (lf 17046683688))))) (node (node (node (node (node (lf 286725) (lf 109962706092076) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 50583239802900) (lf 141303419363561)) (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 131953275027600) (lf 139103053766869) (lf 3187075)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 46734412161093) (lf 128108474179749) (lf 3195211)) (node (lf 10625756967207314882576) (lf 1794253) (lf 68726792478765) (lf 983047))) (node (node (node (lf 2483101701) (lf 12482895930) (lf 2483101701) (lf 2483101701)) (lf 130303739125901) (lf 531472590289027094) (lf 679987)) (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 279256166205571098) (lf 1826911) (lf 3293455)) (node (lf 981871590655615122) (lf 125907571875973) (lf 1071984270166769830) (lf 3277151)) (node (lf 55528357404707) (lf 7315496973) (lf 139104396091627) (lf 14227767320))) (node (node (node (lf 188423) (lf 14227767360) (lf 188423) (lf 188423)) (lf 4228243495) (lf 123159866671304) (lf 1794235)) (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 11658630518499585654812) (lf 9371954918371161129118) (lf 3195173)) (node (lf 990878240020267148) (lf 8486466157489704943750) (lf 62129454227497) (lf 1105944)) (node (lf 56627600613411) (lf 1712335) (lf 8855504637150434525356) (lf 10469629980))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 51133398294557) (lf 69826907979838)) (node (node (lf 14295474325) (lf 138553498501216) (lf 14295474325) (lf 14295474325)) (lf 17114325167) (lf 1153045214430691536) (lf 3227955)) (node (lf 2080612377) (lf 128107668906121) (lf 7449976939) (lf 13422878792)) (node (lf 1400875) (lf 132505178579145) (lf 140203907735787) (lf 13422362664)))) (node (node (node (node (lf 1106053) (lf 117659287601196) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 119311307415701) (lf 141303419117745)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 1351829) (lf 139103322218709) (lf 3252619)) (node (lf 10404224882845128286226) (lf 55530236715013) (lf 129757741613220) (lf 3342667)) (node (lf 3422855203) (lf 1794243) (lf 68727060930637) (lf 17046683655))) (node (node (node (lf 4630683653) (lf 123157785346106) (lf 4630683653) (lf 4630683653)) (lf 1062946280693907620) (lf 122060287959238) (lf 8121147479)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 12819325083) (lf 69825498701855) (lf 3227927)) (node (lf 1946378261) (lf 7822338331541218279556) (lf 62129454243941) (lf 3178861)) (node (lf 55528357404677) (lf 14832738501) (lf 139104127639725) (lf 15435874328))) (node (node (node (lf 1237127) (lf 15435874368) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 6241869851) (lf 8389492828)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 35738356244511) (lf 6510338129) (lf 3227943)) (node (lf 253975) (lf 468418346611163204) (lf 66528037642313) (lf 1105960)) (node (lf 11745419427) (lf 1712209) (lf 69826572574827) (lf 123155772080156))) (node (node (node (lf 112711552868493) (lf 15301640259) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605713) (lf 53332555767837) (lf 17114587327)) (node (node (lf 47830433718291) (lf 15301804132) (lf 47830433718291) (lf 47830433718291)) (lf 4362592317) (lf 7181492323) (lf 3195197)) (node (lf 6509813785) (lf 8560262138234951729288) (lf 7449960491) (lf 14227767303)) (node (lf 32438747488291) (lf 132506252353681) (lf 140203907735727) (lf 14362001448)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (lf 59927477755949) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1433735) (lf 13422755912) (lf 1433735) (lf 1433735)) (lf 12819161239) (lf 139103322218653) (lf 3326211)) (node (lf 102815008792731) (lf 97926090784102505085681668) (lf 56631493189671) (lf 3293521)) (node (lf 3615787041520735256611) (lf 1679437) (lf 68726792429613) (lf 11543085080))) (node (node (node (lf 10000375941) (lf 12483231802) (lf 10000375941) (lf 10000375941)) (lf 1062946280693858444) (lf 122060220711062) (lf 2089213)) (node (node (lf 936845489248239752) (lf 1695864) (lf 936845489248239752) (lf 936845489248239752)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 3195163)) (node (lf 86322065875085) (lf 1630279) (lf 66528037642343) (lf 3211631)) (node (lf 15369281699) (lf 14832738445) (lf 139104396091597) (lf 17046683672))) (node (node (node (lf 22541666164741) (lf 17046683712) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 1810651) (lf 68726725247036)) (node (node (lf 46730922074117) (lf 131955757547606) (lf 46730922074117) (lf 46730922074117)) (lf 69823216705583) (lf 123710025179345) (lf 3195179)) (node (lf 4228112407) (lf 468418346611146760) (lf 132506789404901) (lf 12483354682)) (node (lf 22542605918217) (lf 62128917192777) (lf 69826572574767) (lf 10469965852))) (node (node (node (lf 112711552966797) (lf 16107044931) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446953) (lf 51132995575837) (lf 141304358904033)) (node (node (lf 10671546515) (lf 15436021862) (lf 10671546515) (lf 10671546515)) (lf 1597507) (lf 1876069) (lf 3350935)) (node (lf 6509797401) (lf 876621) (lf 1941739) (lf 15033171975)) (node (lf 10994736881380318601250) (lf 6107619411) (lf 62129856946257) (lf 16107044904)))) (node (node (node (node (lf 1597603) (lf 12482773050) (lf 1597603) (lf 1597603)) (lf 3984712917445207425036) (lf 52232641372183) (lf 974931)) (node (node (lf 927837191354318982) (lf 14228774996) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638710399019) (lf 139103053652125) (lf 3162383)) (node (lf 120409073885339) (lf 125907840344261) (lf 4353900032388126785574) (lf 3277149)) (node (lf 93469629776035) (lf 6241755205) (lf 110016382146554406048989228) (lf 1597464))) (node (node (node (lf 13221666949) (lf 1597504) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 123709622493385) (lf 2089195)) (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 35738221912093) (lf 140202833862875) (lf 3178785)) (node (lf 86321998758028) (lf 98531217821735768159698950) (lf 66527500754985) (lf 3252619)) (node (lf 15369281669) (lf 663631) (lf 139104127590573) (lf 10469507100))) (node (node (node (lf 40134926016521) (lf 1597519) (lf 40134926016521) (lf 40134926016521)) (lf 26941189365801) (lf 1810525) (lf 2089087)) (node (node (lf 117108525670547) (lf 125359358771296) (lf 117108525670547) (lf 117108525670547)) (lf 11732696719070832476190) (lf 1013431976714764496) (lf 3178801)) (node (lf 12819095707) (lf 128106595147913) (lf 128108541542600) (lf 1597447)) (node (lf 468400752277372964) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 12482723880))) (node (node (node (lf 385041) (lf 16912449603) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 105181121531399715726917660) (lf 141304291885280)) (node (node (lf 1677910037) (lf 138554572243056) (lf 1677910037) (lf 1677910037)) (lf 811075) (lf 486445941139456068) (lf 3211591)) (node (lf 6509764625) (lf 876635) (lf 68727060930667) (lf 15435874311)) (node (lf 102815948431523) (lf 51132995624981) (lf 508967238012370992) (lf 102266124582956))))) (node (node (node (node (node (lf 286727) (lf 11543371820) (lf 286727) (lf 286727)) (lf 1053937981860438178) (lf 46734747664404) (lf 132507192074417)) (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 3959840803) (lf 121510733455517) (lf 3195139)) (node (lf 32437539397651) (lf 55530505183301) (lf 129757943210180) (lf 3244363)) (node (lf 1335331) (lf 1925325) (lf 68727060930661) (lf 1106040))) (node (node (node (lf 4630585349) (lf 13893058618) (lf 4630585349) (lf 4630585349)) (lf 97318390243469) (lf 531476438915268630) (lf 64877763379250)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 270248416591036442) (lf 69825498701915) (lf 3326223)) (node (lf 981886983952629915) (lf 125908377247941) (lf 127558852591782) (lf 3318163)) (node (lf 24741763391493) (lf 14027432133) (lf 132507057873069) (lf 14362001432))) (node (node (node (lf 319495) (lf 14362001472) (lf 319495) (lf 319495)) (lf 7449468967) (lf 1794139) (lf 1144052859522465978)) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (lf 11658900736126696652828) (lf 9371950412022486253726) (lf 3227941)) (node (lf 120956816359564) (lf 1646665) (lf 66527500738633) (lf 10469212167)) (node (lf 56628003282983) (lf 1695943) (lf 9298240007368015970476) (lf 13892812828))) (node (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605737) (lf 68725718605853) (lf 69826371108926)) (node (node (lf 14295408773) (lf 139653010145376) (lf 14295408773) (lf 14295408773)) (lf 17114325151) (lf 6913040483) (lf 3277107)) (node (lf 4362330141) (lf 8560262142083443769540) (lf 7315742819) (lf 1695751)) (node (lf 32438747504683) (lf 132506252353741) (lf 132507192090799) (lf 647208)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 59926403964965) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 1343636) (lf 123709890928797) (lf 3260675)) (node (lf 10404368998033204142098) (lf 55531042086981) (lf 1062977070777794724) (lf 3178833)) (node (lf 2886000675) (lf 1925315) (lf 68727060930605) (lf 17046757502))) (node (node (node (lf 4630814725) (lf 125356808634426) (lf 4630814725) (lf 4630814725)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 8523800679)) (node (node (lf 11879456909) (lf 16107044943) (lf 11879456909) (lf 11879456909)) (lf 12550758555) (lf 69825364451415) (lf 3277079)) (node (lf 6241361947) (lf 8412634141899923931268) (lf 66527500755045) (lf 3195245)) (node (lf 10773348923200854310916) (lf 15906480325) (lf 139104396091621) (lf 16107044888))) (node (node (node (lf 1368199) (lf 16107044928) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 6376087579) (lf 8389492796)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 69823350956091) (lf 6510321745) (lf 3309863)) (node (lf 516127) (lf 360328107062231048) (lf 66528037642281) (lf 11543085063)) (node (lf 15503515811) (lf 53331750395977) (lf 62129856929839) (lf 125354795368476))) (node (node (node (lf 95118293049477) (lf 15302418532) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 68725987057741) (lf 1153061708313116862)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 4362592305) (lf 6913024035) (lf 3277117)) (node (lf 6510092319) (lf 8560262142083443769480) (lf 7181459499) (lf 14228185172)) (node (lf 58827831861283) (lf 5839167571) (lf 140203773452463) (lf 15033172008)))) (node (node (node (node (lf 1335431) (lf 11543707692) (lf 1335431) (lf 1335431)) (lf 59927477723173) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 12752044182) (lf 139103053717709) (lf 3350935)) (node (lf 120407194837147) (lf 97926681079912863791333380) (lf 61029808136231) (lf 3342673)) (node (lf 11208532131) (lf 5436448837) (lf 59930162339885) (lf 12482723864))) (node (node (node (lf 11074117765) (lf 138550948364346) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 123709622509781) (lf 2072811)) (node (node (lf 1204243) (lf 16912449615) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 105785658228184424664121374) (lf 3244315)) (node (lf 121506572230805) (lf 56630687899719) (lf 62129454243913) (lf 3285391)) (node (lf 11611185285) (lf 15906480269) (lf 139104396091565) (lf 10469310492))) (node (node (node (lf 40134925950981) (lf 13422362691) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 1827035) (lf 17249050861)) (node (node (lf 10182728842672787832836) (lf 14362280022) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 69823216705567) (lf 141302345474265) (lf 3260715)) (node (lf 6375596055) (lf 119310502125765) (lf 128108608659657) (lf 524295)) (node (lf 57727112241161) (lf 53331750363153) (lf 69826438324327) (lf 138548935098396))) (node (node (node (lf 918820095555379332) (lf 16107724912) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695639569) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 565315) (lf 59930162520133) (lf 3178821)) (node (lf 4362313745) (lf 745551) (lf 16040943787) (lf 15033491552)) (node (lf 96218878664867) (lf 5839151123) (lf 62129856946225) (lf 983080)))) (node (node (node (node (lf 873787397950718084) (lf 12482797626) (lf 873787397950718084) (lf 873787397950718084)) (lf 3984766962290204688396) (lf 531476438915366982) (lf 974899)) (node (node (lf 1187857) (lf 14362001487) (lf 1187857) (lf 1187857)) (lf 33539064487979) (lf 9298167940976811344076) (lf 3211535)) (node (lf 102815008776339) (lf 112713432342661) (lf 4353927054535982366758) (lf 3342685)) (node (lf 1351717) (lf 7315497029) (lf 110016824881924623630434348) (lf 13422362648))) (node (node (node (lf 13221798021) (lf 13422362688) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 123159866687700) (lf 2089179)) (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 68723839311917) (lf 140202833862871) (lf 3211553)) (node (lf 990878240020267148) (lf 127008023060679) (lf 57731273269289) (lf 3187075)) (node (lf 1026915284114751620) (lf 647239) (lf 130307497500845) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 1695939) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 14295408787) (lf 126458870415456) (lf 14295408787) (lf 14295408787)) (lf 12819325103) (lf 1153045214564942040) (lf 3309873)) (node (lf 14966579355) (lf 119311039013061) (lf 131957033582792) (lf 1105987)) (node (lf 468396903785332744) (lf 101553901283135817486237712) (lf 110621361578709332567638062) (lf 524328))) (node (node (node (lf 647185) (lf 16913031292) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 123709890978005) (lf 141304291786976)) (node (node (lf 1677910025) (lf 139654083887216) (lf 1677910025) (lf 1677910025)) (lf 1614019) (lf 486445941139456036) (lf 3227975)) (node (lf 6510092313) (lf 12175328519692063703106) (lf 62129722712109) (lf 15436144742)) (node (lf 129204227498147) (lf 46734814781461) (lf 508966138500743216) (lf 11543248940))))) (node (node (node (node (node (lf 286739) (lf 13892943916) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 414377900465750036) (lf 141303419347177)) (node (node (lf 9961593105864873607174) (lf 116561655005256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 139103053766813) (lf 3219847)) (node (lf 50031738724379) (lf 55531042054213) (lf 129757943210148) (lf 3260747)) (node (lf 2617548835) (lf 1794255) (lf 62129722662989) (lf 16912449543))) (node (node (node (lf 4630618117) (lf 116560715481146) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 119311441649815) (lf 8523817079)) (node (node (lf 401425) (lf 15302516836) (lf 401425) (lf 401425)) (lf 279255615845777434) (lf 69825498701911) (lf 3227925)) (node (lf 981886983952621714) (lf 125907840311429) (lf 130857387475110) (lf 3342687)) (node (lf 55528357437477) (lf 14832771277) (lf 139104127639781) (lf 15033171992))) (node (node (node (lf 581639) (lf 15033172032) (lf 581639) (lf 581639)) (lf 7449600047) (lf 6376104027) (lf 2072701)) (node (node (lf 10403111059) (lf 14228062292) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 1843297) (lf 3326245)) (node (lf 1302559) (lf 40136939708425) (lf 66527500738601) (lf 10470088732)) (node (lf 10846892702916925472774) (lf 1827023) (lf 1957999) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 53332555767885) (lf 17249067199)) (node (node (lf 954848892909928580) (lf 126459138850916) (lf 954848892909928580) (lf 954848892909928580)) (lf 1144019321196232862) (lf 7181475939) (lf 3309875)) (node (lf 6509813789) (lf 7969930299079227113608) (lf 7315742763) (lf 1105999)) (node (lf 32438613270563) (lf 132506252353737) (lf 140203907735783) (lf 1695784)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 33538393350181) (lf 120960776315076) (lf 9445818464107210014896)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 1564823) (lf 139103322218701) (lf 3285391)) (node (lf 10404369013426501156891) (lf 46734412128261) (lf 1892455) (lf 3211601)) (node (lf 3422871587) (lf 1925339) (lf 62129722466349) (lf 10469212184))) (node (node (node (lf 11074084997) (lf 126456320278586) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907596) (lf 122060287959190) (lf 8523800663)) (node (node (lf 14026940557) (lf 16107823216) (lf 14026940557) (lf 14026940557)) (lf 104466155389082) (lf 69825364451359) (lf 3326231)) (node (lf 4093878293) (lf 8412670170696942895236) (lf 57731273498697) (lf 3309933)) (node (lf 11611185315) (lf 13758931085) (lf 132507057823949) (lf 983064))) (node (node (node (lf 1630343) (lf 983104) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 423388948615282714) (lf 8389361724)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956079) (lf 53332622934096) (lf 3326247)) (node (lf 778271) (lf 468414498119122952) (lf 62129453998121) (lf 11543830572)) (node (lf 15503581351) (lf 62127843418185) (lf 69826572574823) (lf 126454307012636))) (node (node (node (lf 112710479093893) (lf 15435874371) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672337) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 10256777031044749778950) (lf 139653278580836) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 4362575921) (lf 7181459491) (lf 3277119)) (node (lf 1946361873) (lf 647245) (lf 495455339820105770) (lf 14362001415)) (node (lf 10994520702001000833058) (lf 6107603027) (lf 9372026984762365821102) (lf 15301640232)))) (node (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (lf 2213825486369090469900) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 121510330736797) (lf 3178765)) (node (lf 102814874558611) (lf 97926681115943859833552900) (lf 4353927054535982596166) (lf 3178845)) (node (lf 11476967587) (lf 6241787981) (lf 68726792233005) (lf 524312))) (node (node (node (lf 13221601413) (lf 139650460008506) (lf 13221601413) (lf 13221601413)) (lf 3288719403) (lf 119311441764553) (lf 2072795)) (node (node (lf 1812111379) (lf 16913129596) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 105785658223678075989245982) (lf 3277083)) (node (lf 121506572230797) (lf 98530627489893313900199942) (lf 62129454243881) (lf 3309935)) (node (lf 15369347237) (lf 8707854109071898083468) (lf 132507057627309) (lf 94568469331996))) (node (node (node (lf 22541666230281) (lf 13423370312) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715651750) (lf 14967070875) (lf 17249050845)) (node (node (lf 10182981046451145187332) (lf 138552827412566) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11732417495893935505438) (lf 141302345474257) (lf 3309867)) (node (lf 6375858207) (lf 128106595147973) (lf 132506789404873) (lf 1105984)) (node (lf 26940786647049) (lf 62127843385361) (lf 69826438324271) (lf 139648446742556))) (node (node (node (lf 918828891648401540) (lf 983107) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 68725718491165) (lf 1157564759124345056)) (node (node (lf 14429708439) (lf 139653412798566) (lf 14429708439) (lf 14429708439)) (lf 581699) (lf 55531981545509) (lf 3195205)) (node (lf 6510092317) (lf 876623) (lf 1941613) (lf 15301640199)) (node (lf 102816082665643) (lf 1744981) (lf 508967238281003088) (lf 16912449576)))) (node (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (lf 3984766962290204639244) (lf 423386199232135190) (lf 811091)) (node (node (lf 1140957193) (lf 14362992726) (lf 1140957193) (lf 1140957193)) (lf 279256166205636650) (lf 9298167940976811344028) (lf 3244303)) (node (lf 120409073901723) (lf 125908377215173) (lf 130857454854342) (lf 3211615)) (node (lf 24741763391523) (lf 5167947789) (lf 110016824868412175078228012) (lf 647192))) (node (node (node (lf 1105927) (lf 647232) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 119311374647496) (lf 2089147)) (node (node (lf 5570256915) (lf 123159530176596) (lf 5570256915) (lf 5570256915)) (lf 68723839311901) (lf 123710025162911) (lf 3326241)) (node (lf 120956816408724) (lf 7896134315035445444742) (lf 66528037642341) (lf 3219847)) (node (lf 1368103) (lf 778319) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 79174032212100) (lf 14227767363) (lf 79174032212100) (lf 79174032212100)) (lf 35737416622121) (lf 68725987057755) (lf 69826908110942)) (node (node (lf 10537312389) (lf 131956428636256) (lf 10537312389) (lf 10537312389)) (lf 12819325087) (lf 1153045214564942032) (lf 3326257)) (node (lf 14966579351) (lf 128107668906181) (lf 131957033566408) (lf 1597575)) (node (lf 468400752277372936) (lf 101553901350691461298487312) (lf 110621361574202983892762670) (lf 548904))) (node (node (node (lf 253959) (lf 17046683715) (lf 253959) (lf 253959)) (lf 132503030833297) (lf 139103322218715) (lf 141304157569248)) (node (node (lf 1677893641) (lf 16912449656) (lf 1677893641) (lf 1677893641)) (lf 1630403) (lf 468429893160960036) (lf 3342663)) (node (lf 6510092305) (lf 1695949) (lf 68726792478821) (lf 16107044871)) (node (lf 129205167038635) (lf 51132995510293) (lf 132507192107241) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc94285841501ba24aa34ec69d010d251e19a893f89ca145a483c301069d1a0e3198881117625841f088cb0c6a245c3d9885302e21f5c0718415075a251a1f0c6331202274c1f089c10c661fe44298881117625841c98639106e1e2c45c86350fae241c32c895f0f6615dc2dc85bf11fa23bc40c8273034e0ac40be816905e2265c2fe43e1938218cc3fc89a30d06225c44088bb12c21e3432a828d13aa274c3eb80d901be00744d583e1058e0a540df819903b6275c40c81a7127d275e039823087c3268c14686330c720f8441b49d59346195431987f910a6220445d896104b2099440c89b313a9268e31987f910a6220445d89610c7218dc31a89d7120e0a2c4d1825904e6099447e88190b6601cc0a1891d045e26b412782510529268e14589d70c66220431a88bb120e214c4b08639106e268c15889c31031268e14589d70c66220431a88bb120e06743fc885312c218e431b8145027e0ed41d7807300de26b440c89a3037e06540de85050a52076a4ebc63313ab274c3eb49c18c661fe43418897110222ec4b085290a8e23bc2dc89c093a718cc4d3c9a710a526d6043870d0e7a1a6a4a1c3a9074e1962382c3ed08051a0e31989010c66214c31987f90c66220445d89610d0623bc2dc89430e0926660db828c928709641328819036e08cc489c3af0a151c1631987b300ba1a0c47787050aa2195c44088bb12c216e431c883703c2077c0ce81bf0a160a3448989ab052a05c416389b50fad24562a985068e0b18cc44088bb12c21a0c47785b90c6a196448a890711ca1f5c0b987b28d0718cc341854512011a0e319868312011a1e02e81e08d0718cc3fc830710fe1e2c34189cb080a25140d081a907e2002434288530f661a1c4d486a902d203c2341c6330ff21a0c1838913033a25243d988f700ba07741a781bf06661492341c307068a1a0a380c70506f91a0e4a186330a5213cc44088bb12c20e4c31c883710fe1e2c45c8647051a06743fc855f0be216cc27f85010c3e139c200845b0cb219d442988e508ba0df438087030d061a1c395869d0b3a099415881e11332076a4a1c0cb0c6614a42798881117625843fc855f0b660a2c4e58409034e116c40c86590c1219d411988e500e6250c3eb49d189ca13ea2a0c3070a8214024e7c1bf03b5273602881e0935b031c4d649cb89fe187c20249c9860e10224e3c301081124fe49f88ee938b18a447b49c380e605124e0c31b0a0926fe118810303c60a924dec4a309bd26de192850a87c32204065878d0516038c06f80d911961ecc00e818507c2214a4d7c1a503c10f8644086351176241c32c89610c8e05f40b4817911ca19d447e8901135e26d428588ef136e1014183889707c20edc0398819137709b44dcc2b105e126de4728129072622ec3c6887f0f1622e41f683f111b226dc1838311112e00241f084390d0a0edc26d868700d212fc34e809b046a021a4dbc3ef0c3e102427d847b0af21c1e38d868f86fa1a3c38349b586020ebc20281410c46040c15082a70562078c1188818935f14a429f89ae936701cc11949b1849e066410449ab818618dc3238967135a195c44088bb12c20a2c3d9878d05221fe442989ab003a037c4d849ab8f66066c0f189ab136305c43eb49ab82fa05044728073075e19d440c850b11fa09944d588ee935f141c47749ad82b2049a4d5c06300e620640d38589043526a602e8100934f05c43d949a5864614224d1c26505e20b1c14a49a18a9e0f4c1a849158cb218d448a499f867a15542924123855e190c0ac8122933b257c1d5896093370f441ec837d00ca1c0439e869693330bc40508243029a021a4cbc0a903b6078412180870d361a0c35d870d030201741ed42db810e0b6c377c6a10e6a1bba4cac5850c99264e18f85550a1126462d9860c931f168c306498d8bc2147a4c5c5a10a0910a6214836693130c6420749878d061c041be498589ca13f24c1c73f0d0926061ec85fc92bf19642d185b312bd115e2b1856909f505760ae8457098525fe1f6842092fb0d3c052834a92f718743314979918a19d445f4977863e14124bac5cf0bed25ce08b80c892e31c0c1be496f856220d24b6c8e3057a20324b5c8490b5a21324b4c4990821259e31c863f12052596253866292c7085c10f856703e5258631a895f8c6e0e424aec7d512b718cc3eb495983f608aa4abc1af051925560db85bb0a0d254e314862b0f560cf43d249518bd6026a4a7c33d086125362c9864c92970c7c284494989ca14b427f436d87860f141b649478cb218d448b494587da10124a1c46b08111ace39f86b29283037406446d38e7e1b4a49fc31b0a152186430801c927b1db444d809a9277207c3a9801c927319c442346d58e6a1b5249bc08706fa1a7449ac73f0e0524ce180841292631234208492f84e624b62e785f8925706cc0dd801c9253128c32f4927892212041c8492588ea193a491c0e305191a9637f8695810e1a5435249218602101248fc5b1036e141a48ec233045e065c104491b87d6137a48cc00d002e06f2345c009010e1a1439f869c8d1300243458688922f120c24a8390922b11fc24783909227032c146491180120df4344873b0e09243e34d873d0db5243611981b70ab5242e31d863d07212426410882d104e0c1c200438d871a0072483c48709360e42482c31f081d) (q (ReplayFast.packedGroup 6 0x261c3864a77935a050253ac2cd12c929ce0d384fc94e30c1c1a94a6f82fa29b60b887ca94d703dc261842a94d30344235840294cf147c29282550bdd299616682f094c70f2c26f4a6187aa0f345294a5f8b961bda4b2c62f12c9297631685cf0cc1296e34886fd067129662a48307139528a60088a2894af16d432c4a238022288a519c8b3147228ca52ac0870d421b5c35b81f1021a0a9a529c4a5095624da528c05d0a9e0782527c8b3051a26cc00d8a40949b079c2768192944b28e45124a4b900e204c2d98a35802228d2524c0190e75291e1f88402948b006c00c80110eb5290e31b86590b7e16ac4208a3900361efa226c44d0219290606f80d90ebd28ae4128a2a947f16242a04a3d8cc20a9c120856b010e1cdc2ed4a2b947228aa518ca39146128ee1e88936942315245084a398cb218d431b85bf002128de0a2814101b2049a51ac01900361ca24dcc265137128ce32c86350c6e16fc5114a318cb218d431b85bf145f006c516c0190ec528ae32c86350c6e16fc514c01b003224ea513c01b00321cf24d0c05d1341289632c86350c6e16fc41dc01b1075288e00d80190ebd28861848408943f09a42fe4a1d877a1a9419d4a1994321edc15887b89437142428383ad0655286615982bb0ff5285e0d381e0942b236c2a387ec940b1f943ef868a92e3098c2bd89369103198c178864f029e111c25980a70d2a1c9a43ec2f30e261a2a43cc5c1046521d6320801a90e3114c24b886d8c820062214c42909b521a626e84db07ce19e2432c861140a08bc1d7841490c30ec41d6841490bb044c16f82ae90b7139c312485789d2189241dc0190e9d200617e84148fc307dc0fd871901351efe00c875a803b1e0400e47758eea20ea3cdc78910011d8e3a1879a8ebf1e143f0475b8eae1efa3a7c76d10c11d1e3b8875a8e7f1df439f473d8e8e1cf239dc7790e751cd63c687348e5b1d2c39647298e9e1ca2392c7630e490e463b483908e271d9c38946f3807e1bca17fc04f05fd0bce3ae82f286870f141a1433f878a0cfa1a0c3c506811c663b4871886770ef419d4339877a0ce219bc3bd066d0cee17b833a86730bdc19c433785ee0cda1c8c75f0721006e00d8390802300441c8401980320e4200ec875003920ee434801c900321f400e479b8f3600723f0c87900391efe41d801c8eb7219400e473f90e2007239ec7bf00391cee436801c8e6b220400e472d8fc20072394c80100391c9642b801c8e33217400e471390b60072379c75b00390e2e1c5801c85ff0bfc00e42f385e600721c0c38100390bf617e801c8d271bcc34946df8de61b7a36cc6f30db11b3e37986ce8d8f1bcc36346bf8de61afa35cc6f30d711abe37986ae86fb1c941be40878e4a021a004c72500111c2639287128d1b1cd434646e18e761b82365c73b0d951b1639d86c48d571cec35546a78e761a9a37ec73b0df91a7e39f869e89e31cfc27846f78e7e25c2342c73f0d091bae39f872c8dcf1cfc38c46e58e7e1bda371c73f0dd51a6639f86988d371cf434d46d18e7a1b42358c73d0d6113c639484f086fb1c241be42898dce0a22370c6e305111a8e37282888d3f1b8414440878d46021a34dc69b010d1a4634f808680131a44004468d8d1a0022349c6930011266e1dd899a8e070f0438149ab85f626aa4cec2fd133927be3f389ee903f209440f49858a5a26120e4c0450391071e02281c689e30bec27845dd878217721eec3bb07b90c5617a83148bb70f042ed45df8782177a25bc3bf096d12ce1df84b2896b0efc25a431785ea0c5a189c2f506250cee023833a8673011c19c4337808e0cda1edc3bb07b50f7e1dd83de81e3010c07840ef808603ba195c2fd0655017e024805e81f3012c07c41d1809a0742261c3c709850cb617e832c865f0bf419745ef879217ba262c3c709890d0e17f8342867f0bfc19f434185fe0d02030c04900c105761e3815c9427173c272851893070cf428f46a18d42021a354c00913061aa2377c6610bf2098432f85f902ae09d416bc6ef05ad24d6259837d126a1c7a342c68500112846183834e941f151c2a688e8941b07f41154a0b88d2192a4dfc9bf028128260a080c5028909fe13f827d0135281e08682a48e6707f40cd470386fa176c381873f0e6528161d883b3045d280e025804d0529278e41289e289af183c26b8610874f0e9c1d88612940316c428649ff896212b449b49fd87fa10024fdc0870d361cf435d46c38e7e1b0a377c6ef010d1a8639a86a0924f20ac41b84a710510cc617e8330903f207c49387b88c2b155c2f3861493f3178c2d2861293ef12f421c842e93d70f9c4f549f587da10021fec61f07fa13fa4f9c4510855271631389c493e303a421049298b8e24a24f7c7e1124e1ed24f6c9ed0aa214e43f849ed8fc614ec44749eb8a5214ec30685e7109527a617182e50135279e1f6842293cb0f4c2fe44a18ab2141224fc4a10706127a4f1c7530135242e31f881f1215278608b813e93bf155c29046818e7a1a0400446f98e761be24eec5550a3d276e2f3851e93b311bc327470b8e160df24eac43712d1274e1ea835093a30ad432749c1856a19324d5c4eb09da24424d1c4690805265e18389d092c3070c28d495f866a146a487c90f010d24ae3eb817110a5245e34186550c6622ec31a888107c2232c48b89610f1a) (ReplayFast.packedGroup 6 0x32c26383e10cb6189c551817d15ce0a6c04e805715e22bac2a385510a761eec33e828d107a1efc424884b028a00d410585ad151601da578c0cb04ce1efe3dd8841051a1ff40a2803512ae01cc31a86370f7d0a6e068865b01961eec420867d051a051401a829b0a8e1544424883d0c6a16b40d9875b094228f631b80188537032c0698627158a03443dd813f020605141468035033a196c33e8755019e0a6c51e86350c6e26b457882d3047a1982578c84110721d5406980cf0d3a1a6c34286db030a0a14561841b0eb621241538019058e128414a883d037e2bbe02e81dc947b20e43aa80cb15de16b412d8ad310910a6e0688627158a196c06980cf01961eec420867d051a04fc0ce81e103b601740df883d053618d431b89ad052a0b1c0ad82e70cc2049c11a8af100321284424429b8f7604fc081814500c60a340ce8627158a15dc57785ad0436087c424829d0536261451e4af195861a7404386850e6e0bd41bc89490bb52b4e569869c95df1eec14687fd044e0512576c0ff15d7078456cc19d05190416519810507c124e649c885295af0eec1e085fa959f17f4540c397072a10220c4c171150a0b24175869d0d421acc356810d01e20a9408080530d0a06240c681da94ff11ec38d86a10b9a1a3a4eec17d107d267e13085fb0bfa091427c81da8dd31c2c4c386930dea1ad614288570629167e1ce840883d707ac0e081928adb09142fd456980a600b40f0439f89e21bda082c627158a2a145648ae1020a0b34331866102f205c456a839f02fa118c2ec85d709de12cc38f86b30dee13c431183f115b113c6201839b080913be57083ed128a100c1cd84738d1e1c6c23d446395aa1a6c35087170e4612cc1f6894508060e6c23d439f8c4e2b1432d85f1157a172c33e869d0d42131c56b4105820a05ec0ea812d8c4e015c05480a700f62b84542854d0bfa077c2fd81e10ac6173c0c3812d0c460a1c20281c9005a1a14364412d830e2b8409682c50dd613dc342802d034a10241d0859e858b1b240e4412d830e0fc42028625039213e427886c8820b041409681d5908e19d4426412d8c4e2aa45708ac9150a2b140b9812d05a6198c33084c90bb209042eb823d0812100c31183f1147a0a7c08686b50d6e1ac434786e9061e0e7c1ce82c50d12067c10d412d8c4e2aa45708ac9150a2b1434e86910dfa04b43118285050e100c202868508ce132418483110dee2b7c32f85d514fd04b63138ac9158a2a1435086ad0d3a1acc34d86e90db605cc5548ae1025a187c1f683f1021a03c44d4810100a61a14567883d0f76211423185290a8e075442481931502079c3fe4463959e2b8420d82a503260b140df81c31096267c42489cb061a13f42c086f68837079c0c6827b03b504b65548ae1158a100c312846709921bdc2b4865e820b2b9c3138ac9158a2a1455e86a10d5a1c8c04386cd0d361aec34e854d15c2060c0838ab7020a18843118285050e100c202868508e600b418480530dee2b7c0ee81010b96072432f841b0a2d04163138a8515c22b142a68107156e2124564810509de1a14029810101e20fb4382862508e604b409886f70ada0a92082c3f1020a04c4201410787de041c2318ad5089d13be3138ac509de0fb442280f1096626a432f883d0b8e173c425833d13b913be57084030c4a11cc27786f6820b2b841f8810508061894152846308e615b437b4ae995aa12ca573c5f115cb196c571c4c70cf92b8617c82f508092b7e542869b0d421bd435683150002014c078810095bb097c16482f095b71c7c2594ad9821a28f256bc6f70e4612cc382839b12892b561f7844708052b4e561868495a30fbc22e84a5089d2b3e142819f03120b141524acd87da0fc4354c6a901e12b2e34d869d0dea1a141f88403080a0e6c18a4ac9829a053c3314ac793f6060a562c3c1077e197a561c28515812a8e2558aa29583068427483fd0c492afe1348a5f0afa163c37b4a5f8bfa17e41e88a5e957b0b4c55dc5d30cc12ade55b8623050a0a1c20283110d092ade27b8aab156e272a27bc1a103521a141f8862509ee101255ccaab0a022ade18686f6946728cc3fa4aaf8fce2aba55ac7e7027e05144ab807300da1cb4559c1190c6a0062558c2cd0cc52abe008801b00321cb2519ca3311fd2ab62e7862d0cbd2aae2bc84e709f92aa61f7845d08052a9e2fd84cb0cc92a962e585790bf12a8e16a866289430c6c2504a4f916619642d185b30c6e288a519c833149e1a0c5198815109e2a8616689b8949f293c4274a8b863615542824a4f90661ebc52788f9151616d454e8635116618dc5118073028a05041458a4101b226b409389d702b62a7e0cc8294949f1ebc4198a8b0f5e293c54ec1710fa52a6e0df81cf039a076c104819d045608c40568282953318bc46a4a9783b606fc2904a4f8be222cc31a86370caa288c039814502820a2c06c8127149e2a5604a8a9381160a0a548c06700bd2a3e1668a5c951b150c27e4a8b902a26e4166817d120219c4470483b802220ea544c6590aee24b43414a87837e03a414a4a4590822912513c011144d28e62da85ab0b7e22bc31b8a390032006c00e4a85808601040804a6b94d610c2541c3330b8e147a540c8410b7618d431b85050a0e00f40d8875b003201cc5044a7f8672107253ec2cf05a21a4253dc3dd14f3))) (q (q (ReplayFast.packedGroup 6 0x205c57e8850960317342fc4afd84d21ec445a887b0f0e07a4567c0cb15d907a6158826902e205e456e81690d361a5c0f48aa1010e1cdc57e86f50d2a26e4163817d159e1c2c1f78a7f080a069418a8aff80ba26a4543ca8703bd2b3e2c78ace83d309a41b9857d03d2086410e81a500c92bf61348589034e17e44c28aab0bbd025605f809510a12ade348869d156e2bce06780d315861a2255ccaab1572161c37b4a9f81760a9204ac5f1017e1ec433c81710faa02544768a93836e0a3406c863d04962a2631d8104849716f4125456d8ada09061f78a7e82130dc402e805707b61c4438686890d360a1c08482c904820a9a4ebc5870af213e4385869307e226b60678404812b13cc05f8a330f6220d446481710faa17c433c865b0cfe131c0b488b7116a21ec3c38095135a11141f78a7f033a0a3406f80d90f36092c31d801a849701cc4d989d70282092c549812694ff0dec1b8827314a2076c0f0805300ae14442fd83db0e221c3434d81c115ce1a2407e828702120302288c245010e1a4439b85df0c5214440e1862514730a1c3444a258bf217f412289b5936a0f6a4d6c273135a2aac52881db03c2015c2b6ca250b0e1bdc387869d07b615b2512c5f91572091434e49ad84e606740d481a1051a032c0bc81d50b0e15e427c898708121c5c23d41d58bf217f45408a7f148e0752082c8b70036004400c879a812b17c433c863b0cce18f42e083b5028a050406f80d9135a049c3cd8095011606bc1418a9f045102fe5198105104e1e8c05f86831086226c5128942817f02fc2a385510a7615344608887118623142d68a8b0c6a28c631b810692872a8440440bf904e18cc05f894312f228be0be88429287209c4a18809108628ae55088ca928718d431b88430be220ec493c1710f8d20ee083889b00e605140a080d901be049c3a7809501160a0c51640bf8c66232c05f88c10b7620ea05fc633119602fc41dc8091542210a05fc633119615dc44c885f0ed6082c2da88c5017e210a083c89b107502fe3138abd059a09cc547867d02f2198c2fe8aa5098e05a434d870d017e2944280839507b502fe35087230d3a1b4c34886cb0dfa06a40d08689039207c414381df054e017407e8109017e0ce421184b2820b0414083879507c21e84518879315421e5a1acc6370c6a1e840088a2e820f04145198107104a18cc31a86370d0628a431386591456250c2bb85b30b721fec418882d04d2069c2a68a890bf229440ed84fd105e171c41081bf0c3e2a5c2938333067a0d6441484e3124e1072083c10714720f82525c6350c6e2912524caf1149128e632c8a390c6a18dc5258aa115e52bee13381e095e729142d9884c957f16d42df8abe95e316b42dc8abf915e006c00880190039292647488a70b66006c0088a48948718ac4bf439f87ce137a096c4391089041e1f0810701a2033c06980cb0c4e15345628abd15e20a340ce8a4315e6015c0f041078c4e15345628ac9150a2af409686950e4e1a7455f839f059a19642bb8a43020d0e7e5708ac50cc6198456a84b30b960fb41cf4a4394861efa083ca850d3a2b842fe85f91502172c37b8107158d2afe2a68627157a2a145648ac5025a1a745708aa9157e05f457cca430ff91efe13482730ff9041651981050f7e206a57bc1a109f92a6e06c80df12751efe3ca83e1104a1efc06580d1051a1ee40a28af710622be42a385510a7620b454d882095f3032c146819d0f2a209431a8637145201cc3fd826515cd2bde0ce854d04e62b9a3dfc7bf106219d4559c17d10552a6e41785ad0c6a2a2c53bc63714511efe0bc86270cb6208c3a885f10cfa131c3df816902e2198c33085d308c5297e23186628f7f09cc2a6817910461d4416382cf05a229f437c87bf02e220942bb86370c6a28a41c9875110461a742a685f10c4e20743dc84630cbe173c2e5882f0dee0fbc20283010ad2297c3fd8589105a0c54285819d14a1297e54d807314ee0a523dfc2cf04e617f42fc8a810b9e182e168827314fa1a54365871507b6017452887bf03bd041651981050c161e5a517c7a10c6a18dc5174a3d8bfa297c1ec869c8c170f8431382cd15661eb433a87a70cc62a843c981770f1e182c065814500da01cc3d08957147a1d8a516c1af1366006a305c5b50c6e18d433a87a70f4205dc264878f08120c04305814512ae28b4146460b8f420a6c145801b00e626cc30583b695670f8416686270cb61e843cf87410be21534139867d098e2a3c3308abd15420bc42e5879305661e3c55980cb028a255c14686350c6e28b601a807314592ace166862705e20acc564866315aa13bc23184b301421c840f081df0d961efe0c381c888e72b5420184f108e5008e0ed802303bd0a6e06c80df0ec5075634286890d3a173438041059466041406580d1019e034c14d83e10f7e0a345598aa103a92ace57b86750fa222bc4098145027e255c03981b51566007257bc8a30f9620340a2895700e606d43ba8a3d8c6a28f257ac80d036e236a3dfc0cb0a9a1efc02b827515d51efe3138abd0a9a2b140658af10f7e09a4579c7bb10721efc1468755028a04fc0ce8063006a29440ed883d15e61a14364869d03920b5452e4af3833a082c420818503ce070c3ad81bd0436212c08c86350aee2a2c00c4af18a9a032c1398aec95cf03fc0f0429b81a2) (ReplayFast.packedGroup 6 0x424146819d036a06bc27e8aab0a8214043ad86190c3e0c4405a86e8821321243dd875710821d5441c883f0be2032c06c80df0eb606140d78a9304b2098413a8109158e051c04d81cb03ea066a549c1d50bfa17e40548a71029605244d483db14ff1c44344828707e20302538c183158e1af42e686f694bf17c4323867f0cf2131c32d86c49077155428346c5830e22643b6885f0ed60ad413985f1132a05a40b888c10f8e05e456e864d0c9e1a4434e85770b1a162c2bd86c50dee2024222844914fe06dc146883b01b2037c1c6818503fa06b40cd81bf0045061e15a8273132a05a40bc8add0c9a193c2c6858b0af6118456b8a3301a603fc0ef81e1008a061c34886c5035928ce5428ae1126d26f6402874d0ffe24da4d7c28d133f142c065892090f322944358777126d1446519801f0a221f6a33ec43909b9144628887f70cfa1fcc32c85b30b4618dc557467d8a221fdc3ee86590c6a18dc3418aaf059a16fc4dd87d88a231fa43c887f70a2219d43ee817d0fd914463ee87f30f221fdc3a485110196034406780d30f6a2ad40a2828d0fb2018c0ce826d056205a410b817903ca079c50245118fe61fdc3a487e507c2196c3138abd059a13bc0b8867d0cc6131c0bc8462817f172428b4095928a03c200fca33017e23243d88835012a007c29485470aa214ec2a688ed112a23d442888fb16222a8447d890313b60ccc19e88d707da18ac0be88e307ce26f420e401f817e007c42841e980a626ba084c08b00ce051451b828b07060e3c43c401f946602fc3d888c9012a20d4084801f02d21ec406980cf019622d443d87870a22240c3138a5f019607a2288c7b101a6033c06588b510f61e1c288899f14bf2c0c58488ec933f1ec40658b0d11c6267c26f83e7112a01745754a5582f21a424cfc4a3097a235c07d897e8a231ec43c488b70c5618a4288401f817e1ec40b4801e8e2f156448f4687897a137a2b6c3370a35007e51980bf1192025408487b1106a22d43c3856d003e0b34331866109461a1c12f824502fa077c471805d09be0f9c44a4687859a198c0b8817902fa118a00fca33017e23243d88835012a04243c488b7120605f4471899f11da007c11a82c902e226e43ea88170b6206dc51c828d0747137c06f83e707ca0626195850a803f23243d888ed116a21ec3c383a3003e05c43ea818904b2099440b85b1036e26cc48f850b08f71564195418980a605c4000800302f21a6c38b856903c210144a28409034a188c1f7847b03120dcc52a43a391921ec40bc88ed074609641328b09102e16c434381710fa91a1e47681b7046600cc45a887b0f0e232406c89b30f360614565850b068a0caa1d1c7b102f222d43c3869b0d2e21ec0b887d50d0e205c15889b9058e086457f8aca8433067c0f38219042e0e8c0324687916a1e1c34d86c111da1ec443d820b036e0a3406f80d90f36061456581ad0d0d267e41a856d02fa238c48181790f1222dc52f84df097a235c4a28311133e08d4164817113721f5451c881694bf0f2c1f3889500ba29c251cc4c10976026c0338a36933f22d443d87870d2a1a4434e86ff1472296444a83e709be128c25e88d707da10744bf80eb06721a2427282850c4915b63c488b70c4e18ac31489030a23235c47a85e702fa238c120c4bd123627a4336410991f60424065827303d32bb43d841098f6220d447d817102d222d43c381790212189c55e82cd02fa297a084c7b1106a23ec0b887d5116a21ec3c389030a22042447681e91526205a0f4c8b510f61e1c0f4410982fa09cc120810903ab014c0d481e0821309cc0b481091352294418381a1159a1012084c17904e605c40b48109155615b40ed410984e606840ea837107de10144cf84f90bf2289408481de83ab275c0ea424182fa05e40b48ab704820fbc0d48a7e848305e40b4869d0d2205f455b8a3904811446481817904e605a445a887b0f0e186c315840511ae15a40be88e3097a137c26e83cb087217ec2fe88950ac6017428881de812b28cc05f87b1106a025458788509627171c4c188d6961f151c476854d11f614a45878b11923e205a587cb0f1542240a587c67309ef05f447141ed83c2061c0ef4095946602fc4648835012a1ec40f688fb09de240c339816b11c513be3138ac883db1ec427784f70196034406780d30faa04fc0a281ed11da2144584c265051a06dc40b41ed8faa22d443d878703da2144581c27104be2b4a0f6c789116e22d443d87870c3a1864313890310a20994138825f102e1a6c348806700da1cac34489e903422c2427e84ff03da0c342ce44f791f62c0c45a878711c619cc428890302f2097c3138171059a297a277c7b109ee23b456784ee961b05f43d844ef91f61ec445a887b0f0e2c0c471867310a2240c0b881790c4e2a8416687d5102e198c33081b715aa118c2eb828d09de091423980df01b212cc01183f10f361c840c2868889ef23ec3d888b510f61e1c27b80cf01a62c34471867310a2240c31382cd02f2198456980ff048a077a586cb030f612c2e0e481de961306140d081930f362c1e0df8b05818e0a5227bc8fb116a21ec3c38b0311c619cc428890302e205e431382cd0cc6198456a8463048a175c27781db08e612cc31184f70e3d28e60d08a3909ed2c0e0be885095fb01cc1db4095946602fc4648835012a)) (q (ReplayFast.packedGroup 6 0x33c41685771036208c40e8751104a1d4c0048185034213a45698b1d07fa13fc0888909060e09fc4f182350bca18ec41b867b0c4e0f9c5608611031e155c0ed882f04e20ba428d866306662c7c2568367087220a258fc7010dfa24dc25883368013208c40e8751104a1a4c004870b051211141f78a29080213d431286270c7620da586c7fb104620743a88179080621a41f783f10e161a4c0c28a9b163a051409f811100ce278c11a816914652c2640d82bd0d5e1fea213c5110c9a04242888827084e20c440d82bf057a1ee43fd8a71105a1e5421388311036192c234846108e220ac339823f847e20da538c5b1161908fe411881d0ea20fa411f80cf01a60ffc538423f87d2189c3fd8823103a1d440bc88690d8e208411f870b0dee1a4c05a8b1d02d21a7416786610b8e17645844b1d953624ec58dc06d028908fe3fd88230ea215842738ad3163615bc330823f02d207bc369869c9637171c2ea8b09905e2bb62ab85cc95a7209454d8145027e01b4039893b023228a22e6c1cd0a41109e326881b057a1fec15f87b90c8e17c433f86790c962adc2308795103609cc2fc85c70bfa0f2c2638823103a1d4441287530b9a20b40db828d01b2037c0bc893b084e20bc2e485d10ccf05a449b4427836e0734293819b0a4207d42aa8a39067e136c21386670529173613985f903aa0fa42e680cf07fe1a4c22b870a8b9b0fa413981d50bf217f40bc86c707b61c3c38a81690dee173434a46c7860e26a4202814b1599042628881090d8e1e8a434c3110352272a363c797056a1e7c3a0879915ba19343278469074211843d386c70f5a19cc3d98627059a297c1788563159209c449b46c78f2e0ad432784750f1e118432683a115ba1e843cf87410f321d0c2bd82730b1a161438586f705e21e4c3d486c7058e0b2c0db869d051a027405080cb053607840f681df035a06fc0168295033625140fa87a501ee026a08ac627157a1bdc5768b08821314440848115118a226442f876b10860ad456e816902f219343278695074221a4385845f088e22fc33988cb153f189c558486990860ad4326856314be232c339817d117d0b1636e827a8323166c1be872e822b24d4426883f10721d5408a864d0c9e11d423483a108c21eec423867310a6189c096870b0d720a7406780d307f61a4c142862503220a9414f815102190a761be872f0e021bdc3858627161201ec02b8101014e07b40ef81e1058a166c10681a50d260a1c54f412d8aee160c2bf87fd161a212208ac755107220fc4268647056e0ae43fe87bb053a192435788490afe164408a88470ce6214c3138ad30196033c0698ac3027e1a4c081870b07de10042278307094612b441e812d10d12b4e201840907de0fc4188870b16121a4c02b82d9814e07b208ac75710821d5441c883f098e19ec32d8b0f0196051409f806700e6040c08a809b046a05ec16c46f187de100216ccb0f01a6033c0b582d8822b045431d8a4485b31a7456980870d0a187436e86f103420b6420d82a6961f2aa4382817b13921bdc387871f07ba133c0b584b68d5f06dc14680cb0a810a7615b87fd05721d5441c883f109a192c234846108e2211c33988530c4e2bac04ac4ef053a1c2c37b87010d5e1b1c584807b00ae040405381ed03be078416281ad000215a404a42c583aa1a2414383f10c4a13941624b098e161afc277818295d720fc06580cf01a60ffc4cc8aea853b189c5848755107220fc4268b0f00ae029c05481ed03be07840ce829d109216c44d7850707f215641a9883c853b139c0ea84fb07f21894143829d0d0a15bc36485d503912c3e2778627158e2c2616985d70cc124d615a8add0c9a193c23a8469074211845848169161e05e451983fb16222c543398b170c4e0b3433180fb1632011c3ac842312692c6649b888105ee108a58bc78b10fe24da58ac77f10e624da588c77310ce24da587c3c1114222b452f867311712c262bb82b50ac2160c2b1857f14be2c245878b1111fa20643eb8b0d836e2c32588c673115e1f4440981b7051a036406f801d135e142c31189bf075e18f400d4b0f8f96203457a88df161b0a3406f850b0a0e18242ac89b306552b7e0bc8a850c3a186c3158629053e1014165869b15be2874386805d07be0d42584c8e911b619cc4774a5f8c4e0b3433041098a22297c084884295ff01741a747078e0e11e2084c64702122654326864f0aee163423a85f115fe2122581c7cb01b2037c3ba4aff8ffa19e43dd81b715ef26bc31189bf00e618ec31e8a4495db015c13a81ed03be02a42fd85cf05892bae41c875510920fa4538ca7109f5075e55b883f10921614325846103ad2ade238858b0c952ad613a80a90bf92a4e1dd83bf099d29fe17c82f5080118662b4831483af0fa45428ae1138e098413a8ac7029605244d4810100a6075c27e8aab0a02188430c861f01821ba2538c4e712210fa62748af682130ae415b85f10c8e20fc41c875510821d5c3fe867f0cf21eec2638109036e0a3406580d901be1d6c0c285410c96118423889c704b2098413a8ac7028e053c0a589a9107a290c42284bd0872136c1e583e90bee27a404d85c7039607d412b49c78bfa17e40548a71029605244d4810107b6014c53f45418aee19244e3850a82130adc3fe8755107220fc15c864710921614325846108e2) (ReplayFast.packedGroup 6 0x11c4230846904c21e3c32681510f5a061c56e879f0f321c2c36c8219059607ac4dc828503e2052415142198f3e1e6437b871f0f4e2b743a08937013a09c417880a1058e0b340ef87b3096a06fc3d08743052a03a452187a5048203dc4a841eb859607aa0c3c5770f2e0ad43d1857f0b061ea43c981b71332141c28580df135e1564311832b00e626fa0a8c5770f2e0ad456e879f0e821e6413989950af6163417887a90e161e4c16581b70d721b6434a80a1135e07b40f88186800b001408485111086054442182b5118a05a43b5889902f22b7434d86970c9a193c1d0869d10be0b641d1858304ca24dc0b88449089607a410c828709de0a9407f84e88433086434244ef850e030415280fd09d308340f0444f81be03643a743a3908605a43b5889902f22b74043872f0742166c1bd83a2884f032c4cc43a38ed622640bc816915ba1a8438d817d02e211e216cc76b1132021c36b869107420ad442f857f0b2624dc22f8449089622fc16c83a308370a1442b43a383e20a8c15282870d120bb40ea42d98eda226c313862b0c52232c45e86871185054613982b502fa2994362407f8dee1af403f815107450a7e14383f10c49060e122823d03b501fe03f818284c30ae449241eb82920a820ebc14b0201045611e87028177139c27d409584c22c02002c5110212025408a80050c9e0ad415b82b9109a1eec3fe86af109215fc2c880bb088a0fbc2008403060e032c41e8145027e01cc0818a45089e128c1cf8847094a18ec42940bb8eaa20fc53f87010176075c02b81eb019e034c16c868883d7015c20484f903cf029c0f041d794fe20fc38586df0e021ff43aa893704f607540eb80cb019e051409f868900da040c0c28285034213a420d8193054e1d6c0df82c71609075e426883f14fe13bc4298b0f084e211a05dca7f0176033c0698689050a068427481ea817729fc201840910d2188c30f83f109f207ac34440058a22025408a85770c9211d4234846108e200142c9858303ae20fc41c87550e1605441d1805704ce07b40f0820d034a1a4c14380cf054a02ec08041518e0215a406780d30d120a140f382a502a20a7a2b4c70b029605340a4810105460a8402981e7050e1a4a1d1c70b0d7e060a0ebc17915ba05a413289b910f20b1c5678a33115a1f0c0eb829d027e0a340ce81bb03b62c1c389429d81b2037c38941d7877a0eec0d9850b0a0e0c042ac834b11050016288847108c211a423a80950c92045408481d7000a20fc41c8755109a1eec42387fd10a6189c1d181910e022bcc14e43a38aee158c2bf865f1092128c0db83a3133109f62b18a5e800b03ec08a864902f22b740b4827d1582001207dc3c114be22e2002c16915ba05e4238846108d211d41fc8a33162e032c1fd8627059a04fc08180fb000a1d6458c41d78a2211c4230846908ea025408a810903ae20fc41c8755109a1eec42387fd084e032c06780d307fe26641468849033a15fc27f85678e0213a434441d78c9204540bc8add02d2075c13ec47108c211a423a8649100a1d343ff89bd0d221a842b285670afe1adc2b480cf01a61a240868ab483af19240bc8add02d2281c238846108ea045456081d701960ffc4cc887904fa0eec1de88ad0f860d2c14681451106067411283e712921854454427d933221e413e83f98e8a1ef449b427d827e040c00282fb15b213fa002c9370e16010402280050db2077c0f88a7083af15dc51988ad0f8609f443c859b036e1cac14686b10da2036406f8713030a07c40eb427d8aee21a433e83f91396067413e467d8ece0efc1dc83c1077a101433e84f50c3a145c20e88a9113a1a1e2f382408cfb101427a83070c4a220c31583e70d0e227213ec76707722b84542828d01b2037c38981850d8e220c1f384df0cfa12ec51c827d14592b06238846108d211d4324837706f215942b3857f0ad2032c06780d313321f343bb813f0d221a240818ab5850a0a922b4ca8515be1a4435086b7030e10143128285050e1a24086856914e30bb41514a0788e2118423484750c9215dc3b988a10d422c4435b85670afe236c57a81d7935e061e31183f1140d04560c385850b1a21243fe81150d5e193a08ac1870b1a1ff42c28849036e20e441f858b0af615dc324847508d211843dd811515ee214a04ac5110212193432582b5056e0ae4234846108e220fc41c87550ffa1eec4238aeb03ae213421388530c4e0252213c7571082109c2d2867d07960f9c41e805d06a60c041838849138f06dc285467d89be27e413e8a38884f109c26f84dd07960f9c21f883d00ba26a41a880e9066610ca213c4bb09822914125c073146d075e32682b50c9611c415b87fd08c22bac234884705721eec3aa8839107e075c0db8ab5051a036406f875b030a271c1308ac709de052c0a788531352290c41e8845097a19f2084c4270212206c3ca88270a222b04592882d0496193c40d8795104e11d41d087b9164629c42c187fa8497206c3ca88250c8e20c433c858d0ff605c40db87b9051a0364485863d04952c962c2857f0b2220c43278b2382f2208c40e875108d211844158673106e2c863338b1f84be0b3c1784ac1884e042440d8795104e144432382bf057a19243dc87fb161220b42c2857f0b2220c458680cb028a019c036805f019605140368073066204fc033882701a6)))) (q (q (ReplayFast.packedGroup 6 0x13944af4b0787aa0d4a582c3050616244255ac7cd01be2ad2580c41308220eac1964af785721eea579c0c308292bae2c6864c81f3031c07c4adf8c5a0b3c569c5d90cc12b3e06f875a9583032c1808944956b1cec06c87cc95070af44a64a778822103c06e82fc94e7139429584fc82b318b4362403186fe0f0c1e2803106c9043635086b7021a0a8207cc15901f100c60188330944f11d438247c58f8a289a538c4690c9615040f542538c72190c082425184a2094c0cd4913878a0f1c21943b5876a244a532c5a51419297e2bf864c9477101451cc61f09f528be31084fc94570f4c267456789ce159a509c5cf0a311bd6232864e8d031a0437a831294131b2c3484a078aa61412500c553123d27ae2f08982937f17842904971906625c441685470fb525c64b8883510661f6c2a6853b0aa220c441788210b5a2a2c412863514ed25c64198971106215343ed49718a5220cc40d87db0a8e25c4416499d827e04ec1d9807692e30af448f87fa92a7028c05285fc92a3154c4ed49478876001249ac0d10e0924a62c1864c8e3f1a3c39184b6896b1c7c25a490b88b61c6a484c57f03422442454c0e31261215e2c285f89047033c06986848f03118449b477b88be193a3b6c64f0c9a0e8422f87008eb305fc49b47538b9e197a395c2cf05a224da38dc30108291b7e2bd864c8db325c432646d18ba6172c49b46c780b60f5c29ac535066a0d42362c52b14251b0631785cf128d1afe22d864e8d7b0af417846b98bce149a34bc69b0d2e0192358c3ed08391abe24184108d4b0f6451d468b866a145a343c5890bf119f62d6899d0a09188e1398a508c1701741a945e587c60eda102c24f033208122b4c3370dfa1c02277c5190a2e0714352833689d3103c208803b065905462c0815087470fcc1fa89108407080c0cd439f81da03ac34543618602141216cc585138109f6317841d1506197a125c59314e509060db8a00843313ec30f84008293118432741098f9e037c10c40fb81ea253a03fc0d90519008e23489d08013137c1b084dc800b144400285290a8e154429d854d0012209c3ca882d105e20c44108823103a1d4448f87fb004611a42308471105601fc41b881b057a19342c1823e80ff0f9c41286730bce0e7c30684bb0b5e16845144023923e1fec32782bd10350026002854d0a7615442a3852900121e8c46088871186231448f8a2f117e20244218a2b0ce609041cf85af0b4212ec0834009800a153429d85510a8e14a4288802300121ea43ce87ab0f5a1e5c48f879300fe03ec2f389db0666254c19e87a507da10744dc84a3058e19b203fc79700fe03ee55087b280ff19cc0f587a68013144400285470aa214ec2a68023001201fc32785290a8e154429d854d0212008c234846108e205242bb85510a52092c07d883d10a6211c1f3839f0c4e24a430640fb82f22b740b480fb04fa2a842c18b1684fb26f413e8818849715dc29d8529049605e456e816905b2090440888a90ef621bc2c1893685b320342c1812c8497154441e89eb108d09062f385210c1a183c1f5824d050104b64508b108213008c426881311d2224432788f1154223f4457878108ea1f4432685771076141454581bb03660bf406c813f023218ec00c407f8a2200142a385510a761534011864f0a2200142a3854d0aa214ec0118009021205240f582410aee14a423a846108e224d441f88390eae20f442587bb0ffa04b403f883b013a141425081bb036601dc50482fc848324d442441eb88d2193a0a4c5470aa214ec2a680230c99042649a884c8013151c2a8853b0a9a008c294820b0c9e1934234846108e215dc00481090292247c452886b03d6064413e88ee84331f3c06c873e83d714a444688e7142a0f9c2f3860c829324d4084c91f109100264748891001223c2011c2b5056e212441e884b109a1ff42d88009836e20ea002c005104e14443ca80090c9e11c4230864d103605e4411881d0ea2008c3fd82650b06164c17881e9130e1c2c0b486f5126e2b3c12181df03b601740cf86190d260fc42024023800a144441387950012193c234882b08ea1ee423884610c9a206c0bc8823103a1d44084820b03d6261c360823f106e08644188273132a0bc44168169133224dc54d8243030a008c0a4423f82f22c820f5c57b0afe20c4120882c82a3139c5394009800a0544418851110360af43fd82bf0f721e5441388250ea604240f5882b048220b411f857f0b2215dc3248b0d0196033c0698145027e01cc033800915a62c7408889e304fe07e42f2822b0c2606741f383fd121108fe002851102121e5441387b90ff60904416881b0c9611842388219047d09064cc82411535086600287b90212086431d8ad2848306bc00788270b62247c28589af0ab20cac1f6838307ca01cc41484df097e28da10cc8250432137c1f2890a8433005c4128753097a130451c80f905c6072c14a41eb9036061e0be8794801306140044151800a144440d82bd0ff60afc3dc882702a200143ca8827103609cc2fe83cb0bf2208c40e87510212144455b864b08d2118441584df09c6128c0c386f70e1e07ac3138663059e173c0bc860a83d720ac3ca8837097a10fc1a2817907b5061e41285610b9620dc26084bb049628a20a8c585161220b20a4c1ad03b500162888109000a1e8c3cb82b50c9e) (q (ReplayFast.packedGroup 6 0x273e1e283c7086a10aa11fc8af1166273c451884100121da41c38097011e0e241e183c706fe08fc15e82b5057e201c51187c5168e0a2c06c80df0fc208ac11886090272137a5a3c28d0a0706d40d78719022e140c1578a3b851e0322281c221027508fe45788a3052608fc3f342938c4e0a4c33988ba847f228c45788590eca0ee41c3838906fe193432783a1147622ec281889b08ea11843e28b47100e24a411f4b47915e228c327845b168e28ec45d83a1001221643b283b9169a2d4411f4b4d963e193c1d088590eca0f141dc838707120f1c1bf889f11022c341668a23169a229c2bf823f847e1e825a6c769012e023c0db828d0456037c3f045038a522c7c326864f0742116c45188590eca0ee41c3838906fe2d341388b4f05a21a5439385030f8a1bd449b856316a212cc32f450386fe140a5a8c5290aca158c2bf88a70ab2154c442868b11552d3e32783a110b21d941dc86630cc222042b189fe969b0e1c1c483c3078e0dfc26d843b0f42221402e817103c21f145a5c19d12452d1e1e183c70c12137a51dc009115e0f0c1e383c90ce6184c3368259058e0bc2281c0e30a06248a51ac17f0d29140e20a84110a0600f41af832c939f2d24420460780ba2212018c1af036a1c62004c8af070e15dc5a380310fce229c4208009100e069c4e7400991661f9c42088a7115e00c43038577070e28d45828b4b033a06840d480090a522d2c0ce88590eca0ee42ab88850c9a192c526889b060e11c423080bb14761c0434480cf0f410a4e1e283c70792189c314862b117622ac44f866d12260a4c2934b4b8a520e1c1c4837f130a22ac2ab85010c9a221418082bf06da192c3e2889b08b62ce60718414939f22cc45385290aee0f141e48265130a22ac0ed81bf0a4d0db61838500806322cc3f38b4b0aee22bc1c389cf146a2c1401888bb10820dfc32682b515e100c645783870fce22cc5a589cf146a2c1442088a70a8e15dc42c83c507720e241e1837f0c9a0afc3e283e90c962d34272898515be13ec0ce81a906022ce449188a311360db41ff8885006210e41b4889f00a21e840808179073d2d365a088aa939f210445385470aee201c0d38265130a22ac4e786ee969715dc4578387168f16c42d38807168e22da5a4c17d0f4109ae1358936968f21045a2c2bd0c9900261e3855b0c962ce422d800911452d061e483c50a3d2ce6505864d113629361c3838906fe0afc49187c4938b0f141e48526933b126c243801a801f23c400a800f0136044c4ce48f1968e0ea243ac7f3141e23e21d4c0150c8607ec59c8b3b166a2d0443a83930c7e21744e2852b07522d1412c81af04622d240cd8577013a06fc4968b4b11d2231447888fd109a1394167862d05a2192c23085190baa29325a5c1df0c9a192c2fc80411696173c42588c310de0b4423086d096970bac429492d8ff21fc449687f2968b07ec59c8b44938b09fc2db822e87532ce40fd885d0c7e21d45a08647166a190c59d81af046215dc1d883a90cf2271447488c511e223f43168a0b1696237a4e2cb4d11de232c48089c51696282c4724b4d94ba239c46188f3138a282c5a588dc90eb190c43a4b4b89be138c25184c50cc610e446588f706da225a5a4c229033609341414b4783f607340d7819a96871fa44608547118d2d065a1864316822cdc47f4b438c862d0c5a08b37160a23ea5a0c1fb16722d025a1c63f03f62ce45a18b45835e08a25a1c259035e190c0fd8b39167608c42bb8b3711da240c29f85f90b9e23d40e6819a968306bc11849cd939a02ca59fc5850c951a0601283490d012cf647588f90b0a23fa59dc1b1166608c24dbc1b10b7a26da599c5a916652ce6321807310e92cde2df85ab00352cd60d78922966716f400d452b8a562ccc473853711d12cce298854311e114ae3f787f30a561fc2598c5850a012cbe48088e10ce623e24e9c05b13a521a60698868948f033c523499b894a197c2f984ce8437266c10d4b2d80e608ba595c34108652ca60db8922964f0c1c51d4b2583660a32591c663048e197a590c0870e6d11ee2858507075611ea356c5a10a0d03c635086ad01e12c762d785a1020927ee4fd8180962b06bc0da879a942f152450b4b058b6e16940824a25808a2892239cae108e515a617b8568957f0be455f4af18c7e18ec31e8a228a47013402785228ddf0f141e485228dd30bd437446d9958a1bba13bc2770db12b2e5708aca944b2b5c5124463877e118a239c3bf08e52b3617a8b0494c30efc53046d187821b42352c3bb0d490e7e021839e93ff0efc4ff487d8de621f2529c3bf14a510a621c84288ad30efc2b4468185ea1a021d1c2f907452afe0218acc949b22b458a43f98f860fe2502c7491409265e15c89d88d8314ac360452f850a2932153c5a9054d0db62978996806300c41b644a18b5e128250ec047143927ae2ab89ea940f16b4503444f81c6113a51ac5ab157d169e2d38af09453201c51a4a23904a28a2506c8b31445094e32082528687013c1a14341809e0d02153c1b11419078e0818137054e078c1174b19828a04fc03681170e692c3e45d8011161d02fe1f783f10d2602fa0e8c19903a102fe37f870b066e02fa58bc53704e6076a588c31f08252c3e45d801b00321cd22b4c4a7094a15a219fc04f067d2c3607a84329613045c0a1495f8a5e) (ReplayFast.packedGroup 6 0x2d5e18f855906c92d562508a4496a71a1436481c696a30cd41a74b4d8cc22b7c2ea8a52969316c4127c27f0465074612781d0968f0bc413889fa96830bac3314b3b814227ea59bc3350f812cce021804708492a662d685590a0d29e62dd850a94cf121c09f4a5b84ca0bc2526c1b303761d6a516c1b50ee9288e15f86f512521c2c0b281750d29276615f89d89413129c52149fd877a296a4f4c043008e279c3b749cf83421a224e4c1bf04b2076a4e2c30713fa27224cecb230e06197a4b4c1cf05ba0a520aec0f501920574586494781ea25ca1b4c02f007a0da2489c0e312d118be3eb862f0f9123c654c890091a300ec28448b38022006c45948bb8c7618f400d4241808a090245bc5a90a1522ce00c8762915f004400c801b0e7522ae31e8768914f073429241158ac60452451c4870936283244fc89f0c5218ac468489f91aa18c4479489b88220d5420a4885892a201a438c39b069521b6170829483ab0fdc0dc81d490b31da4284484180320072412c0110032006c3a348078032004400d87748fcf15442a3888c8f430f74267476986520c943b2c3910eb3006400d82fc8b4f0c7c2aa8a0712ee234c2d3848305251c7619285bd0a191c662508a0c8dff19c433988fa8ddf179c2ab860c8d47006c39244178642038420b468d8aa21534448467f917e124c3e3467d8bce1482004c0091339003e004800e8c0f002447843a980120ea22e0c009166d0f260048b32878f002459d43c5801219f21e1c0091459004600480108033002400c43b9801221c21c4c00910d9006e004801a870f00244f4427f801209fa04dc00901350dfe2d8897686f7103c01d8410852710dc482423f8c6a18dc506422d918e1f4c24c88fe83ab23243ea8497090a04120dcc499090612543e240998d261bfa004c0090fcd025e19a841c811f162c329403181be01b40a1400990820e1c0ea8647071208fc14b86450062023c00485f101320a0c139809711660f0c1e383c90c9a15dc2c2858d114e201c178864f0372141c28582c708b619b433f84db128e15744e281cd0e32082401b822c847f00c4004827303aa191c2f888590eca0ee41e183c706fe2bc445d86790c9a162c2bd82f1163e193c168845b09be228c22f87588063023c00485f101320a0c139809703aa191c1c3838906fe0afc15a82bd0f8a288c578880700621e8411f837b0455025e1e283c7012e0a4c06580c301ba226c3828433113d0a4e04b85c103aa00241498b3f114d0a4e0ea8999100e0af442040978b82075404b838707120dfc22d86490526181c09f87c48c0f075415f884085270e1c1c4837f01ba036444d82930f89170642081d5001217042c688070b0a229c2bb80170be2026404783890506181c10481b70455181e0ea80090c8e17c41e183c706fe0a5c578864f0cf2116c26f8b468b8319340ea450384e60bc2237c58b08ee194a114c24303b5025e1c380970452209409380c50a0611bc453450383aa00242e0864d0b1a140a2e0c2b70a072664403446f845207544128009132a0ad4420437b91660754004854d1176191c2f883c507120dfc2bb85c10bf2173c45589c514ce06fc2aa860703bd08a614b88b30f420754004854d06fe2bc415688bb06f6045c2378923051a226c06f81330e32066c0df822903be017402b85030aee163411888068a07075445980090a9a2adc42c83b90c96282c2fc85fd08c20f6c2e58a788453002412c82690452201a237c8b303aa00242a6819d0062201c134858d03b617e40df85cf138a22aa1bdc37f070e0e243e2817110810a4e0ea84750c9508fe00485f10ed2025c047838906fe1f8403680df046626642e041d5908222dc1c3838906fe08fc31981d4847f22dc31c823e848328240e4423f904a22dc5a388b3001209cc1c3838907860f1c1bf82f105661f1424984db128e22143d0801f1696188a0eac8bb059a2d32004c0091691074e23780518582193a004c7a116a222dc1e483c3001222bc11f860d0c22096445988590eca0ee41498673108222ec0288807057a2d4c327817102f205a435e864d12520b3c2cb89370d2a118438e873903a5014600488af07860f2411f87e716a222dc30686731176210445982930f4221643b283b900a22d4c3278b1f0c9a05e41d0817115921a5434e871d0e72074c23086f70afe247c45341d3898e226c23c89cf08760dec2248447113e221432f841d066a176a028c23f10821e845a888b711660e1c1c4837f056a0afc51187c500a2226c52680e30a0501461e483c3001222bc3068841052618443f386731176096442c8765078a0ee41e38051113e2d044558adf122603a42158439110a01744d48ac902f227b40f680b990461a72028c841056a0a4c3f38259078a0f241f68241110a247c45380510a3e22aa028c3c5078614ec0ea84e50c4a074c0ed81df034201443468369017224820e9c1c30d1a02e405e8a47020219240e989848d1b21643b2868d0d45090602e855103be06fc37788ab066a0d3c18083070482229a5a9c3c3078e193c22d84da96a308fc00488af07860f24306867516912d3e0e281de847f210411f88b716920f0c00483c9115e19d43098259070e0e241bf863311762d341c3838907860f1c1bf82cd05e20acc26f84930f8906e60dc81b10e312d3631c8a22969321045a3cb491145))) (q (q (ReplayFast.packedGroup 6 0x1a7434f818b031e07725d0cb7d173f2c24039838882131f3c08488109733053c4fd4a5582d22952585c1ed16152b2e3ea80d915950076303801c972f17d41784b878cc205a40bc8b6d08c2192a55ac7cd101e181c55a828d036a2e1c39d4b9585ea0bec27d4a81808203fc54089b49723045c5be813e971b09cc552872a933701740ef401d93360a340da8b8700392c5e29b8273162e07840e289b580ae01744da43a9808201140ef41098752042414681b50e7e2e1e5be8b7f961201cc321838896fb12042488388968f2c7c0a78b46949f14ac47484e5049503ce0798111019128e6527848f08fe18d450644079472101a1e7c3cf13fd1a1e136868694f306d40d7875e94e70a7c488496d857a2baa370c2f705f6145a352c3ed012d12760d3858914e5121e3ec81b5035e1cb2096c029025a1fb2181c1790d3904b6096802906061af44dc8b8711c50c0e32d802911c21e9c1fb880d090e238c1818171033a1f2c31c828d16060024002448780521e9c09683f7172e2d6c330848710560ad43278169163e05e45cc864c890f181c58186070c8e0a340da8775022e12720c3c1b30a0d04b601482cd10561e9c0c386390259061e01482cd10561e9c0c38171033a1f2c3038b030519061e01488e10052196c1fb830311c60b3441587a716b61f2c0c3812d0c0e2c0c4cc412d91c60b44167896d101a193c0bc892908e204b20c3c65b00520fdc18188e30f4e0b4416788670ee6228450a88db030e05e44e5830d090e118449b84e70afe13f2243c2eb0c9d061e32d802907ee0c0c47187a711b6285443488670ee62284067818708e211845bf41878cb600a41fb830311c61e9c50a88db07fa033c16687731142193c325840105d213d40ed81e10c4a015c0c786e114f900a60be87910052061c5a08794830f1a940ce80290f62061c14681770f1e0a6c0658aa31372198c330879309920614554879f0f321d040ce817f0812100c180802d07e229e434286890f521a741868b94801304e424380090b8207f41184acb95961f520c3c2cd16fa061a5c5c11b155d2df6014817d168318e43d84037806e0caa014c17d0051201e34b828c805311a432386a50f321e7c40387930c9e192c5ad80230f1e1e543038b41053626643d484f90afe16440148408969b20545a687d28d4b196c1fb86a4821b1d245028285021903c602180f096c703d42174b4d8c0e2902565c0df0f352a9e303829a900f2e343d846a586061a940be8806953301742a881e094d715fc3254a678b22192a403c7b105d607aa352c30302fa1e7c3cc87410f621ebc3c8846913b2008c0f58a0b0f1e1e5415e8793168219840bf816d0c0e2e7c2b1829b13321ea42a38b8b0b22060c38a4303860605c435286390fda1f2c323801f090e126c31a8806938b07840c180ff08c5266e06c80df00391a5e3da87d90c0e036406f872c8043008434b434d869a0d4c29c833a8f4318e441846a582fa0c0a32bc5491389110e1328a1686d3195c00f43038f22243c1b480cb0f4e1ebc35287ad0e821e64181846b0f1e0a6c22187a914b21e744cd87ab12ca155c3d2833d114d110e3d385ad036618dc48a8a9912ca110c1a08a6b0f490c0e0658aa90f5a1d043cc817f0812100c30f866106061ea42a3899b061a13f40c1830f8ac61c0a181c0cb0cc61024180816d0e821e643cf84f3140e1eac5a68adf06060c3c5658177030a0a6c3c743698d4a1eb448787a70f5e1d043cc828d0f421ea42a3836908b611ac3c78aa70f3a266c3d589650aae1e9419e8a67155700d40a24aa796c6198a1b4c7af0f421ea42a387a7051a1d043cc89c50f3a266c3d589650aae1e944f5833d06d2299e453815d0ec50da60da83690f260f8c0bb8aa111661e3c533879493372df433147a1851a06dc3c98aa10f411a963d387410f32243c352846708ba05fc5c8490f859a1e8631c87948d4b1ebc3a0879902fe1e84554840917220e7435287908f431ebc0bf816d0e821e6406587a10f5214fc1fe8aab08020c3433184a514a61b4448747a18f5e05fc0b687410f321e442a682730d4a0a34553899b036e1b442c787928d4b05b42a6827303b62a9c17885fd048a172c5a086a48e2b1a5452987150f412e7e2c586d0973b090c28c4b9b8936121c5224b918cc22e44331426b925209aa5ccc3a10ac604b6230812c972f2d6c3e54b958bae1c02487c263154d09e6487827897270c342044b9189561b425b4c39b16d12d062528b4096e3190c3208b70971f151422b4b8d857a07aa49fc52d127d2e2e2a289c4877f0f041df8664893b04ec09f80730c8612725c4caa1170f18e44154a2d945a0a325c2c9491095170e1d685c29707205c15a87fa9703168c0834b7f87fe159c27f4959835e25625bec949061a05fc5a64b7b856a0af44198815051a181c0da875e96cf06a45b34b79836606ec3af4b77836a0a325bac1b303761cfa442c483110925562aa89548577099415d82f0946b05b451a4b738c6a18dc5b8c76908292dbe01b832c8133026419c4b6d956e1b4235ec2650d792dae18689f516d30e842804a678236299a06ac0a913f500a6200870100520fc435380d496cf0c4427f4b65901e0c1c4014b6389922712526ca4d05192d86580803d08252d7e1ad834096bb0b7404d4b5b857e24920a9c15308412d6627285310495) (ReplayFast.packedGroup 6 0x197619a84e50a92257c28b81c30cba175420e83f307ea2b341a74bb38d361c341ef4bb191fe2ebe5ad8a8314f31f4c5a688150c82190c506828d092201cc5848a78975b1a7c3124bab8b5e14125d2c6430ed12e862b18b9989d6145a5cbc607089e2662070c0e102892e5658a881697230dec53b4b8d8b221caa5c3c44707e6107257ec3e50b6e2bf25b7c607089d2db616f8b5c968f00f417e4b3d8c82190c59dc769081d2c76320864311652c6606d80e10ec52c5e1dc89e095270af44cc87929437039406e8762940b1ef44ff87c8808f011c022851a8d9f1b3c39c492f972229e2333c59109f502965498a1b04d6189c09680a5125e191c1fb8bab0f690efe0b48145027e281401a8117030a1cb2135c7f5014b09ac0528627077e109e0be88e0877f24bc32383f70c722c5c0528627153a09aa052c26b04e624bc32383f7025a131c58c8b1d02e205a40bc83bf05e22a0450d800508b6124c53f8a190cce1f3421380a4963b286c096892f0c8e0fdc5498b170fa52c66096892f0c8e0fdc1668a1b15261ee458bc493003d2a4e0b8826a943718e449748d1851a234450d492f8be2007431387f50be2007431388ff04e624bc41982cd056a0bc2497c5f1003a189c13588ff02e21f4c32d88f112da20545a6894714f20a32135c26b0c4e1eba203c30d0b0e101a135c12d0be200741fb826b125e1e3c24989c58c8e14424dac2f1014e2e62497c26b0f2a0acc2f889c50acf140c3c8426b8be224ba086c7e5021902fe1f680be84bb0974135436d8776159a020c54506d900860208020814b189c052471595261c5205fc61b017d09ae15e826a8acf01044da40d58776035204fc6751749008604f802085f70bec2b34b138c0e2c6251cc67514711a9631886a493fb011c4fe495f8c62257a1bfc55306fd22162458884960b16d45824abb8b5a2c7255ac3af16dd2a9600c82fc95030104022874904e615340ef4a638bf217ec1cc83da938b0b343ca892f8c720072496c04b01ee026a13cc661025a131c13c82f1047a220213cc64f08c211c4331866105e212c411e826b014e09e2187c16915aa28ca05cc661172e1932052c6610cc6174c231401d817200743fb88fb014a0c3c55d87f70f0e22d447f830f04e605e40b48171025a131c52a86cb0a9a2c2c07f880788c6198a333c54d04e605e40b48171025a131c33086630ba6118c4e283030342208a187c2cd106a0b4416788ff0a9a09cc47a88b50f0e04b4263817102f229f43658619102e0c3c4768b0b00ba2a0407e889513fa17ec2aa89e716250c3e2c4830e8c331f543038acb04a612444e1430f87d217f40e48a8103bd02963d8801d817204b405287f310e61eb45ad87d1156a05e43278b1f0c9a11c4230801d061e198200ec873115a1dfc166872b1062160c00e88128a572d1c33140a58a5602943a487df16b625b455b87d90c3206dc403828d0fb6032c166866315aa2eb230cc96d16b604b43f78995056a2e843ed40a58a5602e432d8679025a09cc05286190a9a2b1433386610cc60bc4251892d0c9229fc1d485d302f205a4139830316da2b5407f81ed1045199e17582d1059e2adc4b6864f0dbe05e42308a33084e26f230cc17104e6186435e82f1056a215a30cc171059a25b442b40a58cb619e40968667158a029455b82730a9a2b1409686610cc60bc40b481790b96174c251892d0b0a19242f9877710d621e452a89ff07de2b5437c8a1d080203fc1a88618814b2adc4b68171059a24bc2a682730149199e43b878311d62cf45c381710fa60b344ca8833057a2d3432188150c82192c506845b00e62c245bd452b8f2209cc2958b5b12da298c17882b50ccd298e4b68b5b059a199a362c041167514ae05c87af0a560ad455b896d16b609cc5078ac50cb619e409686c50cc6128c4968585125d24b632585fd08b6298a362c2730f52029655282cf04e616143258b9507d217f4230870b0d9e07240ef8041014a2e32295c64d0b0a1ea205cc12d098e14ac362892d0fee1e1c43d88b511f6173c29b82730bf217ec1cc8a5d155a2b7c16889b503da05e40b880b908c524b6279812d125a1fcc3bf88ad10e62d6c3e88ab50c9a2c5c2c185631026198400e82cd10612ad615e82b5156a204a58bc64d02f2193c1d084610e561af40c8492d925a2d6c52e896d059a1f643ed8a4f836e201a496c5cf0a6e09cc1d48ac514ba0b3c16886e1156e17e42bd82eb0f0305e43c0864e90af20544198b4d13311b163d8852b0f5a25b45478b5b0ccf1e4c3ca878f154e2662295c8570cce143c295812d098e1fdc3c3887b116a23b447d82730b9e21a436285fb0bf2070c1cc8a5d155a0b4458b84f913ae0fbc22384008ccf143c096892d0fe61dfc456887311d2293c4098b5b0fa22b7c33382b5156b00744184a6788e2299a333c64d0c9e05e452f859108c2199a496c50f0a562ec415f82b512da04b4496892f956a20b2496c50f0cb616144978baf125924be2c2892e976326543f7864d0a06193c2bd858b059e0b44230817910f1215e3d887ad0a1e14ac2e7879104e6215c3d44baf85d229725d6c66102d205e4368430382d20c0a5d5c4930a211a8e00c80110d452e9e50c8ba7175318d431b87c4974f123c2df8658974b16d45d1c659091e0d625d0c6430f6a1f6440386971742121a34fc179163e)) (q (ReplayFast.packedGroup 6 0x24dc2a084710c9506b60118627034a007438b80230c4e09e44cc80cb150a082c09681a5003a2804084853b09e60a743e181ad0f810a76011862704f226640658a85041604b40d2801d1402042429d81b709e6181c03f80df053a1c940d6c05d15be0bac17783030cc22a640ef81ed0d8614540d68309069d09e60d28279063b2e0c14dc2bd12dd09e60118627034a00741fb85b1140206dc14680cb02f209e43dc80df08f6001213cc0230c4e2a1409684c7059a0ad433188f502d22b7c23141a58046189c09680a5034a1fcc0118627025a0694052827905661e8213cc0230c4e04b40d280a507ee1f4424986390c8e007a0d2c5ad0cea18e432c849302e22e9a04fc7f7056a1f6a01bc3af006d00a60528103063a1eb401480770b5a19d45d140778f622a4c15f82bd056a1e3c3c98aa70f2900a605287ad063a00a403b879105e2099404f879280ef243c014c79f0f321d0418e84c70f6200a413c80290f1e02943d68103063a0b343ca81a50f2601dc3c841a58e86181c58e849115fa01cc193846b070101de132820b059e0b44014878f0f6202943d6879f0f321d040118103063a131c326864f0d8a27ec2bb845b08c202744b981a50a52154429d81870f3a1eac14d8915151605140dd8076834b1e643a081e103da06740d28693051a0fc44cf410382061e8a05cc0230c4e02e211fc4610de1040e081831d014a1eb431c809f0f2a1e4c5508790820700a43d8879f0f321d04081831d098e08fc3ca82b504f3008c31380a50a5609e211fc0290f62040c18e84c7087a0af411f461b8026002c3b1423f8f1e0a5c58e8491047d10f6014879f0e82008c313852b0f21040e487831d02061e8c16687950f622d6c3c7849116390c760118627025a1e8a081c7a902060b3401186270f461e543d8801d087a0af415f831d0f2510f621e87a288d7045c0a0443d8046189c00e82cd0f2a10f43c98029063b1e3c58e860700e62bf414d8b09063a1d8a21ec94d0f61040e08187a886f72b1437b8adb1339040e08187b1057e0af4166823f8f2a1e4c3c78607163a0a6c4e141038f46040c20c80230c4e27a416787990f3e1ec43ce864f14be151453384610e561bdc3c8827100b61b2432e8b0a8207008c3a087990f3e1ec43ce83070c9a05242c8857f0dee1cac3c886fb00b602a41a6402996b61ec2011ca870fa608fc4708023020600a431c883314ea235421b8912847f00a401181030876122c4c4823e82070dec46380a511f2008c014865b087a1f4c51c812d0c5a23c4479855701f60cf44f588a711462904081443d918e1ebc068843d11c204b4235861b080510f601188c7014a26ba1bdc8c7014a23e401180290f5e196c51c812d087a186c31688f30aae0cf44f588a70d0e0dec3e94687947229a4470437b914629040ae8103851a2aac3af40238046040a136c50311f1008e011802908762a1c45487d2804723fc01188c70052029447c855904da247c40a426d8fea1af405288f900520b3441986430c821c62011c8c711fe23ac13688e1025a0dec011883286f7196c4788a8303d62764497426d918e09b44754337866e2582136c8ff0fea09b45ad86bd14f220cc15a87af11621e0c43b8179163e05a41b5c6950c9e11842388a5f0e1509b61668baf106502c61bd840f06321d92017c31f06d60d94058805f005e252a135c5cf0d0d08b613687f2805300a4081c4270f5d00a63d78103147223e405288c7005210d44548a9c80531c8432d88f10206191c13588e1005205dc46387d3045a038c5b9426b82061c8451c88f904d6231c2458b3b102a16ec0db828d0a16102c42b4b3b820628e447c8b49106626ee16689ba8e431c8447084410206196c4788b3b07ee191c0bb87d3045a2d3607184108e43196c4788b3b0e421eba5a4c63902052cee08188c7014a04b44d7ca3911f1215e31a863716750456326864f0742111c08a460988be25ca081c60910ae20cc3fa8103154220545438b290fa52346326864f12521e161d087068c13215c41987af0fea040c46380a502e205f447c87d311c2234455088150b621e140db828d1482037c0c3847b0a160cac1d783a513662d2430484bf09bd234646380a511f2040c46a88d1102a16c41f681b7135d2486490850a91a3215c4198aa10fe9215e3fa88d10f5e0a5c0818b4d02e2215a5a6c6bd11fd25ce2cb85830e15234646887af084e040c4b98a870fa525ce24680e31246190c5bc897315e619043b44a8782e21eba468c10311fe231c05288f911a22384014862d03d623cc15e8a011029234644987af058e0a5c3fa805d020605c43e9885704ca190c5a680cb01b22de44688529150e04025a6c28d16f2045c09f864109222832081c7af0206109a497c7d3169a251c5bd41038fea1ebc08188c70e4305c43e9848d0c3b038c2ebcbb50289040e4978833059a23ac47f87af112601742a482b5098e22c43c1887702e20c1c3e9814917622ee420c816902f2175c30e861b0542193c081845b027e032c20245d78cc6198425987210e461bf4350833b0bae2edc3474bb98f5e224c47f82b50a920c1c1fb805d059a196c478843f0cc6193c251845b09b60f2c1a94bb18292193456f85910afe1bdc181492f91fe23ac5d888c711d61ebc541892e976f0c141a74bb5956a1052497c81502e21f4c5a6892f1245) (ReplayFast.packedGroup 6 0x582035c2bd00c100d60118627025a00d4035807102262b2a038c1430922094a035c03500d61fdc01a80230c4e22d40658031102e027c4768547034e05e40a889cb061a094c0348071058e19843318183061d01c60188817013e23b40d380230c4e151c13281db037e05440658acb025a131c1578201052a24b446b82eb0cc60fb4239406b8046189c0968253092204fa01ac0230c4e00c415e801d006a1f62024c80f16ca200c20485450c922c9a01ac2bd0046189c096804901be01ac06f80350519012615e80230c4e04b402480cb01b21ca4061807102271904321801b09220502061c023013e0af440785470e9a189c0ce8195032e272c1578b65058e19840d685c713be2042038c049057a03643948641002a01c412880c300d20c22061c2df013501c602482bd01b21ca4320801501961d3401186270c860abc00d8205040201a404d829501d224b40af880b05d6279c33081ad0666171c14888108093008c313809f057a04b4024806b8286120424880618c8228a2024c28d037a00540cb8641055e190c00d806910ba2d72018c0230c4e007401880490b4a16dc084404980621ed4011862700621f5404f87cd14ce1d143de87c3003a04b41fb854710d201c40308049002602d4063811d0242058413f8301060e1f041f3806b046608bc0ce81f703fe026c3e2809d076e116c325857f05d6198c33084a30b8e060c1d38611140a13542ab80b316be10b2035c01304fe1f541c4806b013607dc115819d05ba08d401185470e8a189c14a8969037e1f3c0ed898505d209c42bf8663140a128c21c8b6280c301c4011809f0f9a189c53387450f7a04b426380a5001606d40308231046607fc13f8147023e1f141f28b77019600ec1db845b0c961c1420182eb0afe0fbc09940718046189c04f87cd0a8e21a453387450f7a1f0c09683f702260f940388049016a030c0b08301076e116c325857f09f20bac33186610946171c0c181a515ce09641388613140a13545b14161847e0bec27f890909f5030e1fb87c3013e1f343de8745022601c402480b50026008c313812d07ca151c4348a670442032c06182eb0cc619840d684a30b8e095c3e783070f82155c308827f05be0582110ca3b04420aba038c0230c4e04b41f28a67098e029400581b500e208cc13f8147051a032c01d8179076e116c3258705080615fc1f7872b026706b41bd41138c82042632187c480c306d4019828c8093039c4ab873c8063008c313801d025a01242d285b700c204245c585770c96116c01840618c0e2b2c082848102360182084c5b70b4a15dc303809f0046189c325845b0212046c08b8011115e1bcc17f854705d619842e38113028a032c0d68b270e7e1c942ab851e8227089c099828c821315dc325845b02120504033864307222db2084c2af04460502024c20b0046189c00e812d009212042488b7d02260424243824f026e0ab4118424f8552008c313812d16fa181c39641138c0e041458a879b03fe01b411841098046189c22d8a4714fe04b45be8607013e192c5628109026e044c12786f30e76151c4348a670afe0aac331866104ae13e40c181a505de2b9a155c0230c4e04b45be849109020ba4320839104fe08bc11987e1033a0fac4e6410982120aa606f806d027504260118627158a116c3258a4714fe04b45be84910c0e027c1fb83310de60bfc39d854710d2299c2bf82eb0cc619842e3825709f20c1c0c18725034a0f9c0658ae704b2184c26a813b15220d9a024c6070046189c00e8109009200c40898117049e1cb2018c60700621cb413cc0d916fd04263038acb00c2044c08b824f0f3501860a1807304a50126175809f0046189c09686630cc2128c2e38049150a06b40308643021203645cf41098062181c1fb873b0e7e190408480310c0e0504154827910ba09fa154c0670c0e0bfc3f082918552149c148816084f30bfc115819d0a3e29642ab872480c3008c31386610b8e181c09683f70236044c08b824f0e761cfc2a38a670c820184084c3910a462bf42ab832e80c3044c12781170236008c31386610b8e198c251827f021204cc11787e107d602cc30884db06c60182024c64300910886110828c8093032c09f86070226045c12786f30046189c04f81170c0e044c127873b14ce151c17982ff01a6033c06586610cc62b1409681090092095c180830707fe1c9432583e706ce15fc27c843903061d1c4ff805704e2078212bc23f08ae0bec38089cf09fd042630381170226093c17982ff04fe0e041c681130046189c33085c70cc6128c10582ad05560a34117819d00ce060c04d8257037e073c14881db021210cc13885d513fe2092127c00b00da06d412741ad8046189c330866315be17540d2c0230c4e2b1409684c702f205a4350830f0e4611c43828ae8813f06940d6809f057e1fda04fc09f0fee0af452782bd0fb106b60b880230c4e069400e812d098e09e40d682bd04ca1e1c14e88950aa201741758a9903be06740b48179051a032c3308663048a118a14ec4a104a506b60118627034a007414e81ad04f2190c32084a114510a760d681a504f2008c313801d10060bac14e85af0b420c263218a28853b008c14e819d05de2a6214ec1ad034a205c01186270cc6198440287ff0e9a09e400e812d051a2454065810902f205a456a8adf0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc26086690c2609fc1268815013625cc04e86948167003c41982b505920b2c16380b3011f023c32640b3897a131c000863b0c7a283447c8b2f0cda179c2f580fd125a02cc086c491123503f625e89f7165503e60008837056a193c22d83f7000a1fe2078c2b507ee193c22d8469000a1fb2063c0050fe5030e49480c2818b052436f8027018705e449b40b384c21f4a04fc1eb11c1023e458878310ee162c2bd878080d312440348a36801f003c000863f1171019631586b0801f000400782bf057a18fc320864310321f5c587860700e6012439a80d9022e04ea024c0df16ed003e000817102fa019402482ed02f205a414b80010c7e1904321878b161e0b6c121800f0c9a16342c988fd11de128444b80718aa2266a037c0df03760a32035c8630ede24da032c63f0c82190c47288190fae2c3c303849100e62c4c0a080c501be1cd2024c001009100d6238803480c701743e040498c7e240201ac5970ca500c62c88652804f11c4047400f8c7e1fe2000c049001e008c313802702d205c417880a7000200c4562812d098e1e1c41a887b0cc2198c11e803514aa0c0c06780d30d121acc142844d0541012600780230c4e009c0b4817105e2029c0008ac507ee193c326866108b61184238823d0ac6001451980cf01a604343ed40278062000416688350046003c327845b00430fdc001c0050fb5000600780230c4e00040b882f1006204b400187f704ca01aa001c00f0046189c000816902e20bc40538259158a193c326866108b611842388577047a158c51983f90196033c06983ff028a04fc08b8003137a09941df828c800725644cc806d10f21cb417986f30a8e0582000c0230c4e2b1400182ed02f20b3c1688171001e000432789291506116c230847107f221e451980cb019e034c07f828d028a04fc0ce81bb03660efc031811703b2085c0c6887c8003000c1768179059e0b4414b81710046189c018801d001e04b426380a50f0e21ec3fb8a5506061bf400080ff1046067c0f68a990a8e225414e88ec8003021c39b86d30dd61a6431384630cbe00041b984f10bb6187c1f883ed0a7603c40f489a9066e1a12000c04900ca008400080270202251407840498092158c2cc8547034e085c0ed818d12c5012610f821d033e15ac0f940038046189c56280230c4e04b4018829702e201ac007864f08e2118422d864d05da029400180cb019e034c07f83fb00de0124022874d03be26642a3877680930bb41678a5506061bac024406f8f6a1f643218641028a01cc55740498046189c024859b06f215943448625031e062c0ec40038046189c0968031052e05c4035800f0c9e11c4230864d02f20b3c16884c7150a28cc350808714be15942b187230cbe2ba41f689450c4a000c3ec869713321fba001c2cf150a295437c800313520404012831480070b3c52a86f905a2008c07e80eb0d3e0a242a88003062901ae30c881680bf0bec27f404985a2008c313854705f62eb201ac627100d00c60118627025a0fdc31c864702e21444249848f1751003e0b880230c4e04b4052800f00621f443dc82b50faa19d45d340318046189c09680310926191c00783f70a2100c6007809f0046189c09680a507ee007418e803110f61e1c4768789106a0b3401a8049033a2c5408c81110fee2c1413f854710d2001408c80b5041612440f180190c420a14517856109fe1a4c18687310b390126007803100460fdc3fb8005006a04d414640358046189c0078031063a007409683f70fee00d400281af09021244582801b03fa08c409c828c806b008c313809f006223b43fb854710d2003c41a82cd0cc60c740968acb051a2c5405a819d0fee151c41a8787116a189c1fb851108b6120424880190ac2032407a88d707da2dac4fa84ad060e1ba2018c2b5001e0c7401183f70fb600c40d78035000900c60118627001e0ad43ed8031063a0074024819d036a24ec00980b5018e044413f80230c4e04b400e82b5001e027c4168ac5103a1d44533897110d20584183882107ce00c418e83f7000a207c09b85610b4a08bc17581f90aea198c33089e309ae184c2518183013a02cc26a89ff06b610b44144049801e0ad454d828c806b008c313800f056a25c404f882d10d200c4533881d0ea22b1418e801d025a116c40f8137148e192c2b085a502c208cc27c82eb04b2198c3308ae703060692018c023001e0ad44b8809f105a189c562831d003a04b401881af07ee1f6c002886914ce20743a8845b103e291c32581fd14ca058427c89c9033500c600782b515360c745bb893b051a008c313812d003a0ad404f882d158a20743a88a670fb625c443480b502c20c1c41083e706020c741fb80050276089c033822500be0bac33186610946171c26b86130aae13541b38b630685003e31c8031001e1f5415e87b6801f00c40118627003a027c01a800f0f0e23b440b87f70046189c09684c70a8e09940d381e100ae0bac57381690cc619840c18462801f045c15e800f0196037c39480230c4e027c15e80490e9a0bac33081ad0b8e2bb4408400f857a008c313811b025a003c3208a2909220512007c2bd022e046c0118627025a04dc03583e5075e01a40378729001e0b7415e87290046189c04f880f14ce1ffc3a68ac5025a0a34243819500be151c434829501f210a45b28049019e) (q (ReplayFast.packedGroup 6 0x85e21b828b0825017e2a488690cae2964067805e840b034c51041ff8a7a266a0fccb350092062c3ad41f78c822e920f2c58d03c70b0432941d98df21c420e8c2cd056a04520dec6070f25045601186270cc61984178864d0bea04520d6c0290f4506960a686c4833f193432783a1174206420cbc5c91731065629f8b30831f232c00087b2831b196431b85c0818709a4061418b81b62c5a0a1c2bf02ea1bd45c6864c823f21243fe81a70fb9044e089811f01c6105431d88aa8227044c0a1843b1151050e08f861c8227044c08f80e3082a104421b8ab502850626132822c8287047c07181448227047c07184150822110418c88bb022504ee18e88510ffa0adc40d411f892e121431f863b1176006408f41378f2626e43c8411f8932116c08f879b0eb6274449d411f892e121408f4133932606cc0dd82fe8227038c491811308822d82089c133090a125c089811f8c760042089c923037a04cc24b848508b618cc089875b023e2c5209ac09101e60bf2099c92301c6105401e83190c7a18ec1c88aa482432e14424411f93a22bc2089c63b003104161e08b210bb901ae17b82f9084501a62d485068043161446040038ed22eaa000c0010042000c0348837056a0482034c0210006000403487d7057e259a034c00112ce00040108003057a2064034817d11c901a6303806900921cd2010c00107c2000c1fb863f0c7a18ec0108835020a0acc0354021800618fc01083f7056a043457887db02fa0014248882a821b0afc15a87b880bf119c22e83ff00bd03c6009800b002a1e2415e8728804300041f08020806b116c325402191fe000c15a863f1065000e0108001000603c44814003800200843fc8003006a23ba001c001004221fc45c878b00060bc40bc816904be0daa01ac10d0042000400187f90a0623f42ac8035123e2062086c0210002000c3fc850311fa05c43eb887f11721e2c1fb82f102f21af40b4825904be20641b5804911de16c40db89b3031100d6000802110fe22e43c5800302d200d2073c33913cd03160688a26804305c401040b388ce2e4a057c1e50491008600083e1004102764d585190ad6064a046c35f0c2d01d60d0868480d32df413c403380ba285a010c0210faa23fc27b87f70066235c00187f70f120fdc28188fb0dfe0bc412c8265102e027417282e1070e01a400283eb090227e40824033800613dc281811f11f50086089817d004200cc09d87ec806704ec001816905e21ed403a8673006501d63f98263018900ce019866b031500ce20c863d0c7e18ec0998aae804305f400180210fda140c46f87cb0ee62284433800305e205e435e816904b2097c406836b11b62bd42d88999136622ec581402180060fdc05987c90f7a1d143e184bd05e205a40bc8259004204d43db87d10ce61ed412f836b0f9a16c450081b7133204dc11582330066074403a80af01ce02344fc801701ea21b410440b3816619cc086413b87ee04b631f8146816702cc0864069870601a2086c3f70c7e051c3a487df0fca04ec3f940b387ee02cc0a1812d0ee20e1c086891b090218ec412412d825a012c0278432825b04b41c3418b8e960e1c48d863b13dd050e17084bd028e1faa059c3f70c7a050c33680b30bc618fc55781478d7e00120a1c63d097a18fc31d81331049044e3e987f50006109c0a1867302261fd20a1c00304d9044e31e863b141a02cc1f2866902260bc209dc00305e205a409a411f8c7a047c544413787ca185c26f84e1076610e44864135804e052413b403585e2008601a814904b9000e0008021000604861f0890281fb112c15240f98936270a04ec63b0c7a041431f88fb0c5610641fb86ff0166128c260809d01d225fa04fc7f70a8e23b204ec789052a1fdc0df89b1013a027c250881711da09940d3854703b5008601080f180020f82063c3ef0805030e2a181a703b5023e0cf81c30a5d00860108003052e18f431d810507ee05c4035c17d0a221f5424888e28043000c319863f1069003e44e806a80070004007800301f22402001c00f011e000c06380c30006023c0078021018f0ad416482cb07ee193c22d8005018b2a043f287df0189008631d800f16b6207c0078021011d000e001808f001e03c400180c3801e2aca001c08f001e0fdc0018831018603f424880c681fb18ec31e801111762102061c2610fa1000e1638a03011e18ec31e800f00060ad416482cb0186004445d801905fa1bcc38982f302f20524326869506d615dc4b988af138e28a2061c003056a03f43398a0307ee0e4c1f2813302f209840a4864f0c9a0fe43de87450f86030c22d857714be1edc3e68121094210fc26c41218ce6130433481208267000c15a8673140618ec1fb84910166128c2608133052a03a452180050fd504ce24889b1013a027c25080050fb225343f740fd8ce612f433685eb0bce03f4496812d87d6193c22d84de800718ec1fb8b5b103e000a090c27f0c25047e33984bd01670f9424884de813f16dc13f8b2c813b12441f2843f09c5023e047800f10660ad404f408f858e003c41982c9059602cc04e82b5011d02762638001140620cc31d863d141a235447c8b2f07ca09843e9849109be128c04e829501d20fb44bf841f113e0ccc35c411384b2099430985b71029027641982b5029219342bb863d0c7628341f288b10f06) (ReplayFast.packedGroup 6 0x1fb44718b8911c90dee21b82788163221405843798666241a116c0eb0201083e0ee820f03bd002e005822c86d7002c5a3436980162e421b3c00b10010d8e0058a7685fb002c17e435d80160e2a1adc00b07010d0e005838684ff002c13f409b8016026a010c0211189010e02186a8868310dc215433d8eb60ce60278762837310dc017404f80160ce4000874f071a013c40081710371013e000804e86731e6c00580010e9e0ce415f873d01c62004246817d0ee90ce600580010e9e193c22d8801009f113c027433184d217e2099c6270045026609980988243143c09042278a1e089a197c67d01310c9e4c680988643255404c431d8b4e026218cc6ef01310c564ed8098861f229c04c430986fe0262179ca0101310bbe4c1809885cf27ac04c42e1937e026216fc91501310b7650380988587254404c427d84fa026207dc0fb01310abe5458098855720ec04c42a995da0262152c5cd01310a8654b8098853b143c4f642918c2a0262144c993013109e64a78098839f073c04c41cd839a026213bc33d013109b62f4809884c717b404c425d8bc2026212bc50f0ab5093e2aa80988493155c04c423f8a4e026211dc521013108de2928098846b147c04c42298bce0262078c50f0685028e28783408127154c04c40918a1e1572044c461018d013637682c28097076c05181dc807f06dc45b402d8a7e17ea00ac985005a13ea009c65b05ce0a52005c757007e0a5c04980910112013400a800b0096004c30d8001127a0a541738113009f05c439e403f81260244044804f009a0054005804b0026278c436878d052a0b1c3ad80230c4e00fc21984a30cc500a60008028807f00fc31c8788807f012c026886d0f1a0054009800b052a1d6c01187710c4e0b1c027861b0cc2171c114873d007e149c3be403f80960134436878d052a0b1c00a801300161d6c01186270cc2175456f8663095a2594000875d0ece04a401f864f0f0a193201fc0890126024400a80130016012c026875b000224f4323886d0f1a008c3ae803f01e2248c5948179033a1de44ff8591130908a600a81710c35082600d8208843b1b3c2ef40a181420d4210bc3d904ea17f208dc11b027d08562ac89768427163450f420584d207a20fcc5db0e7212ac0bd869483830adc57541a98572193a0c9c64706d105ae07489a88133212c0c9884b02d6044c04c416b91ee05ac3d581a9038223d442580011186037443781d1105e266440882bd04a2193a0e0c84b0f560004461816b01ba06a43f888f303f2237424589990822204421d8265111e2b6454c41a982d6212c3d58001118603740fc88dd0002230c0d4843b02e21f3c24685d6835324c404cc0990f9d05ae4258193109605ac3d581a9042505ae3d5884b11ee081447a816b102207043f8420590960814109c1710f9d08160b5892310222dd415e894d11cd07e6425817d0f5507065508639105d05ae0b5828c8353038c0c9c8c300021eaa0b5c1b5035e1cfa070c06d01c105761e4850a8297193c304864c81ff0bc40ed81e1029a090c362409982e21eaa046c421083a03ac04c4081810221440468a0b10850206428808d108611a42bb80810ffa164c2c68849109a03fc41e8559030e07ac09d806f0eb603644a3884506c227d207fc85101021ff4046884308d21e5c079c64f0426085454c408190a2023442184690eaa20fc41c80810aa203fc424879710d2291c07940ff811a210c42881b700fe11a43cb828d00ba081406580df0202268c3ad814b030a2afa040c08d10862144040858502ba2122040c83d03f2214442680ff0afe05ac2c8808082d7151c046884303520c443cb80d381a6272a07fc21d10910206426883d03f2196c1058577011a210c42881290eaa20fc41c8797010221240db8559051a01fc0c38ace810311a42a38a4702c213d427c817b0102064c13d81e101fe085c53d40ff82d603fa0c9c6db02d61a6a040c46902f6291c04081c1046e08e40ee80ff07ba1c4438786890dc6064c14282c30c9d03fe26780ff15521c1438f41c1948e076c0f081c11222085e07f8aa883f32144046884308d21d5441f883910a6189c3cb8a4702ba21242a3886914ce29ac2c280f302c213e40bd81f90306198411d822883f311a40b5871482bb06dc14680cb14e103ce533830702c1023642884c70eaa1d5c41c80e30f2e092411f87fd166a07e4146881b033a06dc0da88490eb6151c08980f310a619ec11e85770b0a15fc2c8884d04fe023441e8b6100ba2a6422081dd01ea05740df823906660a544e982c714a6198a046c84d04922a8c071875510720d14046845b092e1214522824f046a0c0410b884512ca0b4c0bd8714849f155c2f0860e811b104420a835d011908fe42880e3049e095c4248547047d095e0718851063e105422d864b0aee16344bb85591099093e41e8851041615443cb80e3047e095c2cb85830eaa20fc41c828d033a2a64109826704b6044c429864f14a6117c127893684af038c428864d0c9604ec128c45b16e1093e12782498c4e0922127c14d0cc609260898852847f082c424811f0b2608f6325890b0a0108d65a58120845f1b7c37a846f02ea24da116c32106321d62113c80f12922042112ca0f0fde14fc43a42238722006c008801905fa103a110c5d1038a147210fc3071079087631d863d16a9))) (q (q (ReplayFast.packedGroup 6 0x18d431b87690072063424a841503fb06cc06e835a831b18d431b87690072006400d833c831709a452840398c6e18d401c801102b7125420a41418b7204e652281278032006c0088338801302140c587dd01b2037c3ad8607035e0fdc093800910a2213c1fb8035806a0012004c60700122712093c0d901be1d6c303881b035e061406583f70aee049c42283ed027211144908849028218dc4284141801e0fb441c87550afe1644427862b080a13d41888a728273036406f875b035e15dc1fb87dd0c0e213c09c884f0c0e07d40fe820904a20012093c5770fba036406f875b0c0e06bc093884d109e0634126819903ea07f410483c300e609fc07b829502b60504128c49b010210ea126c5770c0e04e611881390009063606c80df0eb6181c2298004824f15dc3ee80d901be1d6c0d785f1031a21442c288490a16049c09c83ab0466093400d884f010211fa093c1af0a16061c1288127054e0f0a093c607152a049c126801b076a0502126c73303fa09341188067050509461c1845506560d5c1af842a824f1164093418d8fba036406f875b0c0e06bc00481930319062e042800107ee06b43d986330f6200041fb87af0f22037c06c87630c0e1e5404cc2b5028d02163c980010ff901f613b843906c9003e128879f13ba003c03e88b90852130a03ec4d51161003e458807d114a003c2a387e481070f9c1ee848104ee0b9c0058364801f003c1ee879f010a220a007c2c3001e020c18a88828107020c45682c3001e01f445283e7158a22e4235809904920a44114825904fe1f9440281a705410266272818a8107026445a807d114a0f041dd85850bed01f604188ad116201f444184d1005d021626387e481070b0c041888300fa22c2041c3dd063e15644c5808309420e2a041c451081d01f63f284c70f3d003e1bb837506de0214041807d0c4e18ac00788b88587130c16188b1077a122c26ac6271589122e45c863b0c7a0e2a1dec3e5087a122a18ac3bd07762b141a584d511710b0e26183bd077610d41ee88b1113a1e7c441833f058622942a284d885870b0c18a87e4858718ac1618ac5117113661a8805d0fc9130e45684d90985135618084d4805f093c01744d989b2229429f88b089b3136429988b089b314a401788830a9e1f92017c3dd005d135e127897689ab103c21e847b0c760e2a269c27706810946128883e89a314cc261400f889a003a04cc79f0fca026444188b1098f0ef41dd832e898720fc56b82730fc902763578411093e0e3204cc83f04a21e7c4ee80b0805f02640174007800e027208dc485023513060228b5280070e0c00144bf8c62025a110c537044102c61ee80b0803b04cc00e44bd871a19fa25dc4c70ced12e6263867a893f131c2614493898e127a05cc4e10171124626d80b8891f137c05c448d89ba02e2245c4d90171122627180b8890312e405c447f890202e223ec47f017111ee23e80b8886b10d405c4439887202e2239c4d301710fae1f580b887cf0f9c05c446f897e02e2235c4c10171118e25d80b8889b12f405c444189a202e21f2c3e5017110f624480b88877124405c442d891e02e2214c6730171109e24680b8883f124c05c43ff89aa02e21fdc67501710f8e33880b887bb10ec05c43c984ba263a1c5c01b0032004438940b18c6a18dc058438784ee08da128c2510f3d0cbe2a8805d06a10c561de83bb00ba14f41a84251800222620c5c3bd0782145a07cc34f066608fc3018236817303e41e488db070e0cbc12888a110ce1dcc42380b911ca074441583bf07fe062c52f811502861f2a05cc3fb108e03e41c380b911be0e2c124832f062a226c22d863f02260434327438b91c203e4423888b079228543d387ed00ba0fec1c3832f04a2219c4ab828d033a06d41ff81dd0eea06fc580844101ea0a5416381150716239218cc3e306310e1e1c383c9865e094459483c9108d0e9e0ce850a870f238419783a70c520fec44587ed11b614c407c80b911421dcc3d3805d07fe211c1c3817911ca2b7c1ee864d0c9e11042c8845b08321054440830105a22ecc1a943a7874e0fee423832f01c60f221d3c8db11c21e9c197884707f610dc46683ff083e20ac1d38a6e883f18a43f680f902f2297c45088670ee62b740b4864d0d3a16441c386f711ca12b455843a7865e0e9c12843ff908e0cbc12880f9057e0ad43e583a710550fee07c8847065e09441ee82bf056a0a343e5882b036a062a1eec0f9065e193c22d8410817302e442343bf81ca2dda05cc3bf10560f2407c82b5065e044c47282cd01710f2653787a6877f0cbc12887a702e21f2c1d3c18b036a248a1c8c1c30df615b2197c32f117d062e128860703161dd2128c7a7108e000445f80f9101a0af43f6894d14de236c071811311ca2a84327825110550e2e0898a6e87030b0423a865083b30e5418981d907b50cbe19787a686ff07340cd432f8002211a092c093065d026604c80dd162103e647088470f4e000445f80f901c629ba07cc7a7000222fc3f68381111601742a888e306fe2034146838b033a06dc0da8b01088203d44a081dd037e0a540ad86370c6a18e400c80f902490e0647183810f4e0e441d383b3882a18d431b800a874f0e34471439181c629b21c6c63511090e2e1bf880d12ae28b21bfc7a706fe0e1e537811307031e9c00088be86ff) (ReplayFast.packedGroup 6 0x209c010894280e3041c05288c91086008440482bd00e219342cb8adf0fd20af4327876b10be0f0c1a687c680e31e8c083809300e20f144644071918e1fa44218107004220243b5885f09c201c446584dd06c101c6010880904ca041c09281bf063201c44434319820e0c6425085a107910d2615e894d1181041e3d1884302fa210c46081070042202454188c909e218d423c42b7856e19320ecc1bf066608fa083c107104e2304010880909de210a083c8c50042202442189bb03821a0c46440258a7e16240d3826903c214042fe8953004a0d240ec40218042232423e8577020d0086010884289bf0cfc11a4319863218f426f42ab836e0aaa164c503029a0b2411740218042231c04cc7e90132209a271c45b0009126e226842a88fb126c23e88c88937138c083c6590c6a18dc083849b0f8e1e8c0b8884289c711f446485bf0b5628c223ec021104e2704421418d84ee27ca010c84309c6008431f88cb08fa040c493804902fa063223ec76b10be2e5c17987c7118a0afc27b8114804318fc465876b10be11f446284e300422e5c3e382bf14ba13de16782d1045d0086010864b0c9a116c15f80490f8d11f6271863f119613dc28f84ff0c8206dc460810302fa11f228fc02315be04cc3b5885f0a3a19842ea84ff033a06d40db81af0e9e2304081898502f216444ff8a53117a2d8c5868439014513fe1468b6f0a3d13de25184e309fe210c31f88cb09ee2e5c28fc7c702e21e8a28ec1330cc5143e13f861289ff210c0be87a289ef231c46086270ed6217c33181430f8e063402444f1919218dc32c85b31701117e31c8826869b116c011832104ca04a43b5864d129a15dc2c685971182231435e8b1f05a213c422f844708920d843d1817903d20c0c228848b0dca1bf40378317069a113e2ac8187089e27843a7434d910e017425f834c89e3160c2cb876b10be13441e0836e89bf18ec08343c98c7a041a024c607089e190c5cf80490e9d0d861908843035a0d8446083c9059a209c26f880909df2a0c271c6391191137e42183c9059a209c19083611182190423e88c907f616d423c865888fb210c16688270ed6217c23e8143857e297c0a143c99086217c1e488c90d7a04540e88809057e209c320847d8f8e181c227818d0c86041c1f285b700e62c6c1db8b0905f9063621d847f03190f26421832106c223041fd83c9110e0174221880914ae05c425e43c987f6189c1f38249079218dc33081390b8e264223cc47d085a04e21b0c36110be029446484e102290d8604985f10ed60b3c1688479110e017405288c909c2193c3268179074215dc245836106a511e616a84df068a1dac42f84e10c9e128408382e708f222f226fc2d1059e1dac42f8445014a232427084de8643210c3b5885f0a7615342a88b43118a221c25080a5119213841908107088a06b408a82cf05a2137e0bc864d05b6134426f43218a9a2314421853b168615444438321014a2324270876b10be0b9c45e84e30f4611e63138171022a0b3c168830302f2193437389fd07422e1c23c44e38a9a2314421853b1686029446484e10c9d0c8629d8b430aa2221c2a688c51086138c4648321101218e4550882689c72d0c29d88430ed6217c27084dd09bd138615e84df85e6202226ec115059e0b440bf82db0295136e3568858868311ec4824293863e0a4c4c5843d08f62c3a041c2770682092404144d586f2232c24c80e30c6a18dc20a8b0f075e05121bcc00110a50b7633182f1088e053c138837485ab029446442098b1a192a0c6c641020d05063448290814b06340a081b3014905060dd818c814b13540a0884f0fba06340db87fd0f2e029431a863702720abc41e8551031a067402e818b03ba21340df809305ba0de411b414189aa1f7426a86350c6e04e41ad81411086213c31c881b0c6a18dc48b8139031a06740db87fd0a7620e41c9879709b612844268a5d155a0b5410444db8a76189c41c8755014620f454c805d04b6099c0ee81bf0386136c16382d5052a0b0c07488231351136e41c87550cc6198425185d5161a27fc42244d5922e050426a84d980521fa226ac917031a050431c81b70052250c413400f801e1db20a5c00f029507e600781f881ff003c07f4241801e09020cfc00f033d069600781a480bf003c02f422f801e08ba0a1c00f0285001e007800682c3003c0b044d1801e25ca263c00f1221130e00788d08917003c5d94481801e1caa181c00f060511460078a54880b003c4da43c3801e288a17dc00f05f50f060078a3485af003c16b43bb801e27ea05fc00f017d0ed60078acc8747003c1d1439f801e0e7a1d5c00f09dd0ea600789d68717003c51e437d801e2b1a1bbc00f14f90dd600789368323003c0c8436f801e1c1a1b6c00f15710d960078a3286bf003c1be4357801e261a19ec00f0d1d0c5600786f685b7003c34a42c3801e1a72043c00f010d0a9e007869a8543003c3804291801e1a42141c00f1355096600782da84a30f94244424d8a961f8a104c5cf04d2076c0f083a90bf217ec0e280570b1e15f4529836c814b050448b86370c6a13cc2dc8a49020e006400d8011014a1d6a0c9c023109d063648b8193031a050401487dc832706340a087e8831b05040c685b90a160eac31c81930cb1063631b86350271050631b86350ed206340a0850a831b)) (q (ReplayFast.packedGroup 6 0x2ba085c05d0286077c10782110c9902de4ac806080570fbc25283710c4e197c2e98ad1159206ac55484f71456133c14886e50d6600ac09580b70d121ad408540e18c4e1d4a028c0510f7501fe07080e3166a01fc1b342ed87ce156430b421589e620f4428884d12d608520aec15d00c10b1604382c485d704543cb426f84de1e5a167c589143d09be08a86330f6506de0db80170d0506de1f181b6837b09bc1eb41b78f66005e00b8796835b0cd41e8412d8b5e04b20d2c5770b1a142c0a5c1b700c104ce0dd824f134904560d68017022a1ec40998795059a052c0d2878f0932038c4b287a513aa175a0d2c177002d052e08a80a50f6104de2d185b3027104ce5a08115835a045415e82b5057e01843ca81bd0f1e181c1df83b90ec5045600b87410f321dec327864d022a04cc17684c90cc50456236813305e205fc26484810ac6197a06ac0ff0782052a00bc01701aa018409b87b1035a0ad415f8795037a1e3c3038427077e2dfc1b34017826e1ec406a8061035a1d043cc864f08b603fc00b878f022a0b343ca81bd13862c7208ac133080a198a07fcadf059e045200bc1370f62008c099864f08ca19341d0857701aa01843a0879902ca05d411782db06ea1eb4393857f0ac61ea432f84b3084a024c2ac80170f3903563c881370f62008c35e82bd163e19342cb87990e820f0c0d282d101aa09940d6894d0f5215dc327845b05d61e742a8835301fe0c041d342eb87ba241209bc1ad02660e34052863906b21e5416686610b8e04dc2d985bf0caa1eb41758a5d022504de31c8795059a04dc31c8795035a0d641c6865909821e3c15984ab07f61eb2260c38d01c6270a255c6390f2a0b342b344a994ae018201fc03f00c1121e223836e884b06b40c38a1b13310f662d8806087a318a449f43ab955a14dc2e783d307b20f4425384ab075613ac529856904410bfe1ee88af0016121a00cc43d00310aae1558060836306c403040118036004400c82fe880300043d443f5923e01821f9c7a5000222f21e4c58d0bf1054e2548152814302a405042f981120f2457442278c4e12c433141ab9646133c16141a389da070c50941558a920c1c43482270801021652f837480d70f9c035407d87ce14044c2830100d7092403e4047808e06ac4a4404792920cd42a2897d12be151427281a3034e0cd43148517048a011c04283f50d9a0be4035808702aa12fa076c335097e10941f980ed06e912de21a842a838f13942a28629008e0a4436582db0e4e0dd42c089850346071c4af85190baa12da211c4a50cbd0fd631483350a2e0914023808509821b341fa80870846055404b44f788ba1002277c247173913860e682a9047d137e137898087af0f5c2fe405986020162243c43d081d11c621a841086830f741a041038002040a209c0b1014a2ed202cc2450a8a2e3c53083530696016428a8a1c817713ec05d84e50bbd0bae32c86350b86103a113c61f07e207e6333816082b711c42cf41438aa22bba08dc43703f1044e1ee84350abe137a07cc435081d021628b851b048a071a030c7d902b6200c3c980f9102e1ff4089865b010a104c404881500c21ffc3a6811b02861edc49181dd833a0bb454c411b901e05c43db80e3023619045b88497145101860b887b700c2248a089c8190f261ff404288090226121a07cc15b1006021440487fd014a18d431b8a29092a205440785450fb21e4c02e81710f6e1384071819d10c2105431181dd0cb20c0440981bf044e03e20adc08510120bac277828b0c6a18dc005815b145113c60e68249070d13be042880909c21e4c0b887fc89c3248c3db42eb8ffa1e4c175848782e21eda175c7d90ffa205c04288090f26044c071892308260184175864f08b610440be83dc8827205440b88190c4e1ff43ff874d0ff604ec16681d115ba05a40bc864d0c9e198433182c3088e0e842ea831484f30f9c1ee802f01e22d5a0fcc27704f21384215406181c6046c0fc81b303761ca408b813f092e01820fcc41309e2200c071811b033a20543a6880f0a8a13bc21a87930226206431384f70c8228a424b84150c720c0440b8501032a04fc33186610afe07e408b8183090d13de40a86270ffe1d344a4898506020c1420a8499102e198c330857f159212942ec817b06e913be27880e309fe202c27785d6882713dc07181f7082513de27880e316c113c627883dd086e202c4b284fe89e313c4071819d162213da27fc113103113de40a8933044d13c6071811b02262064278880b086e09dc13c842b169a057c24f842689e313bc5a6896507b913be4b2842689c3057c24f44838906103a13ec3ed094e09f2218c435086108fe19f823e896b0c5425a44dd805222f224dc4350935135622d849087c300041fb83e1014a040a1dcc3b916fd10fe247848d07ce10fa244c3dd07ce1222133c26706f906f63ca878f037a2c62040c0810f75133e05484ce86b70374072835a88fb1eec0bc878e87930cf439143c589aa1eca00bc64d0aca158c038400d801a005c06e8369082a0f741964361884e1f5a1a6c2bf057a0ad43e38809172e209a16ac4ab094a294c2c3838a80e314e4345402180e2008442188c5020e20244b682d486331634160864c825b14141d2860c80e3041c05288c7108601c44658021101223243f482bd025901c63f4884300e2) (ReplayFast.packedGroup 6 0x5e41cf89a906261be422840a98f76014c323895d015208443e88639151e1ee2054c64700ce05744ae84bd0f76014c31c86590f720fec54787d080b7016c054820f0faa0e9c1e087c50aee1eec4e086430f7102a6054805b0f7605743e387d300a618a405d87d70296142c283878f06020c7c206840b0a521f040fb87b9059a198c25187b500ba05f41a983cb092102ee054805b0f7605743e3804f095622ea054c05b0981019e075878e80b71eec02d817d0f1d016e3dd80a50faa0af402d80670fad01ee5c3836f072e21c2033c15d0f8e18f431d864d0c9e1da43e2857708b6142c20a81bb03f9016e3dd80a50faa0af43e9815d0f8e014c31487bd12da193c26187d108b6111c2248663059a1ee402d8063886a2cf202dc7d30c5205743e387c904f2025c3e0405980f6016c58540538f6a019c02c80530f76018c05485f10fa605743de8745057a1af4494878f02fa05e431f87d709860dc413840638f7210140318a5b0faa0b344e087d70b26073409287cc80cf016402987bb035e1ed43c781cd033607ec08e87d500ce05f41fd40598f6a014c08480bb02ba1f1c31c806707f61f4c3dd87b90cde1f5c16682850f8229d43138aa30cc6198432382f30f9a013c3de8745051a18d43c7819d03aa050c02c841482131ed43ea80bb00a61eec0ed8109023b1ee408681e282131e3c0ae87c7009e19041df873d021205743e3828d033a1f4c0bc82f30f9a151c3de87450726047406480f50c7e1f2431787d7044e1474330823d095a060c2bf8374823b05743e3811d04fe0ab421241db80a602ec3dd82f30f9a1f4c2a387d502ba1f1c027878f055e0434174828d0c8206740ed8a99037e1f041248643046e1f1408c889a855f0bcc3e687d30be21ef43a28a5f03c605e43dc864d0b2203c4138c62701fe193c1688481010e111c39b85db0cbd02ee0ae87c70f76013c3e987b504ca02ec3ea82bd051a1e3c0ce8a9902fa1f04017894d0f9902ee3da863900c71ee42028a5b059a256a029c7bb0fa2018c02987b912da02a2029c2b100a61ed2031c7b50f761f4c3e8815d0f8e1d142a6827300c60efc138828d07c6067439e81e1016a02ec26087cd054f15342c285fd07d22cc459f8b690d0109c6145804f03f60dfa05dc7d100c602a631c87d480c71eec3dc8053075a1f5405287cd0f721eec02983ad0faa09cc3e9854d02ba1f1c3a280bb055e0a9c2fe83cb015209c431386631592128c2658087077612f4366849116160f7403142af8f720eb43e9895d0c4e2af2153c5790b0e1eec13987d30f72014c1d687d50a9a1ef43a282710c4e19843318ac90be60a143e0847d05aa27fc1dd8a1d065d0a163e986270cc6128c0ae87c709a61f244b280b084e31eec3dc8053075a257205dc2cd12b9014e13987d30a9a05743e3874505e22b7416682cb0f1e05f40bc830308a2021c15386e50d961cdc3868b0b00ba014c3e08a63005e177c3e683730ac60c4c05d41e38f7a07443eb89c10aee2b7417982290f9a297c14282f104e20abc0f1842905ca0d0c1f584fe855f193c4e083a102da1dec1fc42858f7a07443eb864f13820e8456e8745058e0b2c0f1822d8ef605fc1ba404f81ba03940278a1a83c710a4114863b0cda18f43e2846b06b20f9427f415d8f7600043c7415984be2d3a003c4e516ce106c56183e9050a070c0d083ef13960e7429780070b3a0d7c397402d8a5a18a42e781590756108c0e2802d12ea09d42bc858714ba05341ba413d83f61cf209ac3d502862a6411c82c4823310f424a87d3020f05f404040f18c7e1f5a075c17d0f75019e0528067020e0f843cb80a500ce041c1f08635095211e45cd81730f75019e31a86370952125409c406180c205f4429406181e2240c033806110a5036e2c981e280c323bc0008171027a232c3eb80e3150601840a2841500e600341b5406780ce214a066c0cd0459019e1bc88cb01d6225c15781710fae1fe402e80671671026e0d8815c80cf240407588970aa20c041a780e306660ca448080eb112e154423888d9066a024c11a830f064e08dc1368735026a1da40df809b01b6077c132806681b7036c08c42af827a214a149c0a907bd04f6000817106c2232a078c3c5125503ae1ee83e70ab20c7c5ab83410526262c58780f10b5e0aba073c0eb01cd046608c813c8a1f1ec400088c88a0714f434544018f3a000444343b187622302069c31101a508ae30285ff04550ec62008848875f10f4522400984c200243dd43ad856a2bda1b5c1af06d5088e2078369044619141d683af03f608c203fc3ad0762103a030c07f00c10126024806089ff143c03043bf877e0182179c2f300c10c2618480608417082c48c44ed8e66018209dc20b0275047e105811e80d301a403044eb96520182267c71d00c113064cc806089672cd403044ab936e01821e3c3c700c1129610587be884b219403044058416286213fc27f00c10f8e4ab806080cf019c03041f583ea01821ebc20b0b890f062d4806080db01b403041fb83f60182140c20b0501081e105820687732474030423184620182039c07300c10e9e2de8060845708ac0304233846601821b3c5a500c10d662db8060842316d4030420f8b7601820d7c1af00c106d60da8060841b083415b81f283571eb44628001109904ae02b8afa815f060c12d81c509de)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc237842e810f189c0c182d30cc1000e1c280028093072c210403b918e00ec029863f00920294464834d010d012602487a281ff270415a85910afe2b740b6822c80930124464803b013318cc0294049918201240d5809905b2209a04cc03b00df18fc0294049804200ec029817d085100ee02481270692049c1a6811509e6191c32d885f0ed6008425c86790be21fa401d80ff0c9a15dc0bc864f08b60e8402482650d7a0f0c55081e905a20ddc00a882709161be418b809900de113a04cc60b110d012609386470046196c01086790be212e402480988397132424341279192049c22f41b9872a0e642804127852e04543f488c9104e0b340108127104e196c01082b3002a06e42f88ae3039614420dcc8c9004205f44bc412785e205f41398978810f193c22d80050fd101260d580210852014c08a8087009211fc21d8641024d063e2148052831b0d041ee831f07ce15645ab898b000600420a2c44d00a500ae22e802a81ab172c1e4408b828a0052032c1b312950146449854911d500ee028803b109d014601d85290aa214ec2a680d500a2213410a883d0c8e0c7c18484a1131629141a081d30239014606a854d0a76154401d8529107a210c42683f500a20b9c12e85a11316211403283e70c220f9c18082e7071e0b8419381cf06aa0a0404584c509aa27d2032c84d05ce211402984a7064e0ccc0324051909a12844218a4500a206340528850831b0fd43238469031901462508a451086014423f864300090636428864f0c8604ea028c13710a20fd400a847500a103562a388490077014c01185510a76151c2a6803b031a223443588e900a606e447681d501aa076c029818f0c820bfa06ac18f10d61ddc4ec80d503a200544168641024e002c1ac849700e617920eac8ed03aa014a0edc1d11059075643581d10c8620b20dcc8e9026e18e453a882c831b014c011854d031a06e405288fa8373014c0c681db004614ec0dc84d7063e0a2455d81b3009e114c20a41b98aa2029444a418d80a6076c02980230a7600ec20c854d0aa214a40c6868d10aa0cfc19380030d46190c0e88820831b0a240c688730efe00bc06a814a831b135c2bb8b450611046e09b8894813b116c213864f057e005201dc053004615342a3853b0aa214a401d888911a61dbc4678863013a235c26e831f12ee0c244c585af104a03541a040fb890a005204ec053004614ec2a3803b119e15342a88889063a075201dc053004614ec2a685470aa206340528053031e22344748137086e0dec26984f1023603ec07b809d090600ec1ae418d80a6008c29d854d0a8e15440dc818f111a23a4476843709e2020c07d811b13b21cec0c68417002906e602980230a7614a40ed81e304ee06e20f1c05303b6008c2a885290d1a0fd40f18aa11041078e32080030c861a8a0edc02303ab00a419041cb883e109c0e4c50f10a1071e12d8240826f18dc09b863508f20fec32c4017883e005422d8935002d06561698374831f212408188c082bb139c2c084fc829f1f7400087e8827b100441e412587e62112091c265094a213208ec84f010302043ee4119882a0a34180819d0329038e0718014821b1e440be87dc81ab0af406a4109863e0d0404d410595f210b452540f1884e0052075c1cb03ea066a030c33500f5016e134858d00b5014e4d3801501d6240c02987b300c223f44298001119625b427540eb814a014e4298053112e1fe43d98061000223f44658623016b067414680a981c6021e0b8801480cf248c00a405390a623bc0c787f912021ecc03088fd00a624043d9806111fa1fe413983f70a8e1e2c033890302e200542598923077e0ce40ce80b5054e0782033c7b300c21a0c57180b080b7153c4f2405384d216240d38547130a17e42c481a70186060c0a883e9043a0722023c2b90c99005604387d70fa6014c05486290cc6014c04387d701d6176403387bb00b61f3400a87d315061f54296826b0fa20fec0ae84bd0f8e12243e087bd0946053c246848f086a0f2c3e4878f008e0cd42568179060a0cbc0e340eb80ce1eec02d87cd010e1f5c00a87d315061f54029852d04d61f441fd815d097a1f1c24487c101521394314866500e2128c3e480bb886a1232054c7bb00b61f3404387d7002a2a0c3ea82cd0c721ee2043c0150f76021c3198b450fa9021e00a805b0f9a164c31987d4802b1f4c3dd80a90faa019c0ae87c700b61f340298745002a16142c8878f010e196c56f87b501761ee407582d10c8203c421a83dd0f921f0459b832f08fa122a078c64302ba1f1c3e2811908220a2c11140eb82ba1f1c05d87b9077e1f4c3dd80a90faa1e3c043805315be016c3e680150b2215fc03386290f7a1d140bc8663094627fc3e48435085e2d8c147813d024502ee3da87d30f7602a43ea878f010e014c56f805b0f9a00542c8857f0c521ef43a283ad059a0b7432740878fae02a43ea805b0f9a00542c8857f0b0a1f4c3dd806702ba1f1c02984e50a5a18a43de87450f6a18fc3dc810d02f2193c0b48add06de021c08284470892112c36b83d10a32106c0f88333037e0a8c24d82c70f9227c414a40158f7602a43ea89c10f7203c40ae87c70f761f4c05487d500b61f340298985033a0a34027818501961e3c272852d09f60c0400a80670f7a1d1456f864b08b60e6c07c87c90f6a) (ReplayFast.packedGroup 6 0x11c05785f105b2162404c8021018600e40ed804105d500863238a0b050a0082061c09900721f7204cc09905b202bc023812b034e062c1754099815e011c10c82d9013204ac18480c300490266095812105b202bc023849d013e214441c8755107a211404c81db0c6e057a095c047013e1f72090c2d9043202bc023849d034e17c411286270b12129c10885d312ca04845464099815e09a416c81a7008e08642f882250b1200ac04c82b507d20544280835f041e137c0f183110dae174c36881f302ce086a090c4df0c3e10740a989fc823f0bbc16e838701a7095413540af85b202bc0238193023e034c01c883d05960b6405785930a8a076c071828d033a08f208fc0af05b20b2c01980d303b603ae1ee80ea81a709041fb804705b200cc0008041029d02be019805f808e027c03e403995060b62019c03302e60902019c0330c8e0b64541811c806708641208047013e189c16c8851023e017c0ed80e3052a0a343ee820b0a8e04ac0578639076600e440d883d0eb62a8c0198143030a071a057c71b0241017e023809f10a20864120811f05b202bc3ee854701320504023805f05b102be08f875510720864023862705b2139429680d30fba04ac05781418c72206a057c08f154602bc14f814082432b64090424185d6011a10cc193008d026623385950131036e11180da81330c3410c40478132011a07fc0d905c9011e12080ff008e2142120c0ff0482011e0be80468483011c08e8175932e0cb207fc7910f621e5c02382d90f321d0403780ff0f2904fe23a8b3e806b161401a40db843a2832042c14f0f21011e02387dd05c605c43c84047810a0b8c02381710611021602382e302e20b6415f87990e8201bc018879502ea059456e86f5010900c623b803080a708bc12e4047863a0b641718053031e011a029c2d905c61e5c19081db066204fc06d845b0912014a0d6c359076d014e16c884f0a8e1e5c171832103b60cc409f884501b611943aa883d00a601740d3859302a2033428083e9076904fe0a28435077a087418940db86620b6417187970642076c06d82ff0912014e17182d90f2e0c840ed8331108a213c17f883d04a204fc0d68053044608741f2813880a7014c111821d04820d0a09fc263024e09fc09f83670671094612884e8868713fc19cc35902710bfe21e847b05fd0cc616c82e3008f21342c28047065b01bc40d432188ea034459f884d031e1c14422814510721d540aa883d08722cfc42688390eaa055441e83e701710ae615c881a85c70b8c3c882cf029d0c7604c8850861306dc3d842e581be0ce2171c2e506120b8a189c22302710c2618483f705d1097612e805286130a8c15382ff843a04e217cc06f1036002414642e980de0012172c27d05c70b3c0ed41f98c3e0fc45b381f885bb15c417742d985b22122167c0e3059d0b663d4817d07620b7416c82cf81e203ac20a83dd059d0b760b887a885b3038c1d842d582e2022a168c54d0fed089e21a807e813f027c113810303ba038c14a84130115097e31a83b8822b02a408a422782e204520eec17d0229027e04f81030f6222540be83dd0f6206e60b880eb81c603c4208409f8f6205f401181030fee1ec4054828d03ba008c04f87f70f6205e408188ed00ba110c0758835077e0d143c3828d160206745ca84350c462a6446b825f0372105423d843d071106e61a2802306020cb41a98393044e122a075c0230c4e027c3fb88ed0f620174221834510f6040c166817101d6198407180f1051a11c420a819d036a235c180832d0c46050c4a484ad072606e2167cab50115027e04f8022822f045c00a403b800200ea165c2c112990b1e09b87f6858b051425b424b85d60004125427d8f5e0004427424b8c962142008c223043a004411a415f86f6057c26941b9848a115c381415d9036039e0fd819a80fb213409b88508083213c31388390eaa151c0d3886902ba030c426813710a2092c2c9864b16b2299c0208461107a0c5417d807d0df6039c42240c3834e151c313812b0b1228fc13480c303c606e45648a2480bf213c2a3862702ba04ac41c87551546017c41e82b5109a092413e884505de171c21181950cc10ad63138aa30a8e16241348abd00560e2a00bc93907fe110400b884504ee10aa03fc07f09d1057e0af827083af045c3ad41a380ba075a05fc1a3017d0ace06f80d90eb50ac625181450d4a2112157c2a71489095e151848e827f0f742398613027e185a0d6c5c7035a08a209fc257045104a60948492802b04fc00a42ad883e0052153c43b00290a8e23f801480db01b400a40df81be005214ac4990029036606c801480e701cc00a428f892e0052088c1110029045e08b8014850b196c25d42798cb619e2138c65b093d09ae32d85ee80a719b4029426388d6014a12ec2e300a509061728052847f098c029422f8bd6014a116c5e300a508a61148052844718f4029421d8c76014a076cb3301d9085657082f8811b2ccc046420d857e08ba05fc61f017d07c610681f08423189c32f420f8a9a0cc2038c63100e107f6318850283c7150c16741a38c5a068a0d8c3ef09ed025e315809681d72a7c011403d836203aa01cc03d007101463f380508207040c01d4029805200ea0edc03b108507561ad8860839f00bc11f41838bf617e41e9858d1129049e231805281ef)) (q (ReplayFast.packedGroup 6 0x12ac003409f94e2001a04dc0a5000d02662a08006812f1284003409580160642046c5a1000d022e2848006810f06ec00340838366001a03fc559000d01d6191800680e7002c18b40718b5e001a036c3a7000d01ae192800680cf0ca400340638a0a001a02bc50b000d01462868006809b0fd4003404b87b2001a023c31b000d00e618f8006806b001c2608a1b03ee190c04d4031800e024c1148003002100b600380930d5900ae1348895030601744d085c703b2077a011c4c1000d008640d81c11099007e003814b00cd005e0318006801713cc003c04705d6002c0b980470326001c0ed800b0042011c31380170c8e0a5404f863915f21d5440d8ae50be2038c20a828d07661f741758301033a20f4028805d154604d41a94017802e011c175817d0015005e040800a801b0a3c07d88b2800f002c023800d003e0fdc0118017008e040c42887551072189c16c800b0072151c12088690c72206c551802b09ca001c14f868502f602c4161402b808e007c31382d900160fdc00b80390206214441c82410c72206c5518547005600b441e830700ba06c45088b0706a60cec50e83cd0dfa0b4c15084570cc100b602383f7020600ac4228021002e21440058023006606ac13b84f105661d6c07a80c9161a18dc08882708057011c1fb8103002e214400f8839001600e4120862705b218e440d854710d20fb42538a0908362c8c046839f060e01745834023808e0fdc08187dd008e005c1fb810310721d544288141008e007c31382d9001614fc120802d005621a455e8aa3004a0db401181a107520fc40678287042e216c0598364804b1b24161805704ea2c2a011c07506d9007e02383f70049005e323804707ee040c0058015823a00360b982ea8017011c0058103109e002c0ed80470016040c3aa883905b2008c006802105d6005c14b801f14ce00c40d5803506020c1c41e83e7002a192c22d86430c8204e403981ac802b0b6402380230016040c41c875505d6151c00f8a67006a003400b80210aee13e40258015054e0a8c3208138809706bc05b89c901cd00561598014806b151c43481f9135a0582018c2d914ce151c4ca85850c960fa42308030803f005c023800b020618e44284017808e0bac16c80230a8e002c313886902061d5441c800d1036007c53380350356001422d82a70546192c535864f148e055409c8161107a13d427c80870096005c02683fd098e1a24312829912f612bc148805703cd012e3aa88390c4e092417382e1064e21140df83330d62012c4ff404d808e0b642a386270386106c561804b07de2b241b2403580160b640118035003f011c00581030046003442882ad003d00ce0da80df051900c6010804d0042011c16c86d5067a139c2e5856f012a07ba011c047001600ca00bc7050112131c18a8390801b002c02381030fba011c175800b03b60b64081800d00fa008442881050a7e0344434802308b6100c2048407043e1d5441c8345017e005a011c0470016040c00688510c72007a009c75510721b4436c400d8016011c17581030fba002c0ed8475008e034408187551072189c16c8547027e1c1432581ab108a15fc2c8886902aa291c0638409107a0bec18a84c706021bec19b806a8017011c0c982cf008e004c175817100da008c023800b05d60b642a380130eaa10d442283dd107a0174066807100fe213419f80210062022c1df80c30eb60374006841515b20e4c1808a9902860d4c055823904f60f7c38486dc8063008c023800b05d60b642a3801307ba20f402e883900fe00c452f86f5062a1c3c041841506020a4c1a94083808e004c16c800b0dea297c01883dd05d6032c07280dd013206143ad407180ba0b642a3804709ca01c44af8b510baa070c18583b5060a0e8c25680968017004c005806d88b611ec21e809d03522914320881a8017011c17581710042004c02382eb0c4e0b64057806d00fe20e43aa800b0116206c52f80310dea020c069816f15920dd2069c62701630b4c5694083909a1d5441c862701060aa44ce88450b8e12c4330816f032902be009804705d60b64208811901960394045836314be00c437a81850152026616c8023150a01fc2a38839109a20f418a809900ba1c3c42280cd05260ed41a9407f80260b6403f80f1015d01fe00982d90b0a2654098864a8017103c32086430015004e023809f10a201f42f882d90c6a004c21a83dd108a20f42af86c107ba10d419f80470226034c11b4013808e027c428838d0822032c14580e501ba1d6c17586390162011c04f8851071a103c03e85f10046008441e807f01ee2ad44d4819903ea097c0748a9500250466010841101ca0d8c0d781fb01ef0084207807f156a08c202fc11b1121008e02382d900be1f7404f80230b0a193432582bf08b602be071811881170afc15c406d877e0d8a00ac08b002a01b40eb405f80be0f743c881b90fb9017e023805f0fbe1fcc01087910fba027404c80af067e07443ed80c3009e105455a82d4818706bc18784e103f608aa057c7f30fea1e443f182d9008e017c3ee809d01321fac2a287df07ee139419a80710baa02bc15f82ce815f189c327817100f502660108435081e089c1b480f7156a06bc13f82328083013c3ad4039808e00ce08187dc804b040c427402185b202bc10c80c300420fdc01980248043) (ReplayFast.packedGroup 6 0x116c057802b0009008e0188029032602142f8801500fa000c09b80230276051a011c643012e1904522400383b6046c025804f004600cc001800900c6015c1958037103607ec1c18110802b00c400a80358136072200ac03100520052018c0010be20bac0c9805b025a00c414e803500be013402e81150046099405a81e0806b00c4175805b025a00d40b8806d8002064c175829d057a19342cb89290c9e2b7c04e83f70c5a038c238805900c200bc0bc8aa103962084076882880c300043ef87e300c21faa02cc0e3016d00d601a80318002064c175805b025a028c09b85f11072214441e85390fba0174036802d08b600c4422833516a20cbc180805901c61052036c0010fba064c02d82eb025a20f4051811b0096019e011800100ba14e402b8301081a2d44018884480b7077402d4035823600d202dc05b00cb026c428405b85d605f400ac647002900c6218803108e101661ca82c112521bd41ab870d0525014614680cb00b6192a026c2c70fe5011e000805d0b9e1b8419a853500821b1c0cb8221079d00be01787988083000425f861f03f900c6065816a805b03cc325402781820a0a009c00108ea2974070864b02ae15ec2c580d1018a0852008c047076d000e08d804b00fe02c4028806705f90006001800104fa231a003c25b04cd000604d800303920004003800303b611d400980110356079408d8041004b11d432580991249004e0018001010a001c09482e8800f000c0ed81c905d611d4068824b0c9e0b0408d80988003001c00181db039202140098011035600b409e8025000201dc1398799004d00960018011004a06aa016c003000e004c0e480110356076c0328025000201dc3264025806200760e0832c8027000c0e481db023a11a400080770c9d001e31380030052076c0e482eb10721d5400e802d000e04f42a8805d004a06ac55b80310382048c104858d040a06f406a81ed08c2131c00980cf034500c600181db02360a340318009039a0572012c5510c4e024c026810b037e08dc11d83330b8e008433083010486022c0ce806c800f189c00181db03920bac01680290eaa20e41a280310356153455b80650496118400381c10246084c36c80d50ba60d5c18a870d004a01e41ed4007818e000c0ed811b000e008c0458ac1024900c607d80c7000600b402683e7012e016409d80310106073415480b10406006c300845504ad016607d80c700060724327864d08b615dc00280b100610076001801d0391009e2a682f10dbe0524013814d06ae0d7c35d86cd00b20602036c6271532029c564837c80cf01d40da805080cb15dc2c680d280c703fc159405b8132193a027c0d90045010606580228063000c014875b0056190c1538388805b13643ee402b81b2045a008c0930452063c07a8010800f032400380d2803b000c0ed81eb003a074c15e811c803b000c0ed81eb0192046c00e809f025e0472003c0c7023d000e04d802b000621dc3cc82f505ee00c40168855000e2bfc3ef402b813600aa017c2f505ee008442a402b805e21dc43d87990082019c0154041803e05c441c402f8136000a015c2f505ee00bc42a87df0043154457f40078d1a1fcc346824c8007001c42880030062088c016802111f61fdc47f82d10f6205c401580648043046c010400390a2000c47d802d0fee0bac01ec273112a02d45284035822a0a32001c0930192000c3fb8253154220d2003c007006a00f442787af02e2010201ec2230106073401e8031009e1eb44b68796809f088c04181cd007a013c10e81cd0106066c111801b015610f407c812b047e01bc103404181c6048201ec4ed002d00d60038031005a00d442787f50f5e23e4449803d00b605c40324035800e00c402087910e821eb43cb896d00ee00d400f82c90f290106020804f0446018c10e843d02710106072804080cb088c07180f100c7105410e80aa809f04340b98106807b046c1118021843a005e055813900da015a003c007009e020c0e6819b007a019c03182c10c9e008422d82030402005c135812a80c7018c010403d839a020c1758279003e029401e84ed02e609ac00d812b08f6115405d404f85d6001c02780670042018c0b883191099018e07180f1016d008601081d112da20c2027c3bf0046010606e8040805b03dc06180c700ca046c0ea857307ad001e00380c90126020c0e682a5033600b406f826d0c86081a003c0c9000e019c0c982eb0126189c02781310582193c326845b0aee0da405f8063086a0674059833f046e08d40df85c70286198441e82cd104104c6049800301920fdc07180f108e202dc19f813b064e130c2228138809f1f740e8804f0fb6027405b406783260bac08681d3020d001e0498007000600e403280cd027211641ae845315e62502003c067010e022a001c003000d04b60c680068257073c003406580ca001a090cb25000d04260848006807b00f4003411b8296001a08cc2ed000d044e267800682230f1c003403f807e001a081c1a5000d03ee099800681ef135c00340f5825a001a073c341000d037e26d800681a70aac00340cd9316001a017c02f000d03261798006818f093c00340c38512001a049c093000d02fe16f8006816f2dc400340b383ee001a005c00b033d01a6034800680ef01dc00340b1830e001a057ca4d000d02ae3b48006814b))) (q (q (ReplayFast.packedGroup 5 0x208444482b715ba023c327859707460e7c024400d80020a7431480610c9d0026004817700050026003800901361ec2004c001000e007c071800307ee18a415e896d0f5a00243ce877b0a7224a43c8817f0d7a193c22d871b0002000c0b687410f3211b4266800f067a0dd41a583530d4e1aac35b8add09de0cd402a810f0c42187c07780d7004d0026071803900fe03340068414800f05f4001c0070012004c0014007800e001400a88511272041200ac797002a076c00480d10236009200ac0010236001c00185f1000a004404880690226088c5224011823600e4073803f002d002600180050136214400e8005003e046c17c81da800f0014003809b02ea2142001c001109a213c31487970eaa20e40028003002a076c004807d0022034423a8019027a028c29c8705024a0e040a2816f0812022420185970b06187c18a843301d204041a381630a2e146c12282c28033076c23a879701a200140c783e70e0a04940a2843901710046000884d000a00240c7801503b6000c008813d01460ac4029821d0032123c21f83eb125a10ca00cc2a3055d0046002801907ce01fc0c781190c1a08b41178281015a006c52282a70021006e0938256802b0004426884f0f2e0014004812d014620f41628845066a1f740108301002a0066038808d0625005600280570516020c04382230eb6105410e80188013000c04d885103a6001e427809b0101000e0018797000a001c0ed817300fa0984196400780021f74426804b109e1e5c003812d014620f408d8066800f000c0b987968007026c426801f00060722002c2eb000e05c40048007000a2134009c31900c9002600382eb02e2001c00282eb109a1f7400481db006a064c0b98012801300044268173155a128c004803901ce0f74084803f075e0da2004c001032614cc3aa862d014620f425b80471089001e00282eb000e005401d81890136006c00481dd0fee03ac01e401b85d6001400380150076026c47d817d01d601b200ac84d0fba048c03280098002064c29985cf0791001e0008005032618b400f81db005206ac3aa85cf0a66026c0e482790422128c08d808501020a34004806300a2206c36c864108b6190c081801b074a123a002c00105d6064c31685f10062076c01488390eaa005403e80850a760014068847504c224940b780890c96100c160815b012a187c2ea82110a3219840ab81c505ad00160008031005220e40ed8193010a1d5417585f1002a01f4001853b0c5a008c09e810b038a070c00280cb034626a4003837d03d2028455f83350a26189405e8042800b00c40428193005217c400a807d05d6000c011813d005a) (ReplayFast.packedGroup 3 0x1eb4096879d000a028c16287a5066a14e40db80770c5224a403d864e8017000400186290012003418481b700ee1d043cc80050022007c051879d0dea0b143d283350f22059400582210419002e00083350a7218a4005400d800605c4001800907ee038c078801f01d6016404d84710536003444a883511ae1fdc000805d0006099419a85390f0e2b7422886f903d22d441a8839500e5003600080030136007c00480f100b20a6c00280eb01c611c41fb8929053a003401782650d7a07a40bc8169001e017454c81ff02b207b4022845106060b6c34482590da60a1c15b864f03e203f4268400f800218a40bc89290ec2)) (q (ReplayFast.packedGroup 2 0x1eba003c001000e1eba000c001000600ec004826f0391002600180010076191c03b800500de193c271879080030004001800d001206dc03b83090e821e64002800b12da24a43d6812d01461e7416287a5001e1bd43c882bb02ca193c23b83c3096a091c020400f80020034004800306121e641fb800b12da) (ReplayFast.packedGroup 1 0x30002002400087af000602a40018171000e03c40008005082a01ac06d40098076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  intro h16 h44 h58 h64 h90 h91 h92 h94 h122 h125 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1060,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨(R u7 Z314 7),Z4102,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1229 u84 84) u96 96),Z2359,Z3317⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4166 u124 124),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1712,(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨(R u16 Z780 16),(R u101 Z1890 101),Z2760,Z3932⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4053,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1108,(R (R Z2193 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4118,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,(R (R Z1470 u61 61) u157 157),Z2381,Z3386⟩,⟨Z644,Z1753,(R (R Z2642 u113 113) u123 123),Z3753⟩,⟨Z868,(R u37 Z1913 37),Z2780,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4069 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),(R (R Z2274 u76 76) u124 124),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z410 u137 137),Z4134,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1520,Z2418,Z3488⟩,⟨(R (R Z702 u80 80) u94 94),Z1814,Z2659,(R Z3895 u76 76)⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),Z2800,Z3968⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4086,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1189,Z2335,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z484,(R Z4150 u124 124),Z484,Z484⟩,(R u91 Z1592 91),(R Z2486 u80 80),Z3555⟩,⟨(R Z754 u80 80),Z1861,Z2700,Z3915⟩,⟨(R (R Z996 u28 28) u148 148),Z2048,Z2833,(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4008,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2903⟩,⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1256 u26 26) u27 27),Z2366,Z3321⟩,⟨Z618,Z1727,(R (R Z2591 u113 113) u122 122),Z3668⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z2766,Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1123 u94 94),Z2214,(R u57 Z3001 57)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4122,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,(R u125 Z1488 125),Z2389,Z3424⟩,⟨Z652,Z1758,Z2647,Z3767⟩,⟨Z880,(R u101 Z1934 101),Z2786,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4073 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1151 u151 151),(R u37 Z2281 37),Z3178⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4138,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1555,(R u16 Z2439 16),Z3500⟩,⟨(R u16 (R u7 Z707 7) 16),Z1831,Z2663,(R Z3899 u84 84)⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z2000 71) 101),Z2807,Z3972⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,Z1195,Z2341,(R u125 Z3251 125)⟩,⟨⟨Z493,Z4154,Z493,Z493⟩,Z1608,(R u57 Z2497 57),Z3598⟩,⟨(R u16 Z764 16),Z1867,(R u37 Z2712 37),Z3920⟩,⟨Z1032,Z2055,Z2839,(R Z3990 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1089,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 (R u91 Z1375 91) 92),Z2370,Z3325⟩,⟨Z626,Z1732,Z2607,Z3691⟩,⟨(R u1 Z830 1),(R u101 (R Z1904 u69 69) 101),Z2770,(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1127 u94 94),(R (R Z2220 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z367 71),(R Z4126 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1502,Z2401,Z3441⟩,⟨(R u16 Z668 16),Z1763,Z2651,Z3817⟩,⟨Z897,(R u101 Z1939 101),Z2792,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4077 u96 96),Z141,Z141⟩,(R u71 Z1169 71),(R u101 Z2304 101),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,Z1563,Z2464,Z3517⟩,⟨(R u7 Z719 7),(R (R Z1843 u44 44) u164 164),Z2667,Z3907⟩,⟨(R Z966 u84 84),Z2025,Z2813,Z3976⟩⟩,⟨⟨⟨Z292,Z4094,Z292,Z292⟩,Z1199,Z2346,Z3293⟩,⟨⟨(R Z519 u27 27),Z4158,(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,Z3611⟩,⟨(R u16 Z770 16),(R u37 Z1875 37),(R u101 Z2729 101),Z3924⟩,⟨(R Z1046 u5 5),(R u57 Z2074 57),Z2859,(R Z3994 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1098 u150 150),Z2170,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1448,Z2374,Z3373⟩,⟨Z632,Z1749,(R Z2616 u179 179),Z3743⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),Z2774,(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4065 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),Z2254,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z395 1),Z4130,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1510,Z2409,Z3449⟩,⟨Z696,Z1788,Z2655,Z3825⟩,⟨Z909,Z1958,Z2796,Z3964⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,Z1182,(R u125 (R u101 Z2322 101) 125),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u90 Z472 90),Z4146,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1578 u27 27),Z2482,Z3525⟩,⟨(R u71 Z742 71),Z1852,Z2685,Z3911⟩,⟨(R (R Z991 u28 28) u148 148),Z2031,Z2824,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4098 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2351,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R Z541 u76 76),(R Z4162 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2560,Z3635⟩,⟨(R u16 Z775 16),(R u37 Z1883 37),Z2754,Z3928⟩,⟨Z1053,Z2122,(R (R Z2881 u64 64) u184 184),(R Z3998 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4005,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2890⟩,⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1233 u84 84) u96 96),Z2361,Z3318⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1723,Z2583,Z3663⟩,⟨(R u16 Z782 16),(R u101 Z1891 101),Z2762,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1112,(R (R Z2194 u44 44) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1471 u61 61) u157 157),Z2382,Z3388⟩,⟨(R Z647 u69 69),Z1754,(R Z2643 u113 113),Z3754⟩,⟨Z871,(R u37 Z1915 37),Z2781,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4070 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),(R (R Z2275 u76 76) u124 124),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u65 Z415 65),Z4135,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1521 u26 26),Z2432,Z3489⟩,⟨(R Z703 u94 94),Z1817,Z2660,(R Z3896 u76 76)⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z2802,Z3969⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,Z1191,Z2336,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u90 Z485 90),Z4151,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u91 Z1597 91),(R Z2487 u80 80),Z3557⟩,⟨(R u16 Z759 16),Z1864,(R u37 Z2703 37),Z3916⟩,⟨Z1023,Z2049,Z2834,(R Z3987 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4009,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2158,Z2905⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2367,Z3322⟩,⟨(R Z620 u5 5),Z1728,(R (R Z2592 u113 113) u122 122),Z3670⟩,⟨(R u1 Z819 1),(R u101 Z1898 101),Z2767,Z3937⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1124 u94 94),(R (R Z2217 u105 105) u123 123),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u125 Z1489 125),Z2392,Z3425⟩,⟨(R u16 Z653 16),Z1760,Z2648,Z3810⟩,⟨Z883,(R u101 Z1936 101),Z2788,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4074 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1158 71),(R u37 Z2285 37),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,Z1556,(R u16 Z2444 16),Z3501⟩,⟨(R u16 (R u7 Z710 7) 16),(R (R Z1839 u44 44) u164 164),Z2664,(R Z3900 u84 84)⟩,⟨(R u91 Z954 91),Z2011,Z2808,Z3973⟩⟩,⟨⟨⟨Z289,Z4091,Z289,Z289⟩,Z1196,Z2342,(R u125 Z3253 125)⟩,⟨⟨Z497,(R Z4155 u124 124),Z497,Z497⟩,(R u16 Z1609 16),(R u57 Z2499 57),Z3599⟩,⟨(R u16 Z765 16),Z1868,(R u37 Z2716 37),Z3921⟩,⟨Z1034,Z2057,Z2841,(R Z3991 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1091,(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨(R u71 Z328 71),(R Z4111 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u91 Z1384 91),Z2371,Z3327⟩,⟨Z628,Z1734,Z2610,Z3694⟩,⟨(R Z833 u145 145),Z1905,Z2771,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1128 u94 94),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z386 u80 80),(R Z4127 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,Z1503,Z2404,Z3443⟩,⟨Z683,Z1765,Z2652,Z3820⟩,⟨(R u90 Z899 90),(R u101 Z1940 101),Z2793,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4078 u96 96),Z155,Z155⟩,(R u71 Z1172 71),(R u125 (R u101 Z2310 101) 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,Z1568,Z2466,Z3519⟩,⟨(R u7 Z722 7),(R (R Z1844 u44 44) u164 164),Z2674,Z3908⟩,⟨Z973,Z2028,Z2815,(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z293,Z4095,Z293,Z293⟩,Z1200,Z2347,Z3298⟩,⟨⟨(R u91 Z531 91),(R Z4159 u124 124),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1659,Z2541,Z3613⟩,⟨(R u16 Z771 16),(R u37 Z1876 37),(R u125 (R u101 Z2734 101) 125),Z3925⟩,⟨(R Z1049 u5 5),(R u57 Z2076 57),Z2862,(R Z3995 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4050 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1099 u150 150),Z2188,(R u57 Z2921 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4115,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1449,Z2375,Z3382⟩,⟨Z635,Z1750,(R Z2618 u179 179),Z3746⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1910 37),Z2776,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4066 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),Z2260,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1514,Z2411,Z3469⟩,⟨(R (R Z699 u80 80) u94 94),Z1791,Z2656,Z3854⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1962 7) 37),Z2797,(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,Z1183,Z2329,Z3211⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,(R Z1579 u27 27),(R Z2483 u80 80),Z3545⟩,⟨(R u71 Z745 71),Z1854,(R (R Z2697 u84 84) u124 124),Z3912⟩,⟨(R (R Z992 u28 28) u148 148),Z2033,Z2829,(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4099,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1206,Z2353,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u16 Z547 16),Z4163,(R u16 Z547 16),(R u16 Z547 16)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨(R u16 Z776 16),(R u37 Z1885 37),Z2755,Z3929⟩,⟨Z1054,Z2124,(R (R Z2884 u64 64) u184 184),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4006,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1072 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2892⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),Z2362,Z3319⟩,⟨Z605,Z1724,(R (R Z2588 u113 113) u122 122),Z3665⟩,⟨Z811,(R u101 Z1892 101),Z2764,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,(R (R Z2195 u44 44) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1472 u61 61) u157 157),Z2385,Z3390⟩,⟨(R Z649 u69 69),Z1755,(R (R Z2644 u113 113) u123 123),Z3756⟩,⟨Z876,(R u101 Z1932 101),Z2783,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),Z2276,(R u125 Z3155 125)⟩,⟨⟨(R u65 Z418 65),Z4136,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1526 u26 26),Z2434,Z3491⟩,⟨(R (R Z704 u80 80) u94 94),Z1818,Z2661,Z3897⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),Z2803,Z3970⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4088,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1193,Z2339,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u90 Z486 90),Z4152,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u91 Z1598 91),(R u57 Z2490 57),Z3559⟩,⟨(R u16 Z761 16),Z1865,(R u37 Z2706 37),Z3918⟩,⟨Z1025,Z2051,Z2836,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1083,Z2161,Z2906⟩,⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2368,Z3323⟩,⟨(R Z621 u5 5),Z1729,(R Z2593 u122 122),Z3689⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),Z2768,Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1125,(R Z2218 u105 105),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u125 Z1493 125),Z2394,Z3427⟩,⟨(R u16 Z656 16),Z1761,Z2649,Z3811⟩,⟨(R Z889 u26 26),(R u101 Z1937 101),Z2790,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4075 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1161 71),(R u37 Z2291 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z441,Z4140,Z441,Z441⟩,Z1557,(R u16 Z2450 16),Z3505⟩,⟨(R u16 (R u7 Z713 7) 16),(R (R Z1840 u44 44) u164 164),Z2665,Z3901⟩,⟨(R u91 Z958 91),Z2022,Z2810,Z3974⟩⟩,⟨⟨⟨Z290,Z4092,Z290,Z290⟩,Z1197,Z2343,(R Z3262 u123 123)⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,(R u16 Z1614 16),(R u57 Z2503 57),Z3602⟩,⟨(R u16 Z768 16),Z1869,(R u37 Z2719 37),Z3922⟩,⟨Z1041,(R u57 Z2067 57),Z2850,(R Z3992 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1094,(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2372,Z3328⟩,⟨Z629,Z1735,Z2613,Z3696⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),Z2772,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4063,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,Z2250,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,Z1504,Z2406,Z3445⟩,⟨Z685,Z1773,Z2653,Z3823⟩,⟨(R u90 Z907 90),(R u101 Z1941 101),Z2794,(R Z3960 u84 84)⟩⟩,⟨⟨⟨Z157,Z4079,Z157,Z157⟩,(R u71 Z1174 71),(R u125 (R u101 Z2316 101) 125),(R u125 Z3186 125)⟩,⟨⟨(R Z461 u26 26),(R Z4144 u124 124),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1569,Z2473,Z3522⟩,⟨(R u7 Z723 7),Z1846,Z2676,(R Z3909 u96 96)⟩,⟨Z980,Z2029,Z2817,Z3978⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4096,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1201,Z2348,Z3304⟩,⟨⟨(R u91 Z535 91),Z4160,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2547,Z3632⟩,⟨(R u16 Z772 16),(R u37 Z1879 37),(R u101 Z2742 101),Z3926⟩,⟨Z1050,(R u57 Z2080 57),Z2863,(R (R Z3996 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1100 u150 150),(R (R Z2191 u44 44) u171 171),(R u57 Z2922 57)⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1452,Z2376,Z3384⟩,⟨Z637,Z1751,(R Z2619 u179 179),Z3749⟩,⟨Z864,(R u37 Z1911 37),Z2777,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4067 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),(R (R Z2272 u76 76) u124 124),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u1 Z401 1),Z4132,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1515,Z2414,Z3470⟩,⟨(R Z700 u80 80),Z1799,Z2657,Z3866⟩,⟨(R Z913 u84 84),(R u37 (R u7 Z1971 7) 37),Z2798,Z3966⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,Z1184,Z2330,Z3231⟩,⟨⟨(R u90 Z476 90),Z4148,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u91 Z1590 91),(R Z2484 u80 80),Z3550⟩,⟨(R u71 Z746 71),Z1855,(R (R Z2698 u84 84) u124 124),Z3913⟩,⟨(R (R Z994 u28 28) u148 148),Z2034,Z2830,(R (R Z3984 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4100,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1212,Z2356,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u16 Z551 16),Z4164,(R u16 Z551 16),(R u16 Z551 16)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R u16 Z777 16),(R u37 (R Z1888 u5 5) 37),Z2757,Z3930⟩,⟨Z1056,Z2126,(R (R Z2885 u64 64) u184 184),(R Z4002 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1073 u69 69),(R (R Z2142 u58 58) u170 170),Z2896⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4105,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2365,Z3320⟩,⟨Z609,Z1726,(R (R Z2589 u113 113) u122 122),Z3666⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),Z2765,Z3935⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,Z2205,(R u57 Z3000 57)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4121,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,(R (R Z1473 u61 61) u157 157),Z2388,Z3415⟩,⟨(R Z651 u69 69),Z1757,(R (R Z2646 u113 113) u123 123),Z3757⟩,⟨Z877,(R u101 Z1933 101),Z2784,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),(R u37 Z2278 37),Z3158⟩,⟨⟨(R u65 Z424 65),(R Z4137 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1553,Z2435,Z3496⟩,⟨Z705,Z1822,Z2662,Z3898⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1999 71) 101),Z2806,Z3971⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,Z1194,Z2340,(R u125 Z3241 125)⟩,⟨⟨(R Z488 u76 76),Z4153,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1603 u96 96),(R u57 Z2493 57),Z3560⟩,⟨(R u16 Z762 16),Z1866,(R u37 Z2710 37),Z3919⟩,⟨Z1028,Z2054,Z2837,(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1087,(R (R Z2164 u105 105) u122 122),Z2907⟩,⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u91 Z1373 91) 92),Z2369,Z3324⟩,⟨(R Z623 u5 5),Z1730,Z2594,Z3690⟩,⟨(R u1 Z825 1),(R u101 Z1901 101),Z2769,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z364 71),Z4125,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1494 u89 89) u94 94),Z2398,Z3430⟩,⟨(R u16 Z664 16),Z1762,Z2650,Z3816⟩,⟨(R u90 Z895 90),(R u101 Z1938 101),Z2791,(R (R Z3957 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4076 u96 96) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R (R Z2299 u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u16 (R u7 Z714 7) 16),(R (R Z1842 u44 44) u164 164),Z2666,Z3902⟩,⟨(R u91 Z961 91),Z2023,Z2811,Z3975⟩⟩,⟨⟨⟨Z291,Z4093,Z291,Z291⟩,Z1198,Z2345,Z3292⟩,⟨⟨(R Z518 u27 27),Z4157,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u16 Z1620 16),(R u57 Z2506 57),Z3610⟩,⟨(R u16 Z769 16),(R u37 Z1873 37),(R (R Z2722 u61 61) u181 181),Z3923⟩,⟨(R Z1044 u5 5),(R u57 Z2070 57),Z2856,(R Z3993 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1097 u150 150),(R Z2169 u122 122),Z2911⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1447,Z2373,Z3372⟩,⟨Z631,Z1737,(R Z2615 u179 179),Z3742⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),Z2773,(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1132 7),Z2251,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z392 1),Z4129,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1509,Z2408,Z3446⟩,⟨Z687,Z1787,Z2654,Z3824⟩,⟨(R u90 Z908 90),Z1957,Z2795,Z3961⟩⟩,⟨⟨⟨Z158,Z4080,Z158,Z158⟩,Z1177,(R u101 Z2317 101),(R u125 Z3187 125)⟩,⟨⟨(R Z466 u26 26),Z4145,(R Z466 u26 26),(R Z466 u26 26)⟩,(R Z1574 u27 27),Z2475,Z3524⟩,⟨(R u7 Z725 7),Z1847,Z2679,(R Z3910 u96 96)⟩,⟨Z982,Z2030,Z2821,Z3979⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4097 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2349,(R Z3311 u124 124)⟩,⟨⟨(R u91 Z538 91),Z4161,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2551,Z3633⟩,⟨(R u16 Z774 16),(R u37 Z1880 37),Z2753,Z3927⟩,⟨Z1051,Z2117,(R (R Z2880 u64 64) u184 184),(R Z3997 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R Z1102 u150 150),(R (R Z2192 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z335 7),Z4117,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1469 u61 61) u157 157),Z2378,Z3385⟩,⟨Z641,Z1752,(R (R Z2641 u113 113) u123 123),Z3752⟩,⟨Z865,(R u37 Z1912 37),Z2778,(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4068 u96 96),Z88,Z88⟩,(R u7 Z1143 7),(R (R Z2273 u76 76) u124 124),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u1 Z405 1),Z4133,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1516,Z2415,Z3475⟩,⟨(R (R Z701 u80 80) u94 94),Z1813,Z2658,Z3868⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2799,Z3967⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4085,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1187,Z2332,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u90 Z483 90),Z4149,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u91 Z1591 91),(R Z2485 u80 80),Z3551⟩,⟨(R u71 Z749 71),Z1858,(R (R Z2699 u84 84) u124 124),Z3914⟩,⟨(R (R Z995 u28 28) u148 148),Z2035,Z2832,(R Z3985 u84 84)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4101,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1224,Z2358,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u16 Z557 16),(R Z4165 u124 124),(R u16 Z557 16),(R u16 Z557 16)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨(R u16 Z778 16),(R u101 Z1889 101),Z2758,Z3931⟩,⟨Z1058,Z2135,Z2886,Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
