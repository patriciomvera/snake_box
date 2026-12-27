import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2482636 : Store4 := (node (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 141302345474257) (lf 123157516910646)) (node (lf 117110136348821) (lf 549473243359428634) (lf 9298240007367613317292) (lf 117110136348821)) (node (lf 35736342732825) (lf 125907571875973) (lf 140203773386943) (lf 35736342732825)) (node (lf 1384489) (lf 6308945942) (lf 1245208) (lf 1384489))) (node (node (lf 1188989886728896521) (lf 132504104607919) (lf 129757943210148) (lf 123158187999296)) (node (lf 1253401) (lf 12953428125) (lf 1144046262788341934) (lf 1253401)) (node (lf 106113677861009) (lf 128107668971721) (lf 3178761) (lf 106113677861009)) (node (lf 128105521160329) (lf 14967087323) (lf 126454307012636) (lf 128105521160329))) (node (node (lf 11678236816) (lf 29140480991253) (lf 132506789388457) (lf 139651399532616)) (node (lf 7969822190145161576596) (lf 35738356211743) (lf 8892402629997261095088) (lf 7969822190145161576596)) (node (lf 99517145063587) (lf 13758931085) (lf 3195173) (lf 99517145063587)) (node (lf 129205167022243) (lf 139103322218709) (lf 138549740404776) (lf 129205167022243))) (node (node (lf 29139004497941) (lf 12282290327) (lf 139104396091627) (lf 29139004497941)) (node (lf 2214846491) (lf 1581121) (lf 2072701) (lf 2214846491)) (node (lf 8412526040113556504708) (lf 1080987069898653840) (lf 3244381) (lf 8412526040113556504708)) (node (lf 7449485359) (lf 140202833862875) (lf 105565196386356) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 9445746397716005191888) (lf 105565599039546)) (node (lf 47830836387863) (lf 12953542829) (lf 69826438291503) (lf 47830836387863)) (node (lf 35736342700049) (lf 1026932878649892996) (lf 141304359002305) (lf 35736342700049)) (node (lf 26391030841380) (lf 123709622509781) (lf 138548666662936) (lf 26391030841380))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 1892455) (lf 139650862661696)) (node (lf 17593863946260) (lf 16980025517) (lf 62129856946225) (lf 17593863946260)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 3178765) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 53332555767837) (lf 94569274638376) (lf 8560118005452542083208))) (node (node (lf 3288604689) (lf 29140413874196) (lf 1049465172316979368) (lf 138552693194836)) (node (lf 87421711769747) (lf 69823216705591) (lf 1007667) (lf 87421711769747)) (node (lf 125906229436579) (lf 1712209) (lf 3260711) (lf 125906229436579)) (node (lf 59926672416811) (lf 139103053717709) (lf 102266124582956) (lf 59926672416811))) (node (node (lf 1243039678521868309) (lf 101717107974297) (lf 139104127639725) (lf 1243039678521868309)) (node (lf 4228112407) (lf 4362469408) (lf 68727664902236) (lf 4228112407)) (node (lf 56628540153895) (lf 696340) (lf 3285391) (lf 56628540153895)) (node (lf 11879702699) (lf 140202833862815) (lf 123157382692916) (lf 11879702699)))) (node (node (node (lf 13221601413) (lf 35737416572945) (lf 9445746397715736690848) (lf 125356808634426)) (node (lf 87421443301523) (lf 12550840477) (lf 140203907735787) (lf 87421443301523)) (node (lf 88521357631641) (lf 15436792007) (lf 141304224686305) (lf 88521357631641)) (node (lf 92919941079177) (lf 119311441666201) (lf 100066027552796) (lf 92919941079177))) (node (node (lf 147336437301261) (lf 132503030800529) (lf 7382818854) (lf 1835104)) (node (lf 88520954929289) (lf 1135009372759752860) (lf 508967238280806448) (lf 88520954929289)) (node (lf 1351717) (lf 1925325) (lf 3260687) (lf 1351717)) (node (lf 163831125229611) (lf 1567320846489067548) (lf 105564391079976) (lf 163831125229611))) (node (node (lf 11879456905) (lf 34638307581975) (lf 130857723322538) (lf 138552827412566)) (node (lf 981871590655615122) (lf 106115691405471) (lf 2089143) (lf 981871590655615122)) (node (lf 99517145063557) (lf 132506252353741) (lf 3260721) (lf 99517145063557)) (node (lf 11879686315) (lf 9298167940976811278492) (lf 123156845821996) (lf 11879686315))) (node (node (lf 117108525670547) (lf 106115288703145) (lf 139104396091597) (lf 117108525670547)) (node (lf 14966595743) (lf 141300197744817) (lf 140754468831452) (lf 14966595743)) (node (lf 1324114369164197927) (lf 119311307415701) (lf 3187075) (lf 1324114369164197927)) (node (lf 11745452199) (lf 53332555735073) (lf 138550545711156) (lf 11745452199)))) (node (node (node (lf 1122313) (lf 106114751783085) (lf 7248584740) (lf 139650460008506)) (node (lf 118208171548823) (lf 16980074653) (lf 140203773485231) (lf 118208171548823)) (node (lf 88521223381137) (lf 598024) (lf 1157564759124345056) (lf 88521223381137)) (node (lf 128104447402121) (lf 123709622395033) (lf 116558702215196) (lf 128104447402121))) (node (node (lf 148437157003280) (lf 3959857203) (lf 128108608659625) (lf 2064508)) (node (lf 101715094446217) (lf 35738356244527) (lf 141303419347121) (lf 101715094446217)) (node (lf 55528894341157) (lf 14832771277) (lf 3227927) (lf 55528894341157)) (node (lf 129204227498147) (lf 139103053766869) (lf 117659019165736) (lf 129204227498147))) (node (node (lf 7674638256168252833928) (lf 34088551759894) (lf 68727060930605) (lf 138553901154406)) (node (lf 51129505521685) (lf 140200686117047) (lf 8523849851) (lf 51129505521685)) (node (lf 125905692565637) (lf 132505178546321) (lf 3350935) (lf 125905692565637)) (node (lf 8707655931444491223180) (lf 53332690001951) (lf 138550008840236) (lf 8707655931444491223180))) (node (node (lf 117108525703317) (lf 864792845495992488) (lf 139104127590573) (lf 117108525703317)) (node (lf 1318945) (lf 117111747322053) (lf 69827176546398) (lf 1318945)) (node (lf 100617059377319) (lf 120960776315028) (lf 92369177608216) (lf 100617059377319)) (node (lf 16040452263) (lf 123710025212113) (lf 1490998) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 62125695688749) (lf 141302345474209) (lf 125356540198966)) (node (lf 117110136283269) (lf 12819325099) (lf 1957999) (lf 117110136283269)) (node (lf 53328528777241) (lf 125908377247941) (lf 1153061708313116862) (lf 53328528777241)) (node (lf 26940786663461) (lf 712726) (lf 116558433779736) (lf 26940786663461))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 127558718357668) (lf 125357211287616)) (node (lf 18143619768341) (lf 16980123821) (lf 1144045712696983726) (lf 18143619768341)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 3227913) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 122060556427418) (lf 131951865233436) (lf 6789194545579406164104))) (node (node (lf 2214731785) (lf 3557179428) (lf 128108474212521) (lf 117661971955796)) (node (lf 7969822186296669536392) (lf 69823350956087) (lf 9445818464107209818288) (lf 7969822186296669536392)) (node (lf 125905424130211) (lf 15906611405) (lf 3227941) (lf 125905424130211)) (node (lf 837765199746654370) (lf 123709890928797) (lf 139649252048936) (lf 837765199746654370))) (node (node (lf 46731190542357) (lf 855785096552431766) (lf 132507057873069) (lf 46731190542357)) (node (lf 2214846487) (lf 4362584112) (lf 68727732019293) (lf 2214846487)) (node (lf 8412526040113757855876) (lf 1744981) (lf 3277151) (lf 8412526040113757855876)) (node (lf 4228243495) (lf 123710025195679) (lf 1474612) (lf 4228243495)))) (node (node (node (lf 11074084997) (lf 62125695672361) (lf 8302034753247350751392) (lf 1523770)) (node (lf 47832447000599) (lf 12953542813) (lf 1648379043718676526) (lf 47832447000599)) (node (lf 53330676293657) (lf 1026937276964839556) (lf 141304358904033) (lf 53330676293657)) (node (lf 26391030841352) (lf 119311441764553) (lf 92369446043676) (lf 26391030841352))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 901223) (lf 1638472)) (node (lf 17593863946248) (lf 16980025501) (lf 62129722499121) (lf 17593863946248)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 3162383) (lf 11476967587)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 98967321215016) (lf 8560118009301034123400))) (node (node (lf 5436088337) (lf 3557064724) (lf 1080992019110232232) (lf 139652204838996)) (node (lf 102815008776339) (lf 96114251522628260181950494) (lf 999474) (lf 102815008776339)) (node (lf 99517413531813) (lf 62128917192777) (lf 3309863) (lf 99517413531813)) (node (lf 26941055082509) (lf 121510330736797) (lf 1409068) (lf 26941055082509))) (node (node (lf 86321931657363) (lf 106115288719529) (lf 139104396091621) (lf 86321931657363)) (node (lf 6375596055) (lf 12953575601) (lf 8389492828) (lf 6375596055)) (node (lf 56628540203047) (lf 6174711828) (lf 3309935) (lf 56628540203047)) (node (lf 11879702695) (lf 1144036915530088606) (lf 125356405981236) (lf 11879702695)))) (node (node (node (lf 11074183301) (lf 62126769446953) (lf 9445746396616225063072) (lf 126456320278586)) (node (lf 100615582834835) (lf 16980074677) (lf 132507192090799) (lf 100615582834835)) (node (lf 106113677910169) (lf 1646665) (lf 141304224686273) (lf 106113677910169)) (node (lf 128104447402149) (lf 123709622493385) (lf 102265050841116) (lf 128104447402149))) (node (node (lf 918820095555379332) (lf 132504104607889) (lf 1071984270166769830) (lf 1867876)) (node (lf 119307817394327) (lf 1135012671294636188) (lf 62129789599792) (lf 119307817394327)) (node (lf 29140078370853) (lf 1925339) (lf 3293455) (lf 29140078370853)) (node (lf 96218878664867) (lf 123709890978005) (lf 1376296) (lf 96218878664867))) (node (node (lf 14026940553) (lf 34088551858214) (lf 1941613) (lf 139652339056726)) (node (lf 1286173) (lf 140200686117051) (lf 1892567) (lf 1286173)) (node (lf 125906229469349) (lf 132505178579089) (lf 3195187) (lf 125906229469349)) (node (lf 11611185293) (lf 9298154428528259072156) (lf 125355869110316) (lf 11611185293))) (node (node (lf 117110136283283) (lf 106115288703129) (lf 139104396091565) (lf 117110136283283)) (node (lf 10671579287) (lf 12953526433) (lf 2089087) (lf 10671579287)) (node (lf 96218610196643) (lf 121510330671253) (lf 3195259) (lf 96218610196643)) (node (lf 12819226795) (lf 53332622934048) (lf 139650057355316) (lf 12819226795)))) (node (node (node (lf 40134926016521) (lf 132503030849709) (lf 827428) (lf 1572928)) (node (lf 118209782161559) (lf 12953493677) (lf 1144046262788374758) (lf 118209782161559)) (node (lf 106113677893785) (lf 5369307144) (lf 1157564759124213952) (lf 106113677893785)) (node (lf 97318121808009) (lf 1008925627905638600) (lf 117658213859356) (lf 97318121808009))) (node (node (lf 1302673) (lf 3959873587) (lf 132506789404873) (lf 2080894)) (node (lf 119307280490633) (lf 35738356244511) (lf 132506789224625) (lf 119307280490633)) (node (lf 1315106069726691365) (lf 15906513101) (lf 3277079) (lf 1315106069726691365)) (node (lf 129205167038635) (lf 121510733455517) (lf 123156577386536) (lf 129205167038635))) (node (node (lf 10134659219) (lf 279253416822489110) (lf 68726792429613) (lf 138554572243056)) (node (lf 414348759850450956) (lf 140200686117039) (lf 8389615675) (lf 414348759850450956)) (node (lf 125906229436549) (lf 132506252353681) (lf 3178833) (lf 125906229436549)) (node (lf 3288719403) (lf 69825364418591) (lf 139649520484396) (lf 3288719403))) (node (node (lf 99516071190661) (lf 279255615845777434) (lf 130307497500845) (lf 99516071190661)) (node (lf 35736342749213) (lf 125907840344261) (lf 69827176546366) (lf 35736342749213)) (node (lf 127005875314855) (lf 118761551593620) (lf 98966247473176) (lf 127005875314855)) (node (lf 16040583343) (lf 123710025212065) (lf 109963377180726) (lf 16040583343))))) (node (node (node (node (lf 1335443) (lf 35737416622121) (lf 141302345441489) (lf 131953610063926)) (node (lf 7822230220957683957892) (lf 104466155389082) (lf 69826572574823) (lf 7822230220957683957892)) (node (lf 35736342732817) (lf 125908377182341) (lf 141304359002353) (lf 35736342732817)) (node (lf 22542605918217) (lf 6308945942) (lf 117657945423896) (lf 22542605918217))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 129757741613220) (lf 131954281152576)) (node (lf 13745439023113) (lf 16980123805) (lf 1974385) (lf 13745439023113)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 3293449) (lf 123708011454617)) (node (lf 8560118009301034123428) (lf 1810525) (lf 138548935098396) (lf 8560118009301034123428))) (node (node (lf 3288473609) (lf 3557179412) (lf 132506789159081) (lf 125358553464916)) (node (lf 7969822190145161576584) (lf 69823350956079) (lf 9445818464106941382832) (lf 7969822190145161576584)) (node (lf 99517413499043) (lf 14832738445) (lf 3309861) (lf 99517413499043)) (node (lf 1053944579064422562) (lf 139103322218701) (lf 98967589650476) (lf 1053944579064422562))) (node (node (lf 46732801155093) (lf 106115288719541) (lf 139104127639781) (lf 46732801155093)) (node (lf 4228128799) (lf 4362584096) (lf 8389607532) (lf 4228128799)) (node (lf 1368103) (lf 753749) (lf 3318163) (lf 1368103)) (node (lf 7449468967) (lf 140202833862871) (lf 116560312827956) (lf 7449468967)))) (node (node (node (lf 10000375941) (lf 35737416605713) (lf 9445746397716005191840) (lf 116560715481146)) (node (lf 47832447049751) (lf 16980123835) (lf 1648386740367253550) (lf 47832447049751)) (node (lf 53330676293649) (lf 14362935495) (lf 141304358904001) (lf 53330676293649)) (node (lf 26391030824968) (lf 119311441764505) (lf 94568469331996) (lf 26391030824968))) (node (node (lf 900803498022609028) (lf 106114751733905) (lf 7382818854) (lf 1736788)) (node (lf 17593863929864) (lf 16979959965) (lf 62129789829200) (lf 17593863929864)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 3211535) (lf 11476983971)) (node (lf 8560118009301034107016) (lf 68725718556701) (lf 100066832859176) (lf 8560118009301034107016))) (node (node (lf 5436219409) (lf 101167217803412) (lf 16040960235) (lf 125358687682646)) (node (lf 120407194820755) (lf 106115691405495) (lf 2089191) (lf 120407194820755)) (node (lf 95119098552453) (lf 53331750363153) (lf 3195179) (lf 95119098552453)) (node (lf 59926672416805) (lf 139103053717661) (lf 116559775957036) (lf 59926672416805))) (node (node (lf 99516071190675) (lf 106115288719513) (lf 132507057823949) (lf 99516071190675)) (node (lf 6375858207) (lf 12953575585) (lf 17249050861) (lf 6375858207)) (node (lf 1324087980348211239) (lf 6174711828) (lf 3342703) (lf 1324087980348211239)) (node (lf 12819243183) (lf 1843297) (lf 126455917625396) (lf 12819243183)))) (node (node (node (lf 13221666949) (lf 62126769446929) (lf 1876069) (lf 131953878499386)) (node (lf 118207768879251) (lf 12550774941) (lf 140203907735783) (lf 118207768879251)) (node (lf 123705863954585) (lf 655433) (lf 141304224555201) (lf 123705863954585)) (node (lf 97318121824393) (lf 123709622493337) (lf 105563585773596) (lf 97318121824393))) (node (node (lf 918828892453707908) (lf 7084346957107568115856) (lf 132506789404901) (lf 1884262)) (node (lf 119307280507017) (lf 1564735) (lf 62129655382064) (lf 119307280507017)) (node (lf 55528357437477) (lf 15705260236) (lf 3326223) (lf 55528357437477)) (node (lf 129204361732267) (lf 139103322218715) (lf 109962437656616) (lf 129204361732267))) (node (node (lf 11879587985) (lf 34088551858198) (lf 68727060930661) (lf 131956697071716)) (node (lf 18143888236565) (lf 106115691372719) (lf 1892535) (lf 18143888236565)) (node (lf 125905424130181) (lf 132506252353737) (lf 3277107) (lf 125905424130181)) (node (lf 15906218149) (lf 1826911) (lf 126455380754476) (lf 15906218149))) (node (node (lf 86321931657349) (lf 101716973658265) (lf 132507057627309) (lf 86321931657349)) (node (lf 12819095703) (lf 17248559281) (lf 69827243663455) (lf 12819095703)) (node (lf 100616656707747) (lf 120960776315076) (lf 3219847) (lf 100616656707747)) (node (lf 16040452267) (lf 53332488618016) (lf 102266795671606) (lf 16040452267)))) (node (node (node (lf 40134926082057) (lf 106114751783081) (lf 130307766132901) (lf 109964048269376)) (node (lf 100615985488019) (lf 12953493661) (lf 1080995317913796782) (lf 100615985488019)) (node (lf 123705863938201) (lf 5369307144) (lf 3187075) (lf 123705863938201)) (node (lf 128104984289445) (lf 977398781112287384) (lf 123155772080156) (lf 128104984289445))) (node (node (lf 1433745) (lf 1378133375436881971) (lf 132506789404841) (lf 131954818023496)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 9445818464107210014928) (lf 6789122479188201341064)) (node (lf 1315106070263595045) (lf 14832738501) (lf 3178785) (lf 1315106070263595045)) (node (lf 102816082649251) (lf 139103053766813) (lf 125355600674856) (lf 102816082649251))) (node (node (lf 84672462880915) (lf 105015642742935) (lf 1639371844329701420) (lf 139654083887216)) (node (lf 14832378013) (lf 140200686117023) (lf 8523833403) (lf 14832378013)) (node (lf 6641602578041397330052) (lf 1008921229187940496) (lf 3293521) (lf 6641602578041397330052)) (node (lf 3288719399) (lf 1576329145188270110) (lf 100067638165556) (lf 3288719399))) (node (node (lf 117108257235077) (lf 549473243359494186) (lf 139104127393965) (lf 117108257235077)) (node (lf 35736342749209) (lf 125908377215173) (lf 69827176415294) (lf 35736342749209)) (node (lf 819750800968704162) (lf 120960574849172) (lf 100065759117336) (lf 819750800968704162)) (node (lf 8781505959783715651750) (lf 123710025113761) (lf 116560447045686) (lf 8781505959783715651750))))) (node (node (node (node (lf 10872832132) (lf 62126769446959) (lf 123709622460577) (lf 138550679928886)) (node (lf 1237015) (lf 12953542837) (lf 62129856897071) (lf 1237015)) (node (lf 53330676293661) (lf 954875284611965060) (lf 141304359002337) (lf 53330676293661)) (node (lf 26940786647049) (lf 999917878962077846) (lf 131951596797976) (lf 26940786647049))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1062977070777794724) (lf 138551351017536)) (node (lf 18143619751945) (lf 12148121757) (lf 62129856946257) (lf 18143619751945)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 3326217) (lf 123708011454609)) (node (lf 8560081976655523119240) (lf 68725987057749) (lf 139648446742556) (lf 8560081976655523119240))) (node (node (lf 5435957257) (lf 29140413874196) (lf 1080992019110461640) (lf 131955623329876)) (node (lf 7969822190145161560200) (lf 69823350956063) (lf 9445818463007429755056) (lf 7969822190145161560200)) (node (lf 125905692565667) (lf 15906480269) (lf 3227943) (lf 125905692565667)) (node (lf 1417261) (lf 139103322218653) (lf 100067101294636) (lf 1417261))) (node (node (lf 46732801187861) (lf 101717107974313) (lf 130307900350637) (lf 46732801187861)) (node (lf 6375612447) (lf 35738289045536) (lf 8389607516) (lf 6375612447)) (node (lf 56628003282983) (lf 6174711828) (lf 3195245) (lf 56628003282983)) (node (lf 7449600047) (lf 123710025162911) (lf 117659824472116) (lf 7449600047)))) (node (node (node (lf 11074117765) (lf 62126769446957) (lf 9445746397716005126304) (lf 117660227125306)) (node (lf 1252030385236410391) (lf 12550840493) (lf 132507192090855) (lf 1252030385236410391)) (node (lf 87046200935750735069642768) (lf 15436677319) (lf 141304358772929) (lf 87046200935750735069642768)) (node (lf 97318121824421) (lf 123709622509721) (lf 98966515908636) (lf 97318121824421))) (node (node (lf 900812294115631236) (lf 132504104607913) (lf 843814) (lf 1753174)) (node (lf 84122774184073) (lf 864793395117523100) (lf 62129789829168) (lf 84122774184073)) (node (lf 93469629776035) (lf 1794253) (lf 3244303) (lf 93469629776035)) (node (lf 1400875) (lf 1567305453124878364) (lf 102265856147496) (lf 1400875))) (node (node (lf 10805715081) (lf 1499191) (lf 16040943787) (lf 131955757547606)) (node (lf 837756402579759250) (lf 106115691405487) (lf 2089175) (lf 837756402579759250)) (node (lf 125905692598437) (lf 1513271053890756624) (lf 3178801) (lf 125905692598437)) (node (lf 216197523944275980) (lf 139103053652125) (lf 117659287601196) (lf 216197523944275980))) (node (node (lf 117108257235091) (lf 101717107875993) (lf 132507057823917) (lf 117108257235091)) (node (lf 12819112095) (lf 17248559295) (lf 17249050845) (lf 12819112095)) (node (lf 1324114368627277863) (lf 121510599237829) (lf 3252619) (lf 1324114368627277863)) (node (lf 16040468655) (lf 53332690051105) (lf 131953475846196) (lf 16040468655)))) (node (node (node (lf 13221798021) (lf 91882494582086001678942224) (lf 884837) (lf 138550948364346)) (node (lf 100615985504407) (lf 16980074669) (lf 140203907735727) (lf 100615985504407)) (node (lf 123708011454623) (lf 5369307144) (lf 141303419248833) (lf 123708011454623)) (node (lf 101716168335497) (lf 119311307448473) (lf 1277980) (lf 101716168335497))) (node (node (lf 385055) (lf 3691421747) (lf 128108608659657) (lf 1966192)) (node (lf 88520954912905) (lf 35738356244535) (lf 141303419347177) (lf 88520954912905)) (node (lf 55528894308389) (lf 14027432133) (lf 3227925) (lf 55528894308389)) (node (lf 102815948431523) (lf 123709890977949) (lf 116559507521576) (lf 102815948431523))) (node (node (lf 14027202705) (lf 30239925518358) (lf 62129722662957) (lf 139653278580836)) (node (lf 51129505521691) (lf 106115691372703) (lf 1761463) (lf 51129505521691)) (node (lf 125906229502117) (lf 123709085524113) (lf 3277119) (lf 125906229502117)) (node (lf 15906218125) (lf 69825498701911) (lf 131952938975276) (lf 15906218125))) (node (node (lf 99516339658901) (lf 106115288604825) (lf 139104127590605) (lf 99516339658901)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 69826438225983) (lf 14966841503)) (node (lf 127004935774371) (lf 990910679573102740) (lf 3342715) (lf 127004935774371)) (node (lf 12819226791) (lf 123710025212121) (lf 105565330604086) (lf 12819226791)))) (node (node (node (lf 1188972293469110281) (lf 132503030849705) (lf 129757943210180) (lf 116561118134336)) (node (lf 963870386419851410) (lf 16980123829) (lf 1144046262788374702) (lf 963870386419851410)) (node (lf 123708011454621) (lf 128107132035269) (lf 3350935) (lf 123708011454621)) (node (lf 128104984289417) (lf 1008925627905540248) (lf 125354795368476) (lf 128104984289417))) (node (node (lf 1433759) (lf 1482805) (lf 132506789388489) (lf 138551887888456)) (node (lf 7969714099905612644488) (lf 35738356211759) (lf 9445818464107210014896) (lf 7969714099905612644488)) (node (lf 95119098552483) (lf 15906480325) (lf 3277089) (lf 95119098552483)) (node (lf 129204361715875) (lf 123709890928845) (lf 131952670539816) (lf 129204361715875))) (node (node (lf 1220629) (lf 12819292311) (lf 132507057873125) (lf 139654889193596)) (node (lf 10537312397) (lf 7084410014100092207262) (lf 1702429936701104186) (lf 10537312397)) (node (lf 8412526040113757855906) (lf 1080978823225868432) (lf 3195229) (lf 8412526040113757855906)) (node (lf 4228259887) (lf 123710025195735) (lf 102266661453876) (lf 4228259887))) (node (node (lf 117110136316053) (lf 549473243359494170) (lf 9298240007368016167084) (lf 117110136316053)) (node (lf 53330676293663) (lf 117111478853765) (lf 69826371108926) (lf 53330676293663)) (node (lf 1035927981531652258) (lf 770135) (lf 102264782405656) (lf 1035927981531652258)) (node (lf 1450033) (lf 123709890961617) (lf 117659958689846) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2482636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17cc3dc84f08f7b0aac2cb47ad8f5a163c15287a50bc11eb63d287ac8f731dc42f484530f7a178415185c5041612d41a4840f09a21ee23dec77104260b8c26882b70bb91eee08582e88f730f542f485dd07ca1dcc2f3459d8b3a182a3dbc13708311ed607480a88b3b16742c047a7847209fa3cac10705c916763ca836900c61e9c2ce87b38f3a1eb43d7c2bd0ae1145628a86308b3b0aac2ce85070b4d1e9e03187a70f5e1eb23d8c4cb047617e23d7c2bd0ced1eae23985ca8f4f1e9c3d547ad853e0aac2ca47ab8c361ea6284863a8f4f018c08582e904121e723cbc2bb01fa1e5a3cec2a90556163223cc4790ca91e5e10982e68f2b1e543cb879d0cf217cc28385050bd217bc3d2c10b0f47084c17447a181fa0aec172479f840a0ae4171479d8cf21e62314c79b0c521414312479b8a12144c32e47998be614242f0479780ca178a3cac5e30f27137411c84ca8f23039407384fc8f1f11e42e5478d857a1df23c5c18308351e2624284f88abb15742a5478785f610dc20f4785857a1c023c1c2c5058e14ba3c0c58d0ade167a3bfc44d09390db6031836c839f13740e7477d89ba1dda3bdc1cf0bfd1de60f7849c8eef121427d457782d210ba2bac47d08d20cd22b9c065048915c610482e28adf04d420c4567841e12d21a1c4530831095e09a818c8173069c05c81a4832f059412b8087017e065c06040cb86860cfc1be402380460162048c091019601722b2c23704a9156611b82528a4f156429340398aca00e22aec5650ab914962b285248a8f15bc2a345438ade150a29cc56f0a7114de2b785368aa715d42a945338aea14ca2afc5750acd15562ba855e8a5715c429544df8aee137a2a9c57309bd08f62aa823c8a67154c11e40398a6600e2295c52b007114be29780388dc3141437046c584761b12350c26b0d411dd61a484b28ed71dac3b4c3ad0ed11dae3b585968ee7022c1c045318a6200e23b8c0650cf115a61d3836483db0d2418a405580aa07b210dc22b0436010223dc47b08ce0cd22a8c39906aa102a29fc5510ad214fa3b7c0270e8e031c1a2800d00691db601580c68ed70a8430d476980ce1cc229ec0390a5615c429e4767890a10c22a0c5750a811d960b282528a6315a4298476384a20e0a3b0c6a90c151d7e11b86f28ebb11d426143d381a60f4a33dc2370cf51d6e26d86148eb30e9439b475787ae0dfa3aac4c5098e0d0c22683348ea70cf419c83228ea30b5c16a80408e9f04e409985bc8e9b04cc388469f845a1a7a3a5c05f06cd1d2604d80c48e5700ec013872a8e8f009c02c474580ce091239cc7390b651d0e1d283648e83116431b473f88b213aa39ec155000d1cee36182428e731b0c340473789b2139a39ac3a506cd1cce11782f68e631b0c122472f89b213f2396c1dd04a51cae06280c700b6027a394c02b03551c9e04383828a4715bc29146a388e213c205bc26b0d45013e0278009016e00b2019c34500651c9603383668e47136c390c3ab09cd1c7e22684c48e3b08dc12b471b87720e8a38cc34d06351c5e131819104991c5603a806b000d1c4e1d383668e2308dc12142278116095210cc22704320102387c10307e91c3610782e88a5b14b401c470b841e1c12384c20905d11c1e15a82f681ef03dc1f54705820e0ba2381c43508411c0608082e48dff019c1b646fd88721082058c0b103451bee0b2842e8df307c409681c48def08e434046d588721b5237ac34b06351bce0b482528de3116433546ef87720df20b1c0650495057e0af800302c51bb6090822d04ee0bda375c039059614c42b485568dd3115427246e781e2015402046e586060cd2371c155060a108a370c4910dbf118425e46dd812e010236dc0f905c91b6609882428daf0b0c17146d582861082369c21f00811b4622f841e846708cc11080408d9f1184238833489ff12141eb84fe8d9b08e412146cb89b21392334c4850cd106160c2816c808f0c6402383148223044402046c980ca0da2363c4dd04f91b1616482548d87132427346c183ee06aa35fc2fd083d12b624284ac8d7b054c12642d180f20f341bc42cf859e0b420e7c3d709f906c60d881ce8d770d541cc84128d730b6c16e80408d6f06ac09481ac8d6b050c0d446b388f21082358c46b08411abe0a5822503591ab619f833d09e11aae26c845b09c91aa626d84e68d4f0bf42114247846e091a168c2d100811a8e0bc86a28d4b05d413141ed83da03bc02046a385aa098a350c21d02f206aa34fc21d00810cde1958329066e0c2a1b6c3a906d91a761cb806f018515362ba854c8d3701bc003469984e609d42d845498ad21522345c4650d151a5e03980068d2b1a341264693870e134c187469187ae0e02347c10105d11a360a4815b000d020e0398083000d1a2e23b83348d13114c272468780de0de228ec4230a3a1082290c3ad09cd147619f8306815700640554021807214ac28e8521004114d60b2842c8a3f00e428f85348d0b044c09080408d070eac1f946818266090a33fc139048519f62378157084119ee09b82428cf308e4122467782160b9233ac153088208c40d68053098d19ce11b82448ce30ee4337c3c9066919b601d803d05bd19ae26d84e48a9f00e410b852b0ae2153a0bdc43d02f606aa334c1690859199e04583828ccb0bf41ba4663841e0b8a330c141000d) (q (ReplayFast.packedGroup 6 0x17a21d3c3a70b3b0e3444a401180220c221d3c6310b66186c1d388b310750e9e2e183a70ae20a9c2e643a785560e9c2ce45c38c3618b42e1888c91d3012c29e48e785860af42fa48e5904a005c1bd48e38836195a470c1390495237613786b511ba0cda35ac02b004a01fc1268153104919863dc80c6866f01fc12688370cc10ca613788dd06520cdc13786b491bf054c220824d00f6147246ec06d0126030a42fc2fd08860ca235ac6b510bd236e09c841a91b30a5c2e248d78fca168a1c0c1af025d03a6074838091ab1e542cb48d3855a1712468c2ad0b95176614785d8919f135431a48cd84121722465c2fd087e0c8a464c3a70b81231e14c858e918b10fc35f48c38cf2182a460c133117f0a5c2e548bd86920fd245dc2970b1922e62e086f70c2d22ce459863a8cbb197441485da916f0b941718049040214f245ac3a906c90446149860a80eb009403a8119022202f208cc027023202f2459c63111631d5c457c4d70c5d22b61f782e48b3b0b8c153859c915713dc21548a985c60b94108853c914f204c32448a5831a228e021853c91431bfc321489f88d610fc210489d857a182a3edc06d0fb5226e39b85c10c2e1ebc2ec489981f6041429748978eae16e244ac7570c5d224e1048704911f0cf444545c3855a0a6444785f30b86176c37b8618911f182c26e82bd10b6223c27e489182ca07fc0c4488f87de0d92446c3a70c71222e2e9846b060e005c38148898a46007e18c8047003d221e22b8416910b1934441c8290b9d2206142862a8637084c38240bf80be0c6c05f4159860a056421247f5887a1fd2359c14f0d650bee17d842290ff0afc10382e280af015c25f46b582ea1ad243ec465084921ee00c831887970d8c33883ca90f31b9421148778f92182a43ac3a50d5121ce1e4847709e121c609b86cc90df0bfc1bb486d803a0c62435c5050f5921a617c833490cf07fc1a484c690cb199c1ee401586ea00541bc486380a6015c0d54861871619922b7c4570add217e180800688e711cc2ec846f0cb5217617e8376879719241e585a490b70af41724859841e215e15b82e290ab042c3864853821a0c7610a82e882fb010c18e412d825a05f2428c0f900c9213e0a986b0909b09a4126484b8266092a424c2090f75211e086851e907f08ec41f48458882054c3fc484386d218b2420c7430b6d103e20786308ef717bc3bb85ec8e331dec300401b80361c6241fc2c904a50cee262833b097d15ae01c856a8f031094210833d0f0120f622f842090770b0c2fc453d8a7a043a418c3b909e1120613b8027017911fe23f833109011fee13588308f9308e43e445d388d61fea239c4730ba502460378090907307cc0fd845085730b8c17482b9021a14ba41bc07b02a2093241ac2fd06f502a604580a8850b0d2c18a40f3813e0312068c28501e60342419c2fd0886107a038c071000d20be41785f090631a840bc821d1062002c0d24831807a00b43504817902e00b40d4482f854617121a6c34d021a0fd2416c6ab0b1120ae00a83069053115c40648278b360a842e743cb87960eec19a482586f60de419e8308904711643654489858a122427d482182aa06b2258c48309611a5e34b8378903f115420c481d805606b2017c02f0189206e0608009018920661d68366902f069402881a8902b019c0308582902713643904811858613f2407c1330b59203609c8418901708dc33f469d81261a72404c3ab100f018439848058272116c401c24309921392400c4570b911ffe137809701891ff602f824a8ff710d420f47f9845e09c40d247f787aa0dfa3fac225097d1fb612287ed09cd1fce22a8416830708dc17182530306090a3f8c211021a0ba23f7c06104951fb602f83a506f11ede22a87b68fd7120c29a47e98012004c0d447e782061a0a3f2c48508551f8e1d284e68fc301fc12647db80f6001a294c7db083d00c6295852900611f7e03f83788637006418d47dd87720de23edc017060d1f6607883ea8d3701f434d40a9820602a23ebc08707aa1a4a358c4410d611f562fa84db0c0d0346142828b01a11f4e16086d381fe0b92118c2310da51f4626e86168f9f129c18a47cd826e106a3e5c37506f2005418447c980c209123aec4c909f507060e0812e86a71d4417b422b84560d4c3ae47c7890610aa27cc3d709f11f1622d856e8f431164272468f84261a3a3cfc3ad0e6d0e9e1d38736853b0e9c273427f890613e2053c60b0b0218b43df80a70b01038615d80e105c9029e3168065014e04f40b8c29d0b2d04f626d852081c3038413f40a786ca019409e87c50c36150c3cf87a104121ebc2b882e9056e0da4053818b0072152c2b58171091a10aa3e2c065075a1f0e2e582a70b2d04f611f813d0c351f0610282c505c51efe3b885e28a2f145c31847978c62145c31b454384220424174413d8426136c374879705d204243cf84e508b20da4053818d0a5e150c09e47b980be0da2032c0650b651ece080870c8f0310fc183459d84121762032c63900ca18b223cc21305c501962c0859d00ca1e0423c47ad88d613c23c0c29f05520aac30485c90b26082434744798d92177a032c7ad06d2018c03285e30f0213c2239c47308f1174e2eb846b0ba51e0622982ab0552168c23587808f5b1eb41b480650bc6018c3d947ad86d2019403187ad0f7a) (ReplayFast.packedGroup 6 0xda426582410835156e35588db0be10a3e161855b051e244c473428f8ab60af42d0860d051e17322d0c2bd0b0209a403b86130bb21e7c486455b858616842ad86ab0c0d156e2ad86ab09aa19622d0c6ab0c91156e03b82691059152610785be8a6b08ec113452b8a56156c1a7407180e20de219fc4dd0fae1b12038c01500e100460088309067e076227bc4430d4d13d603e886e89130c142444211842223da244c07d06ed11ce15a838306fe021c27b853504c50f6e455837e865313d41ed42a780560094412407b80f6056c1264077875216041538473065217042d28077023a152431f88f310f50ca62c082a7075220fc214836309120ca42d94489854e168423984d707520fb42448597116a0dfc45580e68f070a442cb45a189b2135c27a865088e710a441f83a906c622f43cf85c10653135c23983110652237a153c4a90b420ea41f6878311ea1f0416382bd0b2601dc153824d0b9204c43dcc209114a1c223c1c7c107520fb414782910b1a08242b88709058e228c0c681310f71168626e84d90b4a0a4430b44a98952132446444a98a4218e20b7c6510136162201cc03901420d8c1d385e30b4205bc254877b0f051e3630584dd0f611e0e331879c8ef70af415585928b430a4c0b744a980721206031836882df129441f403982de00e41d483ed094a1684240416f894a20fc14c80390b2d038e07187910992095201cc039095212942d0883f05c60b9443f820f02de223c3bd85de82df1e0c01c88990a8e1e340b74783894a168423c4039807212942d0883f05c6083c2e3877b11d912a6254877b80ce00e433985f88d6710e43594039894a16841d483ed00721dec240c2e3040e198c41f8783055a12042c94783890217223bdc4a5107e00e42d086630bab0a6445d44a9894a20fc2d084a88903039c26e84fc8073129401c85a105c6120403388c28903083c252883f09020aa42ef84dd09aa1dea240c5c90f1a13542ea40e785ca0b8c02480e6814f0604053447384ea20da1a0c121090107c620a847280230d04008412d83e204b2254c2e3041e1e0a01cc83f0b42242c171820f0f06019c12284c909f612a4033824b05ca03ec1718207042a083c0c080390a8a105c09d4783852623622d0c83f057a0b0c3c185a1121317d414c85908b4322743c1883f058e0b141d483ed09aa0a5c14c858d0b42083c24289088f0720ec15e860b1236247448c8181058a0b0c3c1854702da10bc467491d907e2306033824b118216ca48dc89d107e0a4c2f14919842a23de08282e88a930e642a4483f91ee18e20b7c16f107d242648482e891ef18dc47b82c3122f245c2fc461389aa184a48bc7e5119d24563f986328297052c2e54913851e171a488c28f0b95243e2c782950b892436148828f0b1923de26c84fb11ee13922a4c02b0a91242e23c85b2921323a425949078b2e24162e582950c1523d647a84fc9207165c480c2950b9523fe23d842091fb114c20b488d81fa223247dc2370ae523e61e3885081cf039c29e48f789520b8a47ac7c105ca039c45448f3810e026c064c3830ca1027604e80c900b9205e3f4881686170c2c1924549823a01dc063453b804e031a1edc24f07b610bc244853b0a9205b227ac4f506fd0f6e127837f07060f6c0474329873200ac221832889eb13d421548bd8f7204c420d863290f721ec05e48b58c9a1aac15385ce8f731ee412648b38026001a216c37f09ee10b2456c5d90c2e223e15485c88bb30a4c2ec488d821214b2408c14908410ea631884f305c20d8c1d485690c711c6645e84c2875318c41d4871905560a4c45a810b10b6164a1d4c3a90bc51c6604a85808d93078c21646b58906130230fc7ad111e174a1d4c095074f18b43648580812b025431d438789b223ba168c13f02ee069a04ac0950c610376036824c812b186c1d483a711660b4430f809501ba22b431c40dd8c0e136439085910522239c38c409580fe0e341bd8379070e0cf406e83d10742025419b461f8bc622cc16885bb8bf2167611b88c8866f09d419b438784ea01fc35a80c685a316742dd83a905a20e1a2cec59d075322cc1d488110bfa187c4568648902322341d4c62d0c3616ec1b283a905860b941f7881109ba165c478c2990c1523be11b84ca8d2701341fa40c3829e108204ac27500da0254061802b0d2523b615485dc874f18c41d3861a8faf1f5c27e48c98c72226e26c84ca874f0e9c44a45d1879a165a2e1c017000d0e9e2e185d1074e232444d85c111aa16aa44dc8c90ba2170c1d388b311da15dc44d881309a6196244dc5e3113622b42d2489b80fe0de41d28291054e226a476c6070bba235603f88d491d70ee437245c3916623242e185ad0b8222b626c82c30e6e22b440845c38b8617e246ac75906f123261d385d111660b442fc838785862352180c301084d026604c83868ba3174430d47d182d220fa3aec1dd03c21d7412945d18c5a22d42cb85d10b7623241618291054e226c17283ef05861cbc3e8881091930aac2e8484783ca094a2e8c8470ba223242db48478b6616ec16182ad03060b8c10485c4874f0e9c31842e78422041417343a7874e186a310c0670ce5180607f8846874f0e9c2cb85bb05861e522f4c3650c5917462dd85e30b870b0c0c145bb916617e21d3c8b3074e18042dd8621058615c40c185d1054e))) (q (q (ReplayFast.packedGroup 6 0x1ca2381c097005d01ee134807a8dfb123c22846db88ca20ca21ec43d0a2608bc230848f097d1b5627782f68d8b1a1406246bb857603ec17246b388ca13c2358c20b0ab50bc613b82f10d3e0a4604b826283130ba40998188837b06f414846af845a1d1a23fc1c708fd1ab61d584ea86b305dc2194329888a0d64194442988521de20fac42903e918d637e86348d4f10a43bf46598d6618d2168c2d10c69187e30f86348bdb222c31a45d98fea18d22e9c7030c6917262e986348b8f1e1c31a45c58daa18d20bbc1770c69123e2478634899b133431a44d389a618d221ec43d0c6910e621c8634889310a42244437886e18d221dc43b0c6905fe214817e886710cc31a449b8852126a24ac4950c69128621484a0862310a418844a38852128a223c429088d0c3e214830e82f705ec31a4435886a18d2225c429089516fe1178441098d0e460c482e886e700ac04d8391016e1a121b7c36f06e6031a059c685016602da2d4c02b04ee06b21c8c3910e9116860128820852f05d414b438d871a0de2293c5270ad9165628284f081e700ec02880f28b2302dc34280bc8b1f116c20b418d8aa21e5201bc065006d06261718189031a03940f188a28b1b11bc158458b82661164401430188860c020adc30502b61092017c81b005d15ae1d482428ac70bf4212813104950a6630482990b2910c6243816708610cfe164833e8ab704cc0c4455789b6132a2aac06101510e0611d825304fa05941c043f3895e12d424388e887bb08e433f41f384ce1af204fc28303e6070a006c001001a027c1a042cb82160fcc07685310ac60f74298855709ce136c33382ca8aa3042c1d587370f76077c39187e707ea03b402685310dd6158c43241c9841a07222a4c45b083114f610485488a5302740034521883618420e4c4db04fa038417184e503b607242a744fd82a611040d644a98ad6123224ec2bf04020b8a245c46d098d11ce2338420889f0adc17243db80c219ca14bc1430349019603282970c750ec63f98636875308dc11c85f481df03bc16f432980520c9a18ec8fd0c990a5e26880fd852e03f2173c20f0c6d0b163568477083d0ab611b85f885530adc30342978cce17e20fac44f03ea1272084c1090639096607287b48437086c261418789b61ec2087c63b01fb133c31740a7875a0d92032c10f04b20a5c17280fd01f20b8c024818700ca20fc01c83630142136439b86cb09f60e9422981e1014e153c35586330b6611040a98420852f061c44e421785ca04043c1418784b212043c1410f8c72019601c8065021e061c24087bf0c2a164c2ef82ad02c6172409881390d6218420c3c10f09021dec17183a905ca0fb43ce820109c222342aa83b106c9043e1b180a10526085a032c3a906c6061c03281c7055212040878771055a164a032c4e101420a5c162858b0b5e0f1c15e86db00c90b1627082c5057a1ebc17288f90b190b1627085930b920f1c4288708852f04043c282e9119a16ba0c3c187052b0a642cb4187852e0a4c0c388c10b55061e0318101015a0ba4104818702c61712148c173025d0a3e022854e84b30d8c0508217874e178a06bc0d701aa0d9a073c529084100de2d080e3006e16fc235851100ef1d0c27840378c721e7c01b828f00ee18ac16282c7007216841f68315008e14aa01bc03701ce16841f6858b0b52085c15e82950b5d01de41f85810b4201dc12c428f89b216841f688f484b31cdc1d2872f05ca0f5407c855080ef1e7c15e80370e6e0e9403b860b058618bc26b855b0b8d01de41f85810b42165c1bf811d07aa154201bc5a107da00dc15e860b058616043cf825900ee164414885dc84b313643cf80e7058a0b1c2d083ed099616cc1b482410f71085e26c80390f3e085a073c63901ce16841f6879f07b500de3cf80370e5d039e2c082c30bf209bc26b88cf08e618ba01bc0e7006e22da102c275088a1482071c62d01c618ca087c8d30b1d038e1738259051e0ca410285a107da122c01c82e305ca012408780e309921cb429e448b85ce096414785a107da0b9407188b685cf09641478329040a00e417385bf09160a3c19482050b0216842d984a90a220b8c17281ff01f218ac1aa84450d760ed43aa44a985c61764172448b851e1684254863907da0f6a087c04909f61e440f0810e87b7136439784fb07b60b8a173c2e305ca041407d875d0a9d096619485f8840b168412c82050b2e0a643c642058bf215dc1024259895217e41f687c105ca038c454420585ce00e4171820504b213243c5825284b313ec27e848b0ada147c075878b04b10ca6319858106520a3c2f685a50cb20ab42cb4659883604e42e5461380ce092a2f6c5ed0c26163c15685c509aa0b8a309c269117917b62ea82e48bb3080444488988bab0da406c83648a7f0aa42e544d5882e073420d4329865218ca1edc1e101cd01de03b85e2865312a414785a107da0f6c3e6853f09ae135432883290cb114fe01c84d90d56085e27d82e305ca07840248791021f085c29f810e87b7178c2c0807784d201dc467428f8c5a0b0c2fc82bd0c1618cc15e828f02220f6a2dfc0390c6d0f6e1ed88c7083604e42ea43db87b61696033836887b7135c26a85e707b617b22d0c4f305c202541d485828ab70a542c8452180561aba147c6330c5a0a3c2ad82bd0c1618e426c8521121e) (ReplayFast.packedGroup 6 0x9bc04984d7016e098c26886430d0a0ad4166864b018a18343ab84dd016a1ddc3234199837a066426b862f02f209bc3ab8395032201e40e2800683b304943fa85170f621d420e2c12500220674467826f027e050c22387f50a2e1d441ad876f08250666008826f002606440cc81bd89a218ea0d9c1e509190666008815509ae04c43ab8195883619320c8c125072a031a0bcc09300de037a0b7c0b70d89037e1378590819708e412440b58ea208b400880b70d0a09bc05880bd0026145c203874703a6037c06640b1802209bc0c880270ea2098a008c26f0162032c0ba80b5002202f407bc05f0d36210a066c035068a03da008c0cb016200441378027032a0d4a05ac0cb02f2004405a40cb802209bc41f80bb8d3e0bac14840b5812e0974376804081231d9c3ed87150c9602442f940b18dc602c2057c26f05ee1ffc34f4011919e1bec008405d8d0a09bc29d86dd0181004600888cf04de028417881a509ae02c40d180190056009401384d10ea2098c0498097015e010405a863b00ba001c0de812f0c1e06cc2e786ab0c9a1104378864e80bb233c13784d705e2068c015802709a21d4413180b1015e02840088019016a18ec26c84e1119e1d5c2738517074a01743f283790c8d02d617080b50c82197c28a86f50c5102d612680b502de179c15285130a2a1b5446b8379114102d605a87570a2e214205ac7570a29027640c88d70b4d01d632786530efa183a008c8cf04de0bd4008802b072e0e6437c81a302ca134417083ed053e0a9403a87990c96024637f85a680eb1d9c32385a30dfe17ba008c26f05de135c17a801106c60e6c28787f50a2a017626b88cf10a218ec3658737075a01743278459104d0176467826f0fca0e0c2d18087016e1a9403a809d000d004613782f5119e004405a86fb034500460cc826f05de135c17a88cf017600441cd80338fea1454216401184de0bbc352869b072a0bbc137826302ca134435280b705ea233c0598269017a0d0400c8025000e004428983190c7a1d9c320401180820244137809d056200cc1be830900220cc40e2403384de0274020805d00660cc40ec40bb85de09bc35280b70332135c17a88cf09da10b43fa84b7073606b4012802701760104065830906fa001c02ec26f013a017406683d083330bbc17a88cf04de06640d28297035a16840bc8027016a02ec02082690a3a108427680070a5210b4048858c833309bc17784d70166233c220887910de098c21684250332145405e8371073521be13782f510dd21e6220826f05de0bd446784ed085a21be05a8261034510b626b84d104c60fb40b283950c961924323864309b210b43bb48518cb61f9432f459f90a2167a432c7f50732111a428c6ff0731200627d841909ba200241fc26f034602c40138352906f048c08a8040905b0d8c01b42af838e0aba0eec1dd0a9d1c76043871c904b0e4c1aa841281ef0cbc1a880f7081d20861ca83c10d0d1db61cc876c8dc70874342435988721b8c1ac8006870b0e5c332425184a20e1240ec28d0bc1206e0158397018d200e28987ac8feb145c09282f6880f145c20347d782a620f20f5c1eb02fd129e1bf8383085e10ac20b8047062a03ac0f284a7095104662228355065901ee0a98275000600942d0807b0352087c0bf406d80da024c134409d812601ac08c809d0081037613a80dc8f7f0f04278476b84660bac3b543e7822e0f9c20841e983d211423aac445045e1d523dcc3c509e11b4e15d86d28f6b045c093804086570d5419547b186b61042203c35b080e0d4a397c4450e5d1c0e1da83c5066900ee01d87028f3b20f443c4791876619923c5c2fd10c21b443c3c3bf0eff0ecc19a477b86a2104a2c9c243047218341b4860d00ce164a3bcc0370c591dc601b861a8cfb110433e44b380ca1602101c487040612ca3b5c3e90a0503760a980dc8ebb0494060474984661d5235fc351077e102221bc4370d7d1cbe1aa84c68e2f0e6409284128d5f0b843b540b184ee02c227bc39709ed18c622287168a7709dc29d451982421aba1b9c26d06e513d61cb84f4812b144c04a43ed87da146228dc3ed0a350e6e1f6839a87a30fb41e8439f87da0e7a1aec3ed06b90d861f6836088231044318440b881618c2206c40d0c61102620486308827104c3184123824618c2093c1270c61045608a8630822f045c31843df87be18c21dbc3b70c610ed61da86308807100c31843b3876618c2092c1250c610e261c48630871f0e3c3184399873218c2200c4010c610ffe1ff8630880f101c318435b86b618c21fec3fd0c611016202863086af0d5c318435586aa18c21fdc3fb0c610fe61fc863087cf0f9c31843e987d218c21f1c3e30c610f861f0863087cb0f94318435186a218c21dfc3bf0c610f161e286308a17142c31843c3878618c208ec11d0c610f1e1e3863087ef0fdc3184395872a18c21e0c3c10c61144628886308a0f141c318450f8a1e18c208fc11f0c610e4e1c986308dbf123c36f472d826e0d0a04ac5050a2202521a1c34309e11ca623b85c68e2f08bc3944095812a1604318861b0cee18ec44a82c309ae17e2058c68502f202c405b427d8476094c13e8165035e07f237cc4451039076637c81d88a77048429d426984d202dc1a086850ea21c5c05e44f785fa13dc0a18155000e01bc1bd472984ee)) (q (ReplayFast.packedGroup 6 0xd60e38034837706ec2e541b98372172a0ebc1d70b950bee23485ca85eb119c2e541b7836e172a111c2230b9505760e3815c846b071c11a41c3838e070a178c47d0b95057e0e3815e8563071c15842d988c6172a160c4750b9507560ea85ca828b05142e54225844a172a150c2a10b950ace0e382b2827f10ac379813f058212a216bc06306cd0ae635785ca837f1044206833906bd05ce0b981bf025d0a8e02f8672853701fc0a6405b818a016c06342978536172a148c355087e131a144c355073214441e0807f104a10243ee811507d50a0642986d30572081c29740f9841e1c3433180f9056a103c2818349096109ee22080e684bb0ba40ff825c83b7076c2a7426982a60bea115c22b0b95098e2298459084a055e0ab85ca84c30e4c332425f8a221eb212ec3a509de1c6212ac46f0b95079e1aa81e68187110406142498b921eb4475861e83c70d5438b4147828e172a0d8c7f1026608240d8820905c6078c2ad41b185d203fc38286cd006314b42a680310361053e0a785ca845b131419d803d86ba218c01e805304531adc0bf417d88b212ba074c3d901d1012e025817c83fb1d8c21741e7906e10420f2c68b0f7d078611485ca83a70a242e541cf8546172a0e2c5f1103a177a0d6c4d505d1066626b85b8832b065417487d3041a14b20cac0ff021a14b2058c5470161064e0f386c8832302c400f85250a95063e44e863a82f30e2419f405780ae0d720b7c7570c9d05b6164838082c31a042d9415187561c3a0a6c38906f105061c98790827f0afc42341298582095203ac275005601d207bc06501c50136026852a81bf02f40438564816f136c34480b681ab141c43940cd812a1eb2065c55f0a5902ee28b872e816f1b340988424816b141c1e384f08167079c0f082e2816310ac21781e502d902be1dc8374813b07fc3834091872a1d7203ac443035901b6196838b062101ae28b87b505ed0176207841107820e7200bc445002d00ce11286f8802f00ac1cc832a802709ec2648280801f216c00780d50cf1004637f862c801f137415e87a68017003c058808701360044005814300b9002e008800f0162024c0058006801f135c008800f02de024c03588b300d6003c0b7809300221cf4007826f018e046c0358017002605bc04980110262134400381510066179c37f859a80d700440a1800f02de021c02ec13107060652019c75711c5008e1f583a10ea20d6c2094013801e005c13781250cc1003e011826f02421a7c0d58017119e0044009800f012602dc06f826309a2017c03582cd006612840368399088e053c20e81c308a2017404e885080bb145402e406d804609bc009800f0126048405b804100da0004059869f0356005c1b180110736110c190816103a61d1a019c013001e09bc04984d10046098c00b83630c620e6c05a4013804609bc090869f0356005c1b18011119e050c009863109a20e6c432825f0169004e0088141028604fc059802304de048434f81ab002e233c09884470732004c15a82d9059a08b403a8033039e13fc30a40338cba17ca009c26305ee021c26883ed015e004c34880330be5004e44285e6801f02cc011826f02421a7c0d5801706c6233c00881310122001c0aa8013029a037c043800f0ea2219417b839b088a02bc05d82a50066167c3488882817713441f640338a120a3415285a700ce00ca057c5d70c9e19542a486910f36196a007c155001e0c841cd835b088d0246003801102a2004c2f3872701bd008e1308090801f003c011409785b218ea048c0df02ea03da02ec70309e100ce0658618802f09bc05786a10d0a02ec0668017000e01b404985e501be031402f806b0b320174019826280bb004409882cd01961832019c011031e059413784d1119e0bdc019864b0122191c28988a6802f02bc06686a10d0a0044467826f02aa005c009800f01be017404b809b0d3e010418881ab00460974376840507360ca40cc40cd8176004413780cd0026037c04b869f04c206aa05dc01104de04a405d86b682430b5c14840cd82f2001a057c8cf002209bc0668373088a110c1888199038a0e5c34e8121064a0d2405784d10322001c29d805f11ba004409888cf027e064c15a82cd03fa08b413484570492176a134c011026217bc065861484931214400422d8cae19543be861083fb106432b84ad0ca9064e37683ed09de0dd20c8c36106720dd2057c8cf06e60c441cb8325024a0d5c3a880af08020dd20b7c26f02dd0486137869d072e110c22283730022064c0ce85c3063e0be4095813f03221344137869d06e6233c0088131045a04843428751016e07f4241849b0666034420d86570c9a184426e84f8845b0e5c46e8011026209bc40d805f00f200d428c8751015e0fb4146841b0a42032c2f54191919e09bc09281910ffe0dbc03c8413081600d428783eb0a320ccc3a88041093607f20e2c0cd088a110c3238645002204c420c881f08ae192415185cc83330c440a88017002605340cc86470c8a179441485cc83330e5c27a81910a760c9419c8360819b00440c9819d119e09bc0cc81c5019a0554009800f088e037c268809b0c96190c3ab81250fea031c3a884070e8d0336008819d119e09bc003813f0286135c2e68645088e190c268864b0eae1aac09287f50a2e19243a882a506b6033428c41c5919e) (ReplayFast.packedGroup 6 0x2ce032862d051e18cc07480fd0c6e0c243158245049619cc264813103d2011c215842f06320c5405981850aba0d3a07ec28f021203f42cb810100c21a3c38082e90e1a092c12c81df0276150429640fd81d20194069829b08b2162c41184eb0c760ebc07e8561049e02c446740e98cee15442cb80e90c6e215414dc905036708e42ab40e98cee042c17481df0aa2165c147863300ca18b414d862f112a03a433381b305fa02dc30586eb041a24020d9c63b0c5606cc2b680470a3d0a6e08582e903fe19dc2a8828f0c66019431684e105c20a6c31584cf0c76146c3658453053a110418c801d0b650a760f684c685370bf421f886107161b4402f835c851f20143f9829b0472182c14e824b026e240c080870105d202b412c81df051d0a7611c860b00c2240a14dc805048a132c03084db120d0a2e1f2863a80af015c25e4289872a0a0e1d9837884bf1d44175835b098d01b6036832682b30bd40ac422180fe09cc12641e98d12174a0e8c28b0b2d071615285968387136414e862c836b0ef42cb4145828a0dea0bac3bb0b2d05b60ba881682bf017c03083cb029904b60da845081eb0da42f280e38ce617f2031c06300c21792011c015053e178c00a81cf004604e404fc28d0d9a182a011c023076a14443d6863280a321dc2cb4015813e144401183b50f5a00543df87ab08a6178c4068632802b00542888023076a0aac2cb82930a7e01443d6863b01c6188c3c2861081c7186c08081ac802b144401183b50f5a01442c080e3072a0a6c144801481c7008c28883b500a218ec3d680e2813f144401183b50f5a027a011c0f50a22008c028863b0f5a0f04095c7710c5903de202862c813f014431d809f080e18b207ac0230a2203d419a87030d4503d628884610f7e18b428884610f7e0144202863a813f188c07b864480470a942cb828d01ea0c7409584d303a2071421e80510a2207a41ff809f04da008a04fc1d1038a0c34198846106de17b437e848f087a073c14682a5053e014431d812d04f210cc25d815f0386027c11085df09ba0b2413e415f82be05b4110c74f0b2507a623084f083a310f40e7851108c20a7c198836f038a17b40af848f0dfa0a34028863b098608840e188cf04f205b41d4874f048505b62ef84dd02d9071628881d082570c740e7828d08c20a7c1b7812b001607140f482478bca08d637b860c83d30c7414f82a50b2e073c095800b038a08d42f141c5854a165c230836f053e16ac2db806711b616f439a825e8257073c14682a50b2e11841b78511053e014431d8247038a17742d6812b03d2236c30141c580a218ec230836f053e0a942cb828d039e091c17084e105060abc0e284dd0476132a157c06707520912141c51108c20a7c1b785e50b6e04ac0f4880b0c89091e13d82470e9a1792123c2470fa2177a123c0670266091a13dc18104f317741d4880f048508d6033884a83d31184198827a83a30d5421d86de825708bc39740f58b0221dc077c29f0bc502fe1b987f480ef21dc2c0405d854a0e74339405180a20f142ca847100a3014419a83b50a221eb42788453082e18ca028c511092211841ab80510a06134441c845109e20a0c03b83ff0dc2130c3b581d10cda18b411a805d088a18aa03bc4910a220144281807706e21ae203bc51100a2124423083570a061144141862d10721344077841106aa01dc315834905be03d427883a5017e0d9a03bc46106ae18b403b84d10b02199c19d405188c21244028845081e712042c0405186260fdc288849108c20abc26183e903d2010402886e7046208cc10d86e106ae133c19884d1099a0c4409581c3052609e407984d107d214442488461055e130c11983570626133c1e38597074a160419d82d70cce190a095c00302561e041858448862711842ca42af88c20fe42ca405d8a22118426181e90626133c28184d100aa1dac22884f100ba0a0c0e881c3074a0f1c336812b055e08d413a874b04990c7622b833480ef1444267831d00ee1c0a18ec7ad063a165203bc51108c201da22bc511078a1a8a071c0e30c350206040859687170e2c41a41c98de20adc11d81c910ad111e11987f4885b133431d440b851a181a203c63b082a0d8c202c0f70c3503ce02d80f2823b04742cb43ed874a0eac1bb807980f2165a038c0710b2d0a86150859687b307e40d343d18fa614ba1e5c3c30b2d030641b80c70182009c36e439d80c2165a1cdc8d10b2d047e08f85968703162432885350c2d0dd6438860a86e70b8413b86990b550dc609387b086df14543df41b3894a133421781b308550d8617e839700fe0dea1aec3a50e620f2a1abc5070f7d0d4e112872e81f30f8407c41e38a2e078a1a0c35109150cbe117844104d61fec035430987260d5421f82fd119605043c586d1066a0c4423685c6802b0dd400a8309065e0d4435f87d908250b0609987ee8253095420f408d811a04a20ecc2c10669008e092803b04661fd401181d8845310bc2d981690bf106ae11481aa837306e4228433f888220f219dc5f70bfa01942be4145828a170a061c0c30b9500ce01985ca8437086c2e5415982b2172a196c67d0b950b4616885ca838f17642e5409f838e027a195c4730b95081610285ca865323fc2e543258cb2172a190c5750b950c7e23d85ca843308642e541b5836a172a0e8c1d10b95)))) (q (q (ReplayFast.packedGroup 6 0x18dc04480f1030210b4063c1910c55015608e8395003a09d403f82a706f2031c3c3883708060fec12e828100aa07dc41c81a303b60752046c08d0bc6202c319408d8c7218cc1ae85e30c36047400e86330fe618dc078815f011903c61ca80f0811b18bc2168237011a18ac0fe80470145045619a816b022a1c6a08ec11d004618dc3198887023a18b429f85e30b4a0e6a08ec1cb02390af61d6873e8397038431c411d823a071e074861a823b18cc00e8639038e0d7431680a705160e3c08e87430819048e09187b0838f0c7431c87f30c6e105c2298353038e18bc253862a822b0f041ca88210229071e0e581c6803b16cc0de801d0c360af4190831706ae160408089110a7e044417243578e1204042c043218c66007430d82bd037a0c5c19087c512210c862c087010bf20adc30542bd8c66186c15e834f06ae0c84022861b057a0d3c1ab863305c20c8603f828906e20dcc04787bf0ade0c821b9c1bd0c0d0dc6109856f10ae22b21abc6330c360d3c15e83290ade0d5c31c808f07821cb41b3c1bd0bb90d5e10988570cf6177c45f85f0869f18cc1ab834e86bb02241d84357837a1f140c3c911030e182a1a7c633065e0d0e0de85f886770dd42f1432f8cf6178a18ec0890c6e1fcc31c42bd8c5a186c00e82bd063a0ca60228638864f2444088431d8baa1e8a15ec62d014e0072115c2d3045505360f3826907f20b4a032c03f057900762d9831d0c660c9c30d82090f8a160400a80650c5a0f2c1948023011217c4040814d0ca2007431f839306aa1fdc20443298c360c7431983270f8a160416b87bd0ade196a193c31d0c361f0c18b431d8c66028430d831d0b6604d41048390863b16cc3e1831c845708ac19a431d8c660c063e685e281e30d4c01582df01e20462173c26d0fe9036610482e91096036439d42bd84d203e208ac40d022a033a154c3010825095e0ca840e83bb103c16f84c28147060c2ac81dd05c5012630d800f0c661b2c229848f0d56028c3e684a50092182a0f5c5dd0ee615ea0cfc1250a2e10420cdc25f024a009c16a82f7045e1a7c10e819f033609a414086a7084102661c782690131076e16f847e82230aa430b40e18b1e18ca00ec01d04ad000e00187e903d61682007c00f0c71012611c84dd057a216c17180e10cfe1b1c02481da801f04442f1863305ce236c1cd800f0c150c5e16b858085cf236c45f41118c721ef4088863905ce14fa189c7850c150b9e3ca82e300460b9a088c639057a0442185c7bd112616ca170c2e10cb50c0616f841109860e841478194815b09b4056844685df0b7c25f840109810b3e1588035059e0d6c28c42df80460b7c31c42e1804618e216fc3a508a613aa0fdc1fb053a06ac01382d485bb01fc47287e085ab09641298040858b1d4416a82eb06b60a742624249885a03be16e80ee80af008c124846b086a0b14247805685bb0a343c9860a85b70ee41a142d98dfe071216bc0150bc50a6611c8298854b01e41c6417582ea0de214ac39b052a0f7430441b5854a06d419a42d385b2086a159c4830856072a078c355104a111420480f102d608c438f886881a7034c15942b181a60ac2042c0d3010900d60698034819f034c06742af878e165a155c3b70b2d046e08d8596854b0f3c2cb429d89e6128a14dc4f3093d0a3e27983ea8503140c31d426987d218ea12fc50f0c75097624c863a84b30b7431d425385b618ea120c2d30c7507a624b863a83cf124431d41cb892a18ea0cac5010c75063e286863a8313141431d415f899e18ea0aac25d0045029600a80a4828f0bbc12f412180160cba006c00b0019042611d815e818309bc06040f98732079a06dc147065101ee220807a81ab136427d407582a601d205dc22f0175030e22087d6816b095406140ad84da0482028c155060101362218268808b008c31b402190fe0f4200ac04d0c72008431b804500ca18b4170801500a2033408583a5079a0ba42cb806101b6072c1254021804201343318194804306240808597021202b414a818f0042019431683c3008a141c06a80b50d660cd422980f8832b014431c41898e1a042602880ad809a18e2010c10902161eec33b87a5040e06240568259050a00820c4c855009a01840c2416b87c218ea022c16b0c660a3c022859707ba23c431c416b808a165c31988d102d506162cb88d10c710116319810105d204040308701048a077c11c8237049623840568259026e011437589170a9d05ae147863880a3234445f805080ef22fc46880770b2d03a6259862c811f141c31d40378c5a03a42f180fd011e13cc01b816b030a04e41b483650bf218cc12083a5099621ac31b870d10fe216430084de830b178c07e862d0dfe0e6a0b5c0370bc61c442fc4037806e0dfc45740fd81d218e201bc0e90c7218b404784d10bc603a431680370dfe24240b58559057e03f20b5c08f099a05ac07ec2370996023c27986ff0b2e23442a98194811f20b431d40378c5a00dc04783650bf20fbc227408f8da6019412788af050214e40478382806f18b401b863b0c6e03f431c415f856e094a07ec2390dfe165c468867f0c661d0c43540e98ad218b2059c58310121792052c2090311028e0dd84508113142c31d404d851e0194316863301d203f431b83090c5602cc0af862f0706022405180a505d20b9418b81df0099) (q (ReplayFast.packedGroup 6 0x178c1c385f8806704dc1ca80590c6e08941378139088a00ac019869d00aa046209cc137119e093c05080c6826f049c2c08059026e244400a41378032160402c81370bc61f0c189861a802b00542f141378b02005600a861a824f0ca4093805903a6002c09a83a911360062093c127026b016415441278b02048e02c81d310ee0a8206ac48301a903f607e81cf052e17c207ec6270a7e1782070c1cf0c0d027e30b82c902f20e0202cc633110e038401f8059011b0a7c31c405981c20ca42f18059013e0234319409f8032003c31981390c36027c31c40598bc6038402c40ef803203bc31c405980b203160e2863880b30064319800f052a189a01fc019001e186a00ec15f073d006607e8123003a006402c83ab03a61d82013c2f7056a0b5401381a3007e0312091c639003201640e740fd8032016415040b18b6e002c2fe4059803a18cc00c805901fa02c40b8411d845e09c43fc87eb045903f600c829f00b103c60e885de807f021c01f408d88b61ab200cc61b003a18cc0468019020e06b2058c0b108b618e2058c6ad0c71028e36081aa80b30164319408d8c3602343de80190c66028c0ea86368147023400e80370ba218cc00c818909e2114c091408d83960062035c7830221016646d85e2807f059412d4019807e060400e80190c36016431b87ab03120e6c08388bf09e2182c1d282e505d21aec0ef806a80b3186c00c803f003a023402c810703020ba41728207042a22fc30582bb0146233c2fc40a3816214ba046c61b003a006402c8107117e113c3054013835e004a02cc39b003301641b980190c36016400a85f1003a042c07882e480b3186c00e8019002a063404640198c72186c01f801d0c66245407e85810c6e00640c08059014604742f1814b00fe081442685fa823b041c174879503be0eac08e40a3875618dc36182430262049c31580a30bf1049e1d5810705d21e540ef8181023b1f4c035c6930a9d016620b82250f86178c03584e311de18ac2fc826f00b1028e137803280d71aa448340198b02060403587c3003101ae1d581070e0a1e54341834d03be03b42a74019882e18dc11281810bc601ac05185f906320644137801902f5028e27188ee80d70d340c0806b0bf20644467406b8fa6028c15f88890a5d01661cb802b088a1be434e83ed00ab1adc2e1403f8b66007430d8055112600fc3de861b00aa082400e87050c66015409a861b007e007401b85d10ade18dc0c484f105b61b3a02ac03f0a7e00fc31988bf067500fe2d9834f0c7100d61d58760801b002c092813707fe0fdc006401d803a00d414f85e30c6600d400e828d0c1608e433f81ce806b00fc31c400d824e1464207800d068a00d201fc1bd00aa047400e825f0c66245431b822f00b201ac17b803f03d20a041fe858f04be08bc261828102d6076202cc633003a047448a863700aa097402c4123883204e42f14059803a0bcc00e825f0c6605f430584db085a0164145819480b3007412f805905660a0202cc01d085a08bc13882770542182c1ea805903d2068443b8122834316142be827d04a210ba02cc269003a08bc12f804106b60acc10d84c503ae068402c417d845e097c14381eb03a601ac3fa81e902fa0a020f5c25f050e09dc0e9842d02fa06563e3828082fb116c20c813907aa0a2c091c1eb0bcd025e12f82f703fe1a7c1348281090605f202ac0e100aa025c00e82d5024e047412c869f0482097c091835b03ba103c0f382970f0e0b4a091c01d048218dc091863280ab0074319805502e2065212ec271032b20142f14097803a0b54093811d04b21a7c04b8241056a18cc12f828b032a097417882a70c6e0d6c26183170b0218bc30585350bf10c5e34f8747001a0d1c01a42a7854e1ba426484db0faa089c30742a788b60bec31682a705af049c16b42fb875a13aa178c01d05aa097c12c82410c66048c115863685af0e5409b41238246182a169c2d30bbe04f431642d3857218b212ec01d048218cc0b882a108b619ac40285de826f09dc395411d8c7216cc12e85b3003a0a5c2f18633003a047415081370fdd0aa614b85e283b30b4c0ec422b86b605ac0ca822a823b047431c42a78de215fa08ec5b3023a09763e286328247136c374411d823a07dc091863883ef06f42d64123823a160400e8633052e015409181f7054e177412e85ee854f07dc092825f026e0a9c1ca82a9050210340de82b78c0a079c3c342a9824a097c134821905ee074c136856a854f184c2fe864704bb078417341f788aa0a5c3db81d30cd6177a091c241012e17d443885dc823b18e42d986330f8a18e400e8297003a097c319811d024615e43f98125072a18dc0f0807703b607dc140840d03ce1dfa0fbc01d04be076c0b58335029a20943e541db877e1dea03bc12504be096403b82d482470cbc319411d80aa04742db87690b55047600e863303a60cea03bc35b02460a2c154405585420076319801d0c36047402a80230c6e076c03b81f70f6616020fbc0230c6e20a441083370bc501de29f811500ee178a08ac08f0f7e0bc417d88bf0229076e011863707361ef40eac8290bc501561a180550c7103c6127832680ab015430d86330b1e03c438082b705ae244430540f1802a02363e185e280ab16043198055011a178c078880506e503c602a808d0c72047400e86330fe6) (ReplayFast.packedGroup 6 0x52e1c983cb01020a9a05dc63905a202ec0c082a10bc6162c099814b0b0e058c15d839307961ff4153414b8266052c0b1858082970c240e8824681770b442f180bb054216cc08f81bd04d605f205dc2a1068a052c31b80bb0af223ec2d6414b88b2139426481c281771d0c08f80bb06aa145c229814a868b0d142db85ad01260e4c1e582a306ed0d1608f83450c6e116427284eb03a2132426d83a5048a183402f831e868b02ec1aa851708a60b7c0a5c1ab0296103c19a86cb02d509ae01f826b012202ec28b822f03560b1417b4343872e01e417a42d18c7215a4316817105a108562298459042a17ba1a0c03f0bba0c862bb85aa85a318e404985e3016e0b4218fc09306f900fe467803e861b06cc48342fd8bbe1cfc0e942f38dee185211ac235016102ce37f80b2830704f42ef40b3816619220a2c16b05561032095c2cf03a100fe01f842c80af05143dc403f80ae00fc095802303060214095427b8b5a0a3413d4085851a1e3202dc05b01090bc614685f4825704ac21642d183a2182a053c0a70c5904ae31c805702560a0e3cf862c82570a0c02b817102550b3e13b8517045e0c143fa82d1059d038e40a80e285b3181c3a685c0857f04cc3888604857716dc2c58646856717e4154c23702c1006600c801f0a4a1512141c249085903c62f886f101e109262dd85e2838715cc2c041778e3a02f201fc03f085902e611b86ff0d0216da01fc0b9007e05da0c1c62d0c6e00e430d417780ae05dc01b861a82ef02e414f80b902ee0b642f1417780ae18b205cc057038618e202bc8cf085a060c18f82bf00460924269830d0172015c30d853d0dae17e205cc32107820e5412d802310420aec05c81af05660aa42e1813481730aec190839506660a0c00382f102ee050c05c429b866e0792124c249030507be098856a81730a6c0f780b880af233c0c1839b05fe0bcc19083410686015c08a82fd073618dc2d9831b0c350d0e3c688bf03050d060e78182867f116419f4183830610b219fc66b0c150cee0d9860a866f05ac1d9840c865f162c2d9432d874a0a9444a432b80fe055c4264183919e17e4195861b05860cb42d9832f0306178a197c5f905861e342b88910865b0c84019859d0bc50cae2fc878d119208dc14385e28653162c31b432790da18aa190c8cf06410c7e3ab831e80af062402b42bf85e6050415f832583420cd2190c5f90b02199c18fc4d30c5d09be0798636834f06b40d3833482fb1d04365400f82fa09bc0f840038006003a0cdc19b001d015e02b800e863b200c00741e583ca003a0acc159001d0c26184800e863316fc0074317867e003a189c695001d04a6094800e860b0d0400743038716003a090c121001d053e0a7800e86031b6c00742ff8f1e003a0abc157001d0bf6192800e816b02d400742918522003a026c04d001d0be635e800e81b7036c007426384c6003a130c261001d0bd641a800e819b0334007407580ea003a179c437001d02de05b800e80f701ec00741418282003a178c359001d0b763ce800e8187030c00742db870a003a06ec0dd001d0b4e196800e85a3168400742c789ee003a15fc729001d0aee21c800e856718d400742a98b8a003a153c85d001d056e0ad800e80a3014400741f383e6003a14ac31f001d0a4e27e800e84fb158c007426f8656003a12ec675001d039e073800e84b7122400742559022003a128c89f001d08e642f800e84371a340074215918a003a103c51d001d081643e800e83e31b9400741eb90c2003a0efc1f1001d0766422800e83af1e0400741d59066003a0e5c84f001d06be345800e835b109400741ab88be003a0d3c2f5001d0686232800e82fb108c007417b883a003a0a1c143001d05260a4800e827710fc0074019803204ea0a9c01908b9052e236800e828b11dc00741398606003a09bc305001d04d620f800e824f10840074123884e003a08cc255001d03ce220800e81df11ac00740e182a6003a049c2fd001d0246221800e80b30d840074033801e01fc13a86bc80331054007c0590c66003c30d8019052e178c0198581001603bc2d94033801e016430d82970246178a00cc0190bf201643c680930bc608dc45f88c8801f00cc00c80911026003a048c0330032038430d800f0122178c44d8237116217e201fc2930f1900ce01f803301c301641504033806618b4079803f00b20a5c07040f7808a17c2070c0e10bc618cc08c803e81c3049c07087370031038601f8059105e016401f80f70c420382093c03f00b20eb42d2882e81ef002c0e785c0807f006407b803380660164319803f0f860c02048c0590f8500fe01f80330c66049c1ca85810f9a024400c84e10f0a1c042a187c105860b1c29685331191049e00c803f0066049c3ac86330602006402c807f0d0e0514488884d0f19049e01980190b0218cc3e685e300b2244418980918122186a01fc091007d046602c80ef83a60dd2048c0910269024e02c8910812318cc3e68032809301bc0498090806700cc024863300321fcc0074049809203bc30d409f813e181a02ac1cf0c71012648a80338b6618dc02c80190c6608940938137072a00cc222802b02320be417f805505a2001c037813900920a0c19a4139826e00cc31b8059040a178a02ac41b02621bec0d34033806604dc1ca832900aa09d416e40558032))) (q (q (ReplayFast.packedGroup 6 0x1da431685f9072a0a2413684d7081a00ec14740718116178a031c00b00bb000c014c3270b01002e01f8011005201743f286370046178c03185c104de08bc00582770fea181c15682b5048604c43b281a480c718dc28b81250006018c2da8737074a0dfc1ea81ed081d018e28b826f045e09dc3fa82b50d96114c06a84be80bb016c01486370b6600441378071004616ec2bd86670bb900be01f8137062e00b41ec829c805300fc3f285e30022018c014862f0c6e008c1c7802f00ba1704039879f0b6d01ce26c84d7012216b202ec02304de0b3a017c38f024a18dc28b800300e601742db87430566104c136809b06b600ba039c02304de002c095878c805318bc31b85e3005216cc008826f00e2004401180730f3e038c0088389010901c628b800300e20482048c2370fd9021626c80030c56139c1d281ed015500a600886370bc616cc08f851704de00a41d34071807e0b140d5814680c718dc05a819903a61e3202ec3cb054900a61c483cb081a01c41ef814305b9004600880031101004600881bd00c6017401485e3051a0ea40b081ce80bb00440de80630022073c31b828d0bc60ea404282430266203c02e8578810b1ea4077828d063a0714137822f097e079c042857d0f9217d2042c05d0ce218842c1406d83e2048a031c011037a018c00880850bc618dc036809105b20eac39c40918bc618e4045c1d3067501b601f818f000609dc137822f00da08b40f48684810b18dc04282a1023601b40e8833b1171021608d85ef068201b601f818f000609dc137822f05ee08b40f381fa80c700440de801100c601b404580738b120f6c303406d807e17c42bd85dd02be1c842f384c903fa089a031c5e30c7201660e8833a808b039c19e8134805309dc014403d800618aa008c89509ae0042014c03f000618dc137851301de0c7411784c7067200f2008c0850491000e008829f005202a402c81250732004428a81c5039e000c127800b04da0a3402281bd00da08d4033884b007e16bc26e8063013a1dda036c5ab0bbe082c031c03f09ba12143c483d50eea1042001c029015200440e281cf008a178c001828d0056188413c402b807e17f42db81690d61000e01f8059005204941cc80a90022000c0e24029814e00ac0de805b00b200ac014800b0022178c03981cf0dfe00442db828d048d00a60148636805701640088063039e07140158341017201b2015c011038a0a342f186ff005609dc04885fd0c1a19cc02f86cd026216a40d4869f02ca044c0bb406380b2004404982c7072e02bc031805f068206bc13e40638022024c1cb80af058e0ddc14683c906820cd40f7820480b3004414f8063037a00fc00880590fca0112031c01100b216040e280630153004428a805702820c941b7405980b2029e14f801080b3160402c81bd00220714053806380c603d2053c58100b206f40538011038a02a43e4855505e102a604985dd068202a4180805f0dde19bc18f40a7802201640e281bd02be17fc1ed85e680b301642c0807306da18b2039c1c50021016e3f2803e80b322c4014805900b605bc01f8163112d016e0148059002207ac181863700be016c33881a104f9016e0a2803e8053024c008813b005101660088895060219c40f5402981de04d2008c6390052004402d803f052e01640af8311025218dc22c80bb05f618b202dc0290022045c01f805900e50046014805b014e06f405d80110c5a1da41a04011807e004409283990176000e04882770005029e0de803f058e08a202dc0290176029c0598150800700ac3b6800300b5054641181d30c5a1da40c141458b5619a42ee40a7807e0044053807380e60c4431b812980220e6405d81e306aa04ec3a9819f07420f4a039c011073218dc0f183550a2e01ca053c3090c6d00a601480a70175045e411829680e70f9c16f8072820707e414e40ab8a2e102420983d5022e08cc13f84c480e708cc148402980220c241c9802904c20e9403983a50126098c275407381260bd4039821b035a114c143875b09d100a600883090282024c05d802901560e941df81030252162c39d8131034d04a62c380610582092c14a81310359040e2f786a905f902ae0088260805300fc0558311002202ec0598261074a178c01488070af100a600883bf04be0e4c0a08093012208e4191802907f20b541408335089a0752059c01109b21f8c13040ab82be1d640f54011802218e201ac0930155004605d8035002201641d585e8802302ec05980110bc502ce04983ab0e4213ac26d8453035a04c439d821503a6177a055c13b025101b637f85fc806b18e401a8639028a02ec03680ab0b0220243f385e707ae06f2055c341011720242c0406d817602cc04880bb028a01b440981bc80db024c1d5806d0afa15ec11b824309d604c4229812280db00fc0498103101205442f385dd0692022c055806c828b18e40a28035850e00d405d4145817605f42f18815028905f605d830300be178c0a2c3ab0e6102ce05985e2817705c431c82d101760e6408f817d054209ac12f8145054e178c2c581bd057d0a9e12f81e306aa04ec032874884d705f41358329104617ba135c4d90732078c1aa85170276067c16f84bd07aa09fa0e1c577007d05f6150817d0c6e074419f417d8612078c1aa851705561d5442040bb82e202ea0b1c6690bf1) (ReplayFast.packedGroup 6 0x540058011020e0b9410886ad0d06064c07680cb02a5004601f8015004e004400d8757085610bc1c1837f02ce03ac2544011821e00440044029800600242d882c70c3900560058029002a178c39087050992090c0e686ac802b002c01480150012003c01f83430c5600ac0c8402d8a46007e007801e805700fc3e9849d0856011c25440298c6e009c2d9803f023209bc112831506921ad421540278c6e00d431540158012204c008c32d0e6d003e0508008801b00fc10784590e1a0b8c07283f28013002c07485810016004400a81010e1216cc01f800f0022002c08080150e1a18dc00680890e020ad417481ff001209bc0618305066a05ac0ca4015801214fc013800d02be194400581bd12220052013c00d001206f40c3401180121ef40088638802b185c30381110a690046004800f0296016400480110f0602040f985f90302002c0e4860a801f160400a80090016003400788930e1618dc2d980e104de030c013818901de20c40364027801600540c68638801f0054005818d001e002200ac0150b01007601f84db03261baa00ac01100120204005810b0f7a0054004800b05ca1c242e081f300d50056004800b02160044040800d0cee215438482e90c6e080410682cb074a0c7c1be85b3001a04e4004808101860cd400e817480231f0c004400d801a00a2007c53f0c71003600181c7001e0c2402c800b001e0c240118009094a0384137800d002a099c00840158b02181c04f82c3042d003600484a504de002c2c086cb08a6095404181f3001a20ec380401183e605b4041400f8012003c0058011002a0c2c31c40158b020024007800b0f861e144564011839618e2007c5810012002c0c6800f0f8621242d9400f810207cc006c7830f19002e001861a8013160400a800380ae009c0de800300120a0c00640098012002c013826500fe08841ca804906f605242e14003800606f40134003801e18dc008803d000616cc43685808023003c3cb8009804e06f400580110119000e005802704ca000c070831703b208bc079829303e600bc00484c500a600b2014c05b0c6d009e2fc803f0aee015c005802904e616cc07087e10c5a05c414b82bd004d00a6005829f0c7200a400580550082182a014c003005200ac31b805d0b66063c005800301c209c4137822f052600ec17b804f049900ee176803a80bb18dc2d9803f0056063c005800301c209bc08e402b8056015e046800a80570044015800d00161364272873708a60e941d6862d04420e540ad81490d2d00ae02e802b001e009a015c00f005501563788296801f13643d0800e805f040c01f402b802218dc28b800d09b2002c001802b0b5a0384143827104de08bc2fa84e5027a114c2fe825d097e00bc091402b8c6e00340088003008201542bc85af0f3e0b2429a802b0b6d0156008851704de08bc005827101c2136400184e509ce114c1d6825d097e048c017862c80830a1c005402b82f216e2013c03f001609cc2d980e1000618dc137807b040e01fc17c401190260032007c297001500360b8800b801606f400880550016003c013800d068200ac007800d0c0e09ec0e7402b824a097c02081cf038a015c310802a808300fc2bb85c0801b00440058055001e003401f827700820b5412c869f04820ea415a819b03020314030815f05ae1d14058406184ee090c09887650345010601f82770336009c252812504be000c18786ed05ee1a7c10e826901320a040df81f508521a9c1ca83310666039c0ce81ad060e20ac00080bd010e03441d482450192071403383830c850036008800b00aa003c01385f1105e00340204057872a0a6a006c03f038a097c14682770336096416a825305d6057c051800d09e206bc0bd816b034605fc1d18005019d010612f8057000609dc25281250dda0bdc1af869f04d206fc2078395074a0d942f2402780c2009c0e1860700461812013c63700461702007c03f002201540058003004e0104252806308960cbc2fc812504be08dc15086210c5a090c1ca83370262003a031c06300e2090419f4063807e09dc0cd8181024a097c15c822305ee0ad416a807300c602c2039c67300be037a020c02700c2010403985ad055a1a02039c02700c20aa4020c12504be0a84020825905aa0864039860504560d6c04281dc80e700fc020825904320ad4150875f00c218dc03b8621072a16da020c2a1024a097c03981c30c0a0784020808507aa0a2c1bf85fe810b1da42fe8395056e1032020c1190502130c0b5826906b60d44020812d066901ce030812504be18dc0fb81190c4216dc1ca833703b60cd40f3815903720a04003814d0d0d0186092825f04de09dc31b803b0e65009e030834109c2009c078807104820ac2038c277024a025a013c5dd0542088c0a781d3004e177a031c15f05ad009e11d8277024a097c013813d072a1792030c03f0bba17bc1908125030209bc117803b017d015600581bd00aa160403185e300c21f24339840b0be9018e0628055801606f402a4059805216ca02ac5e300b217e41ed8580807708bc12f82d506b60c6426282df04ad002e01f80110016018c01d87e501ee0154038865b051a0bca038c0230266060445c874d0c0e0b341738891015900ee031800b002200fc3f2818100e2178c099874d049618dc39b83a500be0494001851700b2)) (q (ReplayFast.packedGroup 6 0x17c0e5802f024e18e401f804d097200b410f8231066a0f8c0204003800214fc001800102ae00142e081c30c0e00ac0044005800a005c0134003800214fc002800112220b4c31b80030062055c0de800d0c2e000400f80390c0e044442b810905ca07fc0b281a30046001c00c8013025d003600b8760800700044888005047e03f400180170d5100163e180018002002c018801b041e003448c82e305d203942f18005006a003a006c00b0002006c10780110062003404782af09e2114c17182e9095e12d407280250065006e006800b00220004018808f05fe0e6c27883a50bc6001400d400d8016000401885e30042083c33182e901ca003400280351232003e33c803d0dd50036000800b0022008431c800f00190046008803680132134004404181f2002200cc0d7003100fe03a8008807b064c01f403b801201ec01f403981ba002201ac621003100ce00788e8806300e400c402f8022081a016c7130031009e1b28018804b121c01f4023804a002200fc2750011006e1b58018802f0eb400c400580ce0062001c0030c1100060088637004e0004002801701de033400d801f02ba075a00fc01f037a007c45780170c6e1d5c011401f8022000c00b8637004600dc2f085f7046e007a015c05f06d20062013c0110032000c31b801b002e008c01b85e1019a009c2d881330dfe0a641214027802203bc137804501de0144003814304a1007e00c80cd00461bfc0da86d9062d005e008801700161de40de40178022006c2f1800b006e005c16c802b0b65005e00887790c6e007c004808900ca005c11882df0521007e008803f03021de431585f90856127400f85270919005e004803f01120d541cc801708120a2c188401b8022000c00c8637003600862f1863900321da4186401d80221de200dc023006e178406683a50e4a0e6a00cc62d0023002401f8011003201fc144801b094a007401086390012009c00c801b00220e5422c84eb074a1f7a00ec0330011006e004803f0022006403f82890036060400e8023004320841e081af04360c7c2258126803b006c0058021004e00740e18372803b006c104870905c600a40de800901ca004400c83950c0a0c242fd804b003a1f8c3ef4029807e082417180e5085605a424e818b008612a2013c00900320cac00d81c30bf1008600882e10012004400c839511a9006e00480270033002401f800b0032017c03c801b0042084c2f186790ce60ba407d810508f2064c01640218036006402f85e31096002400886370032017c03e806f0046178c01f824b026218e419d842f0052001a00dc009007e002c2f1801900be004400d80230c6e01e448c86730cf20084107866305d2064c072802d8fca1baa010c009007e0064008801b004618dc03c87e50229006e01f80190036178c1518035001200fc00c805f0036178c12284c90e6213941d282db0c561f3c215401b8bc616cc31c826f0032017c12284c909ca092c2298131024d00660048011072a00641e0837880330064010801b0c7200fc005821305c60ba40728011079624641d2875909ce10bc0b4801c8037000c0058019004212940c080110036178c06980a48043008431c8009007e00b400883cb0c6e0b7c1d280190512002c1ca87590056084443a86c3027e0dec0f881e708a206f40dd85f4805b00fc00883cb074a006400580f70eb20844361813f06cd00ae09980d901490066004803f00220a2400c802303ca18dc3f2808e803300642d9401b801200fc0088289072a0c7c343825b0896036c003401980320024007803f058e031a00cc6390012003c00d85e30e2204c4163802b074a1cfc00c862a8057002411b801105120e54343825b06ee001c0f88173106e065c0e0833a803716cc00480110c6e0a241ca826f003604c42f1837906f60e940f887110e76181c060821f09260bba014c1b702ca04ba010c00900220e541bc401b8c6e09bc004801105120b72008c01b005614fc008800b020e1c2400480270035004600886390f7a006e010802900360c6c0054021807e00a400d800b0426178c17480ff021a008409986f70d62059c01840298036002c0148893005d00a601f800b0c6e00440ef8021020e00ac06687c702a900860088184803716cc010801b001100860108637001600ac07780cd012a0e942d9810704de0ba443383f48043002403c8029005e008401585d1063e00fc10782e9021a03fc315834b040600b42974021807e00bc014801106c60e6c2f88021006b181c3f281bc8043003c4298673004214dc034402f8c6e00ac2e880cc8057004431c40298006004401486270ba20334142862480230044017802b006a0c6c008802f006a0eac39f8003002200bc01a8911007500d600180350c3500ee3918608806b1f0c107845909d60ba41f88566805f002401f80110056002c01783ab020e1c8c39b86c30e121fc41958911027e17d2017c03f047e13843e185710e121fc407f842b085e064c0b484a90a621ebc11e88c880570024008802780fe16cc00ac00901ba09d41894011807e004400a800b0bc611e442987a301fe10ac0d9842f086212140b486ea802b002400880150bc60cbc00dc2c711010056008800b0bc600541d581070d5a1c1425583f4802b22040048093058e02dc48185ae8023005400880030c3606c42f14011807e) (ReplayFast.packedGroup 1 0xc0058031037a17e40e180010b6600ac00a40038016000c00e81bc8007002c001801d000a1c2401485f8800b16cc31b800101c209bc18b803b002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482636 : (runProg 6 (evenMask 217) (s2482636,get4 s2482636 0) p2482636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h33 h44 h52 h58 h64 h94 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482636 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1184,Z2475,Z4043⟩,⟨Z485,(R (R Z1471 u30 30) u157 157),Z2805,Z485⟩,⟨Z770,Z1754,Z3257,Z770⟩,⟨Z970,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u33 Z3946 33),Z970⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z1217,(R (R Z2589 u113 113) u122 122),Z4072⟩,⟨Z546,(R u94 Z1540 94),(R Z2857 u103 103),Z546⟩,⟨Z801,Z1861,Z3351,Z801⟩,⟨Z1016,(R u101 Z2304 101),Z3975,Z1016⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1296,Z2686,Z4113⟩,⟨Z595,Z1559,Z2908,Z595⟩,⟨Z892,(R u101 Z1938 101),Z3489,Z892⟩,⟨Z1067,Z2367,Z3997,Z1067⟩⟩,⟨⟨Z452,(R u123 Z1387 123),Z2781,Z452⟩,⟨(R u7 Z707 7),Z1606,Z3158,(R u7 Z707 7)⟩,⟨Z915,(R Z2061 u103 103),Z3745,Z915⟩,⟨(R u7 Z1139 7),Z2411,Z4019,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,Z2482,Z4050⟩,⟨Z500,(R u94 Z1528 94),Z2824,Z500⟩,⟨Z775,(R Z1761 u97 97),Z3294,Z775⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2250,Z3958,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z186,Z1223,Z2594,Z4078⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1544 94),Z2863,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z840 65),Z1868,Z3372,(R u65 Z840 65)⟩,⟨Z1020,Z2342,Z3980,Z1020⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2697 u124 124),Z4138⟩,⟨Z626,Z1566,(R u57 Z2925 57),Z626⟩,⟨Z899,Z2011,Z3503,Z899⟩,⟨Z1080,Z2372,Z4001,Z1080⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1423,Z2788,(R (R Z462 u2 2) u9 9)⟩,⟨(R u7 Z722 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u7 Z722 7)⟩,⟨Z926,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3823,Z926⟩,⟨(R u71 Z1158 71),Z2418,Z4027,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1199,Z2486,Z4059⟩,⟨Z520,(R u94 Z1532 94),Z2834,Z520⟩,⟨Z785,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3304,Z785⟩,⟨Z999,Z2258,Z3963,Z999⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z1227,(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),(R u33 Z4089 33)⟩,⟨Z577,(R u94 Z1551 94),(R (R Z2883 u64 64) u184 184),Z577⟩,⟨Z864,(R u101 Z1892 101),Z3386,Z864⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),(R (R Z2353 u38 38) u45 45),Z3984,(R (R (R Z1049 u5 5) u17 17) u53 53)⟩⟩,⟨⟨(R u71 Z366 71),Z1358,(R (R Z2748 u113 113) u125 125),Z4145⟩,⟨(R Z647 u69 69),Z1582,(R u123 (R u121 Z3038 121) 123),(R Z647 u69 69)⟩,⟨Z904,Z2051,Z3548,Z904⟩,⟨(R u94 Z1104 94),Z2379,Z4010,(R u94 Z1104 94)⟩⟩,⟨⟨Z473,Z1431,Z2793,Z473⟩,⟨(R u71 Z740 71),Z1641,(R (R Z3205 u122 122) u125 125),(R u71 Z740 71)⟩,⟨(R (R Z943 u3 3) u17 17),Z2158,Z3866,(R (R Z943 u3 3) u17 17)⟩,⟨(R u71 Z1167 71),Z2450,Z4032,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z141,Z1210,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z4064⟩,⟨Z526,(R u94 Z1536 94),Z2847,Z526⟩,⟨Z795,(R (R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52) u164 164),(R Z3311 u124 124),Z795⟩,⟨Z1006,Z2267,Z3971,Z1006⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1242 57),Z2677,(R u33 Z4099 33)⟩,⟨Z586,Z1555,Z2900,Z586⟩,⟨Z882,(R u101 Z1933 101),Z3425,Z882⟩,⟨Z1056,Z2361,Z3991,Z1056⟩⟩,⟨⟨Z386,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2768,Z4160⟩,⟨Z665,Z1586,(R u57 Z3106 57),Z665⟩,⟨Z909,Z2056,Z3613,Z909⟩,⟨Z1125,Z2389,Z4015,Z1125⟩⟩,⟨⟨Z479,(R Z1442 u124 124),Z2797,Z479⟩,⟨Z758,Z1749,(R (R (R Z3232 u59 59) u64 64) u191 191),Z758⟩,⟨Z948,(R (R Z2166 u105 105) u122 122),Z3940,Z948⟩,⟨(R u71 Z1174 71),Z2463,(R u33 Z4036 33),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1186,Z2477,Z4044⟩,⟨Z486,(R u94 Z1475 94),Z2806,Z486⟩,⟨Z771,Z1755,(R Z3261 u125 125),Z771⟩,⟨Z971,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z3951,Z971⟩⟩,⟨⟨Z179,Z1219,(R (R Z2591 u113 113) u122 122),Z4073⟩,⟨Z547,(R u94 Z1541 94),(R Z2858 u103 103),Z547⟩,⟨Z802,Z1865,Z3353,Z802⟩,⟨Z1017,(R (R Z2325 u105 105) u125 125),Z3976,Z1017⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2689,Z4132⟩,⟨Z596,Z1560,Z2909,Z596⟩,⟨Z894,(R u101 Z1939 101),Z3491,Z894⟩,⟨(R Z1070 u69 69),Z2368,Z3998,(R Z1070 u69 69)⟩⟩,⟨⟨Z453,(R Z1388 u89 89),Z2783,Z453⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3166,(R u7 Z710 7)⟩,⟨Z916,Z2117,Z3754,Z916⟩,⟨(R u7 Z1146 7),Z2412,(R u33 Z4020 33),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1195,Z2483,(R u33 Z4051 33)⟩,⟨Z503,(R u94 Z1529 94),(R (R Z2829 u39 39) u53 53),Z503⟩,⟨Z777,(R Z1763 u97 97),Z3298,Z777⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2251,Z3960,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z187,Z1224,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),(R u33 Z4079 33)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1545 94),Z2875,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z1869,Z3382,(R u65 Z843 65)⟩,⟨Z1021,Z2345,Z3981,Z1021⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2698 u124 124),Z4139⟩,⟨Z637,Z1579,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z637⟩,⟨Z901,Z2028,Z3505,Z901⟩,⟨Z1088,Z2373,(R u33 Z4003 33),Z1088⟩⟩,⟨⟨Z467,Z1425,Z2790,Z467⟩,⟨(R u7 Z723 7),(R u94 Z1634 94),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u7 Z723 7)⟩,⟨Z935,(R (R (R (R Z2142 u34 34) u41 41) u58 58) u170 170),Z3824,Z935⟩,⟨(R u71 Z1161 71),(R Z2434 u103 103),Z4028,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1200,Z2487,Z4060⟩,⟨Z522,(R u94 Z1533 94),Z2836,Z522⟩,⟨Z790,Z1818,Z3305,Z790⟩,⟨Z1000,Z2260,Z3964,Z1000⟩⟩,⟨⟨(R Z295 u69 69),Z1228,(R Z2643 u113 113),(R u33 Z4091 33)⟩,⟨Z579,(R u94 Z1552 94),(R (R (R Z2884 u52 52) u64 64) u184 184),Z579⟩,⟨Z875,(R u101 Z1901 101),Z3388,Z875⟩,⟨Z1050,Z2356,(R u33 Z3985 33),Z1050⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2753,Z4146⟩,⟨Z652,Z1583,(R u123 (R u121 Z3039 121) 123),Z652⟩,⟨Z905,Z2053,Z3555,Z905⟩,⟨(R u94 Z1119 94),Z2380,Z4011,(R u94 Z1119 94)⟩⟩,⟨⟨Z476,Z1432,Z2794,Z476⟩,⟨(R u71 Z742 71),(R u94 Z1644 94),Z3211,(R u71 Z742 71)⟩,⟨Z944,Z2161,Z3867,Z944⟩,⟨(R u71 Z1169 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4033,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z160,Z1212,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),(R u33 Z4065 33)⟩,⟨Z529,(R u94 Z1537 94),(R Z2853 u103 103),Z529⟩,⟨Z796,(R (R (R (R Z1843 u35 35) u44 44) u52 52) u164 164),(R Z3313 u124 124),Z796⟩,⟨Z1008,(R Z2270 u124 124),Z3972,Z1008⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),Z2679,(R u33 Z4101 33)⟩,⟨Z587,Z1556,Z2904,Z587⟩,⟨(R (R Z887 u2 2) u17 17),(R u101 Z1934 101),Z3427,(R (R Z887 u2 2) u17 17)⟩,⟨Z1058,Z2362,Z3992,Z1058⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1367 u59 59) u155 155),Z2771,Z4163⟩,⟨(R (R Z678 u30 30) u142 142),Z1588,(R u57 Z3112 57),(R (R Z678 u30 30) u142 142)⟩,⟨Z910,Z2057,Z3689,Z910⟩,⟨(R u7 Z1132 7),Z2401,Z4016,(R u7 Z1132 7)⟩⟩,⟨⟨Z480,(R (R Z1468 u30 30) u157 157),Z2798,Z480⟩,⟨Z761,Z1750,(R (R (R Z3233 u59 59) u64 64) u191 191),Z761⟩,⟨Z952,(R (R Z2167 u105 105) u122 122),Z3942,Z952⟩,⟨(R u71 Z1175 71),Z2465,Z4038,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1187,Z2478,Z4046⟩,⟨Z491,(R (R Z1499 u89 89) u125 125),Z2811,Z491⟩,⟨Z772,Z1758,Z3292,Z772⟩,⟨Z973,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),Z3952,Z973⟩⟩,⟨⟨Z181,Z1221,(R (R Z2592 u113 113) u122 122),Z4075⟩,⟨Z548,(R u94 Z1542 94),Z2859,Z548⟩,⟨Z803,Z1866,Z3357,Z803⟩,⟨Z1018,Z2329,Z3978,Z1018⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2692,Z4134⟩,⟨Z597,Z1562,Z2910,Z597⟩,⟨Z895,(R u101 Z1940 101),Z3495,Z895⟩,⟨(R Z1075 u69 69),Z2369,Z3999,(R Z1075 u69 69)⟩⟩,⟨⟨Z456,Z1421,Z2784,Z456⟩,⟨(R u7 Z713 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u7 Z713 7)⟩,⟨Z917,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3756,Z917⟩,⟨(R u7 Z1148 7),Z2414,Z4025,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1196,Z2484,Z4056⟩,⟨Z512,(R u94 Z1530 94),(R (R Z2830 u39 39) u53 53),Z512⟩,⟨Z778,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3299,Z778⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2253,Z3961,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z189 u67 67),Z1225,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R u33 Z4085 33)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1546 94),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z1870,Z3384,(R u65 Z849 65)⟩,⟨Z1022,Z2348,Z3982,Z1022⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1338 u89 89) u122 122),(R u101 Z2729 101),Z4141⟩,⟨Z638,Z1580,(R u123 (R u121 Z3036 121) 123),Z638⟩,⟨Z902,Z2029,Z3519,Z902⟩,⟨Z1089,Z2374,Z4008,Z1089⟩⟩,⟨⟨Z469,Z1426,Z2791,Z469⟩,⟨(R u7 Z725 7),(R u94 Z1635 94),(R u94 Z3199 94),(R u7 Z725 7)⟩,⟨(R (R Z938 u3 3) u17 17),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3825,(R (R Z938 u3 3) u17 17)⟩,⟨(R u71 Z1163 71),Z2435,Z4029,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1202,Z2541,Z4061⟩,⟨Z523,(R u94 Z1534 94),Z2837,Z523⟩,⟨Z791,(R (R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52) u164 164),Z3306,Z791⟩,⟨Z1002,Z2262,Z3965,Z1002⟩⟩,⟨⟨(R Z298 u69 69),Z1229,Z2674,(R u33 Z4093 33)⟩,⟨Z581,Z1553,(R (R (R Z2885 u52 52) u64 64) u184 184),Z581⟩,⟨Z877,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3390,Z877⟩,⟨Z1053,Z2358,Z3987,Z1053⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2764,Z4154⟩,⟨Z653,Z1584,(R u123 (R u121 Z3040 121) 123),Z653⟩,⟨Z906,Z2054,Z3559,Z906⟩,⟨(R u94 Z1120 94),Z2382,Z4012,(R u94 Z1120 94)⟩⟩,⟨⟨Z477,Z1434,Z2795,Z477⟩,⟨(R u71 Z748 71),(R u94 Z1647 94),Z3225,(R u71 Z748 71)⟩,⟨Z945,(R (R Z2164 u105 105) u122 122),Z3868,Z945⟩,⟨(R u71 Z1171 71),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4034,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z161,Z1213,Z2580,Z4067⟩,⟨Z531,(R u94 Z1538 94),(R Z2855 u103 103),Z531⟩,⟨Z797,(R (R (R (R Z1844 u34 34) u44 44) u52 52) u164 164),Z3318,Z797⟩,⟨Z1009,(R Z2273 u124 124),Z3973,Z1009⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1256 u9 9) u17 17),Z2680,Z4110⟩,⟨Z593,Z1557,Z2906,Z593⟩,⟨(R (R Z889 u2 2) u17 17),(R u101 Z1936 101),Z3469,(R (R Z889 u2 2) u17 17)⟩,⟨Z1060,Z2365,Z3993,Z1060⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1384,(R (R Z2776 u38 38) u53 53),Z4164⟩,⟨(R u94 Z694 94),Z1589,(R u57 Z3118 57),(R u94 Z694 94)⟩,⟨Z911,(R Z2059 u103 103),Z3694,Z911⟩,⟨(R u7 Z1135 7),(R (R Z2408 u39 39) u45 45),Z4017,(R u7 Z1135 7)⟩⟩,⟨⟨Z481,(R (R Z1469 u30 30) u157 157),Z2799,Z481⟩,⟨Z764,Z1752,(R (R (R Z3234 u59 59) u64 64) u191 191),Z764⟩,⟨(R Z964 u67 67),(R (R Z2168 u105 105) u122 122),Z3943,(R Z964 u67 67)⟩,⟨Z1177,Z2470,Z4041,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1191,Z2479,Z4048⟩,⟨Z493,(R u94 Z1527 94),Z2813,Z493⟩,⟨Z774,(R Z1760 u97 97),Z3293,Z774⟩,⟨Z982,(R Z2218 u105 105),Z3956,Z982⟩⟩,⟨⟨Z184,Z1222,(R Z2593 u122 122),Z4077⟩,⟨Z557,(R u94 Z1543 94),Z2862,Z557⟩,⟨Z804,Z1867,Z3359,Z804⟩,⟨Z1019,Z2341,Z3979,Z1019⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2694 u124 124),Z4136⟩,⟨Z598,Z1563,Z2911,Z598⟩,⟨Z897,(R u101 Z1941 101),Z3501,Z897⟩,⟨Z1076,Z2371,Z4000,Z1076⟩⟩,⟨⟨Z459,Z1422,Z2786,Z459⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u7 Z714 7)⟩,⟨Z924,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3811,Z924⟩,⟨(R u7 Z1149 7),Z2415,Z4026,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1197,Z2485,Z4057⟩,⟨(R (R Z514 u3 3) u9 9),(R u94 Z1531 94),Z2833,(R (R Z514 u3 3) u9 9)⟩,⟨Z780,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3300,Z780⟩,⟨Z997,Z2256,Z3962,Z997⟩⟩,⟨⟨(R Z190 u67 67),Z1226,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),(R u33 Z4087 33)⟩,⟨Z574,(R u94 Z1547 94),(R (R (R Z2881 u52 52) u64 64) u184 184),Z574⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1891 101),Z3385,(R (R Z859 u89 89) u113 113)⟩,⟨Z1023,(R (R Z2351 u38 38) u45 45),Z3983,Z1023⟩⟩,⟨⟨(R u71 Z365 71),Z1341,(R u101 Z2742 101),Z4143⟩,⟨(R Z646 u69 69),Z1581,(R u123 (R u121 Z3037 121) 123),(R Z646 u69 69)⟩,⟨Z903,(R (R Z2035 u38 38) u39 39),Z3545,Z903⟩,⟨(R (R Z1097 u30 30) u150 150),Z2375,Z4009,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨Z470,Z1428,Z2792,Z470⟩,⟨(R u71 Z739 71),(R u94 Z1636 94),(R u94 Z3200 94),(R u71 Z739 71)⟩,⟨(R (R Z940 u3 3) u17 17),Z2154,Z3854,(R (R Z940 u3 3) u17 17)⟩,⟨(R u71 Z1165 71),Z2439,Z4030,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1205,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z4063⟩,⟨Z525,(R u94 Z1535 94),Z2841,Z525⟩,⟨Z794,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z3310,Z794⟩,⟨Z1004,Z2264,(R u33 Z3966 33),Z1004⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1239 57),Z2676,(R u33 Z4095 33)⟩,⟨Z583,Z1554,Z2896,Z583⟩,⟨Z879,(R u101 Z1932 101),Z3415,Z879⟩,⟨Z1054,Z2359,Z3990,Z1054⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2766,Z4157⟩,⟨Z656,Z1585,(R u123 (R u121 Z3041 121) 123),Z656⟩,⟨Z908,Z2055,Z3610,Z908⟩,⟨(R u94 Z1122 94),Z2388,Z4013,(R u94 Z1122 94)⟩⟩,⟨⟨Z478,Z1437,Z2796,Z478⟩,⟨(R u71 Z751 71),Z1657,Z3231,(R u71 Z751 71)⟩,⟨Z947,(R Z2165 u105 105),Z3872,Z947⟩,⟨(R u71 Z1172 71),Z2462,Z4035,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1215,(R (R Z2588 u113 113) u122 122),Z4070⟩,⟨(R Z545 u67 67),(R u94 Z1539 94),(R Z2856 u103 103),(R Z545 u67 67)⟩,⟨Z800,Z1856,Z3328,Z800⟩,⟨Z1015,(R Z2274 u124 124),Z3974,Z1015⟩⟩,⟨⟨(R u71 Z330 71),Z1288,Z2685,Z4112⟩,⟨Z594,Z1558,Z2907,Z594⟩,⟨Z891,(R u101 Z1937 101),Z3472,Z891⟩,⟨Z1062,Z2366,Z3995,Z1062⟩⟩,⟨⟨Z440,(R u123 Z1386 123),Z2780,Z4167⟩,⟨(R u94 Z695 94),Z1600,(R (R Z3129 u45 45) u53 53),(R u94 Z695 94)⟩,⟨Z912,(R Z2060 u103 103),Z3743,Z912⟩,⟨(R u7 Z1137 7),Z2409,Z4018,(R u7 Z1137 7)⟩⟩,⟨⟨Z482,(R (R Z1470 u30 30) u157 157),Z2801,Z482⟩,⟨Z768,Z1753,(R (R (R Z3236 u59 59) u64 64) u191 191),Z768⟩,⟨(R Z969 u67 67),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3944,(R Z969 u67 67)⟩,⟨Z1182,Z2472,Z4042,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482636 ok2482636)
