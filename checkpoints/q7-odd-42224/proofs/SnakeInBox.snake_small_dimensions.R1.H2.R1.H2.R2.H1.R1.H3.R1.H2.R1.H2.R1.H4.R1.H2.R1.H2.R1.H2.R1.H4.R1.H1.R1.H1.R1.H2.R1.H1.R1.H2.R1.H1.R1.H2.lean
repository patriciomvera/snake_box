import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 57349) (lf 991287) (lf 62129454227529) (lf 3375473)) (node (lf 2214731785) (lf 8486430125394151096454) (lf 132507192058031) (lf 109961363914776)) (node (lf 86441664369572614550798358) (lf 46734814781461) (lf 8255135803) (lf 125356808634426)) (node (lf 10994736881380318601250) (lf 53332690034775) (lf 3457325) (lf 136355548954736))) (node (node (lf 1409359877) (lf 516151) (lf 132506789388457) (lf 3506553)) (node (lf 1220629) (lf 1044949476249731208) (lf 9445818464107210014928) (lf 109962437656616)) (node (lf 123705863905425) (lf 103367511432038939215151126) (lf 1720442135784439870) (lf 16644595832)) (node (lf 4228243495) (lf 12986944727638820388896) (lf 3506497) (lf 4228243495))) (node (node (lf 1237127) (lf 175926021586976) (lf 68727060930667) (lf 3506559)) (node (lf 87421443301523) (lf 7315497029) (lf 13651140118578578866258) (lf 12080242740)) (node (lf 6778298373) (lf 53332287332425) (lf 3416479) (lf 15435874383)) (node (lf 925745) (lf 107598678076773038304280612) (lf 3342673) (lf 925745))) (node (node (lf 106501) (lf 97926681079912863791333380) (lf 139104127639781) (lf 14362402902)) (node (lf 1269787) (lf 53331750395921) (lf 974935) (lf 116560447045686)) (node (lf 127005338443943) (lf 68725718605909) (lf 3277079) (lf 126458199326806)) (node (lf 3557072917) (lf 128108608413863) (lf 3490145) (lf 3557072917)))) (node (node (node (lf 9518817198302440767492) (lf 335897) (lf 66528037642313) (lf 3482023)) (node (lf 5436219409) (lf 40136939708425) (lf 62129856946257) (lf 117657945423896)) (node (lf 14966579351) (lf 102762974708232082422267924) (lf 1711436586065756252) (lf 138550948364346)) (node (lf 7315218469) (lf 6376087639) (lf 3424565) (lf 7315218469))) (node (node (lf 10000343173) (lf 4228341807) (lf 136905372803273) (lf 3375485)) (node (lf 5704687637) (lf 1679555) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 2886000675) (lf 14899929286) (lf 141304224751841) (lf 116561655005256)) (node (lf 12819243183) (lf 141302345474209) (lf 3227975) (lf 12819243183))) (node (node (lf 13745036271621) (lf 811075) (lf 8389501035) (lf 11274616839)) (node (lf 118208171548823) (lf 663631) (lf 8121131061) (lf 123157382692916)) (node (lf 99517145063557) (lf 48933972287513) (lf 3547567) (lf 16643981391)) (node (lf 132503030849705) (lf 107598678076773038304034852) (lf 3473749) (lf 132503030849705))) (node (node (lf 385041) (lf 125907571875973) (lf 139104127590605) (lf 15436144742)) (node (lf 6107389979) (lf 62128917192721) (lf 2039929) (lf 126456051843126)) (node (lf 1384489) (lf 8389402717) (lf 3473693) (lf 125359358771296)) (node (lf 103366241058964) (lf 1071984270166769830) (lf 3391845) (lf 103366241058964)))) (node (node (node (lf 1597573) (lf 1414197357364863018) (lf 128108608659625) (lf 3424627)) (node (lf 11879587985) (lf 99135754491495030974873608) (lf 62129722499121) (lf 131951596797976)) (node (lf 6509830175) (lf 14765695124) (lf 141304224522429) (lf 14362894422)) (node (lf 1351139265060618276) (lf 1843297) (lf 3522871) (lf 1351139265060618276))) (node (node (lf 13221666949) (lf 105015911309487) (lf 8855486620552901755048) (lf 3473789)) (node (lf 99516071190661) (lf 1925327) (lf 958563) (lf 131952670539816)) (node (lf 55528088969251) (lf 53332287348821) (lf 141304157569248) (lf 126457259802696)) (node (lf 16040452263) (lf 6913040483) (lf 3424585) (lf 16040452263))) (node (node (lf 79790579942186610048679940) (lf 46734412161093) (lf 68727060930637) (lf 12214255623)) (node (lf 7896026205551422750854) (lf 1712335) (lf 7852564565) (lf 136351522422836)) (node (lf 1368103) (lf 6376104027) (lf 3211535) (lf 123159530176596)) (node (lf 1499317) (lf 127558718357668) (lf 3490135) (lf 1499317))) (node (node (lf 1433745) (lf 8412670172895966150788) (lf 7584211051) (lf 16644104312)) (node (lf 1279039888104259596) (lf 123709085524113) (lf 2097401) (lf 12482797626)) (node (lf 1044931881915957384) (lf 123709890978005) (lf 3211559) (lf 138553498501216)) (node (lf 11437512784544503480342) (lf 66527500755045) (lf 3359079) (lf 11437512784544503480342)))) (node (node (node (lf 1597603) (lf 16912982202) (lf 136904835915945) (lf 3408249)) (node (lf 1812111379) (lf 1044949476249747652) (lf 13577312604388730732592) (lf 100066832859176)) (node (lf 6509830161) (lf 48934106587207) (lf 8255299679) (lf 15436636262)) (node (lf 3288719403) (lf 12986944728738600517712) (lf 3375425) (lf 3288719403))) (node (node (lf 188423) (lf 105015844126878) (lf 16040943787) (lf 3383707)) (node (lf 954862087049461892) (lf 1053962173398220994) (lf 974931) (lf 102266661453876)) (node (lf 55528894308389) (lf 53332287348809) (lf 3227907) (lf 14228774996)) (node (lf 7583703087) (lf 6913024035) (lf 3195211) (lf 7583703087))) (node (node (lf 92919001391241) (lf 55530236715013) (lf 8389501029) (lf 1597575)) (node (lf 87971199107220) (lf 1712209) (lf 8121147495) (lf 13087719478)) (node (lf 96218610196643) (lf 122060556427418) (lf 3326223) (lf 136353669906516)) (node (lf 1532087) (lf 108203214782563847118798886) (lf 3375457) (lf 1532087))) (node (node (lf 1433759) (lf 98531217785703672605851654) (lf 7449960551) (lf 100065759117336)) (node (lf 6375612447) (lf 5704933395) (lf 8389615675) (lf 13893058618)) (node (lf 3959775267) (lf 139103322218709) (lf 3326247) (lf 138553766936676)) (node (lf 104465886920854) (lf 62129454243913) (lf 3506535) (lf 104465886920854))))) (node (node (node (node (lf 155653) (lf 434217) (lf 62129454227497) (lf 3408241)) (node (lf 3288473609) (lf 8486466157489704943750) (lf 1080995317913600174) (lf 10201194520)) (node (lf 10805829783) (lf 102762974726248130400632900) (lf 2072701) (lf 126456320278586)) (node (lf 102266259726498) (lf 6510338139) (lf 3522861) (lf 138554572243056))) (node (node (lf 2483101701) (lf 516143) (lf 136904835899593) (lf 3539321)) (node (lf 5704425491) (lf 876635) (lf 9445818464107210014896) (lf 11274936360)) (node (lf 123156108132496) (lf 103367511405016791359471638) (lf 1720442135247568958) (lf 16912449603)) (node (lf 7449468967) (lf 141302345490653) (lf 3522881) (lf 7449468967))) (node (node (lf 1368199) (lf 565315) (lf 7584194667) (lf 3539327)) (node (lf 100615582834835) (lf 14027432133) (lf 8389599349) (lf 13893009460)) (node (lf 55528894275589) (lf 66526963769429) (lf 3449251) (lf 15436734566)) (node (lf 7583703081) (lf 107598382910851810972958756) (lf 3375445) (lf 7583703081))) (node (node (lf 630797) (lf 117111747322053) (lf 139104396091621) (lf 15033491552)) (node (lf 2080595987) (lf 62128917192777) (lf 974903) (lf 117659958689846)) (node (lf 127005875314855) (lf 68725987057749) (lf 3195163) (lf 131955757547606)) (node (lf 1387172460461588500) (lf 130857454854342) (lf 3514795) (lf 1387172460461588500)))) (node (node (node (lf 1106053) (lf 991273) (lf 62129453998121) (lf 3506545)) (node (lf 82209907429036952849055752) (lf 48933703852101) (lf 62129856946225) (lf 123155503644696)) (node (lf 14966841503) (lf 102762974726246480931749908) (lf 1711436586065690716) (lf 13423370312)) (node (lf 7315267621) (lf 6376054815) (lf 3473717) (lf 7315267621))) (node (node (lf 11074084997) (lf 4228341791) (lf 136905372803241) (lf 3391869)) (node (lf 99516071190675) (lf 1794253) (lf 9445818463007429755056) (lf 123156577386536)) (node (lf 11208532131) (lf 14899929238) (lf 141304224686305) (lf 117661166649416)) (node (lf 16040468655) (lf 141302345375905) (lf 3260743) (lf 16040468655))) (node (node (lf 22541129293829) (lf 1614019) (lf 68727060930661) (lf 11275395112)) (node (lf 118209782161559) (lf 647239) (lf 8389566565) (lf 125356405981236)) (node (lf 125906229469349) (lf 66526426865689) (lf 3383707) (lf 16644694136)) (node (lf 132503030800529) (lf 128108474179749) (lf 3490133) (lf 132503030800529))) (node (node (lf 647185) (lf 125908377182341) (lf 1135039063399416012) (lf 16107044871)) (node (lf 10404369013426501148690) (lf 101553901283135817486237712) (lf 13872496543863466164312) (lf 131953610063926)) (node (lf 792726454291169416) (lf 6241820749) (lf 3522845) (lf 126458870415456)) (node (lf 1499191) (lf 130857387475110) (lf 3424613) (lf 1499191)))) (node (node (node (lf 1204359) (lf 1414197357364863002) (lf 136905372803303) (lf 3506547)) (node (lf 14027071633) (lf 99135754527523827993837576) (lf 13577312605488510992464) (lf 136349643374616)) (node (lf 270361) (lf 14295793812) (lf 140754468831420) (lf 15033983072)) (node (lf 1351139265060618252) (lf 53332690018385) (lf 3359035) (lf 1351139265060618252))) (node (node (lf 13221798021) (lf 105015911309471) (lf 7315742763) (lf 3506557)) (node (lf 117108257235077) (lf 1794243) (lf 958547) (lf 136350717116456)) (node (lf 3557072931) (lf 48934106603593) (lf 3187075) (lf 131954818023496)) (node (lf 8781505959783715651750) (lf 7181475939) (lf 3457353) (lf 8781505959783715651750))) (node (node (lf 92919001325701) (lf 55530505183301) (lf 8389533805) (lf 12214919222)) (node (lf 1253401) (lf 1695943) (lf 7852564533) (lf 138550545711156)) (node (lf 56628003282983) (lf 6376087579) (lf 3244303) (lf 125358553464916)) (node (lf 1532085) (lf 1892455) (lf 3539287) (lf 1532085))) (node (node (lf 1695889) (lf 1630279) (lf 7584211047) (lf 16912539772)) (node (lf 1279072873855795212) (lf 8855446076609906966672) (lf 2040040) (lf 13087752250)) (node (lf 1044931881915941000) (lf 139103322218715) (lf 3227943) (lf 126459138850916)) (node (lf 12819292327) (lf 57731273498697) (lf 3408231) (lf 12819292327)))) (node (node (node (lf 873787397950718084) (lf 1564735) (lf 128108608430249) (lf 3424633)) (node (lf 1812127763) (lf 8560226109437932765320) (lf 132507192107185) (lf 102265856147496)) (node (lf 794657) (lf 52232775721031) (lf 7449862207) (lf 16107044931)) (node (lf 3288719399) (lf 12986944728738600517664) (lf 3408193) (lf 3288719399))) (node (node (lf 319495) (lf 516145) (lf 130857723322538) (lf 3408255)) (node (lf 1237015) (lf 5436448837) (lf 1007715) (lf 12080144436)) (node (lf 55528088969221) (lf 66526963769431) (lf 3252619) (lf 14362992726)) (node (lf 401449) (lf 1876069) (lf 3244363) (lf 401449))) (node (node (lf 110511187435657) (lf 55531042086981) (lf 7315693645) (lf 13422878792)) (node (lf 84122707067016) (lf 53331750395977) (lf 8121147479) (lf 109963377180726)) (node (lf 100616656707747) (lf 1810525) (lf 3408145) (lf 138552693194836)) (node (lf 1499299) (lf 108203214755541699262988326) (lf 3408225) (lf 1499299))) (node (node (lf 1695919) (lf 98531217821735768159698950) (lf 7449927727) (lf 102264782405656)) (node (lf 6375596059) (lf 6107619411) (lf 1007723) (lf 116560715481146)) (node (lf 7181000739) (lf 139103053717709) (lf 3195179) (lf 131956831289446)) (node (lf 450613) (lf 62129454243881) (lf 3539303) (lf 450613))))) (node (node (node (node (lf 286725) (lf 434201) (lf 66527500738633) (lf 3441009)) (node (lf 5435957257) (lf 1646665) (lf 1076488969238724782) (lf 13892780056)) (node (lf 12819112095) (lf 102762089264516544363790356) (lf 14020088513050675347548) (lf 131953878499386)) (node (lf 128654538793122) (lf 6510338135) (lf 3375413) (lf 138555109113976))) (node (node (lf 4630585349) (lf 516127) (lf 136904835899561) (lf 3187075)) (node (lf 5704458261) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 13892911144)) (node (lf 2617548835) (lf 103367511432038939215052822) (lf 1720439936224313406) (lf 16913031292)) (node (lf 7449600047) (lf 141302345490593) (lf 3547567) (lf 7449600047))) (node (node (lf 1630343) (lf 581699) (lf 68726792478821) (lf 10200743943)) (node (lf 118207768879251) (lf 14832738501) (lf 8121131109) (lf 116560312827956)) (node (lf 99517145063587) (lf 53332287332377) (lf 3482023) (lf 16107044943)) (node (lf 62125695639569) (lf 107598678058756990325784612) (lf 3391829) (lf 62125695639569))) (node (node (lf 13691388045) (lf 125908377215173) (lf 132507057823949) (lf 15301927012)) (node (lf 3959676955) (lf 53331750363153) (lf 7986798679) (lf 123157516910646)) (node (lf 127005875298467) (lf 6510321749) (lf 3391773) (lf 136353804124246)) (node (lf 12685058197) (lf 130857454854310) (lf 3539297) (lf 12685058197)))) (node (node (node (lf 1204357) (lf 991257) (lf 132506789404901) (lf 3359091)) (node (lf 11879456905) (lf 57729796874309) (lf 62129856913489) (lf 125354526933016)) (node (lf 1318945) (lf 102762974726248130400518164) (lf 1711436585663037532) (lf 1695939)) (node (lf 7315169293) (lf 123710025162911) (lf 3522869) (lf 7315169293))) (node (node (lf 13221568645) (lf 4228309039) (lf 132506789159081) (lf 3416479)) (node (lf 117108257235091) (lf 1925325) (lf 974965) (lf 125355600674856)) (node (lf 1351843) (lf 14430027926) (lf 141303956250849) (lf 123158724870216)) (node (lf 11745452199) (lf 1153045214564942032) (lf 3342663) (lf 11745452199))) (node (node (lf 40133315338245) (lf 1630403) (lf 62129722662989) (lf 12080021511)) (node (lf 118209782210711) (lf 778319) (lf 8389566549) (lf 126455917625396)) (node (lf 125905424130181) (lf 66526963769417) (lf 3227913) (lf 16913129596)) (node (lf 97318457376912) (lf 129757943210180) (lf 3359063) (lf 97318457376912))) (node (node (lf 9961593105864873607174) (lf 7822338331541218279556) (lf 1135037413930598604) (lf 16107233392)) (node (lf 2214813717) (lf 132506252353741) (lf 17181909224) (lf 136351656640566)) (node (lf 1044931881915957412) (lf 8389369941) (lf 3490079) (lf 131956428636256)) (node (lf 4228309015) (lf 1908841) (lf 3457381) (lf 4228309015)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 132506789404841) (lf 3252619)) (node (lf 14027202705) (lf 99135754527527676485877768) (lf 13577312605488510992432) (lf 138548666662936)) (node (lf 6509830169) (lf 120960574849172) (lf 140754468700348) (lf 15302418532)) (node (lf 1351139265060569100) (lf 53332690018337) (lf 3522875) (lf 1351139265060569100))) (node (node (lf 7231862348606289805445) (lf 105015844192430) (lf 7449960491) (lf 3539325)) (node (lf 117110136316053) (lf 1925315) (lf 1007735) (lf 138549740404776)) (node (lf 6778298403) (lf 66526426882133) (lf 3195139) (lf 136352864600136)) (node (lf 1450033) (lf 6778806307) (lf 3490121) (lf 1450033))) (node (node (lf 110511187370117) (lf 55531042054213) (lf 7584194637) (lf 12482723847)) (node (lf 88520954929289) (lf 1827023) (lf 7852433461) (lf 102266795671606)) (node (lf 56628540203047) (lf 104576584825608357357961242) (lf 3260687) (lf 126458065109076)) (node (lf 1482915) (lf 61029942616163) (lf 3359067) (lf 1482915))) (node (node (lf 1302663) (lf 56630687899719) (lf 62129856897071) (lf 92369177608216)) (node (lf 1279072873855746060) (lf 5839167571) (lf 17181909224) (lf 109963645616186)) (node (lf 1400875) (lf 139103053766869) (lf 3260711) (lf 131956697071716)) (node (lf 12282290327) (lf 57731273498665) (lf 3424615) (lf 12282290327)))) (node (node (node (lf 1089541) (lf 4228341791) (lf 136905372803301) (lf 3449251)) (node (lf 10134659219) (lf 1044945627757707400) (lf 141303419347121) (lf 11274838056)) (node (lf 6509830169) (lf 48934106488855) (lf 1720442135784570974) (lf 16107724912)) (node (lf 7449485359) (lf 12986944728738600452128) (lf 3440961) (lf 7449485359))) (node (node (lf 581639) (lf 516129) (lf 1941613) (lf 3441023)) (node (lf 84022336846697872777953286) (lf 6241787981) (lf 1007699) (lf 13087703092)) (node (lf 3557072901) (lf 66526426882121) (lf 3326211) (lf 15034081376)) (node (lf 7583703081) (lf 59930162274341) (lf 3342667) (lf 7583703081))) (node (node (lf 110512261243017) (lf 46734412128261) (lf 132507057873125) (lf 1695879)) (node (lf 87971199107208) (lf 62127843418185) (lf 8121147447) (lf 12214460470)) (node (lf 127004935774371) (lf 53332555817045) (lf 3490065) (lf 123159664394326)) (node (lf 1499283) (lf 108203214782563847118569510) (lf 3440993) (lf 1499283))) (node (node (lf 927837191354318982) (lf 127008023060679) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 4228112407) (lf 5839151123) (lf 1007707) (lf 117660227125306)) (node (lf 7181131819) (lf 1135030266232520908) (lf 3391789) (lf 136354877866086)) (node (lf 450601) (lf 66527500755017) (lf 3211631) (lf 450601))))) (node (node (node (node (lf 548869) (lf 991285) (lf 57731139051561) (lf 3457393)) (node (lf 5436088337) (lf 44535120453701) (lf 1974385) (lf 116558433779736)) (node (lf 14966595743) (lf 102762974726248130400632852) (lf 1711436586065756268) (lf 136351925076026)) (node (lf 128655344099490) (lf 6510338079) (lf 3391797) (lf 128655344099490))) (node (node (lf 2483200005) (lf 4228341815) (lf 128108474212521) (lf 3219847)) (node (lf 5704425477) (lf 1695949) (lf 9445818464107209818288) (lf 116559507521576)) (node (lf 2885984291) (lf 103367511432038389123694614) (lf 141304224751857) (lf 13893173320)) (node (lf 11879702695) (lf 123709890896033) (lf 3178821) (lf 11879702695))) (node (node (lf 1122313) (lf 680003) (lf 7315742821) (lf 10201653272)) (node (lf 100615985504407) (lf 15906480325) (lf 8121131093) (lf 117659824472116)) (node (lf 125905424130211) (lf 66526426865737) (lf 3514795) (lf 16107823216)) (node (lf 7583703057) (lf 107598678076771388835266596) (lf 3424597) (lf 7583703057))) (node (node (lf 253969) (lf 117111478853765) (lf 139104396091597) (lf 15435874311)) (node (lf 3959644179) (lf 62127843385361) (lf 7986798647) (lf 125356540198966)) (node (lf 8486322024707295297670) (lf 6510321741) (lf 3440925) (lf 138552827412566)) (node (lf 103915996881045) (lf 127558852591782) (lf 3375461) (lf 103915996881045)))) (node (node (node (lf 1335429) (lf 1531963) (lf 136904835916005) (lf 3391859)) (node (lf 14026940553) (lf 99135754527527676485877828) (lf 62129856716849) (lf 126454038577176)) (node (lf 270367) (lf 14765695172) (lf 141304224653501) (lf 14228676692)) (node (lf 1351106279309082636) (lf 1008928926708908190) (lf 3359031) (lf 1351106279309082636))) (node (node (lf 11074183301) (lf 4228309023) (lf 136904835670185) (lf 3441021)) (node (lf 117110136283283) (lf 1794255) (lf 1007733) (lf 126455112319016)) (node (lf 1351717) (lf 122060220711062) (lf 141304157634784) (lf 125357748158536)) (node (lf 16040452267) (lf 1153045214430625952) (lf 3375433) (lf 16040452267))) (node (node (lf 40134926016521) (lf 1613893) (lf 7584194661) (lf 12080701492)) (node (lf 6715326495144419672198) (lf 909391) (lf 8389566517) (lf 131953475846196)) (node (lf 1026919682161262724) (lf 53332287234073) (lf 3162383) (lf 117661971955796)) (node (lf 131953275027600) (lf 129757943210148) (lf 3424599) (lf 131953275027600))) (node (node (lf 1187975) (lf 8412634141899923931268) (lf 1957999) (lf 16643981319)) (node (lf 6241345557) (lf 132506252353737) (lf 17181909224) (lf 138550679928886)) (node (lf 1044928033423917192) (lf 8389369933) (lf 3522847) (lf 136354475212896)) (node (lf 3691307031) (lf 62129454243941) (lf 3506533) (lf 3691307031)))) (node (node (node (lf 1597587) (lf 12685099188) (lf 136904835915977) (lf 3375481)) (node (lf 1204243) (lf 99135754527527676485861384) (lf 13577312605488242360368) (lf 98967321215016)) (node (lf 270353) (lf 1761367) (lf 139104060407996) (lf 15435874371)) (node (lf 1433647) (lf 53332555735073) (lf 3350935) (lf 1433647))) (node (node (lf 73735) (lf 105015844192414) (lf 16040960235) (lf 3359103)) (node (lf 117110136283269) (lf 1925339) (lf 974947) (lf 100067638165556)) (node (lf 6778331173) (lf 48934106603545) (lf 3219847) (lf 138551887888456)) (node (lf 401455) (lf 7181492323) (lf 3162443) (lf 401455))) (node (node (lf 110512261111941) (lf 46734143692805) (lf 68726792429645) (lf 12483354682)) (node (lf 720660063086346376) (lf 1958095) (lf 991351) (lf 12214362166)) (node (lf 88858040197222780681601030) (lf 14967087323) (lf 3293455) (lf 131955623329876)) (node (lf 1482899) (lf 108203214782563847118798918) (lf 3318163) (lf 1482899))) (node (node (lf 1433735) (lf 98530627489893313900199942) (lf 7584210991) (lf 98966247473176)) (node (lf 4228128799) (lf 6107603027) (lf 1024123) (lf 12482895930)) (node (lf 3959808043) (lf 123709890928845) (lf 3309863) (lf 136354743648356)) (node (lf 105015642742935) (lf 66528037642343) (lf 3457383) (lf 105015642742935)))) (node (node (node (lf 872488965) (lf 516155) (lf 132506789388489) (lf 3473785)) (node (lf 1220755) (lf 1044949476249747592) (lf 132507057660081) (lf 13087604776)) (node (lf 123705863954585) (lf 103367511432038939215151174) (lf 1720442135784570942) (lf 16643981379)) (node (lf 7449468971) (lf 12986944728738332016672) (lf 3473729) (lf 7449468971))) (node (node (lf 1122439) (lf 401441) (lf 62129722712165) (lf 3473791)) (node (lf 84023517438318590189256710) (lf 7315529805) (lf 811091) (lf 109963242962996)) (node (lf 6778429477) (lf 48934106505241) (lf 3350935) (lf 15302516836)) (node (lf 401425) (lf 107598678076773038304280644) (lf 3178833) (lf 401425))) (node (node (lf 139277) (lf 55531042021381) (lf 139104396091627) (lf 14228185172)) (node (lf 87971199090824) (lf 62128917192781) (lf 974951) (lf 13893025846)) (node (lf 100617059377319) (lf 6510321755) (lf 3211543) (lf 125358687682646)) (node (lf 1482805) (lf 108203214782563297027211302) (lf 3473761) (lf 1482805))) (node (node (lf 1187857) (lf 7896134315035445444742) (lf 132507192090855) (lf 13087473688)) (node (lf 6375596055) (lf 1744981) (lf 1007675) (lf 123157785346106)) (node (lf 58827831861283) (lf 1826911) (lf 3440941) (lf 138553901154406)) (node (lf 450585) (lf 66528037642341) (lf 3285391) (lf 450585))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10cc0c0454b8f9218a2095c171025605ca26ec42f09e50f0e26a84cf0eb50eae36884d50eb102e605c86c509a21b2a035c14702dd001e00e804b000e01ac325869f0f810a6e1f686b30852105c21187eb0d621abc35686a7076213441e285e90a82180c0acc44f093101ae02580070d2e012c003806b040e1aca035c06b07da012c02680070d42008c0108025082e108c35781590d5901ae00e804b000e01aa096c2070d2d01ae401864b0d3e081c3e08696802b07ec34c40078aea0134024806b00ce008c01280070006000400a8681025a0fb420d8427085e1a3c346829b0d250c7623183ce825b0054024812d0cee0074323867f0f810c360b1816e825b012400a84f3040e1a4a00ac04d025a0054186831d07da0054096804d00460084012842508321cbc0ac8730863b013400a812d09e60c361038734802b04b4103812d00460084012801507da106c213842f0efa1ddc0acc3b109a60f142c585ec802b02ec03f8047002a011403a8671053e037409183ab09e90056023812d003a005405d881b03b613cc075c1fb0dd902e626984d50ea50056096804900ce000c000830d01d6077c00e80bb008e036c05c801502b10c360ef801d0176011c06d80b9002a13540acc4f30fed03ae0fd80eb102e02f2096c575009a012403580670046009400380030002201c09683ed02b21afc20d84270d9a1b2c14dc4d9076213141e285e70bd2152c2a085f10c320f6c275831d017e09dc2b085ff0b55056609683ed100e15d405d804d0046009402381590086196c3f4842d08362064332866d0cd213641d8881d0bce152c2f8847307b10566026801d02b21c2c3e04159825a109c20d842d0106008c012801f02b21c5438e83c30e31056600e87c0825b02ec0268047003a20a440380bb010a0204026807f00420094023801d025a1afc393870b01ba036c05580b500361e74394816f061a05643d5872c829f13dc22c8506825b02ec02380dd003a011c0128021004601fc0408085017615d4403878f05360eec40484dd02de04b40a744dd8d86069c03e811f0d920c34362881b02b6201214dc3bb0fd60a6c06e80db01561c343ce801b02de056426e87ab823e01f226ec4c50776006c400815b02ba09cc26e830d0eaa13643d544dd898a1b943b584dd0f570fc41d8881d0f560f6a3c7c80701760214040807f00420094023801d0f1e1af4365880b01b6208e04f80b8900b080435b478f8fd6208c402878e902708043724805829620143e0478f8e7e1d4c186876901ba036c08f878f00fa069c0b74807810601340118025003e209440388130e6913e627c8508900f10b420d8427085e201c3bb482581760134023801d104a20a632c8043008a193c32d87e90fd62002413c52709dd1e3e36587150f1d209600e84f30e421f04368482382e2010c0b980db01561c343ce48218756048a40fc6090c6120761d883f10789206e2b1801b0e1b092c126829c85370a9c38682d105a609c414d4819898a131c36587eb0ea5205e313855e8fef1c843fb8758902b17b430485c89027109421584190e5e1ccc1e187308ad7076c00d41a98352041403e40eb810602040118021003e15ac1b580eb031e16042c5c1e30a8a162a2c4c2d105a60a7a2b5c0f50ace150c2c481e28a9315242b5481189320f24407c603101b18b42f4480b84ca036c1e880ad028e006a404c17302e204ac0a748078f020f0c3be480584960f42401c4f30d65200614f829d058609c2186c4c7061a0d941a187dc8fff150c2ee47fd866a1fee17a83088ff309f414f430d86ca0d0c186457d8c5a15f23eec3a10b8b1f742e245878b0e166a3fbc01b0ac702b406d40eb80d200142bd856301d515d603380690092012c0f785748feb1c3c00d47f385ea134426047f185de0a7a2bfc52909e90f0e1d8844f07de06541e1857f0fdf18742f547ed8de6195c00d47eb816a036a3f4c427029605ba2b1c2a301d20602075c5b90ac601ac0338007000603ac0be82a48aeb00140018001017a055c2b085ff0ae91f9e0fe86a08c6f18dc12047e58f9217623f1c06d054a154431385b8856f0adc1be47e1883a13b21e5c3cb09e51f7e2d085e18bc617821e5c3cb062518ae1cd862b0fbb18b42ed47db8f5a180a3ecc4950a3a1ede3e486008c6f1edc31b45f58c3a17d23ebc37906211f5610186a08b2315242c847d3838209023e8c425079d1f3e19887cd86ca046c1cd47cb823609023e4c6390c6d1f1e2fa861d0c791f160e886be8c37187430d47c38f52185a3e0c1d703aa006a3dfc47309291ef60ff86da8f7718f43dcc61d0b9d1ede31c85988b1b15242c647b5815a0c423d9c36d0a111ec6090807c8b97183426045598b5a14fe036853f0ab1151e2a385ca8f5f166c3d6c62d0c551eae2f387a98c7217c22c7c6390b1d1e9e21584ee8a77002403685350c4e154229cc0090a7614e23d2c6090bd9168e2a485a28f4718b42e247a180120a9429c86150b751e7e315862d0c31161e31685868f3b05140a4801a88eb10540b18170856b0ad400d4305860a12cc186415582aa11d41ec479b86be0e041cd47998f320cec1a6872a8f331d7419e872c8f2f1d3c19d87508f2b099418747938dc60cec37247918dce0ffc375478f815602c40a2801a8f1b07ec10086d08f17194c3c4c2010ce11e1e0fd81ff0ced) (ReplayFast.packedGroup 6 0x17da2f1c64f0bc5184e32f87f48baf19842eb45d58cd217522d4c64b0b51165e32d8596809b0b4c02642b98cba0ae2126c04504990a0e169828284ff0b4c13f41af85a606ba13dc2cb04f509e6165827884ef0b2c13b427b848a09ea13cc24504f109de12282768573196415c401980320ae2008c0110571005e00b82b880371c7400d46118e26006a307c7250035182633f801a8c0f1c8400d45f78db2006a2f1c6bd0035175e388801a8bab1c6400d45a98d3e006a2cbc70b00350ace159801a849b093400d42a98552006a125c24b003500262cb80088af3165c2bc406d8bae01b22b9c6150ae5169630a85a88007189c00145358c4e14d22a7c6250a9d04062d281008b0716942c1455d8c3a15722d8c61d0b61156e316855a8aaf178c2ab45538bc6154a2e8c5e30ba116d62f185b48b671824303456f8c1217da2b6c6090b650d5631c83548983184c260455d8c2213022adc60f09810d562ea8354820315bc08045578ada0402045c55b0115154e2ae808a80db155c036454f8a9e01b229ec55300d9002629e80088bfb0ce441145b789a216da2b2c0110ac90a9616782a4876f09241db45cb89a21f022c0c70d10010c06259830089cf13442c043ff898a0ffa0aac4e702a913e626781e28127133c27c408187e20202026c24d0099001e0498006813f133404f45b9898e1ff2175c05d0fd1055e01d8156817b00e405e426185920baa028c24304c100de01b805084f700f413d4279807a09e213bc03d04ed02fe01c80be8b2b14b43d5452385aa148a136c24b04d90bce16882f281a3010406840cf8082033a0b3c04302cd12164108796871f0b541c7426f849609ba241c2d709050a0e126828284ff093413f428185ae12120d7c24d050106160d781848b2711cc1d883d8877309f41dc45558aaa01b229ac535001111f62d28594846f18e42c941a9812206a211ac6390b9501e611b807904690a96152847d0b72189c2fe482d8f92185a415c51d10530dfc194401f803e142221cc6f908710fde26c83f709d520961c583890fc5208e1cc8287063d17fe27b85088aab17fc2aa434b86860d2c345482186860cd43ae481f8dfe0e1437e4271849609c214cc29904e20a82180c4bf06020f1240ec0c50655206e16b82d307d10a66125824d05311fe602e87f8903312f4181481785ea0c8a40ac45908a61dd2292c0570a4910e632b807c830b10e40c2480b829a0f3a403c1f702e10e0617d8381063d20163178504900713dc29043ff89b60ffc275454d8c2a15323ffc05d0541173e1cd87ff0b9d1fde3d486288b7b16f415247f389e61f7e27884290a611f0617a833304aa0c2440a83be8f6310bc1dcc05d05390ede1db83b90f411eae21484f48b8f09542e3401f803e0c1a3d3c7ef077d1e7628387db09311e3e13a83da8e2b0efc2f6c81f0bd91c3e26586f38896141a2a8c55100d9199613a860d87620f5a2f8c5a30481103620683ce8bd71f7c1d045e98a4e1e9a2e6c2e3074116ee2dd82a48b8f0ec41df45b787620bd427283090fe6170c31c860c8b17032c196458184aa10041e4457b815215ae1b285678682159a2b4c2550ff5159e12a83048acb10cc0a6816f079e0f44163802d04d9151608f87b08a8714842a58508829f132c0a7454189ca11cc1c28497063e180429bc6390b9914ce2128525829a05ba291c107012201f21d1c0ad018a0c441d1832a8867053413583d0871b0e3414dc0c9065507b60e4807c825b02cc18940f180aa099c14e40858a6616dc152408388e60e140124081898a0ec41e0404d8506106c13f404b89ee141a024c2f50641009629284b50a45008e27f8210804306c40d58170803f18bc00ec61d0b8d001e08188208003007402580010c961a7c3e080070002012c096400780960004023801f004a008401180810106021405d8007009a1a8402486750d6603c434b829b09e503c627983ed082e108c35786ad0762134c1e285eb0a86159c078418184ca0f3204fc2f706c20c2a034c4730925000600f80210102001c00080f0800b203c24c40038b720a92000c5690a8a16042b285410b36012404f801f00460204041804d0d021374349806900ce001400180010482080405e855f0a6e15ec10f8180813f027c026801d0866011c05d809f0fd607b4003808100460084012801f003a15ac32c8043008a197c3f480f1098e199440085670836150c33485eb103915ae00e80470176027c3f580db015607b42b5870f003608040ed86e08ad7007402380bb013e07b400380830102008400f856b041e07b4263800701060204024806900ce008c0108025003e0014001800101e2159c2b485430a8a171c2c087fd017e157c29b857b030115ae06d80ab0b160804379856b0da9162e07885650a82166c10f8240813f07b405d8047003a027a2bac3850a41027e103864f01b61af410086b703b6027c00d41ed800e020c040804d0042007c023801d0aea07b4219c70b0cb61f020f6c0bb09ba19c439080db0156006c07885650a82166c12081ed086515d60038081009a008c0108025003e15d42c545ab885e13d22c5c6bf0e6a13cc07883ed084a10642b3872f0e62150c26983b10bd60f122bac0070176020c0408021003e011c00e80f10aca15042cd824103da036c41182ff09ba19c43fb843383b61bb20c0c18f032a)) (q (ReplayFast.packedGroup 6 0x1fbc31487a907da13dc332870308321a6c0e1879d051604e609c83c88ccb138423986648fb715043848673084610bc38187010d36112c3ed4855890e15041c8853090a7112c380482b90a61c142a0870908a6214c38285410e120f2c104869b009613cc31487c91055214e29686ff069e1bd4428c42909e520ae2a0870909ee195c21784190dea06bc381833f09be11cc41586fc908b211418f484b86d217fa09cc1391087074435c47db83860fb41e5872188e60c02234c3d1079e11a4136460b85c60e7a067c32d0652042404e80ce8adb19b425d83d68a8313c42938705106e1bfc32b87db0e0613cc1f6856d0dea06bc17185410c161b5411084730382125c30087c910520092305c83709e2149c38287db0e0613cc1f6856d0dea150437f82e30cae06bc2398847065a032c33d811d0382125c30585e106520dfc1cf456d89e60fb427885270e0a1f6c3818473079610bc211869b0e02070c1d887208a831bf426f86ff10a20ce411e83f90dfe0b8c26f84730dfa212c13a856d047612fc2a047138e26210c1e647db89e6106434d82030fb5214637e86ff0672212a2e2c5c50605213627d884c909f0bd418f484d89fa1f8a425c4730dfe1bf440f808304ea190431f85d10ade0c7c25f83d6909302cc189802d01b5211e1a7858b0cf504b6133812c85bf0ba416f4281897e0f1a0d5c4ab094206ac1404845897a15d2421c03304d9210620c84ee907f0b8c28745f9889e1252287c34107410c1e3d1830689270f5c2fc85f50ba218f418f84bd02750f2e2878493079620fc35c84d50df602cc05687ec907f124c1e580b101561fb2249c4930d3607f40ed86d4907b09d436c450f8a1e19ea41cc51b073d143e41c84938796124c38384c709921bec35c80b5041a19ea249c3cb0cae13cc1f68419084a10ac21787030e021c1437a81af0996134c26887090d721bec05a867b089e044c25884af095a13c429486ff08e60d3c17184930ada180437e87c910550f2e1e586fb099a131c26a84d10e121c1c35c8701107a1a6c0a584250cb607a428783ce907b0f2c37d84d50fb71ae40fe87da906f14a4278465b884a13ba1e5c313106e1c1c1e5870109a61ae441e81d10daa137432d483d906e1c1c1e5870109961c2426986b906220b14137803309e220ee28881e89073082434d465b83fa1a6a1e5c8390d72133c38483cb06ea0c421e5c8390d72133c384865b106e1c1c1e583cf084a080c34d43cb906e0f2c383465b8df21184234865a9073195c330c31303ae0754330483789921ae410087db83a21b523d7c42106391eae0fe86d48cc309ac12545cb8382114c12087af0a0d16a633082030b5107b60e581ec8adb137c13a838507ae0e7c2f085f8866f095426883b10692139413a85cb066e170c2e487a90ada0f5c244828e8f4b082435a842f0e6e10943bc825509a210643bf83b10f4a1e0c1f68473089e070438e83be8f4b10ac10486b48c630bbc1504567806209ba1b0c1db03ba092a180c04b0fb6125217bc7ab08b21e943188506827713841c2851c8263141c3ed849280130d041b184cd0a1218bc3f7801d0c520954203856706c20bdc1818457088a12e417c83010b7a04c409d80088f5711643d5436184aa101c1df84bf06050bde26682f706c21fee4188508866f0cdc3fd483583ae075430348338d7e105c36640f981d203e2418c62f003a0c0a417c5bb076a14e2400c003045a20043f1467f8c321eb43d9461d83ae17da123c24704860c0a2d3c37f0a4108be36784630d9508b6117822d0aa10d76105867e86ab04641d0408586ba0e6a028c5bd010a00242d3861d00a103e617b835d07060d5207bc0f701f21482411c2cf059a14723fac4ff070e1fd2098c131076a0c0411a422989fe08a4400c4770a3d19fe33f88010c961a622d4c6a50b51208631f856f07ad15762ae863c9023149c27848019002203e0e886968fa71fa432185a30fa5200610286748b53004400c80170b511fa610f87108cff19fc10486948cff19fc3f447fd88e6137c28e47f5845614823ecc3fb08e61f623f4c2090d251ede3db84948cff19fc1048686819b033419647c18446089429e47bf8d8e1eee27f821f0ae9198636186608f5704dc1e047978dbe006400880170bed1c963d183048e4304dc22783c10e3b203c24a40cd819a0e3c194467f841219fa38cc4ff0ae91c4e20783ce8e2313fc336470d884613ca385c5750dc506c61f183e70362120a36cc51d0f760c7a0dec1bd089e0b8c408467f8cfe13c235ec80d0c061efa34fc2e505b6198a33fc67b09fe087c29385290d3e1a440e1868b08e60fec336863f0b66125c24a82e30d0213cc211867e8d3f149c34881c30a521a2c34786730d0217ae171834106ca046c2f582408aeb13842ba467f889e1a32339c41709e519b626f84730a3d18162d886048cd30ec41ed465b8022196a2acc0110ab1198e1c183870fc5198600c80170022178a32fc44f09cd0b7e16f87e28cbb1f2428f465b8032005c3f645598032005c30342cb860a0e8412782d9054109ee165855904f519660e084988c9707f40ff86748c730f441e782c704d918b6293841309d9189e02f82e50aa51896351869d0a7518761da82348c2b1ab422586b0803719b400d46118cc61842307c6730c1d182632386088c0f19c430345f78ca6) (ReplayFast.packedGroup 6 0x1892286c50d0ac91406208883c89370fbc33240f98a0203e208ac49b0229171e1f985c680af109c02b41f189c607c2067c0d3019d09ee01e827a8ab31d2c2ac45c98086215a026c04500990a0e0228282835f01140d7454782721c1a04ec09d01b90a4e2e48308808f0ccc13a82f509a20ec41f98255078a179c2f785370b6a151c1918293061202ec02380a101b514ce0298533112305cc0d38166911307841e240d180a6212408180d0800f017406f829f000e036a441c42b09d92206269825902860f12432c6bf0c8e1b1a431c72f0c8e1d7a3c3c34f06721a4c2c58764814b0814052471383ba181a387c163086d02960528525841a1b42286c4270a4910de20883e6814b081405241b187c606c415684370e2509fe022827e814b218c365870f0a1a082434b88650c9e0b8c1a7828507221e1c05286c490cb193c14286c704fe191c366841902c60f9a431c2090f8e1a5a286c50d0fbb1f7410486968fbb034c429450d89ba14323dec4d3027e113c1e0478789e6109420c81af019b0ca406682ab06ae159e1888567061d1c3e0698786819f033c278464787f211cc24940cf819e224208ac43708d5033e3c381d302721f8406740a5822a0d943ee80a50ad5033e441864709ba06bc3de83dd1112100427f81ff0fd218ec320863f0f5a17842b7870f0cca1bbc432852910c6033c08a834f05c622041b283a0912b05741f2489383ae07542fb48918f8e2212447c3f9111b114c32e488b8fc21ba2444c1ff0dd519a61f9866886ab0b941aa488785ca0e7a3c7c3f307621e3a42cc1ef07b5191e32981ff0c8d21161c288448f0f21643c3488583fe1b9a441c1ff0dd1130619185d1098122060ff86e0866f029419b44e78802095400e87ef1056078427345c789a2171a43fc3130622093c1ad83bf0bda142a43ec31306220b14137487b840a1b4a046c16d011a073a286c2050d7d00ae0b6802b02e1142e28684af0a1521e6229804a90ef08143624875840a1b32439c7e10d1d21c626f822308f6147a02bc05710df05340b9430782360d94183486d8996112c18046fd89961bf2435c14903d10c760a5831c90d308f4315401f899a007a430c2c704e11bf622586fd10c1219e1ad870890cb07fc371486383fe1b92430c4cb08960f02116c4e3045a15441c3852087830ec41f783c0860f0c1c1cd412b8256059a3c3c7870cf1217e10286ce90b3081442c42278f5221720f8c22703e121761d883ef07b1216e0ff86ee90b31e1c35b4541885e01740b943a5802a214c2a087d50196076c0ee858b0656093442486a706821aac1d2802981b200a406e485787c206ba2a0c2070d66214410386b309e6005442982070d66150435a870d0c2a1ac435684d307da105c357865d89ee137c239804b060218a411d865c8a831c3435680cb0a4e19cc19686b10d5e09cc30685f50c7a1fa40ec8540802b080c00a485583b60932429c205040619d2046c16d011a05ba423c2050d15210e1b4862a907b05340a3824d07cd17162e28398905f13dc270844b08021c0c23884770996141c1d1862905ba0b9c3e488250a41124e13a84e106720e1424984bb097e1b62233c74b08ce117c2ac43e9883609f41f4482b861212fc1df482186be0e0c1cd481f81960caa3fbc3b3105d040e06f810301b51f6e09c82070e0d1ede16c84a88f5706d40b847098a421f941cd40cf86520cb4067810906220d5c1c744ed8a5a13b2381c7b70a3d0f2e33684730f6d04e62a08709079604e434d84f307da106421587db0e061c1427b87ab0a0e0c04314823b0f9219b23f6c54b0cd91f8620c84f28fb71504384842b084a214c38247c7884a13ca3d5c41908561c0c23987048f3b17cc3d183028e43103c27947018a5a1f8209cc1390f5517262b785c8827304e427846fd8fde18bc02542fb85f60e24270847310791bde11186f5844a1f8a32bc47708e21f8a315c62b0a111956014802f02dd1816016803302dd04e609c867b040a210a1eec42b09e50c1e18385da8747112c200879c852b0944147428b8a96012a09cc6570a5a1c1427987db0746195c296870509e61f6c37a83ed0a821c2427b828b0796195437886f709c204e4381827508e61bf438084250d36070c180844102a6114402788250db2147425f8820809f013c17382950c0a125a0a9c4730446054c33687c707b91bf622586650fee012a09cc65709c214b438284f30fb61bd41f685410e1213dc14583cb0caa1bc437b840f08321c0434d844b0386012c180879d0c5218bc23b847105ce0b7429b87c90fde209440182250fc60bec18f828702710a561fc82750529195e37f865709e61bf406587210fda1c1421481af06591fb62a084870a611c861f685410e120f2c2098417081e106438286f50e021a6c171844b03861e742a084f70e111bf637e86ff05161504384881f06d213dc1e585090c5218cc3e485e10aea08f41cd428b8cae0a2c382852d0dfe1bec27984290dea06bc19c88470df91bee20984f28c1b0fbc26f84730c19164e1f78592851720ac33d84f30fb61bd414586fb06660e8e37e80cb065a195c0d7841903a21a6c10186b88517215437f882b0cf60a2c37e83a3019621240ed87ec851713cc3ed86f50a821c2422983ed0a821c241e5828b0e021094207869b0e06070c390428b8a821c241e5804b0c5e))) (q (q (ReplayFast.packedGroup 6 0x6ec2f841598236182c2ef85b302b10f262f683c8913300742ee85cc90ff080c3554863870a18ae08d862a907b0f0c3b3883d0eb5215e3af883d870a20f242ac6a90d4e21261c2884589aa20f2207c6a900721a9a024c0490d9506c620781b08c5713dc1b484cf0c5521063688759075620f617a8306906305140a48606905713cc27884130a611e7e085879e886f032c2c5884904990c1e05483068217135c08540d782c6035c21b482382c607e23e8c4e30ddd00b606f8313005a21f23cec0c501b51d3602c807c88eb01cc23a46f98ce21be2133c1db0c0e195413383128ab30ddc2ac416582ca0f9a035c15b00d51d2e03881228e8f1d1c19883410e551d1e3a783390e51016e02d807c8217042c3a384e30dd91d1e3a187e100291d0e26f84e30dd10fae27184e10dc5042e102810b07d619c434984df09c21df43b2816301961be60fc87070089035e029816303f21be432a81a901ad1436208850c8e0f014c01480db035200bc0b543eb8e0e0fac39ec0cb065a1c9e2798419085e06ba1f5c2050fc20faa383c7e10e0d042e08586a584061aca184c0a90611042e27884df0e721cf408588530a5a138439387210ce61c4c3ea82030d621a9c35683a50d6a1854352873f89ce18ba389c0cb0e251cf641b810a8e7720c42ff410b8216137c39cc2030d5d042e4298739019613cc19683e103f2076436f832b021608e4038812300511ce6270872784061aa2389c58b10921b7a383c4df09c21d821f5c4df0d1d01361f5804d07c91be60b183e700561b7a219c41108661be2361c37b0d851be60b184378dbe10da379c15f00f91b7e0ee88548d87005c00880190c2101160ed871280830104022832c8d4b12d425686f28087010402181f88d0b054410d81f883db03a43f1407380e607b2008c0730021005e0398016803301cc00c41a980e606a22a2c0730a8901f6039807c8b13058c20d827d07cd15fe1878031062113b620984ec811f023c04a817088db106420786ac88d71abc26e8730875b1abc3e38772866f106420b86a085ab084c2a342d384d2092a168c52d09e10af61cd82bd073d0ac63be842b0ef501ee1a384ea80e7211403d874d05a20b54158873d0a5201cc431873880e701ec3a682b10e7a14a441188410e860b4c158873d00e601ec2bf874c80e70eb4342882300e61094217873f066e1c9a1d6c07b0e9a14a4411807305a20b54235857f10820eb439384250e860d6c1bc82750e7e1ce4306825506660bd4268879c8563208c35282d310460ac4039446b904610bc2c442d385a60b5439d42b18c8e137439342af8ae61f02153c149094901ee03981c100f61cfc1578743011b0fbc383407b8a06208c36f86f90d86052c2368823084a01cc243807b05620a9c235808d0fa2059a36fc8570df21b7a352c7e10e850abe37c86df055e1a9410087e10e951be60e886c286030704180453b813214ea361c6c30df21d1a40dc275063d1be641586f900e6206c3f4482b905608840ec86de90571b0c27b8073103619b43a3c74310561d1c41e481b89ee1b0c2678073055e1a9431d87ad0a0e081c225874b0f8e1cfa3a3c2af0d4a058c20c881a855f1d1c15748258c6e1c4239dc3290e751d1e0e88824894b02c40f4430188a60c02236c40f10fd0fd61d883f505ed0b5e05d8324839b0ec444d4073908a1d1c44c842b00e612943a64073908a11b43a3807b00e60b4416b8527039a129a252c747108a226421586a5094a1cfc209874307620fb444dc4f705ed22662798844894b01cc236874705a20b5c422841d094a01ec0e6874707ba2112431c379075911b6236874b0416218a236c74708da1cfc20e84f288db1d1c15882a70776204423645a9901a171a157c169055e0ac415385a890c7218c352458980ba162244bc0b50cc1218e44b88458e96211443148978e8e225c2f4874c912f0ac415385030f8e11b243fc2d305ae0f8a431c2070d85215e100874a908b08040e886de907b081c3a5482b83f61b7a411c6a5104620960fe86de90470abc15882a703a216a2002c40105c60012400c47310021c74364480188e6219438ec1c10e391f663b988630ed11c7622787bd07de1c723e8c1470fa11af634c82010d650f0635e83c08f3f1384363470b840607f435b470788e621b22fec6cf03861a5a2bac4f70ae9117635586a10d52117435745bf8d9e19b436645a58e161b92205c40b0b4a1dcc1fd87748b4b0fd4201877a88171ab435883ef0d5d101e203840308161cba203c775080e1cca2a7c44b0791117632386b0856f0ab415b404989a2095402443998f3e053a004c6e700121b6a13cc45d079d071611086e6837b082435340fd86d2046c1c283390e11021e2718706809f07140274049826e06f201cc363099a13dc28486290f9204ec198853705ea13841c2831f0c5e007418186330bc217f42ba81a5009203f4167803907360e64043853d0b4a09e415d854f0b7e11cc130405184860142383c82310011b66265887e82a7137c0a9404f8816013a0dec40b0379011e27280468d3f0b3434f466589c22112331c4d11055139e26984e68caf0b3c32b42df85920b7a1d1c4cb0745189e26f87d88c4b0b3441242f789960bda27ec4e10db111a61668662866f0fbc19b400f801e11a217dc4fd05f50d760b4835c8bdf046431345658c92) (ReplayFast.packedGroup 6 0xc8425e851c83eb058c2088501061905fe0ac8413027605fc45683850676081c08d81dd03b607642f186b90afe13fc10f886682ff0564209813b104e0e1410386c5114617643e7413b82c6032c2c581dd1046076c383824c820b1e04080c4730e3901fe02e8265084e0a72035c07302e1015e3388777084e0a7403582d2805f015c017807f0da21b3436384c507e20cec27586170f92076436f407f82b2015c080802f00fe104c26982070efa1d941d88105027607643ed84ff0f7618ec31f855b0ade0c643068781085a07d209dc11b070a0ec4337871f0e92134c0ec87db09fe087c3dd87090c8618ec320836706be168c2c6847d0ab61784120821300460bf41cf80e501de066404487e303c615440bf81430a69041602e81db01b6158c059860680ff0eec05c8827070a01a44588485040e0fc4275813b0d8901a64208758805f0564080805d00ae0eec065858b03b603741398105017221940a8802f0da21b3436283b107e20d0c1ed87c309d500be0ac80cb0202017406e886502be054402b83bb03b6041405c810d0b1609cc02a80a10826081c45b877d0eb20ec41b28045005e0cac1bf8523020e0c1c0b9807d00fe19bc38f83ed085a0f6c3c085fb0be61ea42fa84730b461e8c300863d0a3e009412084bd09f60e4c0dc830b08d20b04034422585ae13aa02bc1590826040402b8283044a0174213829d04d20d8202bc057044b1ddc10386ca820b032c2b1843680af017406580dd0826041402e80cb01ba07e424d815f0656148c02b4101835e162c4138101070a1b4432686bb0d821b3435f879907fa09d4259811b0702124c09984af08f211ec2ec85210232089415e4101835e07ac06981d9040e1d2438f866f0efa1cd42a387870201104e03a80770086076411c42d78266185a0e6c7b90d9905660e8887f03a20562099c53705ae04ca0acc6a509e213cc0ac85310826107442881af0b16073434b86b50d521a841c283390c55073627983ed04061b3436981cd0d950566352846d09e613c4293871302b21aa4358838508ba0cdc19c81d90272087c2d3871888bb1a9423684f10a4e056435887130d521a5c279845d0d5e108c35681d90272087c38c863b101a1ef20acc6a508da1c4c27885270aba080c36385fd070a05622d3c6410bc2046c305415989e2149c36783d309e620cc17187130d8e0ce439086cb07da05622aec4f10a4e13cc10186cd0d8e17f436787b9070a108c36581d9027213fc227862688db1a942ae846d1055157623686a50aba229c352846d0aba169c10186d300721b1a2d3c2030d891576279858b0fbe06ba236c6a509e213cc29388570d2e1a9c35884d50aba105c236833704aa0d04171885507da032c2c582730b920a3c0fc81d90b5e086c09c87c9065613fc2d3455d89e2149c35886a709e61abc3df86a908ba0bd421186ad0762076409c84ff0aba1fa23dfc6af09e2149c35884f303b2162c09c8273035e1fa4211863f0f7e1ab242bc6a509e613c4293885707a61c8410186c510660124367486583f204160ec810490af13c429384f304061b3436288570d8e1ee417a842301721b2c1d881d902721b7c27f855c90af13c429386cf0d9a13cc0ec858b027209cc0d787e9084618fc36587bf8ade18323cdc4c709921b1236fc7bf0d710af615e879b0fc50156065832d01b601540d746a58d4a1b7c424c1d10da11b7e0e8889c8d4b2124352405580aa1b7a424c1df1139107e424863a8303107c0c048498f5a212a420c3311081209e4568764810b0e0c042449b8dbe162a0fac0c700ba01cc0fa817085270bd412a829309351f6621588490fb1208636384d50e5604bc0a6875f0b760ec41f98255078a1fbc317814f104e1d9a2e7c6c70d7e1b141c285ce8fb31ca432387568f9b0d9444c857a8f732194367474b8bc6175c4248612820b04143a582388deb02e436588570ea51a16323801a8ba71f643ba45bb8ebe20043b143df80e605ca18fc8a50edd066e29a857102ad04ce3e48132827b05140a48612827718842f087cc826714dc3d4831f097a12fc290868507b5038e13a8385064a1ee431e85370bb2046c071882102320af4257813b0a4221c423c86f48203046c1c2827509fe087c3dd87090c86190431f836706be168c23e85d10bc215bc1208213064a0c7c08c80e5013612fc05e855f0ac2000c2aa847903360f7a071c11b070a09d419285d30a6e1764410811907360af407182251175038e2c68521004a13ec23d87e30b76040407180ef03c604cc09e85389177088c3f1884d08f204ea45cc4c309921b4a259c3fd04ea12ca1c0c64d0d761b0435f86c704ea0ff408d84b309d6124c30b862108f211ec29b85e10cca0e0408c82bd0de922de10f88b583b2151a379c0430de607e2459c51f10e211e4234430786ca046c38484bd060d22c610386cc909f0db42ff44b38c8218f42e8861b063e12cc27545cf84ea046c1b285cf109d22be268877690ff21fc364430789aa0c1a456c2070d8d016e01f805a9157081c2f148a9870a210e08d88428f6f06d43db48a7881e1ad2452c2070d91228e3e487bb1143076435c451d870a058c28e888788de013208cc119110d227e08781170a79213e1c2884e913b081c1058696822304441cd489b815602c430345f18b9a17c42f240fd89ee03f22efc6430236)) (q (ReplayFast.packedGroup 6 0x8c3fa85210a3e039c0bb817906fe0e4c237881d106209740a881f1017e157c2b085350aaa018400081bf0aa61684120425d87d205bc3be842d0cda1e02045c4ff06ca046c110870906fe0e143b2881d106209742c7808a84bb20c42cc8241036a07043c082671069022e1b284ff0442046c3848385070e0e0c337871f0e92034c11b87c90426008c28f80e702ea05dc0bc817d08de0b3c0a881f1017e157c2b080030a6a1554031825d014e00040df82e10e4a022a167c3850eca0e1c1c1837f0cde1c7c16782410b4217841d0869f05be1cd43c0805d085a05ba167c1b5038205ac0b681b30f02016402e807d082a0cba162c78d000904461c38110856f08043ac413d83aa075c309813d094906660ea889b03d2075c41840f9838217c2012c2cf059a0092002c009000e1b840cc80050d6e074c09c817f0bd21bac0e08365023609042cc87c901f21fd420b40058332002400386e10bd21bac26e87c70db61b9c09f844f0382001432f4199800e1b8400486ed01c603f435b81d302fe0d0c08d83650daa13fc38483850dc60dfc0cc86e7056e09042ce85a10c36178427583a107da10141f882d90db61fe437442b7903a06040da81c10dd6224c133c05302e605ac194842d0b9106660e9817f02361b5427f814b04ce09042cc859d0b421f2430d85e10a3e13ac1d0848d0331099e0e081998f5e1baa07ec00701f906060a281490bed03f610386ec80130c64004800704ce066415b86990d6a088427b80150d2e02d408d8369058a1aa41c2857501fa190c31d86410d42168c3d685e104821424285839d099610f424886ad03021ac2162c311062620ac3f982c5035e0ba41be42b783320024133800703fa1c2c37780b5056e10dc3718369023613dc2d280fd0c8618ec36d85a30f5a0904284850b0386132c21e86eb03021b9a15bc311062620ac3f982b7058a06bc3cb82e986ae0ca20ccc2670012001c17486990442005434b829503a61aa409c838509fe1eec32186410b4611f42f0811b0482084410980e50332046c324869d0d4607040be81bf0d620af4293833909ea10a435042e984ce001c17481fd0e161b8c0e9813902fe177c3dd42e984ce0024003870b052b010405a84f106220c4c28881e903ae00cc13bc1d50495055637786e30f2605540f7c4f71151055637684c30ddd021e0ef84cf11721e12004c267000e002434c86a70442005434b80870d6a1334207884b0c521fcc41587c9035e20a440140878d4e0d9408d82210c921a7440886b102aa0dfc1c18387070a1aa427983ed03a604e404386a1066e1c3435786ad0e2218fc2b7860d04e60ca2043c4ff04420d04171883f0bb217942ee82370f92168c2d880230cda147c1148241086a071c043827b0529055635388110d620d9408d82210c921a8c183833106821a8427986730e1a0fb435786ad08e60ec401286410c7e17842b7839d0c1a217413b85ad02aa0ba40f7853f0aae039416b430786ca046c18387088703195c426851e801307f413380070ca21b5c36e86e107020e0c1c3845d0dde13dc27884f30fe614c420e800888bb0d9408d80150d6e13c429386eb0386074c09c817f082f13fc36b8651048216642d087c90bc21c4428f82290dd211c433982df0a1e1b6a1c0c007082e1bbc27b84cd10860d041c04417802a1adc20b843783a605fa20bc365023610dc374862d0e421bac27986e7082e134436d834105c6095438484bd0b8910de21b88110dd510de08d81c308e618dc012432f835e032419743818fe61b6a1b3c4f710d213dc2a14267800e099c35e429d8b0200cc14e436189fe151a190c3750d850c7e077830286331aac00381fd0dc90c1e27f82d783a604e2169c6e10dde1b8c27b84cd1151099e0038224836318b40d842278d7a08960fe820b0dd905fe110821f0da90566457875881c71bb426386e080d721f40198312800f07440034055870a1f3a017c4d10ad1001e0ac802f0fc2001c39e87c70ed21dac27984dd085620043b64007805e0564003806b09e6137402a842b039901ae0038159005e1cf426e86c50d8e0cc42e786cc800f0564017800700a601740d7858b09e610ac0ed81dd02fd001e0ac802f0f8e01ac00384f309ba015421585d301c60ce439888010e65038e3e384dd09e610ac11340078f8e1cf414180070e8d01ae0ac802f0f8e01ac27984dd00aa10ac2e982250176030c113826701c6076c2ea42678f8e1374279842b0ba608941138385017613a40b480b301be0434071846b0562182c2ec87c90f7609960ec813881c72004399866b0e361d1407142278b761d82112c0db03b602b4059817f8bae165c34285d480d7056401787c70e7a0a0c03580078b5610bc3d8800700621602035c159005e1f1c39e86f5082605fc06180c700d613cc113874f0e561d8c08d87cc80d717a4215806b00e620f40ad81730e96218c3b088210e9d05fe0ac802f0e7a036c0bf80a102a20f743e386f509e60894113c3850fb221143aa42258ec21d3c39587630ad611cc11385c280d710ac035402f805e0c7a0bfc86501b9015602a81db015a10da09dc56301660932034c3fd04ea0892017c159005e104c09d816302fe1be43b280c3070a046c034826506721cd420d826684cb1d941c281630df202ec13285d907360d6c160c57f008909961c285370f92) (ReplayFast.packedGroup 6 0x356000803f0cee03461008090818b0884048c1d10cf1022e0d083d880e3147c0458520807f077c0008091007e01c410280010d220f74429407180e20f0c01f800101a204e410f80c481a3034411082050002076433c40d180e20f0c01f8001018b0814345869509ee0d8c2ff86290f9219b4101868f0fc219d2038c1df000201c4048c8770d0d01c60008847040a01c2045c3870cad01c601f800100e2088410f82650cf101c601f800102360d9410186750bd21374348868100830d0407c403f8002081c1028692801f1e6c1d54007820601ca000c00700120004007808b007e1b24020807081170004007877109ee001c372822100121d44100876f010618a43e4882b0ed619b41ee876c81071334427400f80020024003800f007e1b24041876f011201c2041c0070002204a038c0b503ae07540688610807311cc3d487c90ad9003e00080070dca088400480390bd21c9c3b687e10ed6020c39683f9007e1b24045800f0dfe1da427f82c480d709d41f983b10ab613042f98858801f10940a581b1001e01ac038408b83aa0854153807183ae1842035c4250a6500fe003800103f61b9201cc001000e1b94100876e800b10441e8400180020024003803f000a010401c80b500d601c404584c3099619c43308776811708841008765083e15d2038c2010f0901ae0aa86ec808302d410c831303d2075c0ea81490082092a002c009007e00e40038005021100ce0198108807f00040048007011600fc3f085e90e4e022403881cd016a13c43e3831100d620ea01fc0010012001c0918179044200fc0e982010e921c7c33787650a8e0e1408d84ff0f76190c32085a30b2211f42f082410046084c0da81bf038206dc0be80e50f020af419c873500ba1fac21680bb02e205440f8403f816a0c4c1888375007e031440e81d506520cac020824b01aa0524096809102d606bc1f08172818b041c1c7403f816a037c06c803f00a6031413b4179816a1bb40e9817f0daa046c27f81790dc61e4c1c2870906b60c420bcc179025a224a0bcc0b506220dec1ad831303a61b5427f811b02fe194c36d834d0e120dfc40e8181112e09bc029809101f2099c3754123800e022c084c78d0d6d03f620a831c811700040048007000a1f842f48727011201c40fd86e90dd61b8c32386da80e3017421787b1053e098c03840898e4e1374194832d0f8e04241c782ab06ea159a002c1fb01f9000600280070dc20004004820100721d62002c001000a002401cc4f109e610ac2984005800a000400480070a5e00e4198834306821bb43c287650e6a0d8c04540398066067401c8089024605e4100876482f313341b185ff0442017431a85a302360904100878d017e05e2091c05d099a0d8c2ff86330bc218bc30d801d00721bb437186b709d60d9c1f6837f103a06040b9811b05960284048c0df02060244091422d84021b8a044c19d045a13341b185ff0c521f2427b82210a3e11bc401862f003a091c31985e10c6a168c08d820104820e843378735036a02240e082d905b61e0445984a9082a1df2116c0330d6e08660e98218833b1e1404ac2010ddd01563c686ec8067081c075401b825618ba002c009000a0004126822100660cc41a081fb00aa025427b84cd0236212c31487c910060dfc40e84dd0d7e172c00d403380020014004824d04420a0402a84f706c6133408d88430072212c1bf82cd012a18a431a862f0c661f242d185e10f8e207428f8241074206d4044819d05b2123c00d86cf085608b402e8541054200cc404401b83aa0a9c279842b003508b61b184cd003a091c27b864d0d7e1b2c116856b04aa116405180a7025604d429a4281800200140fd824d8012001c3778363099a093435b85ff0c5e00743e386e70af6137436d424d83aa0a9c30e412b8fde00741408302812b1b1c0ea82a703ae175a02ac6d303aa0a9c0eb860e800b00040048007000a0152045c4cd00ba08842ff86290c6a1f242d1880306fe0e54120878d02f2207441840558dde1bb407184f706c6081c1a186b70236210c169884b06fe18bc319881d003a186c2f0818109d60e840f483ed05b20284182824f051a1ffc36d40058f1a08040cc4001800a015411080090002022c2f487570fc21d540fd86c5042a04e40e0811b1049022e0028055001204f40fd86c48107017421787b1053e0b0c038c2f300e20254095808e80ab000400480050442020c02a83410bd21f840fd824d042a04e427f84dd09e61f1c399873107da1cbc23981c1089e1c0a02ac083000a08840048001023607ec2f487e1011601541838215070a04e43b187d30ec1015636386cf00aa1b32045c5e90442046c0fd836509ba022c0d78829060d0b160e0844f07950ade200844f05c61962041c00500020024041834103f609340ea81d7054e13742cb424d89ba1afa041c00504420004004808303aa075c153824d060e0dfc1c283290bad020e00282210002002408d836503f617a43f0808a80ab020c3f2805481171b3c26e87c70d7e02e436585cd04aa17642ed87c90f4620642df4001800a0adc0028009000e0884162878b0402066410a811b00f2151c045833106821d9439a805d017e05e412085990b1e00020bcc1b5038205cc2168780817f20c40f3879c800301743b284ff023619bc38f87490442034c11b87c90426)))) (q (q (q (ReplayFast.packedGroup 6 0x9442c58827001e026e27f88b4801f0ccc17f81d1001e1b44027804104461ddc19982f5003607842e1809b0611088e11185c30bce0a02111c3b105ea08d2099c4bb0f52088c09942518efa0a141f683f307f21ddc3c0852b08c60a34405826d055a0bb40d5409b84ea1d24337824f04ae0944146878105f6026a146c42108c60f3204dc4730cda190c320863f08fa17442b7881707ae0edc04d81d905a90a061d88255111200ba0f0c27505ea0a1417f87c90072147c3c0846f0a5602f43bb842108c604e6250880b079a0bb413640bd876208d204bc0470efa074408e8285035e162c41384f70082025c14082f509ee0bfc00787c90a3e0f5411a4097808e074408e8285035e162c413833305ea13dc12480470efa074408e8285035e162c413833309ee09d412882810e921c7c338804f03a204740f58041003614dc3e48133102e147c1c4838b017611e437c81db0006057c2af8545017a00a404b80d4808f013c0e8811d00360bfc44187c7106e02e439e80470da61de43bf878302721d9a023c2ff03a2006c02787c70172220c0b480470d9a0eb43bd876108960ccc39f804a808f13dc17f81d10036047402787c70172220c02080470ebe1dd413a83f90519011e27b816b04aa1b3c3b18333008e07842db404f83a2031402782a1054a19cc35042a58542031410186730d7d0a8600d80c509da1c8441b8277099a0a8434b86ad0c2a1ac4025862f09ce0ccc35483a509e10a86142801b018a13b4390883704ee133410184070d960a4e12a824c809f074402787390d99013e0e880c5003620dc13b84cd009e0a4c27984230faa1afa149c0c50526080c3ea86ad0b2a05ac35842938d961afc0b585950d9d09de36982030d69013e0e880c50036047413b84f307da1c0414281af0b1613dc020804f0d521ac413a828d80720a063148190809f13dc26682030c9a1aec36386cf05ea0ccc13a84730cba013c0a984fd08a211043124277850a031400d84f309e214b42184267906e1dfa02dc54501b2037c063805a84cb1d94339872a84c70ccc17a826189ee0922126c14f08b204dc1e44249899a0db43fd4247899a09540c885ed0a9d08fe336882d07ed08f629584ff0a8e085428a851306e6119a111c51907ad07c608b81bf0481073621687f0837713dc0cfc66d0c761eb40c8416b87de05aa0c8c4cd0f6505ee122824907ad05e622983ca82d7112c32e411d823a1a4c10381d10ced049e1a383fd0cfe13aa08ec01b03a219dc26a811d10a621cc26e868107ba223c348411d906e1a52020c01b04420104093811d0d6e1bbc10388370dd904e6199804703c20a4a093c0410476088400d811d0d6e081c00a86ed11061bac3e384f30dce106404686e8813b194c0b0815d0a8a02742fb411d8082087c083411381aa014c06f4111818a05ac0b7807307da0424103877d111a1e02084c6cd111a1b3a083c1d90fb61ae206ac8ab0c0d0316052889d0d650296101820b0da102463e3868c8083074421b403f90621aca00dc01b05fe00fc0628770807f00fc00d80410d56000426684f70d1608343b783dd0eda044c2e5403f80360bfc01f81cd0d91010600d800104121a2a00dc2ff007e000400d801f8cee0244292401b803e006c084401f8002007c00dc01b008207fc0bc40418036029400080408037074c00d800105fe0d72052c001043e01c60e9867b041a151a030c21f05ad009e34a820907ba1ad200dc00105fe00fc00d86770a4a000417f803f0122006e00d81090036000400fc0d10d25006e0be836309ee1334281801b0002191433e86830bfe18a431987f3046e1f242f0868106820d541b3811103a604e410f851f003e009c0118213033e049c29d401f86c613342ff86290f9213dc10f851f07060d0431985e106aa18bc00e8237060a094401180711166067c21a82a480370bfc062801f0002006c34a82090d6a0f7429887a509dd007e17f801b018a000426684f706c6029428486330fe617843408341003e19d41ee86910a621734171865b047e0e8c346401f899a0d8c27b85090d020d041b386350b46007c0dd87ca803f19f427b86450d060d0426683630a1218cc2f083550c6a160c11d823d04461f041d0869f089206540c8806102f614e405182f9003d029617f801b007e05f4052408589ee12a4255846f087a021428f40a58002024633b80a504121b3c1ee86968037031401f800103e2006c11080d50121006e2978247068a047410682090e921c7c33787850d6613dc1b184cd0e12172c2ff83870f0218a431a86330f92168c2f0851f04820e8423781b5036e06fc16c801b020e12a2123c52f00021a5434984f706c613341a585ff0c5218d431786330f92168c30d85e10a3e13ac23783ed0236172c12083a10f6e1a42083c4210eed02162a58504803714fc2e084cd06c613dc04283a1020e1f8c130844504aa006c2824107899a115c083880483e3149433b41cd8442074437241b1841a1dba084c1ff01ab083409140c5818a0354084817d83fe08240bcc1d102ab033c34c4109818a0354084812b83fe048e0e886ec82130834062410785760afc09540d5818a00fc36480d5020e1a5c1ee80a50d9d041e062803f0a49035610480c5807e000433b80d50d2603143458107008319d41ee84dd0d221a0408d83650081041e0e9850306b9) (ReplayFast.packedGroup 6 0x1ec0a4818110c202ac00384aa80f7017420a817302de01cc08180b10139014611380050272105417f80e30dda1b5c36e86510f16006c1a3840504aa13ac30b8619046e1f243d1880d0f5a053c0ce852b03a61b5427f851f0a42026c237837f012e10f42518133053601ca002c2270f16006c002816b08360174028814b05d60f440b082690a8a027406f4051800a05ac24382ff01c61bb436b86dd0ca2089c00d86e70f22074c36a84ff00f604cc19a83ff00a2185c311843f089a1f242d1851f0a4208a42458625022e090203dc05d083609f41dc829f0b020a74178860502e605840e7405189fe0bd419a83ff0c2e186411b87c90f46203428f8521013611c41c4825b04be01440738212800b0bfc07186ed0dae1b74328822707a6006c204807b0c2e186411b87c90f5a21e40ce81d30daa13fc290837f013e1b9c0a58411000a0f3c16384610f2e0dcc10980e106b1027e204807b0c2e1f2427f85210a3e08a431085b50c3220343d186230b4608dc1a38255012e026c245848904820a3c07b811704f5026e1df8663097e0c7c10940978f460bd42dc811d07120c0c05380a306d61fda02dc0230fc2016a035c4f70516147a02dc01b0046003c41b84ed0e42016c01880390ce613cc05483ed0082003c03581fd04aa13dc22584d10096091c31787ef077e0ed427b844b09a2012c31487c90a3e11dc317801d0d3a192412a81c10b9605041d180f705ce0b742b286570146027a035c25509a2093434c40478cf200bc10087e10d25008e0078041013602f4023806b004600ca035c6e904021df2011c78b0036025c09c8023029601ac0b5805d01920a0c0e6406b8272052c3d7819d084201ac100810e80d713dc035410f8296075441a83d100a62244302406b899a049c3764023812e04e43c5801b05fe008c035816b021e067209cc78104021baa087c05d085a0bbc0e6852b0c620a0c064814910c209c415681aa819310b402e80c902dd01ae011816b00ba006c04b878b099a13dc03582010eee1e041d8842d039a18c4141824f029e1164314862f0f921fbc28f83c708de04bc12e80c982e6069c039854501920372035c05d0dda1bac373842d07620fc4318824f029e116438a4023812e006c17f8285035e043c0ce817704021ddc0ac878104a2066411e82150a8e01ac099813904aa0ec4321863b08fa203401185c703120f12035c2f5066601aa0bbc2ff0dda1b9c07181d307fa01ec1d886d50c2e186427f87c90a420dfc08e83290265047617a855a821f043c100811d0eed059e17a83330491043e08e86e6812f043c0b5805d012e0bac0a5842702e6069c0ea8166812f06ec0ce809704021ddc0cc83ef033d025e23984870dda1b9c3c881d30daa1c4431f85b3012d05ae36d82010e69043e23983f903a605ac100871f0cde1d242a384ff0e22190c31f81c10b4611f42d98495048207c4011821308861154087817703d9067e0e0844f079608541b0416b85fe1bb407181d3068e1b5427f823e826708b43b2410583f61ba2041c6cf03f61baa023c0410136006c441804709ba1cc43998047003606ec41b84dd0e6d011e00d8083008e1f1c08287730266099a082c7c7020a006c441816b106e1e0a0b5c775026709541314083850a06bc00d883702661dfc27b80830c521f2409cc8290a4104ce00d87c7106e220c08287830eea04760a784590c5e1fbc2e34105803613cc1f687c7106e11cc08284f70ef2025c22785a90c050416239801b09e60fb43e388370cda18fc2d9819f012e1de2023c8830ec220dc3e38767099a011a05ec09b001e006c33c868f04021a4c1ee8691106e1f1c34a868d099a05aa04dc00f0136089a00ac0150e161a5a054c7e70db5026e00d804f09e220dc279852d00720fb401884cd1119016e37381fd0d59013e37481fd0d5d00e635a81fd0ddd00c637581fd0d6100be3258678801f010400d82ff023a0744027800f040e193c017816300621afc20d805d02e200e406180c703ea016c065805680b701740b8807300b500e641181a901b900c60b182070c9e00c406581dd1046076c38385e280630a140b18207098e09fc38786cb080a01ec30b80390061025e0e085f8805f074400782070c9e013c08e8041003600bc35f805d012e032c06e811f02421514379815f0e0e126a04bc05d0036081c36684c709d2209c1418335039a1b3c11f803989fe041a017c00f040e074436684c709d2013c08e8041050a0d1c1fe81af09d6185c30c87ad005e162c413402f8f920a1400d82ff05ea09d401c81330d9e147c23780bd0d9610840c886d30a5608bc09c400f809e074408e804100360bfc007816308261f840178735083601742c486f9061a05c406180c70a0201cc02b805b8042120c02d807d055a1954178829880af058c026402f8fc21b440b186f90196209c199802f013600c2017c28504fe1c3c3bb85c3015200ba018c7c9110e147a007c04f03a2047400d82ff001e00c439a805d00361df436880970196030c1418057039a041205cc05d0efa032c061828300ae07340b58780812f19c437c80dd02be1512018c8830f8e20dc20980b90e7a0a0c018872f0e661cdc0b5873080631f1c217805d0f620a742c0854102de00c40d3805a808f1d9c3af816b0ec5003e02781d1023a006c17f8285035e011c3be80970f0a)) (q (ReplayFast.packedGroup 6 0x87c0ec869a804b13dc08588030a3e20bc1c5838908ee123c0e380250a7a094c2a6806b028600dc148831b052d00fe101802c8073001c004801b005a042c00082d107a600b426784f70216102c02083f50d6100b63658031000200b4019c8370da500c6271879f0e261ada016c4cb005a05a4441803f014a1b3a016c01505a213cc2fe86cf011a20cc38986c70d821aec326882f043e228200dc0090036042c0078001106e1d6c1e1802d0ea61c8427987010eaa0fb44468756805b042c007802d0fc2080c353402d8216003c00088370eb61d5401681691106029c3ab402d8216003c3aa8001106e1d6c27b83f50d4d006e003801b0d89002600386770216003c34380090cea00b434a84dd09e61f8441b868108561a3c345808901521a42016c0090cea0244004867509e61f84215868f014e1a42004c2030ced001e0ef801b03a2001c00487590dda02d42718001005a1f5c3c2402d800e077c00d80090eb2074437684e3044202d4338802d0cc2000405a86b306220d6c27b87770072132c06f8509021a0ea41d386290c6a1f242d1851f048211bc0da80310f02021425383ed082a0ac421e83b10db100c626584f70b9500b600481d10449002600381d100660024016803100c20002018c0b5106e00c435a402d8a0600b40278000805b02d4168802d0d6200c63e3809e805b13dc0168721086e1f1c35787ed016a0c441ad84530a1500b601880ab005a1ab2055c0b5013f0c4401c80df075213c201cc05d00a621f2016c039016a1abc33984cb09ee00b42e5403985a202d427b866d0c761eb4188835b102a142a018c221038a1a64053888a8013001c01981d102d200c401c800907d60a543e8403982d220dc01c403182d2001c0e8850300620024027c82b0e8500c6003803302d20744168809f00621c84027403185a205a401880b5086e070c0fe84f70dce1ba4265844b0ce6141c31a85a3048200b6086802c813f05a40e88437006213dc0e183fb02f100ce0ef801b000e0744370822109c6000401986a7027a220c3e387e10eae1d4c3aa83ef014e067c3ad403383fa1b82003c1d103be006c3438693006619d43f0868f000e1a542f48691106e1a2c044868909ba027a003c033000e19d43f0868f014e0242054c6470d11029e26580a589be0072051c0b7015e182204fc6470d01027626b800e807b00f401d83da8037003c271801b001e137c024809d0d9e1bec366409d801e138c02481d10dda1d0c37d86ea80c3138c04f4049801e135c27184df0216018404e801b0092028c0534049906e042c05286cd0d9219cc35f8721009102960e1883703a21d0c37286730bd61b6a04ec00f09ae138c26f809d014a029e08586d1007e1a5a052c1230147074404fc7430fc21a6204ec00f09c6137c08584b7096a027436980a50d9a1c84365840305ed027625b84b5095a07443778743044a19cc27987210db606441f686e70c5e112c12a87a680c3003c26b821f0a8e138c08581d90d6e0184376409b83a61ada012c0250701025e1f783c08027004c04b400b80161c1a03dc41101ad01e61fd815280d7132c2a740638412055202dc4e50f1d012e267804a80a30de4190404783a2224a020c47310da070c00e403f8fc21b3200ec3ef08e6112c27b804b0dfa02340988629038e06e416487a90f92164c28f803b024a088400e403383fa19e2017c4cd0e4219cc3ba8733080e0a4a011c3ed060100761578156801f0014102820d03fe003c00dc1230da1003e002801b001e007441b887a803b003c0028209040a1a5c3f084cd001e001410282090d2e137435f83dd10be21d41fc8108801f05f40024007805e0f7434840058082003c011804700b600cc113878b00360bfc0028201000e007403c82ea803b052c20886390162014c028850c800f0014100866f0e3e089c112878b00360bfc3bb8159000e06740cc82150a8e13fc035816b0836017403c816f02e204bc01f829d03ce02fc0da8273012e036c06f8265032e072405d801d05ea1e042cc859b089e14dc11a857d032a0c9c1d9806300be189203cc05d02c205742a2889b01bd01ae0028201000e06741138199042a01e4112878b003601ec09c84150a5601ac0a2803f03ce025c0b08481039206cc251845f030d025e2a280df01b20164060807c80d7089c20a878b00d620d41c6805307bd01ae142822703321e2c13f81e5106a01ac1f3407b800a0804003819d044e066410a85470eee19bc38f84010382113c03d8241021a089c0cc81e501be014c41a407b89fe1c0c2cc859f046e1f242d982130a42126407480fb05ce0b7432b406b80a601460b0854501bd001e0028201044e1e2c00d84f7000e05ac20d805d032218d42d1801d01be02ac44d883102ba05ba00ec10d0a8a09040b087aa800f0014100877704aa007409c8227082a13dc00282010f16059c0c881330c521f24401851f06fe11bc40e8831112a226c3038053000e05ca00ec4f705fe08040ac87770e9219bc38f844b00d611dc200844b04aa06441b6862f003a1fbc1df84bf076a0c2c05380a30a72227c2e54005844e1e2c00d82ff000a04e420a8051029603f4206807b0c7211940298173022a01cc1f1838d04fd0146113800502721054376878b00360bfc373805102d6017417781cd0c6209f4127813305ea0cd4130819d0a56) (ReplayFast.packedGroup 6 0xf9401b404587a60a0a021c3d3035d010600784e90f1201dc03a86530082083c11c80428083194c03b807500de076421c403f802a184a01bc037004e1b3201cc05310dd00de00781d104021ba2004c22b001100ce02e80cb0b16076c09d80da8063132426286ca805f0ae400c8011002e092c187402d870a0c92015c0270cee03440074027840e003a003c4e9000d0096262844f012d008e106800e803f11e40ab83d8800b00140078201040e1b840e886c480371314202833d09d5001600784d70009005604e800e8027085428b400f8036001e00384dd0025002627f80e50425001e0048007002a002409580068013002400380d3040a003c0e8801f106e1b22004c0090037001c0ff86ed040a212200ac2050da1002600487c70027001c007800703a21f72007c1ff00c500260038205000e002436981d110b5002600486cb000e074444240098012004c003800f019e001a007c1ff0d3100260098009002a003c3e2401580360f4c05381af002a0332007c013001e006e00d87e1101d006e0e886cc801f029c00a84cb014e001c007801b004607bc1ee86a880470f74355401b8eda07bc3b1401583a21b3c441869680270824003400f869e0cfc3ae40098012006c00483dd002900260098007001e002400381bd000e034c0138007097212b410486ad0d421aac1a4825506c61cea007c1bd0092003c3ba86b10f0612d425b840705ed004e00983dd0026005400dc4df09e61f843aa80490561005600787290ea61d5c200800f0eb6132c3ab87e100821d52009c00705a2004a004c009000d004e00484df00261d5c358877b005e1e0a009c0490379002600781bc800f00240158781002604bc34980070da2042c00080150ce2006c011842104f200b401283cf006205b424e849f00e6047c1d74031800e0024368815b01d500b61b885588057002400380150da2008c0158693021600041bc803080570054011800700121b443c28087003600ac2a3803306b617fc31487c90fd200b2019c007001200540118693006300940ed8054805b1df42198054805700240038055000e00c2012c01d0f6a181a011c0130012001c368813f0eed004e0098009000e0152009c01300121a4c00a80070da2042c00083790581007613580248027001c00480550012004c3c284f7000e1b44043801500560074011850906b61e52015c0090f0a1ddc45b814f00470024349801b002601743c284f7000e1b44043810b000218a431a87c90b1a147c0f1846f0142036c06580570171004e004800700aa0024011801b0d26005400386d1005a09fc387877d0eca00743c284f7010e19bc38f8033002614241ad87b50056151c01b85850072078a015c0090d26001c3688785010e042c00080150ce208cc118854500fa016406e80df03ee02cc30381470221004e004869309ee001c368810b000219c43148635046e1f242d1858d0cda1e04210803f0a8e084c27c80a101da09040da801300560112009c15f02b607dc2a280130052035201fc233046201cc2a2807d00b2201c06e40338012008c00d8693002a001c368802d04fe1c3c3be8765003a1e14337871f0062151c019809306b600dc2c284f900730284188403781260dbc27b810b046e1f2410982111006147c43880ef086a189427c858703e100ce00380090da21a4c27b810b000219c43148635046e1f242d1858d0a3e19b423787810842084c10884f901da05d40508241036a00cc0af815b0a8a004c089403383f206cc0b880c70e9900c6107810680470024003802300a900b62c580cb035e058c37c402380121ddc3c28023029d0096059831480470024349801b03d61ddc00e81690e6a1e1427b80070da2021c085866f0e3e18a43e488030a3e0dfc2378023062e07642a3802500ae1df2012c3f30071008e40f8826803b002411086ed043e001c083401b8012001c06240158012001c368810b000a1d62004c0150f8e005400d80070012008c00e87210e71008e00380090036005400e810b000220dc0038277000e002400d8015003a008c267810b00021c0427986b107da2232011c0070012006c00a8203003b007439086cc803b00c400080330062000434b801d0e021b3a00ec4f707a600c435d864d08e6070c0fe83fb0d6e1c340d786bf0b161b1c13a8079003a0f5c2588300803b11cc27b87a90bea180431e8495092e1ff4220845105ce189200ac01d000e002400d802d0216000400a88370ef1007600a80070012006c01680230216000444187e1106e00743bf4023800e002400d802d002a042c00084f10a5209da00ec1010f0500560038009003600b400a801d0fc21dcc085800111061dd423984cf004613ca00ec0070012006c01680150fc2007408280090fc2042c00088830ef6112c025862f0fde16c431487c90e2e1d04333816909ba1cf427987310ec20fb445b8024803b042c000888302d2133c00e8083021600044418169099e0074335871b03d6137439e84f30e661d8c1f6803703b2151c26784f7029e00e61d8810b0c5218bc11b87a90f9208d43f7821100b621c417e88810252066a01bc21f03b21c1200ac0070012006c016801504061ab200ac0070012006c016810b000200e4168802d007e1ac430a86af009618a431787c90b621fbc00a869d0c921a8c389867309e61aa435083ed004a))) (q (q (ReplayFast.packedGroup 5 0x186440686230b460ec412282430e460f14147813f03161aec00a835b072e004c120821f0de100561a684d9080a131427586210bc20d541d886170f52186440686230a92168c08d83a107360054121817b078a062c28d8240802b116c22383b1080a136401e84c5001a0a1c1e28141031a03cc07a8353013201da006c3b1007a19a41eb81a308d100161eb83db0346055a000c0d3000a000405980ad00490006000800f00160c5c3cf805d0d7e00343658015003a006c369401d80a6017403e831503b209bc10b82c70a2d000600a800d0d96002c18b810301be000401f879f001e008400e86d300fa0c4200ec00f02d2006c35f842d009e029c367400d802a01d4029800d0d8a02cc00e80df006a020c0008064801b012403a800d077600543678063005a031c0428028804b076c2f1401580160c5c01380c3018e0054012803304fe00dc01884210f7100c6005831704fe00dc3dc802d80e6076c01c85e2804b002c00386d10676009c06380bb0d96009401f80590062011402b80410d9e01e41ff8273005900c600580070da200c419d84db0099009600586cb000e1b44018833b09b6009c06380c3004a01361f684eb1146185a012c00b062e008402e805304fe1afc2f1806900d500860af800b062e00840b78171025e06d403986cf004a0132022c0590d96001c368803100160cec26d8015004e030c18b804507e213ac30b861f0f5216cc03f86bf00b605440b881cb056e1b3a03fc05901e20a7c2f1815b011d009e00a81db004e014c05980da806b09ac0a6803480eb076c013c1dd0bc5002e013849b004e01bc06581f3001501be01380cb00de01d40494027804e074436340638d9e1084365403380ba00cc03f804500c500b630b8537005901de22d8447026a021a031c063018601da034c33d070a01a2048c091001d024e0698004812308340024015802a1b12043c0870f41023604386f68113021c3f14003810e000a036c0870b790066043806c802f021c29e4011802e0064008802e810f021c01386c0810f003c10081d10db901a626f8068807700ec0cd402d89c200b2000c1210001021608f800081070ddc000407d86f2000203dc33d10350006000868b000e06c2000c0070ede135c000401b8732006a030c061087501d601980430b150106020807480c701040314073808201ca028c0410cc100fe020807c805f0104011860905520acc15a807b000200fc1c88051005d01ee26b800e806f1c3c01b407987ce00da03bc1f5006d01d623a803680df208c01b406b82ca00da031c07b006d0136026803680c311fc01b405782c600da02ac415006d013e20d80368097) (ReplayFast.packedGroup 4 0x1422381350101002626c8405069a1314275811b002618842f08009050e0e1c1cf4009898a1364202834d09d6006410682070402082c30b87c90a6e08dc14280430012199400a801b0016162c354401b80e219da00cc23b0007046c26c8405069a131427586230b46004c1d886170f5218842f08241000619a41ec82871071000e20284d907620d3426284eb0c2e1ea408d86230b46090400e82010416004c12c8253048600f431085e10b06000c1de813502ae15cc2bc8019002e017c2f7802703260a24036843507ad006610d820d040e019c10e80190036005604d86d48007101426c83b1069a131427586170f52046c31185a304820804105801304a6090c01e8619101a160c0408447002a000c2b880210252063c02f808c804b00941d0402786aa0b94012c351073d006626c834d09d6185c3d485370402136413a83d7034600f4002803b0aee0bf400c832301fe01ea009c11b002500760d2808a80270ec420284d9069a13142758619101a0efc009845b088e0f140c58135026e185c3d4803d0c42178431185a30482080400e8571002a00841ec808d0a360462010c1a102ad007626c8405069a13142758619101a0ec41df801308b6111c001801586be005200dc1d1113a01bc33b401388b210f426c8405069a131427586210b6a)) (q (ReplayFast.packedGroup 3 0x7540b5817f0dce0d3407c80030dd601540024015801e0244106802b016a0c42003c1d503ae001c435802e8027003c0e88094801b00040074005800a117c0304001840e0002005c0230055002600784e90d4a089a003c0b50046028a000c0070da2083433b80070da2080444e80010d6d00160c28183035a012a001c4d9098a10141a684eb0c2e186431087a9101a1784009824304a6046c1058003036e06fc1008009000a002c1518025050e0032005c3b1080a136401e80170ae602242238081026a007a002c3b1080a13641a684c509d6185c3d4803d002e15cc12982430c42178430c880d07360e7c1af82870112) (q (ReplayFast.packedGroup 1 0x75c0f482010301000600780010122003c0098201041a00ac001812d008d000e048800f0012001c10a820109d200541ad807d06f60dd408d801103a2) (ReplayFast.packedGroup 0 0x244005800d016a0144007800d00020244106802b0012140c05a821903a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h14 h22 h28 h32 h63 h64 h89 h108 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 (R u28 Z1401 28) 32),Z2659,Z3826⟩,⟨(R u7 Z339 7),Z1814,Z2839,Z3948⟩,⟨Z728,Z2126,(R u57 Z3124 57),Z4059⟩,⟨(R Z1049 u5 5),Z2383,Z3531,Z4162⟩⟩,⟨⟨(R u1 Z37 1),(R u63 (R u32 Z1560 32) 63),Z2686,Z3863⟩,⟨Z440,(R Z1870 u108 108),Z2906,Z3987⟩,⟨Z802,Z2193,(R (R u63 Z3234 63) u64 64),Z4098⟩,⟨(R u7 Z1146 7),(R Z2461 u64 64),Z3618,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2755,Z3885⟩,⟨Z520,(R u37 Z1911 37),(R u57 (R Z2929 u25 25) 57),Z4023⟩,⟨(R u22 Z883 22),Z2234,Z3331,Z4122⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2563,Z3696,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z1735,Z2784,Z3924⟩,⟨Z599,Z2026,(R u63 (R u57 Z3011 57) 63),Z4041⟩,⟨Z950,Z2335,Z3427,Z4142⟩,⟨(R u28 Z1302 28),Z2630,Z3762,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 (R u28 Z1411 28) 32),Z2664,Z3830⟩,⟨(R u7 Z344 7),Z1822,Z2862,Z3952⟩,⟨(R u71 Z749 71),Z2141,(R (R Z3181 u30 30) u64 64),Z4063⟩,⟨(R u22 Z1083 22),(R u63 Z2394 63),Z3566,(R u22 Z1083 22)⟩⟩,⟨⟨(R u65 Z63 65),(R u63 Z1568 63),Z2690,Z3873⟩,⟨(R u14 Z459 14),(R u101 Z1890 101),Z2910,Z3991⟩,⟨(R u1 Z823 1),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3302,Z4105⟩,⟨(R u71 Z1163 71),Z2477,Z3645,(R u71 Z1163 71)⟩⟩,⟨⟨Z152,(R u37 (R u1 Z1678 1) 37),(R u22 Z2762 22),Z3899⟩,⟨Z526,(R u37 (R u7 Z1962 7) 37),(R u57 Z2950 57),Z4027⟩,⟨Z904,Z2238,Z3339,Z4126⟩,⟨Z1215,Z2567,Z3712,Z1215⟩⟩,⟨⟨(R u7 Z305 7),Z1754,Z2796,Z3930⟩,⟨(R u14 Z609 14),Z2031,Z3052,Z4045⟩,⟨Z970,(R u14 Z2345 14),Z3455,Z4147⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2645 u123 123),Z3776,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1469 u25 25) u30 30),Z2677,Z3837⟩,⟨(R u71 Z368 71),Z1841,Z2875,Z3956⟩,⟨(R u32 Z768 32),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3200,Z4088⟩,⟨(R (R u22 Z1098 22) u30 30),Z2435,Z3579,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u65 Z70 65),Z1590,Z2696,Z3877⟩,⟨Z480,(R u101 Z1896 101),(R u57 Z2916 57),Z3995⟩,⟨Z868,Z2224,(R (R Z3314 u96 96) u127 127),Z4109⟩,⟨(R u71 Z1174 71),(R u57 Z2490 57),Z3654,(R u71 Z1174 71)⟩⟩,⟨⟨Z162,Z1723,Z2767,Z3905⟩,⟨Z545,(R u101 (R u71 Z1988 71) 101),(R u57 Z2954 57),Z4031⟩,⟨Z917,(R u37 Z2278 37),Z3384,Z4133⟩,⟨(R u121 (R u89 Z1265 89) 121),(R (R Z2591 u113 113) u122 122),Z3722,(R u121 (R u89 Z1265 89) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1763,(R u63 Z2808 63),Z3934⟩,⟨(R (R u14 Z673 14) u30 30),Z2055,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4051⟩,⟨(R Z1021 u92 92),Z2356,Z3500,Z4151⟩,⟨(R Z1367 u25 25),Z2649,Z3784,(R Z1367 u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2682,Z3859⟩,⟨(R u1 Z392 1),(R Z1865 u108 108),(R Z2885 u64 64),Z3982⟩,⟨(R u14 Z773 14),Z2172,(R u63 Z3225 63),Z4094⟩,⟨(R u7 Z1132 7),(R Z2456 u64 64),Z3614,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1603 u96 96) u127 127),(R u101 Z2742 101),Z3881⟩,⟨(R Z491 u78 78),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57),Z4018⟩,⟨Z879,Z2228,Z3321,Z4115⟩,⟨(R u32 Z1191 32),(R u57 Z2503 57),Z3663,(R u32 Z1191 32)⟩⟩,⟨⟨Z184,Z1728,(R u22 Z2771 22),Z3914⟩,⟨(R (R Z595 u92 92) u108 108),Z2011,(R u57 Z3001 57),Z4037⟩,⟨Z944,(R (R Z2325 u105 105) u125 125),Z3390,Z4137⟩,⟨(R u121 (R u89 Z1274 89) 121),Z2616,Z3758,(R u121 (R u89 Z1274 89) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1788,(R u63 Z2817 63),Z3943⟩,⟨(R u7 Z714 7),(R u57 Z2074 57),(R u57 Z3112 57),Z4055⟩,⟨(R u22 Z1028 22),Z2367,Z3506,Z4156⟩,⟨(R (R Z1392 u92 92) u123 123),Z2653,Z3791,(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 (R u28 Z1405 28) 32),Z2660,Z3827⟩,⟨(R u7 Z340 7),Z1817,(R Z2856 u127 127),Z3949⟩,⟨(R u71 Z736 71),Z2138,Z3158,Z4060⟩,⟨(R (R Z1070 u69 69) u86 86),(R u63 Z2385 63),Z3534,Z4163⟩⟩,⟨⟨(R u1 Z38 1),(R u63 (R u32 Z1562 32) 63),Z2687,Z3864⟩,⟨(R u14 Z447 14),(R u37 Z1885 37),Z2907,Z3988⟩,⟨(R (R Z808 u78 78) u96 96),Z2194,(R (R u63 Z3235 63) u64 64),Z4099⟩,⟨(R u7 Z1148 7),Z2464,Z3619,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1666 1) 37),(R u22 Z2757 22),Z3886⟩,⟨Z522,(R u101 Z1932 101),(R u57 Z2947 57),Z4024⟩,⟨Z884,Z2235,Z3333,Z4123⟩,⟨(R u32 Z1200 32),Z2564,Z3707,(R u32 Z1200 32)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z1749,Z2790,Z3926⟩,⟨(R u14 Z600 14),Z2028,(R u63 (R u57 Z3012 57) 63),Z4042⟩,⟨Z952,Z2341,Z3443,Z4143⟩,⟨(R (R Z1313 u25 25) u30 30),(R (R Z2641 u113 113) u123 123),Z3763,(R (R Z1313 u25 25) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u28 Z1412 28) 32),Z2666,Z3831⟩,⟨Z360,Z1829,Z2863,Z3953⟩,⟨(R u71 Z751 71),Z2142,(R (R Z3182 u30 30) u64 64),Z4080⟩,⟨(R u22 Z1089 22),(R u63 Z2401 63),Z3568,(R u22 Z1089 22)⟩⟩,⟨⟨(R u65 Z64 65),(R u63 Z1569 63),Z2691,Z3874⟩,⟨Z469,(R u101 Z1891 101),Z2911,Z3992⟩,⟨(R u65 Z840 65),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3304,Z4106⟩,⟨(R u71 Z1165 71),Z2481,Z3647,(R u71 Z1165 71)⟩⟩,⟨⟨Z153,(R u101 (R u65 Z1692 65) 101),Z2764,Z3900⟩,⟨Z529,(R u37 (R u7 Z1971 7) 37),(R u57 Z2951 57),Z4028⟩,⟨Z905,Z2239,Z3341,Z4127⟩,⟨Z1227,Z2583,Z3713,Z1227⟩⟩,⟨⟨(R u7 Z306 7),Z1758,(R Z2803 u86 86),Z3931⟩,⟨(R Z625 u5 5),Z2034,(R Z3073 u64 64),Z4046⟩,⟨(R Z1017 u92 92),(R u14 Z2347 14),Z3458,Z4148⟩,⟨Z1341,(R (R Z2646 u113 113) u123 123),Z3778,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1470 u25 25) u30 30),Z2678,Z3840⟩,⟨(R u71 Z369 71),Z1842,(R Z2880 u64 64),Z3957⟩,⟨(R u32 (R u14 Z770 14) 32),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3206 u122 122) u125 125),Z4090⟩,⟨(R (R u22 Z1100 22) u30 30),Z2440,Z3589,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨(R u65 Z71 65),Z1591,(R u37 Z2710 37),Z3878⟩,⟨Z481,(R u101 Z1898 101),(R u57 Z2917 57),Z3996⟩,⟨(R u22 Z869 22),Z2225,Z3318,Z4110⟩,⟨Z1177,(R u57 Z2493 57),Z3656,Z1177⟩⟩,⟨⟨Z181,Z1724,(R u22 Z2768 22),Z3906⟩,⟨Z546,(R u101 (R u71 Z1997 71) 101),(R u57 Z2955 57),Z4032⟩,⟨Z924,(R u37 Z2291 37),Z3385,Z4134⟩,⟨(R u121 (R u89 Z1268 89) 121),Z2594,Z3724,(R u121 (R u89 Z1268 89) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z1765,(R u63 Z2811 63),Z3936⟩,⟨(R (R u14 Z676 14) u30 30),Z2061,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4052⟩,⟨(R Z1022 u92 92),Z2358,Z3501,Z4153⟩,⟨(R u89 Z1378 89),Z2650,Z3786,(R u89 Z1378 89)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1553,Z2683,Z3860⟩,⟨(R u1 Z398 1),Z1867,Z2889,Z3983⟩,⟨(R u32 (R u14 Z774 14) 32),Z2175,(R u63 Z3231 63),Z4095⟩,⟨(R u7 Z1135 7),(R Z2458 u64 64),Z3615,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 (R u28 Z1611 28) 32),(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨Z493,(R u37 Z1906 37),(R u57 Z2923 57),Z4020⟩,⟨Z880,Z2229,Z3322,Z4117⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2541,Z3665,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨Z185,Z1729,(R u22 Z2772 22),Z3916⟩,⟨(R (R Z596 u92 92) u108 108),Z2022,(R u57 Z3002 57),Z4038⟩,⟨Z945,Z2329,Z3393,Z4138⟩,⟨(R u121 (R u89 Z1276 89) 121),Z2618,Z3759,(R u121 (R u89 Z1276 89) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1791,(R u63 Z2824 63),Z3944⟩,⟨(R u7 Z720 7),(R u57 Z2076 57),(R u63 (R u57 Z3116 57) 63),Z4056⟩,⟨(R u22 Z1030 22),Z2372,Z3519,Z4158⟩,⟨(R u32 (R u28 Z1395 28) 32),Z2654,Z3792,(R u32 (R u28 Z1395 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u32 (R u28 Z1406 28) 32),Z2661,Z3828⟩,⟨(R u7 Z341 7),Z1818,(R Z2858 u127 127),Z3950⟩,⟨(R u71 Z739 71),Z2139,(R Z3179 u64 64),Z4061⟩,⟨(R (R Z1072 u69 69) u86 86),(R u63 Z2388 63),Z3563,Z4165⟩⟩,⟨⟨(R u1 Z39 1),(R u63 (R u32 Z1563 32) 63),Z2688,Z3866⟩,⟨(R u14 Z453 14),(R u37 (R Z1888 u5 5) 37),Z2908,Z3989⟩,⟨(R u1 Z814 1),Z2195,(R (R u63 Z3236 63) u64 64),Z4100⟩,⟨(R u7 Z1149 7),Z2471,Z3620,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1672 1) 37),Z2758,Z3895⟩,⟨Z523,(R u101 Z1936 101),(R u57 Z2948 57),Z4025⟩,⟨Z892,Z2236,Z3335,Z4124⟩,⟨Z1201,Z2565,Z3708,Z1201⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z1752,Z2791,Z3928⟩,⟨(R u14 Z602 14),Z2029,(R u57 Z3013 57),Z4043⟩,⟨Z958,(R u14 Z2342 14),Z3452,Z4144⟩,⟨(R u89 Z1320 89),(R (R Z2642 u113 113) u123 123),Z3764,(R u89 Z1320 89)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u28 Z1413 28) 32),Z2674,Z3833⟩,⟨(R u71 Z366 71),Z1830,Z2865,Z3954⟩,⟨Z758,Z2143,(R (R Z3184 u30 30) u64 64),Z4084⟩,⟨(R u22 Z1095 22),Z2415,Z3570,(R u22 Z1095 22)⟩⟩,⟨⟨(R u65 Z65 65),(R u63 Z1571 63),Z2692,Z3875⟩,⟨Z470,(R u101 Z1892 101),(R u57 Z2914 57),Z3993⟩,⟨(R u89 (R u65 Z845 65) 89),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3307,Z4107⟩,⟨(R u71 Z1167 71),(R Z2482 u108 108),Z3651,(R u71 Z1167 71)⟩⟩,⟨⟨Z154,(R u101 (R u65 Z1698 65) 101),Z2765,Z3903⟩,⟨Z538,(R u37 (R u7 Z1973 7) 37),(R u57 Z2952 57),Z4029⟩,⟨Z906,Z2240,Z3353,Z4129⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z2588 u113 113) u122 122),Z3716,(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1760,(R Z2804 u86 86),Z3932⟩,⟨(R u14 Z653 14),Z2051,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4047⟩,⟨(R Z1018 u92 92),(R u14 Z2348 14),Z3465,Z4149⟩,⟨(R u28 Z1347 28),Z2647,Z3780,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1533,Z2680,Z3854⟩,⟨(R u71 Z370 71),Z1843,(R Z2881 u64 64),Z3958⟩,⟨(R u14 Z771 14),(R (R Z2169 u108 108) u122 122),(R (R Z3207 u122 122) u125 125),Z4092⟩,⟨(R (R u22 Z1102 22) u30 30),Z2442,Z3596,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨Z87,(R (R Z1601 u96 96) u127 127),(R u37 Z2716 37),Z3879⟩,⟨Z482,(R u101 Z1899 101),(R u57 Z2919 57),Z3997⟩,⟨(R u22 Z871 22),Z2226,Z3319,Z4111⟩,⟨Z1182,(R u57 Z2497 57),Z3658,Z1182⟩⟩,⟨⟨Z182,Z1726,(R u22 Z2769 22),Z3907⟩,⟨Z577,(R u101 (R u71 Z1999 71) 101),(R u57 Z2956 57),Z4034⟩,⟨Z935,Z2299,Z3386,Z4135⟩,⟨(R u121 (R u89 Z1270 89) 121),Z2595,Z3733,(R u121 (R u89 Z1270 89) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z1773,Z2813,Z3940⟩,⟨(R (R u14 Z678 14) u30 30),(R u57 Z2067 57),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4053⟩,⟨Z1023,Z2361,Z3503,Z4154⟩,⟨(R u89 Z1381 89),Z2651,Z3787,(R u89 Z1381 89)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1556 32),Z2684,Z3861⟩,⟨(R u65 Z415 65),(R Z1868 u108 108),Z2900,Z3985⟩,⟨(R u32 Z777 32),Z2179,(R (R u63 Z3232 63) u64 64),Z4096⟩,⟨(R u7 Z1139 7),(R Z2459 u64 64),Z3616,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 (R u28 Z1612 28) 32),Z2753,Z3883⟩,⟨Z514,(R u37 Z1907 37),(R u57 Z2924 57),Z4021⟩,⟨(R u22 Z881 22),Z2231,Z3327,Z4119⟩,⟨(R u22 Z1195 22),Z2560,Z3670,(R u22 Z1195 22)⟩⟩,⟨⟨Z187,Z1730,Z2780,Z3920⟩,⟨(R (R Z597 u92 92) u108 108),Z2023,(R u57 Z3003 57),Z4039⟩,⟨Z947,Z2330,Z3397,Z4140⟩,⟨(R u121 (R u89 Z1277 89) 121),Z2619,Z3760,(R u121 (R u89 Z1277 89) 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1799,Z2829,Z3946⟩,⟨(R u7 Z722 7),(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63),Z4057⟩,⟨(R u22 Z1032 22),(R Z2379 u78 78),Z3528,Z4159⟩,⟨(R u32 (R u28 Z1399 28) 32),Z2655,Z3820,(R u32 (R u28 Z1399 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 (R u28 Z1407 28) 32),Z2663,Z3829⟩,⟨(R u7 Z343 7),Z1819,Z2859,Z3951⟩,⟨(R u71 Z740 71),Z2140,(R (R Z3180 u30 30) u64 64),Z4062⟩,⟨(R (R Z1074 u69 69) u86 86),(R u63 Z2392 63),Z3564,(R (R Z1074 u69 69) u86 86)⟩⟩,⟨⟨(R u1 Z43 1),(R u63 Z1566 63),Z2689,Z3868⟩,⟨(R u14 Z458 14),(R u101 Z1889 101),Z2909,Z3990⟩,⟨(R u1 Z817 1),Z2196,Z3301,Z4104⟩,⟨(R u71 Z1161 71),Z2476,Z3632,(R u71 Z1161 71)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),(R u22 Z2760 22),Z3896⟩,⟨Z525,(R u101 Z1937 101),(R u57 Z2949 57),Z4026⟩,⟨Z894,Z2237,Z3337,Z4125⟩,⟨(R u32 Z1202 32),Z2566,Z3710,(R u32 Z1202 32)⟩⟩,⟨⟨(R u7 Z304 7),Z1753,Z2793,Z3929⟩,⟨(R u14 Z605 14),Z2030,(R u57 Z3014 57),Z4044⟩,⟨Z969,(R u14 Z2344 14),Z3454,Z4145⟩,⟨Z1331,(R (R Z2644 u113 113) u123 123),Z3775,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1447,Z2675,Z3835⟩,⟨(R u71 Z367 71),Z1839,Z2869,Z3955⟩,⟨(R u32 (R u14 Z761 14) 32),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3199,Z4086⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z2432 u127 127),Z3572,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z1572 63),Z2693,Z3876⟩,⟨Z476,(R u101 Z1895 101),(R u57 Z2915 57),Z3994⟩,⟨Z864,(R (R Z2221 u108 108) u123 123),(R (R Z3313 u96 96) u127 127),Z4108⟩,⟨(R u71 Z1171 71),(R Z2487 u108 108),Z3652,(R u71 Z1171 71)⟩⟩,⟨⟨Z160,Z1712,(R u22 Z2766 22),Z3904⟩,⟨Z540,(R u37 (R u7 Z1974 7) 37),(R u57 Z2953 57),Z4030⟩,⟨(R Z915 u86 86),Z2241,Z3382,Z4132⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z2589 u113 113) u122 122),Z3719,(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨(R u71 Z319 71),Z1761,Z2806,Z3933⟩,⟨(R u14 Z659 14),Z2054,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4048⟩,⟨(R Z1020 u92 92),(R u14 Z2349 14),Z3467,Z4150⟩,⟨(R u28 Z1349 28),Z2648,Z3782,(R u28 Z1349 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2681,Z3858⟩,⟨Z387,Z1844,(R Z2884 u64 64),Z3981⟩,⟨(R u32 (R u14 Z772 14) 32),Z2170,(R (R Z3209 u122 122) u125 125),Z4093⟩,⟨Z1129,Z2450,Z3613,Z1129⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1602 u96 96) u127 127),(R u101 Z2729 101),Z3880⟩,⟨Z486,(R u101 Z1901 101),(R u57 Z2920 57),Z4017⟩,⟨(R u22 Z877 22),Z2227,Z3320,Z4112⟩,⟨(R u32 (R u22 Z1184 22) 32),(R u57 Z2499 57),Z3661,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨Z183,Z1727,Z2770,Z3908⟩,⟨(R Z593 u92 92),(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3000 57) 63),Z4036⟩,⟨Z938,(R u101 Z2304 101),Z3388,Z4136⟩,⟨(R u121 (R u89 Z1271 89) 121),Z2615,Z3756,(R u121 (R u89 Z1271 89) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z1787,(R u63 Z2815 63),Z3942⟩,⟨(R u7 Z713 7),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z4054⟩,⟨(R u22 Z1025 22),Z2366,Z3505,Z4155⟩,⟨Z1384,Z2652,Z3789,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R u32 Z1557 32) 63),Z2685,Z3862⟩,⟨(R u89 (R u65 Z421 65) 89),(R Z1869 u108 108),Z2901,Z3986⟩,⟨Z791,Z2191,(R (R u63 Z3233 63) u64 64),Z4097⟩,⟨(R u7 Z1145 7),(R Z2460 u64 64),Z3617,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 (R u28 Z1623 28) 32),Z2754,Z3884⟩,⟨Z515,(R u37 Z1908 37),(R u57 Z2926 57),Z4022⟩,⟨(R u22 Z882 22),Z2232,Z3328,Z4121⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2562,Z3689,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1732,Z2781,Z3922⟩,⟨(R (R Z598 u92 92) u108 108),Z2025,(R u63 (R u57 Z3010 57) 63),Z4040⟩,⟨Z948,(R u14 Z2333 14),Z3424,Z4141⟩,⟨Z1288,Z2620,Z3761,Z1288⟩⟩,⟨⟨Z334,Z1813,Z2833,Z3947⟩,⟨(R u7 Z723 7),Z2117,(R u63 (R u57 Z3118 57) 63),Z4058⟩,⟨Z1041,Z2382,Z3530,Z4160⟩,⟨(R u32 (R u28 Z1400 28) 32),Z2658,Z3823,(R u32 (R u28 Z1400 28) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
