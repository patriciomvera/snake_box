import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2488051 : Store4 := (node (node (node (node (node (lf 155653) (lf 117111478853765) (lf 7315693645) (lf 2080894)) (node (lf 1286293) (lf 14430150867) (lf 8523800663) (lf 1286293)) (node (lf 1318945) (lf 53332555767837) (lf 141304291885296) (lf 1318945)) (node (lf 1351139265060618276) (lf 6913040483) (lf 3375445) (lf 1351139265060618276))) (node (node (lf 1122313) (lf 99135754527527676485877828) (lf 69826438291503) (lf 1122313)) (node (lf 14563860617) (lf 990910679573217476) (lf 17114833147) (lf 14563860617)) (node (lf 11208532131) (lf 139103053717709) (lf 3408145) (lf 11208532131)) (node (lf 16040583343) (lf 1062977070778040516) (lf 3391845) (lf 16040583343))) (node (node (lf 1433745) (lf 14027432133) (lf 111225344864161882050265136) (lf 1433745)) (node (lf 120409073901723) (lf 9076798002144061571270) (lf 141304224522429) (lf 120409073901723)) (node (lf 15369281669) (lf 123710025195735) (lf 3391789) (lf 15369281669)) (node (lf 12550824083) (lf 9076843046387410583718) (lf 3424627) (lf 12550824083))) (node (node (lf 1204243) (lf 12396644407632368042000) (lf 811091) (lf 1204243)) (node (lf 8117414157133615939732) (lf 14564368585) (lf 9445881518900173848766) (lf 8117414157133615939732)) (node (lf 127555161342088) (lf 106390194929469984315408416) (lf 3350935) (lf 127555161342088)) (node (lf 16980091037) (lf 16175145161) (lf 3441023) (lf 16980091037)))) (node (node (node (lf 1335443) (lf 954875284611965060) (lf 139104396091621) (lf 1335443)) (node (lf 1745045) (lf 14430134419) (lf 974935) (lf 1745045)) (node (lf 53328528777233) (lf 68725718556749) (lf 3219847) (lf 53328528777233)) (node (lf 7449485359) (lf 15772459235) (lf 3490133) (lf 7449485359))) (node (node (lf 1187977) (lf 8560262138234951729288) (lf 140203907735783) (lf 1187977)) (node (lf 118757994446996) (lf 1761367) (lf 17114816747) (lf 118757994446996)) (node (lf 12013854883) (lf 8265136760400524181660) (lf 3277079) (lf 12013854883)) (node (lf 401425) (lf 1062977070777794724) (lf 3539301) (lf 401425))) (node (node (lf 2214731785) (lf 15906480325) (lf 132507192107185) (lf 2214731785)) (node (lf 1286173) (lf 9076798002144061472918) (lf 1153060609606779068) (lf 1286173)) (node (lf 11745419427) (lf 140202833862815) (lf 3359031) (lf 11745419427)) (node (lf 12617924772) (lf 62129454243941) (lf 3187075) (lf 12617924772))) (node (node (lf 10403111059) (lf 132506252353741) (lf 2023651) (lf 10403111059)) (node (lf 2080595991) (lf 14967087323) (lf 70927023841377) (lf 2080595991)) (node (lf 3959775267) (lf 123710025179345) (lf 3473729) (lf 3959775267)) (node (lf 105015844126878) (lf 16040960235) (lf 1277980) (lf 105015844126878)))) (node (node (node (lf 1409359877) (lf 56630687899719) (lf 1135039063399416012) (lf 1409359877)) (node (lf 1252047977422446610) (lf 46734814781461) (lf 2056315) (lf 1252047977422446610)) (node (lf 10805829789) (lf 139103322218715) (lf 3449251) (lf 10805829789)) (node (lf 11879702699) (lf 1053968771944571042) (lf 3490135) (lf 11879702699))) (node (node (lf 1155085) (lf 1794253) (lf 140203773485231) (lf 1155085)) (node (lf 1269787) (lf 103367511432038939215052822) (lf 2072701) (lf 1269787)) (node (lf 6778298403) (lf 53332690034775) (lf 3375389) (lf 6778298403)) (node (lf 16174686353) (lf 128108608413863) (lf 3211631) (lf 16174686353))) (node (node (lf 5436219409) (lf 53331750395977) (lf 141303419117745) (lf 5436219409)) (node (lf 10477894764999764770828) (lf 48934106603593) (lf 14093889002893577470062) (lf 10477894764999764770828)) (node (lf 11879637157) (lf 1008928926708973726) (lf 3506487) (lf 11879637157)) (node (lf 319511) (lf 132506789404901) (lf 3416479) (lf 319511))) (node (node (lf 1220629) (lf 132506252353681) (lf 2056403) (lf 1220629)) (node (lf 10805829783) (lf 1810525) (lf 70926889525345) (lf 10805829783)) (node (lf 102266259726498) (lf 141302345474209) (lf 3408201) (lf 102266259726498)) (node (lf 1613893) (lf 7584194667) (lf 126458199326806) (lf 1613893)))) (node (node (node (lf 10000375941) (lf 15436792007) (lf 69826572574823) (lf 10000375941)) (node (lf 117658348609682) (lf 12544200348022960848916) (lf 8389615675) (lf 117658348609682)) (node (lf 15100813457) (lf 139103322218709) (lf 3162383) (lf 15100813457)) (node (lf 11745452199) (lf 107598382910851810972958756) (lf 3490145) (lf 11745452199))) (node (node (lf 112160656171140) (lf 6241787981) (lf 1974385) (lf 112160656171140)) (node (lf 50031738707987) (lf 119311441649815) (lf 1711436586065690716) (lf 50031738707987)) (node (lf 15369281699) (lf 69825498701855) (lf 3490077) (lf 15369281699)) (node (lf 1532083) (lf 135805189808295) (lf 3457393) (lf 1532083))) (node (node (lf 11879587985) (lf 62128917192777) (lf 9445818464106941382832) (lf 11879587985)) (node (lf 121508719763613) (lf 15101272279) (lf 9445881521099734106334) (lf 121508719763613)) (node (lf 15637717129) (lf 53332690018337) (lf 3440955) (lf 15637717129)) (node (lf 105016045559979) (lf 15638257865) (lf 3539325) (lf 105016045559979))) (node (node (lf 1220755) (lf 5839167571) (lf 1728691) (lf 1220755)) (node (lf 12819095703) (lf 68725718605909) (lf 141304359002353) (lf 12819095703)) (node (lf 3288686629) (lf 9445746397716005126304) (lf 3440973) (lf 3288686629)) (node (lf 55531042086981) (lf 7584194661) (lf 138553766936676) (lf 55531042086981))))) (node (node (node (node (lf 141839281831940) (lf 125907571875973) (lf 132507057873125) (lf 141839281831940)) (node (lf 14295474325) (lf 14698586323) (lf 1040503) (lf 14295474325)) (node (lf 2214846493) (lf 68725987057741) (lf 141304291885280) (lf 2214846493)) (node (lf 1351139265060618252) (lf 7181475939) (lf 3391829) (lf 1351139265060618252))) (node (node (lf 40133315338245) (lf 99135754527523827993837576) (lf 13503521126143666995246) (lf 40133315338245)) (node (lf 14563844233) (lf 990910679573217428) (lf 16980599019) (lf 14563844233)) (node (lf 11476967587) (lf 121510330736797) (lf 3490065) (lf 11476967587)) (node (lf 8781505959783715651750) (lf 1062977070778040484) (lf 3424613) (lf 8781505959783715651750))) (node (node (lf 1433759) (lf 14832771277) (lf 111225898279994892218925104) (lf 1433759)) (node (lf 837756402579759250) (lf 8191327264458147414166) (lf 139104127525053) (lf 837756402579759250)) (node (lf 1368103) (lf 140202833862875) (lf 3440941) (lf 1368103)) (node (lf 12685041829) (lf 9076870068535266164902) (lf 3506547) (lf 12685041829))) (node (node (lf 1812111379) (lf 12396716465226405969936) (lf 811059) (lf 1812111379)) (node (lf 1302559) (lf 15101272265) (lf 9408965512754617893054) (lf 1302559)) (node (lf 127555161325704) (lf 123710025212121) (lf 3375425) (lf 127555161325704)) (node (lf 138551150198940) (lf 1080992019110461640) (lf 3473791) (lf 138551150198940)))) (node (node (node (lf 10872832132) (lf 1026932878649892996) (lf 132507057823949) (lf 10872832132)) (node (lf 14295408773) (lf 14698569875) (lf 17114783975) (lf 14295408773)) (node (lf 6509830173) (lf 51132995575837) (lf 3227907) (lf 6509830173)) (node (lf 3154468903) (lf 15369789603) (lf 3539285) (lf 3154468903))) (node (node (lf 13490069641) (lf 8560262142083443769480) (lf 132507192058031) (lf 13490069641)) (node (lf 118757323341960) (lf 103367511432038939215151174) (lf 17114816731) (lf 118757323341960)) (node (lf 15235080355) (lf 9298167940976811278492) (lf 3195163) (lf 15235080355)) (node (lf 925745) (lf 1892455) (lf 3359079) (lf 925745))) (node (node (lf 3288473609) (lf 15906611405) (lf 132507192074417) (lf 3288473609)) (node (lf 51129237069845) (lf 9076798001593970114710) (lf 1139548160517701820) (lf 51129237069845)) (node (lf 15503515811) (lf 140202699612375) (lf 3408183) (lf 15503515811)) (node (lf 12617924756) (lf 57731273498697) (lf 3219847) (lf 12617924756))) (node (node (lf 12013723795) (lf 132506252353737) (lf 2023635) (lf 12013723795)) (node (lf 6375596059) (lf 16846135515) (lf 8658083965) (lf 6375596059)) (node (lf 7181131819) (lf 123710025113761) (lf 3506497) (lf 7181131819)) (node (lf 139650796044462) (lf 16040943787) (lf 1523770) (lf 139650796044462)))) (node (node (node (lf 2483101701) (lf 127008023060679) (lf 1957999) (lf 2483101701)) (node (lf 10671546515) (lf 12544200349672429731908) (lf 8523849851) (lf 10671546515)) (node (lf 15100813471) (lf 139103053766869) (lf 3482023) (lf 15100813471)) (node (lf 11879702695) (lf 1876069) (lf 3211615) (lf 11879702695))) (node (node (lf 1946296333) (lf 1925325) (lf 140203773452463) (lf 1946296333)) (node (lf 32437673631771) (lf 103367511432038389123694614) (lf 14020102025499227553884) (lf 32437673631771)) (node (lf 6778298373) (lf 69825498701915) (lf 3391773) (lf 6778298373)) (node (lf 131953275027600) (lf 131407143526567) (lf 3285391) (lf 131953275027600))) (node (node (lf 82209907429036952849055752) (lf 62127843418185) (lf 9445818464107210014928) (lf 82209907429036952849055752)) (node (lf 10478164982626875818004) (lf 53332287348809) (lf 14093889002893577470046) (lf 10478164982626875818004)) (node (lf 11208532105) (lf 1144037465621479582) (lf 3522871) (lf 11208532105)) (node (lf 1396180759026647062) (lf 128108608659657) (lf 3441021) (lf 1396180759026647062))) (node (node (lf 46731190509587) (lf 1008921229187940496) (lf 2056371) (lf 46731190509587)) (node (lf 12819112095) (lf 53332555817045) (lf 8658067569) (lf 12819112095)) (node (lf 128654538793122) (lf 9445746397716005191888) (lf 3195211) (lf 128654538793122)) (node (lf 46734412161093) (lf 7315742821) (lf 1753174) (lf 46734412161093)))) (node (node (node (lf 13221666949) (lf 1646665) (lf 62129856897071) (lf 13221666949)) (node (lf 10805764245) (lf 12544200349672429617172) (lf 8523833403) (lf 10805764245)) (node (lf 1008894837821505680) (lf 123709890928797) (lf 3211535) (lf 1008894837821505680)) (node (lf 12819226795) (lf 13134550210374361710628) (lf 3514795) (lf 12819226795))) (node (node (lf 253969) (lf 6241755205) (lf 62129856946257) (lf 253969)) (node (lf 10404368998033204142098) (lf 118211661586583) (lf 1711438235534458972) (lf 10404368998033204142098)) (node (lf 1351813) (lf 69825364451415) (lf 3522845) (lf 1351813)) (node (lf 1466531) (lf 9076870068535266394310) (lf 3482023) (lf 1466531))) (node (node (lf 14027071633) (lf 53331750363153) (lf 9445818463007429755056) (lf 14027071633)) (node (lf 121508719730829) (lf 14564384969) (lf 9445881521099734106302) (lf 121508719730829)) (node (lf 96768164659336) (lf 106389051217826615441096736) (lf 3473723) (lf 96768164659336)) (node (lf 9224227823600260169882) (lf 132506789388489) (lf 3359103) (lf 9224227823600260169882))) (node (node (lf 14295408787) (lf 6107603027) (lf 1126035161941164210) (lf 14295408787)) (node (lf 14966579351) (lf 51133398294557) (lf 141304359002337) (lf 14966579351)) (node (lf 2885984269) (lf 9445746397715736690848) (lf 3457357) (lf 2885984269)) (node (lf 46734412128261) (lf 8389533805) (lf 1884262) (lf 46734412128261))))) (node (node (node (node (lf 1204357) (lf 125908377247941) (lf 139104396091627) (lf 1204357)) (node (lf 1220741) (lf 14295916691) (lf 7986798679) (lf 1220741)) (node (lf 6509830175) (lf 53332555702301) (lf 141304291786976) (lf 6509830175)) (node (lf 1351139265060569100) (lf 6778806307) (lf 3424597) (lf 1351139265060569100))) (node (node (lf 1122437) (lf 7969930299079227113608) (lf 132507192090855) (lf 1122437)) (node (lf 14563942537) (lf 972894631594852500) (lf 16980599003) (lf 14563942537)) (node (lf 15235063971) (lf 139103053717661) (lf 3211543) (lf 15235063971)) (node (lf 1450033) (lf 1044961022799544484) (lf 3457381) (lf 1450033))) (node (node (lf 11678236816) (lf 15906513101) (lf 132507192107241) (lf 11678236816)) (node (lf 981886983952629915) (lf 9076798002144061571222) (lf 1153060609606910172) (lf 981886983952629915)) (node (lf 6912598055) (lf 140202833862871) (lf 3457325) (lf 6912598055)) (node (lf 12685041813) (lf 9076870067985174806694) (lf 3252619) (lf 12685041813))) (node (node (lf 1812127763) (lf 12396716473473078755344) (lf 13651140118577370775602) (lf 1812127763)) (node (lf 2214846491) (lf 1008925627905638600) (lf 2105473) (lf 2214846491)) (node (lf 1400875) (lf 123710025212113) (lf 3408193) (lf 1400875)) (node (lf 140200551866543) (lf 1925227) (lf 3506559) (lf 140200551866543)))) (node (node (node (lf 1089541) (lf 1026937276964839556) (lf 139104396091597) (lf 1089541)) (node (lf 1237015) (lf 981902380739747986) (lf 17114783959) (lf 1237015)) (node (lf 6509830161) (lf 68725718556701) (lf 3252619) (lf 6509830161)) (node (lf 7449468971) (lf 15772475619) (lf 3359063) (lf 7449468971))) (node (node (lf 13490069641) (lf 8560262142083443753096) (lf 140203907735727) (lf 13490069641)) (node (lf 118757994446984) (lf 103367511432038939215151126) (lf 17114816699) (lf 118757994446984)) (node (lf 8338730055520019054755) (lf 9298154428528259072156) (lf 3244315) (lf 8338730055520019054755)) (node (lf 7583703057) (lf 108203214782563847118798886) (lf 3408231) (lf 7583703057))) (node (node (lf 5435957257) (lf 14832738445) (lf 132507191877809) (lf 5435957257)) (node (lf 51129505521685) (lf 1777753) (lf 1153060608667254972) (lf 51129505521685)) (node (lf 15503581351) (lf 140202699612319) (lf 3424567) (lf 15503581351)) (node (lf 11946721428) (lf 62129454243913) (lf 3375485) (lf 11946721428))) (node (node (lf 14161207443) (lf 123709085524113) (lf 2023603) (lf 14161207443)) (node (lf 6375596055) (lf 14967070931) (lf 8658083953) (lf 6375596055)) (node (lf 102816082649251) (lf 123709890961617) (lf 3522881) (lf 102816082649251)) (node (lf 139650796044446) (lf 9224444023324234498218) (lf 1638472) (lf 139650796044446)))) (node (node (node (lf 4630585349) (lf 14362935495) (lf 62129856929895) (lf 4630585349)) (node (lf 14429642899) (lf 12544200349672429731860) (lf 8389615723) (lf 14429642899)) (node (lf 10805813393) (lf 121510733455517) (lf 3514795) (lf 10805813393)) (node (lf 12819243183) (lf 13134568226422340206660) (lf 3375457) (lf 12819243183))) (node (node (lf 1946263557) (lf 1925339) (lf 1080995317913796782) (lf 1946263557)) (node (lf 32437539397651) (lf 122610110882003) (lf 1711438235534573676) (lf 32437539397651)) (node (lf 1351843) (lf 69825498701911) (lf 3440925) (lf 1351843)) (node (lf 1466419) (lf 127008828350631) (lf 3375473) (lf 1466419))) (node (node (lf 10805715085) (lf 62128917192781) (lf 9445818464107210014896) (lf 10805715085)) (node (lf 10478164982626875817996) (lf 53332287332425) (lf 14093884496544902529118) (lf 10478164982626875817996)) (node (lf 11879637129) (lf 1843297) (lf 3359035) (lf 11879637129)) (node (lf 1414197357163462698) (lf 15638257893) (lf 3473789) (lf 1414197357163462698))) (node (node (lf 46731190509573) (lf 1080978823225868432) (lf 1859795) (lf 46731190509573)) (node (lf 14966595743) (lf 68725987057755) (lf 8658067553) (lf 14966595743)) (node (lf 128655344124075) (lf 8302034753247350751392) (lf 3244363) (lf 128655344124075)) (node (lf 55530505183301) (lf 8389501035) (lf 1835104) (lf 55530505183301)))) (node (node (node (lf 13221798021) (lf 48933703852101) (lf 69826572574767) (lf 13221798021)) (node (lf 10134659209) (lf 121510599237829) (lf 8255266875) (lf 10134659209)) (node (lf 1335331) (lf 139103322218701) (lf 3244303) (lf 1335331)) (node (lf 16040452267) (lf 13134568224772871192612) (lf 3539297) (lf 16040452267))) (node (node (lf 148437157003280) (lf 7315628109) (lf 62129856913489) (lf 148437157003280)) (node (lf 102814874558611) (lf 122609976533143) (lf 139105067180221) (lf 102814874558611)) (node (lf 1876133) (lf 69825364418591) (lf 3178785) (lf 1876133)) (node (lf 1466515) (lf 9076870068535266394278) (lf 3359091) (lf 1466515))) (node (node (lf 14027202705) (lf 62127843385361) (lf 1007715) (lf 14027202705)) (node (lf 6936696433977169445004) (lf 123709622493385) (lf 9445881521099733975230) (lf 6936696433977169445004)) (node (lf 127555161342116) (lf 106390194929471084095537184) (lf 3506491) (lf 127555161342116)) (node (lf 12685107357) (lf 16175145189) (lf 3383707) (lf 12685107357))) (node (node (lf 10537312403) (lf 5704933395) (lf 2023543) (lf 10537312403)) (node (lf 14966841503) (lf 53332555767885) (lf 141304358904033) (lf 14966841503)) (node (lf 7315218469) (lf 9445746396616225063072) (lf 3490125) (lf 7315218469)) (node (lf 55531042021381) (lf 7584194637) (lf 1966192) (lf 55531042021381))))) (node (node (node (node (lf 1335429) (lf 125908377182341) (lf 139104127639781) (lf 1335429)) (node (lf 14295408773) (lf 14698602707) (lf 974951) (lf 14295408773)) (node (lf 2214830097) (lf 68725987057693) (lf 3195139) (lf 2214830097)) (node (lf 1433647) (lf 15504023779) (lf 3473749) (lf 1433647))) (node (node (lf 13490004101) (lf 8560226109437932765320) (lf 140203907735787) (lf 13490004101)) (node (lf 87970997764232) (lf 990909030104334484) (lf 16980598971) (lf 87970997764232)) (node (lf 11476983971) (lf 139103053652125) (lf 3227927) (lf 11476983971)) (node (lf 401455) (lf 1062975421309026468) (lf 3506533) (lf 401455))) (node (node (lf 1187857) (lf 14832738501) (lf 132507192107217) (lf 1187857)) (node (lf 981886983818403986) (lf 9076770979996205891734) (lf 1153060609606910140) (lf 981886983818403986)) (node (lf 1324114368627269666) (lf 123710025162911) (lf 3522861) (lf 1324114368627269666)) (node (lf 12684927125) (lf 1908841) (lf 3449251) (lf 12684927125))) (node (node (lf 10134659219) (lf 132505178579145) (lf 2056439) (lf 10134659219)) (node (lf 2214846487) (lf 8255168603) (lf 70927023841393) (lf 2214846487)) (node (lf 3959808043) (lf 123710025212065) (lf 3440961) (lf 3959808043)) (node (lf 140200551866527) (lf 7315742763) (lf 3539327) (lf 140200551866527)))) (node (node (node (lf 872488965) (lf 1630279) (lf 139104127590605) (lf 872488965)) (node (lf 5838725143) (lf 1744981) (lf 16577781975) (lf 5838725143)) (node (lf 10625756950164884652048) (lf 123709890978005) (lf 3416479) (lf 10625756950164884652048)) (node (lf 7449468967) (lf 15504007331) (lf 3408215) (lf 7449468967))) (node (node (lf 1646729) (lf 181426532859980) (lf 140203773485287) (lf 1646729)) (node (lf 118757994430600) (lf 103367511405016791359471638) (lf 16846119099) (lf 118757994430600)) (node (lf 1351717) (lf 1826911) (lf 3326235) (lf 1351717)) (node (lf 16174686383) (lf 108203214755541699262988326) (lf 3457383) (lf 16174686383))) (node (node (lf 5436088337) (lf 1712209) (lf 132507057660081) (lf 5436088337)) (node (lf 51129505521677) (lf 53332287348821) (lf 2089087) (lf 51129505521677)) (node (lf 126455515504802) (lf 140202699579551) (lf 3473719) (lf 126455515504802)) (node (lf 12617810068) (lf 62129454227529) (lf 3391869) (lf 12617810068))) (node (node (lf 7748434236364146507923) (lf 132505178546321) (lf 2056419) (lf 7748434236364146507923)) (node (lf 10805829787) (lf 9224371956933029675162) (lf 8658083937) (lf 10805829787)) (node (lf 129204361715875) (lf 123709890896033) (lf 3547567) (lf 129204361715875)) (node (lf 175930450772000) (lf 1941613) (lf 1736788) (lf 175930450772000)))) (node (node (node (lf 13221568645) (lf 15436677319) (lf 69826572574827) (lf 13221568645)) (node (lf 14429708439) (lf 12544182333624451366932) (lf 8389615707) (lf 14429708439)) (node (lf 15100813469) (lf 123709890928845) (lf 3547567) (lf 15100813469)) (node (lf 16040468655) (lf 13134568226422340206628) (lf 3408225) (lf 16040468655))) (node (node (lf 5167620109) (lf 15705260236) (lf 1144045712696983726) (lf 5167620109)) (node (lf 50031738724379) (lf 122610110881943) (lf 1711438235534573660) (lf 50031738724379)) (node (lf 15369281699) (lf 53332690001951) (lf 3473693) (lf 15369281699)) (node (lf 483379) (lf 135805726941351) (lf 3408241) (lf 483379))) (node (node (lf 14026940553) (lf 53331750395921) (lf 9445818464107209818288) (lf 14026940553)) (node (lf 10478164982626875768844) (lf 14564384981) (lf 140204310388927) (lf 10478164982626875768844)) (node (lf 11879620745) (lf 53332690018385) (lf 3391803) (lf 11879620745)) (node (lf 1414197357163462682) (lf 16175145191) (lf 3506557) (lf 1414197357163462682))) (node (node (lf 10537312403) (lf 1728595) (lf 1859763) (lf 10537312403)) (node (lf 10671579287) (lf 53332555816989) (lf 8657969249) (lf 10671579287)) (node (lf 128655344099490) (lf 9445746397716005191840) (lf 3342667) (lf 128655344099490)) (node (lf 55531042054213) (lf 68727060930661) (lf 1867876) (lf 55531042054213)))) (node (node (node (lf 7231862348606289805445) (lf 57729796874309) (lf 69826438324327) (lf 7231862348606289805445)) (node (lf 10805764233) (lf 121510330671253) (lf 8255135803) (lf 10805764233)) (node (lf 2886000675) (lf 139103322218653) (lf 3260687) (lf 2886000675)) (node (lf 12819226791) (lf 13134568226422339960868) (lf 3375461) (lf 12819226791))) (node (node (lf 1302673) (lf 100344827939109294114897932) (lf 111225898279995991999184944) (lf 1302673)) (node (lf 120407194820755) (lf 135804116066455) (lf 141304224653501) (lf 120407194820755)) (node (lf 15369281669) (lf 12913288357932669026334) (lf 3227943) (lf 15369281669)) (node (lf 12550824099) (lf 8781695141208057757862) (lf 3391859) (lf 12550824099))) (node (node (lf 7674638256168252833928) (lf 62128917192721) (lf 1007699) (lf 7674638256168252833928)) (node (lf 8117288054694580748428) (lf 15101272277) (lf 9445881521099197104318) (lf 8117288054694580748428)) (node (lf 127554490237064) (lf 106390194929471083827036192) (lf 3522875) (lf 127554490237064)) (node (lf 16980091067) (lf 15638241481) (lf 3408255) (lf 16980091067))) (node (node (lf 14295408787) (lf 6107619411) (lf 8523800679) (lf 14295408787)) (node (lf 8191210140627843104918) (lf 68725987057749) (lf 141304224686305) (lf 8191210140627843104918)) (node (lf 7315267597) (lf 1859683) (lf 3178833) (lf 7315267597)) (node (lf 125907840344261) (lf 8389501029) (lf 2064508) (lf 125907840344261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214301c1350015 0x7240e5860580f2 0xd72304c46d0c0f 0xeb2305c2f70662) (w 0x2a0a2c1450836 0x4ec005460d80f2 0x1162308c1350c1f 0x12d2309c2710362)) (q (w 0x17142ba46158932 0x185e001822f0a16 0x186601f804103d1 0x186e188831d046d) (w 0x8da30ec5d10b05 0x15b230fc3130642 0x16ec2d2456d8a2e 0x142e286850a8c43))) (q (q (w 0x172c28d450d8006 0x2cc001803d0a0e 0x35c0698035016a 0x49609283908c47) (w 0x16aa2a4c5dd0a91 0x18962cf85ab8bba 0x173a313c28b08f5 0x18ae2b286298ba2)) (q (w 0x1622316c5d10ac9 0x49c0a745898a2a 0x18be183835c824f 0x1122dec5bd08c9) (w 0xc3425b46318232 0x1ec14282a28c67 0x18d62ee85cc80f7 0x15362f085c70a99)))) (q (q (q (w 0x178609c81410015 0x6f431bc1bb0015 0xe1c1ea83bc8c73 0x176e2ee85da8c77) (w 0x154a31ec0b103ad 0x1fc0e545538a2e 0x176c2da407f837a 0x18fe31485b68b6b)) (q (w 0x173c320c5d10b2d 0x16662cd85988b9f 0xc9426446438ad6 0x191e2e585728c8b) (w 0x192601e822f0a36 0x57a325c5db0b29 0x17ca326c3df027a 0xb84055464f85b6))) (q (q (w 0x19342fb46518112 0x168e2e385a28ca7 0x6141ce85438a86 0x6142a183988cab) (w 0xe661c083f90792 0x17d22a1c2e10bdd 0x9ac115465785c6 0x183609a860c8cb3)) (q (w 0x17ba32dc3e10bf9 0x14d406b465d8ca2 0x18b42d0465f8a22 0x190632085828c5b) (w 0x19860de80790395 0x14aa2a0c5d10a81 0x16ec29b452b8b96 0xa5a331c0d70a8a))))) (q (q (q (q (w 0x1e4037466584f2 0x11d423b838b0016 0x8a4120820c8ccf 0x6ec0e446698456) (w 0x1614180865e8cd7 0x9dc32fc2970bea 0x198c0c2466d85c6 0x17ea331c3ff061a)) (q (w 0x7221ccc5fd0732 0x17442d0466f826a 0x1512338c5b70b43 0x19d62ea86738b76) (w 0x35c28bc5170a75 0x3cc022453b8b16 0x16ec2c34677832a 0x165c1b046798b4a))) (q (q (w 0x19ee2dd85d48b2f 0x19d60c286750969 0x18362a1860d0155 0x18160b186050155) (w 0x9e4180853b052d 0xb34171864f0bea 0x17b40b1860d0c0a 0x144c29b80d68a77)) (q (w 0x6142ff8545061a 0x199c1d183ef0812 0x197a289c5f70cba 0x86433482cd05c6) (w 0x149404882a904f2 0xfcc11785730a12 0x17ec1c086550802 0x2c2f5814b016e)))) (q (q (q (w 0x7340e4807903be 0x198c31c86510bfe 0x6cc28983930cba 0x4c000815f0326) (w 0x2c429d804b0076 0x11c0118049011a 0x8400780150022 0xb343364001801a)) (q (w 0x184403c80ab00de 0x2c4000865d0c72 0x540088049011a 0x17b40068021001e) (w 0x199432740018046 0xe642fb403b859a 0x14261f083d907be 0x17b2289c499096d))) (q (q (w 0x5400780010a12 0x602580230026 0x12d2284c625075d 0x131229bc49307fe) (w 0x91c262453b8942 0x10241d145458492 0x18362e885328c0b 0x582312c0830bd1)) (q (w 0x4840b14655835e 0x176c2e6412182c2 0x8da331c4d30cbf 0xbfc2cb4667894a) (w 0x160c2ff850f09ea 0x18e4303803b03c2 0xb342f685430bea 0x20405380ab022e)))))) (q (q (q (q (q (w 0x8400685e90077 0x1240118011002a 0x6000808d009a 0x14cc287856503dd) (w 0xc042fa450f81a2 0x14ce16682e30536 0x57c1f083d90731 0x2c02281490ca6)) (q (w 0x12342f943998c22 0xa6c25084dd059e 0x13bc18085ff0c02 0x3d407985f509ea) (w 0x143c27283990226 0x14cc05680ab00f2 0x34429a85110b0a 0x17b404685e90cba))) (q (q (w 0x3c010800d0076 0x11c0098011002a 0x13402580490046 0x134a000c001011a) (w 0xa04151400d866a 0x112007c083064a 0x14e2008c1e503ce 0x6dc0eb40138a2a)) (q (w 0x862b9822e802b 0x582011c38b0745 0x171c2c2403b833e 0x7ba024c5d3008f) (w 0x126425b804b8c56 0xe6624d81d481a3 0x199a156c2790559 0x13342648405081a)))) (q (q (q (w 0x144624984b48a1f 0x145610c83d90429 0x6b60d6825f0885 0x112043c0870549) (w 0x18d42aa4533835e 0xd0414382c08a6b 0x10941c683ba850f 0x109c20284528a73)) (q (w 0xd1c04b82c48b07 0x4fc10383a48b0b 0x81610282368b2f 0x112303c283054d) (w 0x194e07a863580b2 0x163232ec13f02bd 0xc4c303458d8bba 0x120c33184b48c0f))) (q (q (w 0x18c2331c49909ce 0x5c10446318226 0x57c1d183a50492 0x19b62cb813f0ccf) (w 0x131233ec2030749 0x11bc1c4861b8c36 0x19fe1f0845a88df 0xa6a340c3d50745)) (q (w 0x7dc332468383ee 0x1a0e16a86828ccb 0xf3c1cf46858602 0x1284300468783ee) (w 0x1a2e1c083948d13 0xd822bac575045d 0x6440ba468d84b2 0x15fc2e485188d1f))))) (q (q (q (q (w 0x146c01e4691807a 0x169633d85a48a37 0x18fc221467b872a 0xa5234ac4b50d27) (w 0x1a2a34bc4b90092 0x117c14a468b83ee 0x1a6e01782288d33 0x7dc14b86790729)) (q (w 0xa9234ec27905a2 0xa8a34fc1cd08f2 0x15dc11746a1864a 0x119c20684c48aef) (w 0x1a9601781608d47 0x1a9e0d8802d02c1 0x5ca354c13f0745 0x9c32e417387d6))) (q (q (w 0xfae12c8442804f 0x137a32ec279055d 0x17a26fc4e108ce 0x254162405f8052) (w 0x1184148839a89c3 0x1dc04980a88523 0x1aae064832c80ef 0x147a356c49309a5)) (q (w 0x124c25b451f8b66 0xb0c23582c88b67 0xb2604b83470587 0xf428c85c90a79) (w 0xcf419d86488a7b 0xcf61b284568677 0xe2357c02f015d 0x17c057824d0032)))) (q (q (q (w 0x172c2d840198052 0xe611784230ae6 0x17e0f6804303d5 0x2ec001850b0a59) (w 0x7b62ee85bc83d7 0x1552126c0590ced 0x15bc2af44238bba 0xe28380028a17)) (q (w 0x8be11786470b25 0x1a6a283c51f0079 0x84c1dd451f8426 0x6740b9452d891e) (w 0x49e0cc812682e7 0x160a0ccc02f0c99 0xf84353419d89f2 0x1de08880768aab))) (q (q (w 0xf20a2c4870289 0x146401e451d8a3a 0x14662918052807b 0x8fa029c52100a5) (w 0x15ec11f45218afa 0x8fe2bc823e8a47 0x11922afc5bf08c9 0x170c23245738b82)) (q (w 0x15e62dd85ae88cb 0x148a2bdc5bb0b71 0x166c2c845238b76 0x14662cd85188afb) (w 0x155a290c59b0a41 0x17442af45578ba2 0x15ce2e385728abf 0xf22a3c56f0a8d))))))) (q (q (q (q (q (q (w 0x172c001403d8b92 0x862e580208007 0x14fa293c5c50a4d 0x1584297453f8b8a) (w 0xefc23483c28a5f 0x158623c82a6877f 0xa9a2b7c38303d9 0x85a125c24b0492)) (q (w 0x160e16182c5091e 0x3de07b80690131 0xe941d182490411 0x164e0d584428b23) (w 0x19222cdc5db09a1 0x1f40e545af84aa 0x1534268407d837a 0xccc19c86488a9b))) (q (q (w 0x11fc20c84d08b63 0x36240800c8b73 0x16ee12d82510b61 0x16e22dec1f70735) (w 0x126c00645bf8936 0x170e036847a8b83 0xa6a2e2c671087d 0x101c11b45c78c3a)) (q (w 0x16842b845c9881e 0x88e111839b0b97 0x13222e8c16b0c91 0x101c26545dd83c2) (w 0x16d421f46478946 0x9ec17982948b6b 0x19c619c84d28c9b 0x8ec14b46778936)))) (q (q (q (w 0xbcc1ae423b852a 0x1a6e084836085e7 0x134a353c4090989 0x1a4413046b1865e) (w 0x63e21f8443031e 0x2a130c3db0411 0xf4c1d146b38716 0x3a40eb46b5870e)) (q (w 0x14ae29580ba81d3 0x1ade2ba83850a19 0xd720c4c1890071 0xa4a073c0e701da) (w 0x12da076c5d3008e 0x6f423d46b98c52 0x3b425b428b8516 0x15da17cc27b05f2))) (q (q (w 0x75c1f380bb0a5e 0x1960eb806503aa 0x2ee1ca84610525 0xa6c32681f30c91) (w 0x175425a43e785aa 0x18fc21f452f8c42 0x18fe21884da8aef 0x82a035c06b0131)) (q (w 0x15e42a7464d8036 0x11e423685848a9f 0x1616135822c8af3 0xe5235dc32f06f5) (w 0x6c429945c58b8a 0x7bc31584b48a67 0x15a2315c1ab07f6 0x40405746bd8af6))))) (q (q (q (q (w 0x1b062b985d28d7f 0xa92361c2070015 0xf7430246c585c2 0x1b1e23c82a28c0b) (w 0x1a7c0de81bb0d85 0x19e4149469f839a 0x163a361c3950cf3 0x9e414a82ab0c3a)) (q (w 0x1b2e1fc843e8d93 0x116c2298197086d 0x10de230839c832f 0x21a2d7c25f0b5d) (w 0xc4c15140878402 0x190632082928403 0x1b3605780670131 0xe941d1840f0411))) (q (q (w 0x7c41ca46cf8716 0xf3c34a46d1844a 0x740af46d387ee 0x105c32446d5802e) (w 0x1a4c25d46d7883a 0x192236cc3070d27 0x26236dc3370662 0xbd42ba40fb81f6)) (q (w 0x8f625b84b5047a 0x15d61c3838b029d 0x172e1ca85cb0441 0x1b762dc84190b69) (w 0x13422e2c3f70b89 0x192c1ae45b58b6a 0xfd425a464b89a6 0x6940b043f5892a)))) (q (q (q (w 0x1b8604980a68dbf 0x1b8e212838d0779 0xc9e193840d0995 0x3c605780f10155) (w 0xe5235bc3830d6d 0x19aa372c29708c2 0x67c096466b8272 0x84c1e146e78336)) (q (w 0x8da1e1c48f07b2 0x18d2374c40d080a 0xcec26946eb81de 0x1734129825d0bb6) (w 0x105c20e84b50da6 0x12041fb83cf0b6a 0x166c2e644178926 0x11fc20c84818a22))) (q (q (w 0xec410b459b8926 0x1bbe19a85f28ddb 0xeb2378c02f02c5 0x74a1d6c3810792) (w 0xf241cb46f3836e 0x19c428d46f58702 0x1634156451b8906 0x92410645958b2a)) (q (w 0x1bde0ee81ca8ce3 0x58a337c1bb0cdd 0x108426846f9827e 0xfec288442188fe) (w 0x1c409781cc88ff 0x11c2d186830736 0x1bee1e5838103ee 0x173e1b085cf0975)))))) (q (q (q (q (q (w 0xa9415182470415 0xe542d284ba8dfb 0xa9415181f105e2 0xc1c08585ce8b4b) (w 0x184423c81cc8b9f 0x168c05d46ff850a 0x2ee25c85d3008e 0x11ea380c57d0b4d)) (q (w 0x5c0ad4703851a 0x1c1e2be84648e0b 0x6c10442af855e 0x1c2e0e883ae8e13) (w 0xd82386c25b06bd 0xef212dc25b021a 0x1042387c38f0296 0x11e416043e987d2))) (q (q (w 0x17e61fd85f888f3 0xe5a013c3df004d 0x2b2388c3810796 0x1c4e01f80290132) (w 0x73238ac0f10131 0x53a38bc0850276 0x161238cc1630326 0x6841f6458585c6)) (q (w 0x1c6e23384690336 0x17022bcc2d90af1 0x120c37945c189de 0x1a2e1e5868a8de7) (w 0xbe21f4c44907d1 0x9c33642f9892e 0x19b600386ce804f 0x166a315c4f30c55)))) (q (q (q (w 0x176c00644e789ce 0x13a424984b70b9a 0x13d42e744e985fe 0x173e18984c48b37) (w 0x8da087c53d021d 0x1bda29ec40b0806 0xb4c32546cf8102 0x1bde183810b066a)) (q (w 0x982270c28909c1 0x9861d383a3048e 0x2ee1ff81f70175 0x1c76201842708ad) (w 0x91622c824508a9 0x72a38fc2070ac1 0x13f42fe47218372 0xe7a391c6010bea))) (q (q (w 0x124c006472587ee 0x844284868a801b 0x77c0e545098702 0x1ca609e86048e4f) (w 0xfdc14980490965 0xa14005404983ee 0x1cb610882aa8e57 0xd7a12fc25f0d35)) (q (w 0x58211cc35d0472 0xe5202ec05700ba 0x1514326435f8c42 0x17c2150c2a10546) (w 0x19222f8c4870912 0x13dc346464d816e 0x1a6e20383a68d1b 0x1cbe1e285150779))))) (q (q (q (q (w 0xa8a398c6290b65 0x1cce17883070c4a 0x9a39ac4230731 0x15dc25a402787aa) (w 0xac08a80ae8aef 0x25c01480448057 0xe9239bc0a9015e 0x25405541ff83fe)) (q (w 0x1cee12282368e73 0x1cf60e6813b0df9 0x1bda032c0e900c9 0x15b40f740e98926) (w 0x2a2cec68d0b3a 0xd7237bc079010a 0x41c28e473f820a 0x42438647418206))) (q (q (w 0x132420485048213 0x19e41cd470d8996 0x16c233cc38103ee 0x13bc2688421083e) (w 0x117c35882ca883f 0x1bdc0e642cb84ee 0x16c629981628843 0x1922358c1df0391)) (q (w 0x8aa11cc2390c16 0xe241f6460b84de 0x182e1f0860a8e87 0x582350c0830d41) (w 0x2142c847458a66 0x4f41ee81cd0e8f 0x1d2e16785ee8e93 0x180e0e687170c05)))) (q (q (q (w 0x1cac37e474d8112 0x2240e68135027a 0x17b2395c02f004a 0x14fc0a3474f8c9e) (w 0x161c22e835e8ea3 0x13e027810e86bf 0xa9a087c1b90e4d 0x191c23884a5040a)) (q (w 0x32c14942058e1a 0xa9e23684788197 0x8a223cc49b0bd5 0x1412323c669003a) (w 0x177a265c4cb0dd2 0x124c27786ad0d72 0x1b3e0dc86ce8d73 0xb0a0e0c1c10c4d))) (q (q (w 0x1c3610b8627812e 0x1902346c2d50d19 0x1906325835d08be 0x1c9e13c827d0121) (w 0x812101c2030751 0x1772102c1e1064a 0xc9423882830996 0xefa1d4c1e10d42)) (q (w 0xbc2c144cb842a 0x1e414480950156 0xa9c1f086ec8b07 0x9438b816302b6) (w 0x1f430881ce8bbb 0x108203ec1e10102 0xf74302866d08ee 0x6ac2ce4421827a)))))))) (q (q (q (q (q (q (q (w 0x72c0de86108b3b 0x19b633786f7039e 0x7bc230817f0739 0x4c2b1829301aa) (w 0x157421180470b46 0x1bc05881d70ab2 0x71c0e18289012a 0x732009c12f0c22)) (q (w 0x28c01280d58c72 0x1bec23682ca8147 0x159c1c085db03da 0x25c2fd82170ac6) (w 0x69429983d703de 0x5fe2f6815b02be 0xd840b3816b0b75 0x155c165c5990732))) (q (q (w 0x11922a8c54b0aa2 0x1c9c1c082930b12 0x14741eb85270bf6 0x6940d481a702c6) (w 0x15ac21182ca88cb 0x1bcc23281ef0ac6 0x28c0bf81430aa2 0x7dc32083390026)) (q (w 0x16742fe84210bee 0x42c16682db0bda 0x126c03e85e90602 0x19b40ef85eb036e) (w 0x4c377864a8027 0x19b40ef85eb0936 0x1f42f4810b0602 0x4e2f782cd09de)))) (q (q (q (w 0x1c320bfc3390e7d 0xa4017804507ae 0x56c0ae81a30bfa 0x57a165c1a50356) (w 0x17b42fe802f07c2 0x16641b085bb0b5e 0xcbc16581ef0ad6 0xcd42f983390666)) (q (w 0x95c2e380528597 0x7ec03a80010352 0x840018507006e 0x1bcc04885250a52) (w 0x5ac20982cb0286 0x2d40b2816702d2 0x176c0eb839909a2 0xce419981b70846))) (q (q (w 0x126c085864b066a 0x1c431140218602 0x18e400581cd023a 0x69c0d585fd0bba) (w 0x158c0f781a50352 0x82029c6110a62 0x160c30880530a92 0x192c19783350be6)) (q (w 0x8624d83010216 0x17ec1f085b90bf9 0x7ba029c3c302be 0x40d485190ad6) (w 0x14a40018507006a 0x50c37980910a4a 0x104c2c1861100a6 0x59c0b4832f06ae))))) (q (q (q (q (w 0x19dc26984d1016a 0x108c2ed81d70732 0x17cc0db849b0216 0x71c39c4001805e) (w 0x196c0b140038c22 0x2048c1a50356 0x2440f785630a92 0x17cc2f6802f0006)) (q (w 0x17ac01082cf05aa 0x17a40ef810b00be 0x4c277807d0cda 0x14cc0e380f08003) (w 0x17ba009c16102be 0x9642c940018002 0x1842010c3cf07f2 0x160c30841fb812a))) (q (q (w 0xcbc1ac81ef0122 0x17642ed856d0d5a 0xbfc01785b30b9a 0xb542ff85f30bda) (w 0x10dc1494257859e 0x14aa165c5a3008e 0xce61f3851b00c6 0xce21abc2cb0ba5)) (q (w 0xe640eb816702d6 0x96c0ee85eb036e 0x11c21185ed0bd2 0x16640bf84930ba6) (w 0x176c35683330bae 0x5fe17f85b30b9a 0x116412dc3d70bf5 0x9442fe841f0667)))) (q (q (q (w 0x69402881ab049e 0x42c0f783610bda 0x16642ec856d02fe 0x134420986ad0bae) (w 0x16cc2e685db0926 0x5fe27785ff05fe 0xce62ff84e90c9e 0x20401580f10089)) (q (w 0x3c402c811a8057 0x1afc0f74359815e 0xc2f480910102 0xbfc2d985d90ada) (w 0xc04843c3805e 0x15b41e1810b03de 0xbfc2d9802f0bb2 0x13a419c817f0be6))) (q (q (w 0x95a048c4ef0bfe 0x140c2778091059a 0x62f7866d0002 0x11cc2b083270415) (w 0x92c11b40918276 0x133423884a50946 0x5fe19280830c8a 0x73c0e580910a09)) (q (w 0x20c10281e102fe 0x17a400082e1064a 0x69c05985d08107 0x7bc0eb83990212) (w 0xbdc2b6850b0b32 0x192c2f385e5060a 0x17ac24d81b70b82 0x42c2f6866d03be)))))) (q (q (q (q (q (w 0xb842f983350106 0x427782cd05ae 0x1cac04a86368107 0x22405780a9004a) (w 0x73409e873c8123 0x5fe07a83528213 0x56c10b83b102c5 0x27c09d808706b2)) (q (w 0x6ec15382c50016 0x5fc2c1874d08da 0x3c15183130122 0x1bca007c0890502) (w 0xf8404681610286 0xb4c2f6802f0ca2 0x5ac05985fd0472 0x6940d481ab034e))) (q (q (w 0x16640f7839903ae 0x17942b685530a16 0x126c0db85c10bce 0x17a42f583350216) (w 0x3c08783a90be6 0x427780830112 0x1d341428108801f 0x19bc30740838112)) (q (w 0x78a03fc1cf00fe 0xba42c1874d0372 0x91c03f80d90656 0xa0415282a30122) (w 0x1d4203fc08905ae 0x8f40c5811f0422 0xfd41cc81d30562 0x17ac28881b700ca)))) (q (q (q (w 0x154c28586290afa 0x179418182f50d9e 0x1ae42f485e70bbe 0x17b419a80e9001a) (w 0x124c16684ef0be6 0x2461ea85fa80cb 0x19617080650bfd 0x3439987310bbd)) (q (w 0x22427785f30dfe 0x27e09e869e801b 0x1fc032800d0bfd 0x802000c001001e) (w 0x42fa400d8506 0x3e1c4869a8003 0x1960de80790399 0x157c15785ad0e15))) (q (q (w 0x1fe10883cb0702 0x1802074c4770399 0x3c429940018002 0xbf412a83608213) (w 0x7dc1ab84b282ff 0x134432f84b2837b 0x116422d841307de 0x133c00041cb8926)) (q (w 0x8160dc86b08403 0x1cd2011c1390045 0x11bc302423982ca 0xe2c3a4423d8812) (w 0x4f40e685fd0dee 0x9561f086588497 0xfb212bc1a903dd 0xc44374428388d2))))) (q (q (q (q (w 0x17ac0ef850f098e 0xa1627f84910936 0xa4a083c10704ad 0x178212bc30b03f2) (w 0x8160ef82050cc2 0x7dc1fb852f0e49 0xc340768632855f 0xa5c06682928563)) (q (w 0x169c2b6858903de 0x1c5c00540cd8b52 0x11bc1d04297871e 0xb1627f83dd0812) (w 0x8241198269032d 0x1024162846f0d52 0xf342fb85fd09fe 0x17ec10d83c70796))) (q (q (w 0xb4e0d586ca858b 0x16e42ef862908fd 0x174c2d1868a85d3 0xba217ac53707fe) (w 0x77c23c42e98926 0xbde0d583f90dba 0xba42ff85f70cda 0xfec27342fd879a)) (q (w 0x40c0b3864c8627 0xe640eb83f107fa 0x15ec21f81ef020e 0x178c0d5856d0a16) (w 0x126c2df81b70bce 0x81403e85eb0bd2 0xf3417e83130bfe 0xf2417b42fd8832)))) (q (q (q (w 0xba42ff85f70cda 0x12f4175832c85d3 0xaec15e847b06ea 0x1c4c136822b057e) (w 0x8c1d282490366 0x240dd866b0716 0x18c40a7802b015a 0x4f41ef81630326)) (q (w 0xb8c01782e90332 0xa3c21c82fd0bda 0x9e42f9402b8402 0xaee16682d90562) (w 0xac613c82d10561 0x1fa15ec2f50bed 0xb3416c85f304f2 0x9e4168807e857f))) (q (q (w 0x1a2c0be839a80ff 0x142c2d0839902fb 0x7dc1c085e70bbe 0x9c40a4804485d3) (w 0x26c04e837b02b6 0x2c3088533039a 0xa9c2c180970e2e 0xba4269832f0586)) (q (w 0x6dc15f807f0be6 0xa1427f81df0bd6 0x17dc2fe82c50cda 0x86c10b82bd0bfe) (w 0xac10084cf051e 0x18c404b80ac8137 0xa9e0b181930a66 0xe74209812f00a6))))))) (q (q (q (q (q (q (w 0x174c2ed85a309a2 0x7c429b83ff0b9a 0xf8412a85850432 0x124c2fb85fd0702) (w 0xbc10082e30056 0x57a029c09b0bda 0xf8401782e3054e 0x8341198196854f)) (q (w 0x864153813b0ce2 0x9ac12a84ff0b0a 0x65e01782e307c2 0x26c02985ed0bfe) (w 0x17f410084cf051e 0x1c6436a40538056 0x18e41d2809b804a 0x4f412584770376))) (q (q (w 0x8f627f823c8467 0xf74147821b0465 0x86412a42338bfa 0x17b4171802f054e) (w 0x17f4029813d0466 0xae2fd82010056 0x75a029c4930901 0x1b9423184610196)) (q (w 0x2040574233872a 0x6ac20b424b822e 0xf3c09782ae84ab 0xb6412a85f2854f) (w 0x14343a0862a84ab 0xe1414c807500e6 0x11c2d1839508c2 0x7dc319830d0ba6)))) (q (q (q (w 0x1aea15ec3cf07ee 0x17ac3698663049e 0x2040e781dd0356 0x95415e85e9022e) (w 0x1404029841d054e 0x804267843907ee 0x14e24984b10bee 0x2c012810902c5)) (q (w 0x1384308870f0dee 0x1ab4268832f0826 0x17cc2e6848f0bb6 0x80415882bb0c66) (w 0xe2084c3d70926 0xa4c1c1818d0612 0x11c0f6839909a2 0x174c0db84230bb6))) (q (q (w 0x14dc17c85eb0b9a 0x124c2fb81cf03ba 0x6340c042558102 0xc241c180390312) (w 0x168c16584d1073a 0x174c17c85db0a8e 0x14dc1ff85cd0bb2 0x17cc13c8255025e)) (q (w 0x17dc10082cd05b2 0x10ac02240398926 0x18440a98077077e 0x17cc13c82d104aa) (w 0xa41eb821b042a 0x17a41d580390496 0x7dc02985fd0212 0x57203bc2010bee))))) (q (q (q (q (w 0x2540a681af0c22 0xe405480770e6e 0x4242f481170102 0x7dc02985fd07ae) (w 0xe62fb83ab0402 0x18c40f7814d0dbd 0x52c0af40538202 0x2bc03c86f70c22)) (q (w 0x18cc2ec856d00a6 0xf64017824b0bd2 0x124c01c85ed05c6 0x8e42c040398402) (w 0x714332814b025a 0x8ca03bc0710dee 0x1bcc2a585570c3a 0x53431880a7011a))) (q (q (w 0x73423683c50286 0x4bc1bf80a300ee 0x9e40668687072a 0xb3416c82150be6) (w 0x86c0db849b0cda 0x2ba066c3cf03ee 0x426012814d0c62 0x7bc23080cf0531)) (q (w 0x19cc2b183950306 0x156c21180470b46 0x4b40b283990ab2 0x1bdc0e282970296) (w 0x1b5a067c07100f2 0x2dc075825d04a6 0x15ec0eb84d30886 0x158c2b484230bb6)))) (q (q (q (w 0x18e2075c49b0b6a 0x7340578165804a 0x33e0fb866d019e 0x5640a980950995) (w 0x18440e380af0152 0x3ac0f78101019e 0xfe42da8413019a 0x17dc10083cf0356)) (q (w 0x6dc24d807d0bd2 0x17fc33681df0bd6 0x1532066c21b0072 0x2341dd86f30826) (w 0x734053847708da 0x50c0a581130dee 0x28c0b1815f0a66 0x19b40ef85eb0936))) (q (q (w 0x1b8402240cf87ae 0xefc0a681530c62 0x1992075c3d70c26 0x142c30e81d70196) (w 0x104c26885e70bbe 0x33c30881c701d6 0xb6410a85f304f2 0x126c03e85e9059a)) (q (w 0x19b40ef85eb036e 0x13fc2fb81f70436 0xe42ff80cd0bfa 0xe3c03b40cb8402) (w 0xf0203bc2d10dee 0x11dc23686390212 0x8542f98077039a 0x1a3a067c21b0cda)))))) (q (q (q (q (q (w 0x52c096815d0dc6 0x1e437b81c5052e 0x4261eb866d03be 0x18e42bc80250b61) (w 0x33c2478109039a 0xf5c33681df0bd6 0xa40498044819f 0x60e31880af0152)) (q (w 0x68c22a840502ed 0x60c0a6842b035e 0x4d430881c702ef 0xf5c27f80cb019e) (w 0x17dc10080cd0bfa 0x17ac0db84cf00be 0xe42ff866d03be 0x18c437b80ae8197))) (q (q (w 0xbc171814d0296 0xdc019833a819b 0x15040c282b30706 0x15941fc858d03da) (w 0x14c13c85fd0ac6 0x17cc0c381af011a 0x83c0c180ab015e 0x191c0e38003034a)) (q (w 0x57c0b0812f0c22 0xb8c1ec802f019a 0x126c0db80cb0bda 0x19b42f481df0bd6) (w 0x17dc01c85ff00fa 0x6ca001c201051e 0x85401f83bb0892 0x2bc05382d900d6)))) (q (q (q (w 0x58c0a6846d0c62 0x21401280270e2e 0xf541c383a30b22 0x3340cc4027827a) (w 0x8041478003004e 0x641be40038056 0x18c4299804504e2 0x25c1a380fe8033)) (q (w 0xcf2013c6310032 0x11c426a84c50826 0x27416182c7065e 0x9c0d7814902b6) (w 0x9e14386e9018e 0x1ba411b831d0989 0x27416183410057 0x524096815b02de))) (q (q (w 0x119c16485330032 0xba42f9802708d2 0x85c162807f057e 0x8f42fb81970bda) (w 0x1e437b81c5038e 0x17f414284e5051e 0x17c03e820109da 0x77c2f581b7099e)) (q (w 0x17ec27585ff0cda 0x5f40ea40198006 0x7dc1c085570b42 0x940a980d4804f) (w 0x50c379808d0156 0x7340b2815a8073 0xd04062806e80a7 0x70c1448583012a))))) (q (q (q (q (w 0x152c01c80530c22 0x17cc1648533004e 0x10842fb807f057e 0xa3c10d82c5042e) (w 0x13b42fe8285099e 0x17ac0db807d0402 0x13ac2ff866d03be 0x6600c80030bf6)) (q (w 0x17b2013c13d0479 0x133c1478019032e 0x17fc27685fd004e 0x66100800309d6) (w 0x1dc084848f0be5 0x77c2f581b7038e 0x112430d40398cda 0x11cc0b183bb084a))) (q (q (w 0x734051847708da 0x9c422d405387ae 0x24c23d8045097a 0xedc1d980a700da) (w 0x18c41eb815102a6 0x24c3a2406d8856 0x156431e40778142 0xdfc23a857300de)) (q (w 0x1bc05f802a80ff 0x1fc1e0846b08ce 0x1dc0538029008a 0x10ac212863100da) (w 0x14c30881c301d6 0xb642f9821504f2 0x19b40ef85eb036e 0x5dc308402b87ae)))) (q (q (q (w 0xe401580cf026a 0x17c14284e50436 0x77c2f581b7099e 0x17fc01385f70cda) (w 0x641eb820109d6 0x9e00184ed0bfa 0xb8c01780cd0025 0x641eb80270bda)) (q (w 0xc27685fd0cda 0x168c37240038402 0x7dc25a85d3008e 0xf3c157401387ee) (w 0x9e2a2820c8033 0x1992015c11f028d 0xb4305403985a2 0x14e1708086805b))) (q (q (w 0x142202fc2db0a3d 0xf6402f406d8796 0x1b6242806c80bf 0x17a203bc3cb0cf1) (w 0x190c346407f80fa 0x25e180810b03de 0x1bf2001c4830005 0x18aa04ec02f004a)) (q (w 0xe042d240a18926 0xf1c1eb85fb07de 0x2842fe81cb08ae 0x13440f78413034a) (w 0x17342ec85db0ada 0x12dc080837106de 0x13ac2fb809d015e 0x1bfc15182f10926))))))))) (q (q (q (q (q (q (q (q (w 0x133c00082df0112 0x416f8089013e 0xc2f784cf0906 0xc6437f82a2813f) (w 0x416f809f0bfe 0x133c2f780890906 0x18b41cf40018006 0xf8429981208007)) (q (w 0xf42bf8264813f 0x1784101800a807b 0xf8422c40a18046 0x2fe0a4812c8147) (w 0x17a2063c4ad0c01 0x8bc19f40cb83ba 0x4ac0048702819b 0x11ec176828c819f))) (q (q (w 0x1802004c0090256 0xf6c22940eb8002 0x3cc0f440ff8816 0x47e137867e8213) (w 0xf3c34e845d0025 0x17e421f401387ee 0x352095c1ab05a6 0x1c5405540d582ae)) (q (w 0x24c03c80a682a3 0x5be25384c882cb 0x5de0ec819b02e1 0x11620bec3ff0379) (w 0xfec25d418384de 0x63600b81508313 0x18fa0cbc67b0965 0x4e413041a38952)))) (q (q (q (w 0x140c64139800e 0xe9a0c6c6fd054a 0x3a6103814101d2 0x6f618384f10311) (w 0x72e1448095058d 0xe520eec3870d01 0x12d2100c3f7079e 0x75a101c1d70a6a)) (q (w 0x11dc3a3420d8166 0x14ea0e4c1cf0392 0xb5c151422f89f2 0x9437c42338502) (w 0x8f617f85128473 0x92e14e829f015d 0x114a009c2d10025 0xd7c14942558806))) (q (q (w 0x13c417f804904bb 0x17ea132c1f705aa 0xeac10b426f87a2 0xa061d583e2842f) (w 0x17ea10cc3ab0431 0xe342fd4285870e 0xa261d58390850f 0x17ea092c3ab0249)) (q (w 0x10a42fd428d876a 0xa7e1dd85fa853b 0x17ea153c3c10bf5 0xefc2fd42af877a) (w 0x53e1d5814e8563 0x49a159c3ab0869 0xf4c2fd41278756 0xaf61ec85fa8577))))) (q (q (q (q (w 0x17ea15fc48f0bf5 0xee42fd42c38916 0xb1e1c785fa858b 0x17ea164c4250bf5) (w 0x10cc2fd42e3885e 0x84e10985fa85d3 0x17ea0a5c14b0bf5 0x1ad42fd414d829a)) (q (w 0xbb637185fa85d7 0x17ea17ac52d0bf5 0x17c2fd42f78e5e 0xbf631d85fa80bf) (w 0x17ea189c3ab0be1 0x1c3c2fd4297852e 0xc9e29c85fa864b 0x17ea04dc3ab0135))) (q (q (w 0x11840cb41dd83ba 0x7dc1fb826508be 0x65e17f84f1079e 0x5ba132c6990971) (w 0x5b405f416f83be 0x1c0434540bf837e 0x5b610884850cba 0x1120dfc0890465)) (q (w 0x96c158432d829a 0xce614e84d8866b 0x8b20e5c2130395 0x58a121c2470486) (w 0xb5c04142478052 0xcf61ef867c8677 0x18a430e830d04c9 0xcfe1f086f084cb)))) (q (q (q (w 0x7dc14c84610401 0x117431082008683 0x14436d42018b0e 0xa9a028c36106ba) (w 0x17d2153c2bf0426 0x13ec2fa42dd85ba 0xd4e27f85f4868f 0x17d218cc3190be9)) (q (w 0xd8c2fa42df85be 0xc7e18f85f486af 0x17d208bc1170be9 0x13f42fa431b8636) (w 0xc7618e85f486b3 0x17d218bc3170be9 0xd142fa426984d2 0xd0e1a185f4868b))) (q (q (w 0x17d21a4c3490be9 0xd9c2fa435d86ca 0x9ae13585f486bf 0x17d2136c26d0be9) (w 0x9c42fa436186d6 0xd8e1b685f484e3 0x17d21b2c3690be9 0xc3c2fa42d985b2)) (q (w 0xd9e1b885f4861f 0x17d2188c3110be9 0x4642fa41138226 0xda61be85f48233) (w 0x17d21b5c3730be9 0xde42fa436d86ee 0xdc61ba85f486df 0xd421b9c37b0be9)))))) (q (q (q (q (q (w 0xd54139435186aa 0xca61aa832884e7 0x46a195c3550655 0xd54172411b86aa) (w 0x3fe13380fe85cb 0x820e5c2db0395 0x1214396402189ee 0x25e27b809686ab)) (q (w 0x1362101c4990405 0x11ac26c4375868a 0x9ac20484470542 0xdaa150c31906d6) (w 0x1921bbc36d00b6 0x43444379827a 0xdf6134836886f7 0x5421c1c4f707d5))) (q (q (w 0xce2119c23300f6 0xb2412a43398586 0x9c6138837284ab 0x199a1c2c26b0455) (w 0xa1409e80910332 0x2d405b8616870f 0x8435e81ee8717 0xe3e18e84c4871b)) (q (w 0x6540c882830345 0xc4418e82368347 0x14cc12380448507 0xe461a18338848f) (w 0xe661bd81df098d 0x904229439b8812 0x64c31a42418742 0x8e41c380af01e2)))) (q (q (q (w 0x4f41d280170036 0x13121cfc2850122 0x6bc0a743a18632 0x1c012823902be) (w 0x1cc35b43a3827a 0x185a1d3c39500ea 0x1d414883a98262 0xa4c14d827b04fa)) (q (w 0x1952148c61d0b42 0x10ec36843ab829a 0xffc25d43b1849e 0x5ac0b386488767) (w 0xbc17080ae876b 0xcf609f833c876f 0x1ea1dcc6570d5d 0xa9a03dc2df0632))) (q (q (w 0x1472153c2c70296 0xda2163c1a9034e 0x9b41b9436984da 0x68408443bb8232) (w 0xef626c84dd0022 0xefe08c81130089 0x2b21e0c3070975 0x16f21e1c02f0cae)) (q (w 0x197438083810796 0x10042e543c58422 0x2cc32443d183ea 0x1d431140b3816e) (w 0x4fc00f40758a1a 0x195c1c240b7840e 0x644096413f805e 0x6e00d80ae840f))))) (q (q (q (q (w 0x1c1209fc3e1027d 0xdc1c5401d803a 0xe1606b80d3006a 0xa9a1e9c3df02c5) (w 0xbc1e942a7857a 0xf5604483b687a7 0x9ee13d82fb0525 0x9fc0f682e706a9)) (q (w 0xb3c14941ed8b1a 0x6560ca84da84ff 0x19a4114805b0035 0x804024401b8456) (w 0xb4413c81f70526 0x16e127836e8093 0xdaa100c3bf06e5 0x53a114c26b06b2))) (q (q (w 0x10402b822b8242 0x1164122827300ba 0xafc10a82b080af 0x80202ec2ed0592) (w 0xaec33e420184d6 0x102c12041418282 0x8f627a823c8483 0xaaa0ffc13d03fd)) (q (w 0xd7438e42938e0e 0x5c40bb819109be 0x109c1f6839b0272 0x4e61c483530d12) (w 0x19e0568067015d 0x56c0ae802f0501 0x4f40dc81cc82bb 0xa0623b82968323)))) (q (q (q (w 0xdca14bc1a10565 0x12341ba42ab84ea 0x9f403982948563 0x8ae115816084fb) (w 0xace0e6808103c5 0x26a0bec2d502f9 0x6841df409b800e 0xb2619882f28577)) (q (w 0x2ba173c49d0add 0x2a176c085004a 0xe820e5c2a70396 0xf840c142f3868e) (w 0xbee18d85e88307 0xc6e01480670e25 0x5f2198c1170bd1 0xe44300417d85fe))) (q (q (w 0x20434285e886ab 0xadc07d437580e2 0x17ca07dc0af014e 0xe261a984a10562) (w 0x1b0c0f684010199 0x1b240fb83810b02 0x17ac2fb81b7052a 0x38c13081cd00e2)) (q (w 0xbc40f480070246 0xfb429d81d902e2 0xc4c108846908da 0xce426c84df098e) (w 0x9e415884cf051e 0xf1c1f2838905a2 0x101422b81a3033a 0x8ba071c4a106a6))))))) (q (q (q (q (q (q (w 0x14ca091c40506ba 0x101409184570692 0x15c2091c353084e 0xf2c1e882210522) (w 0x4e42fb81f70702 0x17a417883e5099e 0xb44127853b063e 0xdcc13585ed0422)) (q (w 0x17bc1c4871b0212 0x136423483ed03b2 0x101417984df098e 0xd4c0918339084e) (w 0xf842f641398942 0xd8c0ce85ef01c6 0xbcc091853b0272 0x12841a98427080a))) (q (q (w 0x134047803c81c7 0x1dc11185cb0616 0x10e41c081f702da 0x4bc2fb821104f2) (w 0x11641f783c702b6 0x61c0cf85e90712 0x45c05284d708ae 0xdbc1de824d0212)) (q (w 0x17b400882cd0d4e 0x12841a983390cae 0x17ba008c0e30506 0xdba008c01105be) (w 0x38c08c803d8506 0xefa008c01106a6 0x441a984df085a 0x461a980e3007a)))) (q (q (q (w 0xf626f84470a75 0xe041e581f70b95 0xfbc10885f7009b 0xce426b853b0712) (w 0x2961a984a10d4e 0x29426c8447045d 0xb7c2f6803d0bde 0x44127826b06c6)) (q (w 0x4616684a106a6 0x1ba40088357045d 0x292008c0110686 0x111c1de838905a2) (w 0xf42f785ed049e 0x8a41b5836d06ee 0x1ba41a183110542 0xf600884a106a6))) (q (q (w 0x29601e8311045d 0x45e216819508ad 0x29605280e3046d 0x1a8c1be8117077d) (w 0xf4052831d04d2 0x4625083530022 0x7540eb81670165 0xefc16c8736807b)) (q (w 0x4600880ea814b 0x17cc2f682110099 0x85c160404d8bee 0x38e18a85e88167) (w 0x6140c080370769 0x45e348826281d7 0x9e424481b70ae5 0x48e2f584990a86))))) (q (q (q (q (w 0x6c0e5832d0da9 0xbc327805f01e2 0x84c15f82bd0dee 0x180200dc5f3054e) (w 0x1b0425a405f868a 0x61e1ac86008273 0x58c0e680170c71 0x35c01a838a802f)) (q (w 0xd1c30040d381a6 0x6561a1860081af 0x5a401e849f0c2d 0x1840198037006a) (w 0x4bc30881850302 0x524103815c8067 0xca01ac0650016 0x16a421182e70a8e))) (q (q (w 0x17bc13c86f50b3e 0xd4097861100f6 0x77c2f485eb036e 0x6ac304807d0e2e) (w 0xe4c23e846d08d2 0xce00885fd07f2 0x1a9201ac2d10789 0x1ac2e1403d857a)) (q (w 0x101c3a140618132 0x1f61ef81fe80d7 0x1aa015c18b0055 0x6c408f406b8946) (w 0x22e04580e88133 0x952074c25b0755 0x195c1dd411f84de 0x60609e83d28293)))) (q (q (q (w 0x60a0a0c2850281 0x12bc0e041838362 0x5b6168816c8317 0xd20cec3dd0745) (w 0x195c1004035890a 0x6c616782c88347 0x33a004c1290011 0x10f41d840cf8252)) (q (w 0x70624686008253 0x18020e5c4a90c01 0xb0c30041d98956 0x7fe27c860083db) (w 0x1802100c4d70c01 0x109c3004207853a 0x88621686008427 0x1802111c2e90c01))) (q (q (w 0xd2c3004229869e 0x79e0f38600845f 0x18020f2c1e50c01 0xd3430042558862) (w 0x98e171860084c3 0x1802137c3490c01 0x136c300429189be 0xa8626e8600853b)) (q (w 0x1802153c4d90c01 0x2f42f442b189c6 0xafe19185e8817b 0x17a2040c0810bd1) (w 0x4542f441e183c2 0x36606c85e8822b 0x17a206dc0db0bd1 0xc7c2f441118222)))))) (q (q (q (q (q (w 0x38607085e88587 0x17a206fc0df0bd1 0x32406140dd81ba 0x31606480c48187) (w 0xca2164c0c90655 0x32408d42cf8192 0x32606481e28237 0x28a0f1c21308ad)) (q (w 0xa5c15040a38a66 0x9e413f4297854e 0xb8e0ca829684ff 0xb7c31282fb0545) (w 0xbce16d821885d3 0x148a17dc2070669 0x1004182803703ea 0x7640e58236860b))) (q (q (w 0x8da189c2a703b3 0xc560c381d906aa 0x332187c30f046d 0x704153408f811e) (w 0x1ec0a840cd80be 0x1ee16e8089005e 0x85216ec1bb029d 0xa7218fc29f019a)) (q (w 0xf3c2f64323840e 0xa72194c5fd0bee 0x11b40b881730336 0x5c60dd81b908e6) (w 0x185c1c5849f03ad 0x66e128830482e7 0x189a0ebc207054d 0x1b1a182c2d904de)))) (q (q (q (w 0x4ec0e782ed01b2 0xa7410982888657 0x1bfc0c6428988f6 0xcb625285ce831b) (w 0x8ec1298047047d 0xde185803703e6 0xefa0d1c26f0345 0x79c02241f38446)) (q (w 0x132211fc1a10477 0x1a2406b82c303c2 0x7b40eb42538bfe 0xdb415d82a083af) (w 0x35c344805f019a 0x68e02181a28577 0x2ea112c2190449 0xb441ff81f704ba))) (q (q (w 0xa0c1b440bb84f2 0x88c13183bf008a 0xc5c187425d8cae 0xc2e07c83c28587) (w 0xa840d0810903d2 0xc3e0e0805f019a 0x1b60b681d100d9 0x31c066823f0541)) (q (w 0xaaa0e8c05f0382 0xc740d081090c32 0xb6415d80cd0542 0x35c34481c100be) (w 0x7a211fc0110213 0x7b414e82f7033e 0x79412a82908557 0x46413842bb86be))))) (q (q (q (q (w 0x9c610b83048233 0x73c07080bd0c21 0x4cc35b40bd8196 0x80c00c813900c6) (w 0x2f42f581b70932 0x4c17c82f10612 0xca40fb82d10176 0xcc404083b90bda)) (q (w 0x13cc21c85f707fe 0xf0a009c48904f2 0x6601786570d9a 0x1a4a070c10103dd) (w 0x14541c083ad0252 0x58c0a1814b078e 0x184402181b302b6 0x19c00c86f70e26))) (q (q (w 0x122421c83ff0772 0x38401786570be6 0x17b42d5856d0b46 0x1242e685d90ba6) (w 0x17cc009830d0766 0x4e2fb81ab09e6 0xcd4005815300c9 0x7b4103825b064a)) (q (w 0x2bc054808d02da 0x3b425c404985da 0x38610383328153 0x3841c082110525) (w 0x2f42f581b70932 0x9bc1b283570a66 0x75a05ec489065e 0x2ec05483cb0922)))) (q (q (q (w 0xb440fb827907fe 0x7b410383128153 0xdbc1278269009a 0x12405e80a905e2) (w 0xee42f6821505a2 0x17dc1ff83310102 0x1cea024c5f304f2 0x7b410383270a66)) (q (w 0xf1c1e5826f032a 0x86c05d80a9042a 0x864103404d8be6 0x9ac0d1813f0146) (w 0x124186804d0bda 0x17dc00985fd0e46 0xacc33640138bfe 0x1712024c473018e))) (q (q (w 0x2a026c57708ba 0xbb405286390dce 0xb6419880810153 0x1c405440bb8c22) (w 0x168c0f783410202 0x17642e9856d008e 0xb6405d830d0312 0x2a627981ab0c22)) (q (w 0x138423a80b30501 0x13420982b08167 0x6ac27983cf0152 0x2cc0fb83ff09c2) (w 0x70402f82d90436 0x81c13881e8809b 0x33415081d10442 0x1342fe87230232)))))))) (q (q (q (q (q (q (q (w 0xb6402f81c10436 0xcc404083b8809b 0x41c081818e8153 0x4a410783af03de) (w 0x15ec1ca812b03f2 0x17542d5856d0b46 0x1a4c2e685d90ba6 0x6ac27983c90312)) (q (w 0xc342fb838107fe 0x4640e8830e8167 0x2a405985fd0e46 0x17b400d802f090e) (w 0x17fc3088049009a 0x17c27082a90bee 0x17bc00981c105b2 0xa74137825c8027))) (q (q (w 0x7b406b86890542 0x714004812c8093 0xa405386f7038e 0x98c0308175008a) (w 0x7b413782ab0446 0x9ec12b83a68013 0x9e430e85a10072 0xa02014c2d103ee)) (q (w 0xe623a847700de 0x9bc00481f30555 0xa0403c80388013 0xab4062808d0012) (w 0x17bc197826f032a 0x16a004c5f30912 0x98c22083bf0506 0x2415384130446)))) (q (q (q (w 0x7b4014858f0b6e 0x17b419482d100da 0x17dc1fc80d70d12 0x77c25882530356) (w 0x442fe85f30cda 0xc2a004c0130bde 0x124153825d0226 0xa606b868903da)) (q (w 0x1240a6824d02c1 0x1361df802f057a 0x16002808502a1 0x641b082250099) (w 0x66017865704de 0xcc15381a10541 0xeb2019c0d70d12 0x50c20981d30a9e))) (q (q (w 0x23407c815d0522 0x6cc1dc83c3038e 0x17f42fb83bf008a 0x4c06b81490022) (w 0x9c00c80290066 0x2432b802f000a 0x19b40ef85eb036e 0x1a242fb85f30912)) (q (w 0x8fa004c01301ae 0x2433681df061e 0x2600980d70d12 0x3241df83670575) (w 0xba404e82c30496 0x19b437f82a3054a 0x4e00482df0112 0x2240df807b0319))))) (q (q (q (q (w 0x24009831905be 0x72c131829c8013 0x7b423d401383da 0x11ea00cc37f0702) (w 0x7fc2fe4029824a 0x1360f683228067 0xf0202dc2d500ed 0x444022406189ea)) (q (w 0xcdc156406d822a 0x7041a8407781ce 0x17ca03cc29d0522 0x79c0ed407b8382) (w 0x40401880dc810b 0x80c06886750162 0x6dc2ff82ff0932 0x73c09787210bd6))) (q (q (w 0x6ac1fc800909ee 0x27604085f70bde 0x74c29f8381028d 0x23428e84890246) (w 0x29c0b381690e9e 0x41401781d5015e 0x15242118101021a 0x17342e980d10bda)) (q (w 0x185417f81970932 0x32c2f581b70bfe 0x2427b8081013a 0x17dc2f781ab07f2) (w 0x841db85ec813b 0x1754315857b0202 0x17ac2ff86150932 0x2427b866d0196)))) (q (q (q (w 0x27431285f707f2 0x7ac08280d08043 0xbe4031813302f2 0xb540fb868302fa) (w 0xffc10185d3008e 0x6dc24c81d502d2 0xbfc1d985cd0846 0xac0e9406389ea)) (q (w 0x23429f84890702 0x29c28e874f0246 0x4040868105015e 0x142015c5eb036e) (w 0x1463a5827f03f2 0x1442f9874f0e71 0x3440d281630c22 0x17b401783e10056))) (q (q (w 0x7540b3816b00c6 0x32c2f581b70932 0x108c02385990cda 0x17342e985d70a92) (w 0x17f42f782ff0766 0xae2ff808109ea 0x8540a682d70e6d 0x38c11b832700ba)) (q (w 0x96c01880df057e 0xc6388818503da 0xc0c12881f50a41 0x5ec28680b90c92) (w 0x41428e80310266 0x2040f78101021a 0x15b410180b10bae 0x174c2d185d90a8e)))))) (q (q (q (q (q (w 0x7540b4816b02ce 0xffc30a85cd0846 0x17ac0db849909ea 0x1bf2018c66d0196) (w 0x20416b833b0656 0xe404681d280a3 0x122417d829f0286 0x81c02885f3042a)) (q (w 0x5e438881ed04b6 0x1bfc2fe85ed0062 0x152410180b10102 0x108c0ea85d30b46) (w 0x13d41ff86150b9a 0x32c2f581b70932 0xc62fb80090cda 0xf5417080d90545))) (q (q (w 0xac33686ff0062 0x2401085ff0102 0xa82010c07f0bee 0x3d4079806f08d6) (w 0x18440e1816501de 0x5840af8533038e 0xa72015c02f07c2 0x29c0ad824d0896)) (q (w 0x11b431c802502be 0xcc2fe8689039a 0x53401e82728063 0x14cc02280e1048a) (w 0x134153861901fa 0xe60f6825b040e 0x78a01dc03b0455 0x1314190861f04e6)))) (q (q (q (w 0x84c03c403d8d12 0xf430f803f0c32 0xf634484c5065a 0x11140a7819f0539) (w 0x1c5c04d801d08da 0x181c10580070276 0xe401e840d0dd2 0x17f4019866d03be)) (q (w 0x7604480090d12 0x162c17385170709 0x9e408e82950b02 0xb34327814f00e2) (w 0x3e4056802b014e 0xec0d78533049a 0xbc24381b70216 0x2418085f707c2))) (q (q (w 0x16541ad403d8042 0xcbc166864f011a 0xa4403380a7049e 0x10c110811b0146) (w 0x8ac0e386110082 0xf840178487067e 0x24c30840518602 0xf84017802b02be)) (q (w 0x8b417982268057 0x131413082ce80bb 0x99c226844f0522 0x53c003802700ba) (w 0x1440d785330056 0x84085828f007a 0x19b40ef80390bd6 0xbc00486890066))))) (q (q (q (q (w 0x46a003c5fd07c2 0x3407886e90132 0x17bc2a1808907aa 0x84004802f000e) (w 0x29a003c0330bfa 0x56a006c0f901e6 0x2bc0cf82e503f6 0x3408d81e9014e)) (q (w 0x80401440278c32 0x16c02b82770426 0x18e40e6812f02b2 0xe42fb8027004a) (w 0xa3c344866d03be 0x9e01080090602 0x66c34583f301a5 0x162c2c385170c42))) (q (q (w 0x1c437b8375023a 0x55c01840298602 0x14cc07c800d02aa 0xcc2fe80270063) (w 0x8a415040278bda 0xf607882e50382 0x184401a80950be5 0x56a01ac08d025e)) (q (w 0x10401a81cd05ba 0xd605780ab0236 0x1a2409a81c30511 0x73400f863680af) (w 0x1542a2805700ca 0xadc0228237014e 0x884109822f056a 0xb940e0829d0542)))) (q (q (q (w 0x842fb803d006a 0x1a2433681df0072 0x15a00fc28f0012 0x16c13b827900f6) (w 0xd600485f7025e 0x88407d8653003d 0x18e414e82a1004a 0xd403281cd08da)) (q (w 0x17dc1808029004e 0xe42f580210216 0x17f4019866d03be 0x1c2f680090d12) (w 0x9e01885fc803f 0x59404980ef00dd 0x3ea014c6110386 0x73423682a10ca6))) (q (q (w 0x19b4344802900ca 0xa401280d48053 0x740d78533004e 0x7c2f780890dfe) (w 0x1e2fe8033000e 0x1054311807302e5 0x4cc16981ad03f2 0xf240a283950262)) (q (w 0xc041fc83810dea 0x158c2d58423036e 0x15ec2b285a10c1a 0x42c27b81ef0ad2) (w 0xea4075401d8356 0x5fc13e82e703fa 0x1dc13f81b104be 0x6c244874b04f2))))))) (q (q (q (q (q (w 0x150430e8599003a 0x158c2b2856b0b1a 0x77c2f581b703de 0x42c14783010cda) (w 0x6ac27b85f707f2 0x7bc1e48002803b 0x73430c812f0026 0x187c31c811b03e2)) (q (w 0x3c408786c50982 0x1bfc1ea8233010e 0x17bc2a180890cda 0x84085802f003a) (w 0x2427b85f707f2 0x17b2001c0070356 0x13dc0d58003071a 0x2408585f7000e))) (q (q (w 0x6940f740038042 0x13d408586f70242 0x1d416340078bfe 0x69c0d48169016a) (w 0x6dc0ea8015041a 0x142009c49901a2 0x17f41f0802f0076 0x3dc37580a6802b)) (q (w 0x3c409382db03b6 0x6bc299802b001a 0xf842b68007002a 0x6e4063802f0bfa) (w 0x176428b80130bd6 0xffc03085cd0846 0x17fc2fb84f5060e 0x84004810b0006)))) (q (q (q (w 0x3a40c1823a802b 0x760638207009a 0x17f400e80150cd9 0x145c00985eb005e) (w 0x1842e684230bb2 0x17dc27a830707fe 0x2408580030bfe 0x1a405340158042)) (q (w 0x10402181db0236 0x8ac01d8611024e 0xf84017833f02c2 0x9fa00ec1b90bfa) (w 0x3c402e864f03e2 0xbc00e853308a2 0x45a00fc5fd07c2 0x95c0f78107034e))) (q (q (w 0x1d2c13c859b00ee 0x5400f801b0912 0x1c00985eb018e 0xbc10d810b051e) (w 0xc1c27a85fd07c2 0x15b42e6858d0846 0x174c02385d90a2e 0x8403085d70b32)) (q (w 0x17dc00185ff07fe 0xb140c540078012 0xb2400e800b051a 0x14c0638555005a) (w 0x46c1218533013e 0x8cc07886ff0192 0x150c044866d07aa 0x17f41f080070bde))))) (q (q (q (w 0xbc00180210012 0x17fc0258060800f 0xfe400180210216 0x6ac00484f70bee) (w 0x7941234007800e 0x4bc06382b103ce 0x96c10385eb065e 0x4c31782cb03da)) (q (w 0x42c16a81f70d16 0x1734211830709ea 0x174c2d185d90a2e 0xffc03085d70b32) (w 0xe5c10f839c8027 0x64166812f0b36 0x31c0dc8083039a 0x22433686ff0192))) (q (q (w 0x17b42fe80130bde 0xffc03085d30b46 0x96436c40138bfe 0x10e419485ed0bfe) (w 0x4c1fc84f70356 0x242fb8003000e 0x5c41f640038042 0x98c157400788ee)) (q (w 0xa004c1ed050e 0x9d41b740038002 0xde431b81cc8027 0xa140488597027a) (w 0xa00ac0030112 0x4f4001401987be 0x761ee80028037 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(1,228),(2,118761618210949),(3,77380476899359591415308414),(4,1058473466921992294),(6,105014031974536),(7,1139539913710534820),(8,16980516960),(9,5192891136857185085911085192708192),(10,1744998),(11,1044943427257794708),(12,1908937),(13,165),(14,1974505),(17,129757943210147),(27,2292179706860628747397295614697492),(35,3449173),(36,9334957829284195778656),(37,209465555419168),(39,3542139679013033197596),(47,122609975935072),(53,1139541563380900010),(54,11678261276),(62,125909249663177),(63,2072604),(64,1220636),(66,75564763609932093623320702),(69,129757741752453),(71,311992929976338370548405469207),(72,15638241382),(75,4169401056556357124125),(79,1085478022054920328),(80,1062977070777835666),(82,118209178140768),(84,13489668124),(91,8449568133852861366405),(95,1017916331868324003),(97,837756402512576541),(99,16845856894),(100,138551150198813),(101,12685107228),(103,75566940505900969257918627),(107,141304223744096),(109,121508719599644),(127,9445818464106740031689),(132,76473413496164559415656544),(137,10805829728),(143,9445818462457472614502),(147,11476983911),(160,125907571351654),(164,1153043563887599712),(165,11208515686),(166,11745419366),(167,95668720124007),(183,140754468700347),(187,105016045428898),(192,15369576624),(195,141303418437728),(196,1711438235534499932),(200,15369461908),(202,122610244370528),(204,15369576614),(206,132506520166503),(222,1711436585461620765),(224,16577650814),(228,8560320691077555650724),(236,16845996158),(238,129757741351014),(240,16980090908),(246,16576921702),(249,1076448830084137056),(257,4722929492200654258202),(258,16980418747),(259,132507191197798),(267,13423403111),(273,131403384602726),(279,122610245099646),(284,127558718193797),(286,1711436584387780667),(288,77380144857964065217855693),(298,131407411535998),(301,16175145062),(305,131407411134566),(306,126035128867280662823149588),(309,132505178546272),(310,114912455172192),(321,139103926198368),(322,15369789542),(325,1126035161941237907),(331,633900867054719691905198702695),(335,9076870068534930620518),(336,9445859000900962992254),(339,9445859000902036996222),(350,15638012006),(364,14564384864),(369,5192915902912263716085738505035872),(370,977398781112287329),(373,1062975419631042662),(378,8781695138458540515430),(382,1108016365586137190),(392,139103053766752),(394,8892384597999451160672),(397,118761618407569),(399,42540367076656659825509152104693678176),(408,10805313564),(414,125909249630341),(427,122610379333728),(438,9445732885817342558304),(439,9445732885816805687392),(440,8191345279406278180960),(444,1876115),(445,2072827),(449,111225344855152483302449200),(451,125908309819494),(455,9445872513899808006240),(460,140754468831419),(463,1031443076151812198),(476,110511657222240),(479,11678261344),(500,1135038513643356337),(670,132507057823962),(698,125909316518055),(699,316950433490434828759296966704),(701,3481969),(712,70126147164364328548991108),(740,139104127590618),(769,11946590354),(780,12819316881),(782,3416405),(789,68727664943136),(795,12013682820),(796,1466500),(811,14564270176),(814,103367511405016791560798230),(822,188),(841,316950433158370914134779363376),(842,316950433490434827659516706864),(843,309521886043754414385807376404),(853,9298154428528259072029),(857,125909316288644),(868,292182262422707962826025648148),(891,1327253),(900,954875284611965077),(907,1458309),(911,8449599694786998206597),(916,139104396026082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2488051,get4 s2488051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2488051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xa00fc40f0005 0xe940014021826e 0xa62038002804f 0xa015c1990005) (w 0x1ca4001402d8b92 0x3e00780028063 0xa019c5910005 0x81400140238046)) (q (w 0xe60508002806b 0xa01dc0ff0005 0xbac001403d8116 0x10e0e480028083) (w 0xa022c2850005 0xbf4001404d83ba 0x14e048800280a3 0xa02ac2390005))) (q (q (w 0xe1c0014057867a 0x1761bc800280b7 0xa030c11f0005 0x9040014063833a) (w 0x19e1cf800280cb 0xa034c0b70005 0x504001406f8302 0x1d60c8800280e7)) (q (w 0xa03bc07d0005 0x1c7c00140798a7a 0x1ae035800280f7 0xa03ec6b30005) (w 0x742fe40038aea 0x1460a68050803b 0x142026c01b0099 0xa7a028c1ed0446)))) (q (q (q (w 0x1b405383e90572 0x11401382490102 0x20e0dc80c880db 0xb9403687170086) (w 0x1cc033802500aa 0x16c02e814b0016 0x14c00d804d002a 0x10e00081ed00a2)) (q (w 0x1cc005405580fe 0x16c04b814b0bda 0x17f401681ab0516 0x17bc0228031009a) (w 0x7b4021837b002a 0xc7a021c0550002 0x7b40228207030e 0x61c03281d880ab))) (q (q (w 0x15602a8045040e 0x9ac01d80610629 0x81c12d818700aa 0x1561f4829e8077) (w 0x16e1bd801f071d 0xe640b783110059 0xdb40f982a680c3 0x7b41bd8311032a)) (q (w 0x1044026406581ae 0x8c402180010076 0x92402a4067846a 0x9c1dc8017042a) (w 0x6c0268051014a 0x114198808100a6 0x5e00081ed0086 0x24067805d0015))))) (q (q (q (q (w 0x11415e807305ea 0x98c0ec801503da 0x260008067046e 0x14c00d87170065) (w 0x20c005c015008a 0x2600b80090cda 0x26004804500ed 0x2600481b90015)) (q (w 0x24005c0c90cd9 0x5dc0354009802e 0x131c02082630042 0x124032802d046e) (w 0x35c02d837b0cae 0x5602180090002 0x88c13a83bf06dd 0x65415082a70c32))) (q (q (w 0xdec01d81ed0622 0x13200bc0d700b6 0x18400a8017005a 0x10c000800901ae) (w 0x125c047865c8013 0x1a5c364858f092a 0xfec1868265006e 0x2416882790422)) (q (w 0x2411a82e2802b 0xfec0d58692802f 0x18c31b86028043 0xde00485fd00ba) (w 0x9403d80db00d1 0x1d40e680c90c72 0xee044866d0036 0x18e401e84c300f5)))) (q (q (q (w 0x224336805d0c06 0xf62f7803b8076 0xf2020c4870011 0xf340044043861a) (w 0x12610b8008808b 0xf2026c2990079 0xa6c01e4051852a 0x15601d820880a7)) (q (w 0xf2030c41b0011 0x25c01e40658602 0x1a6093800880cf 0x22035c14f0011) (w 0x8f401e406380c6 0x2614b800880db 0xca039c03b0d55 0xec38440338076))) (q (q (w 0x5600a803c8077 0xc201ec0430311 0xc602e806300fa 0x76411b822f0011) (w 0x19b2004c0010382 0x20401b407b8196 0x1142bd838280ff 0xfec03685ed0baa)) (q (w 0x11dc31c85ff00ae 0x174336860303c2 0x17ac03f81ab0102 0x304042405780f6) (w 0xac017809f00d2 0x1f4011803300f2 0x6c00e80630dee 0x6e42fe803700ba)))))) (q (q (q (q (w 0x2a00ec001018e 0x17f402b801d0062 0x17fc02581bc8047 0x13dc02b810b006a) (w 0x14a017c0230356 0x180c0f882cd00e2 0x6ec01380590636 0x1ac00181b30012)) (q (w 0x64c014801f097e 0x1bc30e80c90072 0x6c33680190056 0x7bc2f6856500ba) (w 0x194085802f00ce 0x6ac27b843900ae 0x7400540038046 0xc03f85fd0022))) (q (q (w 0x184072804e8013 0x18ac2bb82030d2a 0x126402284f307f6 0x17ac2f681b50bfe) (w 0x1d4054860303c2 0x240d5805d0cda 0xdc2005c0030102 0x9b411a805f00e6)) (q (w 0xe40d984110636 0x64037865700ee 0xd400580090872 0x1d437b80bf077e) (w 0x1740dc871700fa 0x4600080030036 0x9dc028821d0099 0xb6402f81c10582)))) (q (q (q (w 0x11400a80210be6 0x11c00880490bda 0x13cc021803d0ba6 0xd403a85ff00e2) (w 0x400580090082 0x6540a440118006 0xe40c981b3005a 0x17400c802b00de)) (q (w 0x56000800301ae 0x2c00880c90212 0x400484390cda 0x340f440198006) (w 0x1c1ab82a104aa 0x180c012800508da 0xa0c007803b00aa 0xdec00d805d098a))) (q (q (w 0x32400a80d700b6 0x10e4336800b0022 0xc00080190012 0xfc0898012800b) (w 0x65423582ef0186 0x1401684c3002e 0xdec06b805b002a 0x17433680110192)) (q (w 0xc00580090872 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h28 h30 h31 h32 h33 h58 h60 h91 h122 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u76 := (R (R (R Z3957 u12 12) u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u90 := (R (R (R Z4031 u26 26) u60 60) u124 124)
  have good : Claims4 f s2488051 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1753,(R u22 Z2772 22),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u90 (R u76 Z478 76) 90),(R u121 Z2093 121),(R u57 Z3011 57),(R u90 (R u76 Z478 76) 90)⟩,⟨Z758,Z2342,(R (R Z3312 u96 96) u124 124),Z758⟩,⟨(R (R u22 Z1098 22) u30 30),(R u57 Z2490 57),Z3707,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨Z141,Z1839,Z2824,Z141⟩,⟨(R u76 Z581 76),(R Z2164 u122 122),(R u121 Z3132 121),(R u76 Z581 76)⟩,⟨(R u65 Z840 65),Z2372,Z3393,(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),(R Z2588 u122 122),Z3776,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1932 101),Z2882,(R u71 Z321 71)⟩,⟨Z641,Z2217,Z3200,Z641⟩,⟨(R u90 Z910 90),Z2409,Z3528,(R u90 Z910 90)⟩,⟨(R u121 Z1280 121),Z2644,Z3837,(R u121 Z1280 121)⟩⟩,⟨⟨Z387,(R Z2033 u39 39),(R u57 Z2926 57),Z387⟩,⟨Z701,(R u76 Z2264 76),Z3262,Z701⟩,⟨(R (R u84 Z1021 84) u92 92),Z2461,Z3613,(R (R u84 Z1021 84) u92 92)⟩,⟨(R u90 Z1545 90),(R u84 Z2692 84),Z3883,(R u90 Z1545 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1760 u97 97),Z2790,(R u65 Z31 65)⟩,⟨(R u90 (R u76 Z482 76) 90),(R u121 Z2106 121),(R u57 (R u27 Z3015 27) 57),(R u90 (R u76 Z482 76) 90)⟩,⟨Z773,Z2346,Z3320,Z773⟩,⟨(R u7 Z1139 7),(R u121 Z2519 121),Z3713,(R u7 Z1139 7)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1868,Z2837,(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u76 Z595 76) u92 92),Z2170,(R u121 Z3142 121),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z851 65),Z2377,Z3427,(R u65 Z851 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z2593 u122 122),Z3783,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1937 101),Z2889,(R u7 Z339 7)⟩,⟨Z652,Z2221,(R Z3207 u122 122),Z652⟩,⟨(R u84 Z944 84),Z2418,Z3572,(R u84 Z944 84)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z2648,Z3866,(R (R (R u90 Z1336 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z2051,(R u121 Z2936 121),(R u65 Z424 65)⟩,⟨(R u7 Z716 7),(R u101 Z2304 101),Z3267,(R u7 Z716 7)⟩,⟨(R u22 Z1028 22),Z2466,Z3617,(R u22 Z1028 22)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u101 Z2729 101),(R (R Z3977 u60 60) u124 124),(R (R Z1600 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1773,(R Z2803 u86 86),(R u1 Z37 1)⟩,⟨(R (R Z515 u3 3) u12 12),Z2126,Z3105,(R (R Z515 u3 3) u12 12)⟩,⟨(R u76 Z785 76),Z2358,Z3333,(R u76 Z785 76)⟩,⟨(R u71 Z1158 71),(R Z2537 u97 97),Z3722,(R u71 Z1158 71)⟩⟩,⟨⟨Z247,(R u101 Z1891 101),Z2847,Z247⟩,⟨Z599,Z2195,Z3158,Z599⟩,⟨(R u22 Z871 22),Z2383,Z3451,(R u22 Z871 22)⟩,⟨(R u84 Z1227 84),Z2630,Z3820,(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 Z344 7),Z2022,Z2905,(R u7 Z344 7)⟩,⟨(R Z673 u30 30),Z2225,(R Z3233 u31 31),(R Z673 u30 30)⟩,⟨(R u84 Z997 84),(R Z2430 u103 103),Z3578,(R u84 Z997 84)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2674,Z3875,(R u28 (R u27 Z1349 27) 28)⟩⟩,⟨⟨Z440,Z2057,(R u121 Z2940 121),Z440⟩,⟨(R u71 Z736 71),Z2329,Z3278,(R u71 Z736 71)⟩,⟨(R (R Z1070 u69 69) u86 86),Z2477,Z3653,(R (R Z1070 u69 69) u86 86)⟩,⟨Z1712,(R u22 Z2757 22),Z4142,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2811,(R u65 Z66 65)⟩,⟨(R (R Z545 u67 67) u91 91),(R Z2142 u58 58),(R u57 Z3112 57),(R (R Z545 u67 67) u91 91)⟩,⟨(R u76 Z802 76),Z2367,Z3382,(R u76 Z802 76)⟩,⟨(R u71 Z1167 71),Z2564,Z3762,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u37 Z1907 37),Z2859,(R (R Z298 u69 69) u86 86)⟩,⟨Z618,Z2205,(R (R Z3183 u30 30) u58 58),Z618⟩,⟨(R u90 Z899 90),Z2392,Z3456,(R u90 Z899 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2640,Z3829,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z2028,Z2910,(R u71 Z368 71)⟩,⟨Z694,(R u76 Z2256 76),Z3258,Z694⟩,⟨(R u84 Z1012 84),Z2442,Z3593,(R u84 Z1012 84)⟩,⟨Z1475,(R u84 Z2683 84),Z3879,Z1475⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R u57 Z2067 57),(R u121 Z2944 121),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u71 Z748 71),Z2335,Z3292,(R u71 Z748 71)⟩,⟨(R u22 Z1077 22),Z2485,Z3674,(R u22 Z1077 22)⟩,⟨Z1729,(R u22 Z2766 22),Z4156,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1754,Z2780,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u76 Z479 76),(R u121 Z2096 121),(R u57 (R u27 Z3012 27) 57),(R u76 Z479 76)⟩,⟨(R u32 Z761 32),Z2343,(R (R Z3313 u96 96) u124 124),(R u32 Z761 32)⟩,⟨(R (R u22 Z1100 22) u30 30),(R u57 Z2493 57),Z3708,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨Z154,Z1842,(R Z2829 u39 39),Z154⟩,⟨(R u76 Z587 76),(R Z2166 u122 122),(R u121 Z3136 121),(R u76 Z587 76)⟩,⟨(R u65 Z843 65),Z2373,Z3397,(R u65 Z843 65)⟩,⟨Z1177,(R Z2589 u122 122),Z3778,Z1177⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1933 101),Z2885,(R u71 Z330 71)⟩,⟨(R Z646 u69 69),Z2218,Z3204,(R Z646 u69 69)⟩,⟨Z917,Z2411,Z3530,Z917⟩,⟨(R u90 Z1319 90),Z2645,Z3840,(R u90 Z1319 90)⟩⟩,⟨⟨(R u1 Z392 1),(R Z2034 u39 39),(R u57 Z2927 57),(R u1 Z392 1)⟩,⟨Z705,(R u76 Z2267 76),Z3263,Z705⟩,⟨(R (R u84 Z1022 84) u92 92),Z2462,Z3614,(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z2694 u124 124),Z3884,(R (R Z1550 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1761 u97 97),Z2791,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u90 Z486 90),(R u121 Z2109 121),(R u121 Z3036 121),(R u90 Z486 90)⟩,⟨(R u32 Z774 32),Z2347,Z3321,(R u32 Z774 32)⟩,⟨(R u7 Z1141 7),(R u121 Z2523 121),Z3715,(R u7 Z1141 7)⟩⟩,⟨⟨(R u76 Z185 76),Z1869,Z2839,(R u76 Z185 76)⟩,⟨(R (R u76 Z596 76) u92 92),Z2191,(R u121 Z3143 121),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z853 65),Z2379,Z3443,(R u65 Z853 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2594,Z3784,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1939 101),Z2892,(R u7 Z340 7)⟩,⟨Z659,Z2222,(R Z3209 u122 122),Z659⟩,⟨(R u84 Z947 84),Z2420,Z3574,(R u84 Z947 84)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2650,Z3868,(R (R (R u90 Z1337 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z2054,(R u121 Z2937 121),(R u65 Z427 65)⟩,⟨(R u7 Z720 7),(R u101 Z2310 101),(R u32 Z3268 32),(R u7 Z720 7)⟩,⟨(R u22 Z1032 22),Z2470,Z3618,(R u22 Z1032 22)⟩,⟨(R (R Z1601 u91 91) u96 96),(R u101 Z2742 101),(R (R Z4062 u60 60) u124 124),(R (R Z1601 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1799,Z2806,(R u1 Z38 1)⟩,⟨(R u76 Z520 76),(R Z2138 u58 58),(R u57 Z3106 57),(R u76 Z520 76)⟩,⟨(R u76 Z791 76),Z2361,Z3335,(R u76 Z791 76)⟩,⟨(R u71 Z1161 71),Z2541,Z3752,(R u71 Z1161 71)⟩⟩,⟨⟨(R u22 Z261 22),(R u101 Z1892 101),Z2850,(R u22 Z261 22)⟩,⟨Z602,Z2196,(R Z3179 u58 58),Z602⟩,⟨(R u22 Z883 22),Z2385,Z3452,(R u22 Z883 22)⟩,⟨(R (R Z1232 u86 86) u96 96),Z2633,Z3823,(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨Z360,Z2023,Z2906,Z360⟩,⟨(R Z675 u30 30),Z2228,(R Z3234 u31 31),(R Z675 u30 30)⟩,⟨(R u84 Z999 84),(R Z2432 u103 103),Z3579,(R u84 Z999 84)⟩,⟨(R (R u27 Z1367 27) u31 31),Z2676,Z3876,(R (R u27 Z1367 27) u31 31)⟩⟩,⟨⟨Z447,(R Z2059 u103 103),(R u121 Z2941 121),Z447⟩,⟨(R u71 Z739 71),Z2330,(R u32 Z3279 32),(R u71 Z739 71)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2482,Z3663,(R (R Z1072 u69 69) u86 86)⟩,⟨Z1723,(R u22 Z2760 22),(R (R Z4144 u60 60) u124 124),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1818,Z2813,(R u65 Z70 65)⟩,⟨(R u76 Z573 76),(R Z2143 u58 58),(R u57 Z3118 57),(R u76 Z573 76)⟩,⟨(R Z808 u96 96),Z2368,Z3384,(R Z808 u96 96)⟩,⟨(R u71 Z1169 71),(R Z2565 u58 58),Z3763,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z304 7),(R u37 Z1910 37),Z2862,(R u7 Z304 7)⟩,⟨(R Z621 u5 5),Z2211,(R (R Z3184 u30 30) u58 58),(R Z621 u5 5)⟩,⟨(R u90 (R u84 Z904 84) 90),Z2394,Z3458,(R u90 (R u84 Z904 84) 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2641,Z3830,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z2029,Z2911,(R u71 Z369 71)⟩,⟨Z698,(R u76 Z2258 76),Z3259,Z698⟩,⟨(R (R u84 Z1017 84) u92 92),Z2457,Z3594,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1499,Z2685,Z3880,Z1499⟩⟩,⟨⟨(R u76 Z470 76),(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122),(R u76 Z470 76)⟩,⟨(R u71 Z749 71),Z2336,Z3293,(R u71 Z749 71)⟩,⟨(R u22 Z1082 22),Z2486,Z3675,(R u22 Z1082 22)⟩,⟨Z1730,(R u22 Z2768 22),(R (R Z4159 u60 60) u124 124),Z1730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1755,Z2781,(R u65 Z21 65)⟩,⟨(R u90 (R u76 Z480 76) 90),(R u121 Z2100 121),(R u57 Z3013 57),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u32 Z768 32),Z2344,(R (R Z3315 u96 96) u124 124),(R u32 Z768 32)⟩,⟨(R (R u22 Z1102 22) u30 30),(R u57 Z2497 57),Z3710,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1866,Z2833,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u76 Z590 76),(R Z2167 u122 122),(R u121 Z3137 121),(R u76 Z590 76)⟩,⟨(R u65 Z847 65),Z2374,Z3424,(R u65 Z847 65)⟩,⟨Z1182,(R Z2591 u122 122),Z3780,Z1182⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1934 101),Z2886,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z649 u69 69),Z2219,(R Z3205 u122 122),(R Z649 u69 69)⟩,⟨(R u27 Z935 27),Z2414,Z3531,(R u27 Z935 27)⟩,⟨(R u90 Z1320 90),Z2646,Z3854,(R u90 Z1320 90)⟩⟩,⟨⟨(R u1 Z398 1),(R Z2035 u39 39),(R (R u57 Z2929 57) u58 58),(R u1 Z398 1)⟩,⟨(R u7 Z707 7),(R Z2270 u124 124),Z3264,(R u7 Z707 7)⟩,⟨Z1023,Z2463,Z3615,Z1023⟩,⟨Z1594,Z2700,Z3885,Z1594⟩⟩⟩,⟨⟨⟨Z35,(R Z1763 u97 97),Z2793,Z35⟩,⟨Z493,(R Z2112 u97 97),(R u121 Z3037 121),Z493⟩,⟨(R u32 Z778 32),Z2348,Z3322,(R u32 Z778 32)⟩,⟨(R u7 Z1145 7),(R u121 Z2525 121),Z3716,(R u7 Z1145 7)⟩⟩,⟨⟨(R u84 Z186 84),Z1870,Z2841,(R u84 Z186 84)⟩,⟨(R (R u76 Z597 76) u92 92),Z2193,(R u121 Z3144 121),(R (R u76 Z597 76) u92 92)⟩,⟨Z859,Z2380,Z3445,Z859⟩,⟨(R u32 Z1202 32),Z2616,Z3786,(R u32 Z1202 32)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1940 101),Z2895,(R u7 Z341 7)⟩,⟨Z665,Z2223,(R Z3210 u122 122),Z665⟩,⟨(R u84 Z950 84),Z2424,Z3575,(R u84 Z950 84)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z2653,Z3873,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z2055,(R u121 Z2938 121),(R u65 Z428 65)⟩,⟨(R u7 Z723 7),(R u101 Z2313 101),(R u32 Z3273 32),(R u7 Z723 7)⟩,⟨Z1060,Z2472,Z3619,Z1060⟩,⟨(R (R Z1602 u91 91) u96 96),Z2748,(R (R Z4111 u60 60) u124 124),(R (R Z1602 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2807,(R u1 Z39 1)⟩,⟨(R u76 Z523 76),(R Z2140 u58 58),(R u57 Z3110 57),(R u76 Z523 76)⟩,⟨(R u76 Z795 76),Z2362,Z3337,(R u76 Z795 76)⟩,⟨(R u71 Z1163 71),(R Z2562 u58 58),Z3758,(R u71 Z1163 71)⟩⟩,⟨⟨(R u22 Z264 22),(R u101 Z1901 101),(R Z2855 u103 103),(R u22 Z264 22)⟩,⟨Z605,Z2197,(R (R Z3180 u30 30) u58 58),Z605⟩,⟨(R u90 (R u84 Z892 84) 90),Z2388,Z3454,(R u90 (R u84 Z892 84) 90)⟩,⟨Z1235,Z2636,Z3826,Z1235⟩⟩,⟨⟨(R u71 Z362 71),Z2025,Z2907,(R u71 Z362 71)⟩,⟨(R Z676 u30 30),Z2234,(R Z3237 u31 31),(R Z676 u30 30)⟩,⟨(R u84 Z1002 84),Z2435,Z3589,(R u84 Z1002 84)⟩,⟨(R (R Z1469 u30 30) u31 31),(R u84 Z2677 84),Z3877,(R (R Z1469 u30 30) u31 31)⟩⟩,⟨⟨Z458,(R Z2060 u103 103),(R u121 Z2942 121),Z458⟩,⟨(R u71 Z740 71),Z2332,(R u32 Z3280 32),(R u71 Z740 71)⟩,⟨(R (R Z1073 u69 69) u86 86),Z2483,Z3665,(R (R Z1073 u69 69) u86 86)⟩,⟨Z1724,(R u22 Z2762 22),(R (R Z4150 u60 60) u124 124),Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1829,Z2815,(R u65 Z71 65)⟩,⟨(R u76 Z574 76),Z2154,(R u57 Z3123 57),(R u76 Z574 76)⟩,⟨Z811,Z2369,Z3385,Z811⟩,⟨(R u71 Z1171 71),(R Z2566 u58 58),Z3764,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u37 Z1913 37),Z2865,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z631,Z2214,Z3193,Z631⟩,⟨(R u90 (R u84 Z905 84) 90),Z2401,Z3469,(R u90 (R u84 Z905 84) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2642,Z3833,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z2030,(R u57 Z2923 57),(R u71 Z370 71)⟩,⟨Z699,Z2260,Z3260,Z699⟩,⟨(R (R u84 Z1018 84) u92 92),Z2458,Z3595,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u90 Z1532 90),(R u84 Z2686 84),Z3881,(R u90 Z1532 90)⟩⟩,⟨⟨(R u90 Z472 90),(R u57 Z2074 57),Z2999,(R u90 Z472 90)⟩,⟨(R u71 Z751 71),Z2340,Z3298,(R u71 Z751 71)⟩,⟨(R u22 Z1083 22),Z2487,Z3677,(R u22 Z1083 22)⟩,⟨Z1732,(R u22 Z2769 22),(R (R Z4162 u60 60) u124 124),Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1758,Z2784,(R u65 Z22 65)⟩,⟨(R u76 Z481 76),(R u121 Z2102 121),(R u57 (R u27 Z3014 27) 57),(R u76 Z481 76)⟩,⟨(R u32 Z772 32),Z2345,Z3319,(R u32 Z772 32)⟩,⟨Z1129,(R u121 Z2516 121),Z3712,Z1129⟩⟩,⟨⟨(R u84 Z183 84),Z1867,Z2834,(R u84 Z183 84)⟩,⟨(R (R u76 Z593 76) u92 92),(R Z2168 u122 122),(R u121 Z3138 121),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z849 65),Z2375,Z3425,(R u65 Z849 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z2592 u122 122),Z3782,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨Z334,(R u101 Z1936 101),Z2888,Z334⟩,⟨(R Z650 u69 69),Z2220,(R Z3206 u122 122),(R Z650 u69 69)⟩,⟨(R (R Z940 u3 3) u20 20),Z2415,Z3534,(R (R Z940 u3 3) u20 20)⟩,⟨(R u90 Z1331 90),Z2647,Z3861,(R u90 Z1331 90)⟩⟩,⟨⟨(R u65 Z415 65),Z2049,(R u121 Z2935 121),(R u65 Z415 65)⟩,⟨(R u7 Z710 7),(R u37 Z2290 37),Z3266,(R u7 Z710 7)⟩,⟨(R u22 Z1025 22),Z2465,Z3616,(R u22 Z1025 22)⟩,⟨Z1595,(R u37 Z2710 37),Z3886,Z1595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1765,Z2796,(R u1 Z36 1)⟩,⟨(R u27 Z512 27),Z2117,(R u121 Z3039 121),(R u27 Z512 27)⟩,⟨(R Z780 u12 12),Z2356,Z3331,(R Z780 u12 12)⟩,⟨(R u7 Z1148 7),(R u121 Z2529 121),Z3718,(R u7 Z1148 7)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2843,(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u76 Z598 76) u92 92),Z2194,(R u121 Z3150 121),(R (R u76 Z598 76) u92 92)⟩,⟨Z864,Z2382,Z3449,Z864⟩,⟨(R u84 Z1215 84),Z2618,Z3789,(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z343 7),Z2011,Z2901,(R u7 Z343 7)⟩,⟨Z667,Z2224,Z3211,Z667⟩,⟨(R (R Z969 u67 67) u91 91),Z2427,Z3577,(R (R Z969 u67 67) u91 91)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z2659,Z3874,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩,⟨⟨Z436,Z2056,(R u121 Z2939 121),Z436⟩,⟨(R u71 Z733 71),Z2325,(R u32 Z3274 32),(R u71 Z733 71)⟩,⟨Z1062,Z2476,Z3620,Z1062⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z2753,(R (R Z4137 u60 60) u124 124),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2808,(R u65 Z65 65)⟩,⟨(R u76 Z526 76),(R Z2141 u58 58),(R u57 Z3111 57),(R u76 Z526 76)⟩,⟨(R u76 Z797 76),Z2366,Z3339,(R u76 Z797 76)⟩,⟨(R u71 Z1165 71),(R Z2563 u58 58),Z3759,(R u71 Z1165 71)⟩⟩,⟨⟨(R u22 Z267 22),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2858 u103 103),(R u22 Z267 22)⟩,⟨Z609,Z2203,(R (R Z3181 u30 30) u58 58),Z609⟩,⟨(R u84 Z894 84),Z2389,Z3455,(R u84 Z894 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2638,Z3827,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u71 Z367 71),Z2026,Z2909,(R u71 Z367 71)⟩,⟨(R Z678 u30 30),(R u76 Z2253 76),Z3255,(R Z678 u30 30)⟩,⟨(R u84 Z1008 84),Z2440,Z3591,(R u84 Z1008 84)⟩,⟨(R (R Z1470 u30 30) u31 31),(R u84 Z2680 84),Z3878,(R (R Z1470 u30 30) u31 31)⟩⟩,⟨⟨(R u76 Z467 76),Z2064,(R u121 Z2943 121),(R u76 Z467 76)⟩,⟨(R u71 Z742 71),Z2333,(R u32 Z3284 32),(R u71 Z742 71)⟩,⟨(R (R Z1074 u69 69) u86 86),Z2484,Z3670,(R (R Z1074 u69 69) u86 86)⟩,⟨Z1726,Z2764,(R (R Z4155 u60 60) u124 124),Z1726⟩⟩⟩,⟨⟨⟨Z87,Z1830,Z2817,Z87⟩,⟨(R u76 Z577 76),Z2161,(R u57 Z3124 57),(R u76 Z577 76)⟩,⟨(R u1 Z823 1),Z2371,Z3386,(R u1 Z823 1)⟩,⟨(R u71 Z1172 71),(R Z2567 u58 58),Z3775,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1931,Z2881,(R u71 Z320 71)⟩,⟨Z638,Z2216,Z3199,Z638⟩,⟨(R u84 Z906 84),(R Z2406 u39 39),Z3501,(R u84 Z906 84)⟩,⟨(R u121 Z1279 121),Z2643,Z3835,(R u121 Z1279 121)⟩⟩,⟨⟨Z386,Z2031,(R u57 Z2924 57),Z386⟩,⟨Z700,(R u76 Z2262 76),Z3261,Z700⟩,⟨(R (R u84 Z1020 84) u92 92),Z2460,Z3596,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u90 Z1533 90),(R u84 Z2689 84),Z3882,(R u90 Z1533 90)⟩⟩,⟨⟨(R u90 Z476 90),(R u57 Z2076 57),(R u57 Z3010 57),(R u90 Z476 90)⟩,⟨Z754,Z2341,Z3304,Z754⟩,⟨(R u22 Z1092 22),Z2488,Z3689,(R u22 Z1092 22)⟩,⟨Z1750,(R u22 Z2771 22),(R (R Z4165 u60 60) u124 124),Z1750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
