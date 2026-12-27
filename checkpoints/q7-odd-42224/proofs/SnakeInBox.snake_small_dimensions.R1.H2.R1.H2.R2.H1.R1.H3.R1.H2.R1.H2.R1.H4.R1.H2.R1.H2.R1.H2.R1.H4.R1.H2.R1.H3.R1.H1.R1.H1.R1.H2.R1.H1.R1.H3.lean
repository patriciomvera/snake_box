import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 6510272597) (lf 111830139851395718072385586)) (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 104466155389082) (lf 9371954918371161129118) (lf 140754468831452)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 62129454243913) (lf 3195149)) (node (node (lf 6715398561535624495238) (lf 16107724912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906480325) (lf 132507057823949) (lf 3244351))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (lf 97318524526761) (lf 16846135515) (lf 7986667575)) (node (node (lf 1745043) (lf 12215091254) (lf 1745043) (lf 1745043)) (lf 69823350956087) (lf 1153045214564843680) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 16644489270) (lf 35736342749209) (lf 35736342749209)) (lf 7822338331541218279556) (lf 136904835915945) (lf 3277079)) (node (node (lf 32438613270563) (lf 138551887888456) (lf 32438613270563) (lf 32438613270563)) (lf 62128917192781) (lf 69826572574823) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 3959840803) (lf 123709890977949) (lf 8523849851)) (node (node (lf 118209782210711) (lf 17046929534) (lf 118209782210711) (lf 118209782210711)) (lf 105015911309487) (lf 1876069) (lf 141304358772929)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 114912455614661) (lf 7449960547) (lf 3162407)) (node (node (lf 59926672416811) (lf 16912449615) (lf 59926672416811) (lf 59926672416811)) (lf 8855378520966094717072) (lf 9372026984762365821102) (lf 3211615))) (node (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 2039991) (lf 9298154428528259072156) (lf 2072701)) (node (node (lf 102815008792731) (lf 16644374568) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047604256) (lf 108203214782563847118798886) (lf 3227907)) (node (node (lf 10773348923200854310916) (lf 13422362691) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1794243) (lf 68727060930661) (lf 3391789)) (node (node (lf 3288719403) (lf 16644751446) (lf 3288719403) (lf 3288719403)) (lf 51132995625029) (lf 9445818464107209818288) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 139654083887216) (lf 62126769446959) (lf 62126769446959)) (lf 6510272537) (lf 2056419)) (node (node (lf 14027071633) (lf 13892780056) (lf 14027071633) (lf 14027071633)) (lf 35738222026797) (lf 53332689952801) (lf 14093884496544902529118)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 62129454227497) (lf 3244303)) (node (node (lf 26940786663433) (lf 16913031292) (lf 26940786663433) (lf 26940786663433)) (lf 15906480269) (lf 132507057627309) (lf 3375425))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 97318390276241) (lf 14698569883) (lf 16712130743)) (node (node (lf 1745053) (lf 1597596) (lf 1745053) (lf 1745053)) (lf 34638576148511) (lf 7181475939) (lf 9445881521099197104318)) (node (node (lf 53330676293657) (lf 12482797626) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 136904835899561) (lf 3473689)) (node (node (lf 10994736881380318601250) (lf 14362001487) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 62128917192721) (lf 69826438291503) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 13422878792) (lf 110511187435657) (lf 110511187435657)) (lf 34638307581975) (lf 123709890928845) (lf 8523833451)) (node (node (lf 18143619768329) (lf 105564391079976) (lf 18143619768329) (lf 18143619768329)) (lf 140200551866527) (lf 107598382910851810972958756) (lf 141304224686305)) (node (node (lf 87650737709102135901454371) (lf 109964048269376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1044945627757707400) (lf 15906726115) (lf 3309863)) (node (node (lf 90673421238059478307651596) (lf 117661971955796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107603027) (lf 13577312605488510992464) (lf 3514795))) (node (node (node (lf 1433759) (lf 2031623) (lf 1433759) (lf 1433759)) (lf 2040001) (lf 69825498701855) (lf 14020088513050675216444)) (node (node (lf 981871590655615122) (lf 102266124582956) (lf 981871590655615122) (lf 981871590655615122)) (lf 17248559295) (lf 131407277777123) (lf 3326211)) (node (node (lf 30239724216359) (lf 1695939) (lf 30239724216359) (lf 30239724216359)) (lf 1679437) (lf 68727060930605) (lf 3359031)) (node (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (lf 14832804037) (lf 1007733) (lf 3260783)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 35737416605713) (lf 5704851481) (lf 8389566565)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 1423205656064114732) (lf 123710025212113) (lf 14093884494345342271550)) (node (node (lf 14966595743) (lf 109963377180726) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 13282160193960214593576) (lf 3457297)) (node (node (lf 10920688686960707141640) (lf 13893173320) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 778319) (lf 139104127393965) (lf 3506497))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 132503030833297) (lf 68725987057755) (lf 16577781975)) (node (node (lf 17044108140563) (lf 14228357204) (lf 17044108140563) (lf 17044108140563)) (lf 69823216672815) (lf 7181459491) (lf 141304359002353)) (node (node (lf 123705863954585) (lf 13893058618) (lf 123705863954585) (lf 123705863954585)) (lf 7896134315035445444742) (lf 136904835670185) (lf 3277083)) (node (node (lf 129204227498147) (lf 15301640271) (lf 129204227498147) (lf 129204227498147)) (lf 123709085556937) (lf 110621361574202983892762670) (lf 3211601))) (node (node (node (lf 42334217674757) (lf 14227767303) (lf 42334217674757) (lf 42334217674757)) (lf 11437512784544503578646) (lf 123709890863261) (lf 16980599019)) (node (node (lf 1261025489527685128) (lf 11274936360) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9371810785588483047582) (lf 130307766132963) (lf 141303956250817)) (node (node (lf 124256223805603) (lf 117660629778496) (lf 124256223805603) (lf 124256223805603)) (lf 876635) (lf 16040943787) (lf 3424553)) (node (node (lf 130303739125901) (lf 131955623329876) (lf 130303739125901) (lf 130303739125901)) (lf 14698586323) (lf 13577312605488242360368) (lf 3457381))) (node (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 16711688361) (lf 105785658228184424395685918) (lf 141304224768237)) (node (node (lf 14832345243) (lf 109962706092076) (lf 14832345243) (lf 14832345243)) (lf 565315) (lf 8781695141208057757862) (lf 3482023)) (node (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (lf 5167947789) (lf 68726792233005) (lf 3506487)) (node (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 122609976631495) (lf 974947) (lf 3375473)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 62126769446953) (lf 6376087579) (lf 8523800679)) (node (node (lf 1728659) (lf 138548666662936) (lf 1728659) (lf 1728659)) (lf 35738356244511) (lf 1153045214564942032) (lf 141304358887615)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 117111478853765) (lf 128108608659625) (lf 3424531)) (node (node (lf 10920940892388331913224) (lf 125357748158536) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1827023) (lf 1957999) (lf 3211591))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (lf 8855301943827497287824) (lf 68725718556749) (lf 16712130793)) (node (node (lf 84023517438318590189256710) (lf 15436316774) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115691405471) (lf 15772475619) (lf 141304358969569)) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (lf 44535120453641) (lf 1925227) (lf 3326241)) (node (node (lf 129205167022243) (lf 16107044943) (lf 129205167022243) (lf 129205167022243)) (lf 132506252353737) (lf 132507192058031) (lf 3424597))) (node (node (node (lf 112711552966797) (lf 15033171975) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974220062870) (lf 139103053717661) (lf 17114816731)) (node (node (lf 32437673615379) (lf 123156577386536) (lf 32437673615379) (lf 32437673615379)) (lf 11806208975238779502624) (lf 129757741859012) (lf 9482770504547611443392)) (node (node (lf 55528357437477) (lf 131954281152576) (lf 55528357437477) (lf 55528357437477)) (lf 1794253) (lf 62129722712165) (lf 3195179)) (node (node (lf 1062946280693907596) (lf 123159664394326) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8043744303020015894674) (lf 132507192107217) (lf 3424615))) (node (node (node (lf 82209907429036952849055752) (lf 94568200896536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 1153060609606910172)) (node (node (lf 990879889489084556) (lf 117659287601196) (lf 990879889489084556) (lf 990879889489084556)) (lf 1614019) (lf 1908841) (lf 3178761)) (node (node (lf 127004935774371) (lf 15302418532) (lf 127004935774371) (lf 127004935774371)) (lf 14832771277) (lf 139104127639781) (lf 3440955)) (node (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 1108007568553951382) (lf 1007699) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (lf 5839167561) (lf 2056439)) (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 137451705688234) (lf 1843297) (lf 2089087)) (node (node (lf 2080595991) (lf 16644407340) (lf 2080595991) (lf 2080595991)) (lf 55530505183301) (lf 62129454243881) (lf 3326221)) (node (node (lf 8486285992611741450374) (lf 2031683) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758931085) (lf 132507057823917) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 106114751783085) (lf 14832853147) (lf 17114800375)) (node (node (lf 1286297) (lf 12483526714) (lf 1286297) (lf 1286297)) (lf 69823350956079) (lf 1153045214430625952) (lf 9445881521099734106334)) (node (node (lf 53330676293663) (lf 138550679928886) (lf 53330676293663) (lf 53330676293663)) (lf 8412634141899923931268) (lf 136905372803301) (lf 3375385)) (node (node (lf 58827831877675) (lf 139651399532616) (lf 58827831877675) (lf 58827831877675)) (lf 62127843418129) (lf 62129856897071) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 1105987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840787) (lf 139103053766869) (lf 8389615723)) (node (node (lf 6715326495144419672198) (lf 94569274638376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911309471) (lf 55531981545509) (lf 141304224751857)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 128107132035271) (lf 7449960491) (lf 3211559)) (node (node (lf 59926403964965) (lf 16913129596) (lf 59926403964965) (lf 59926403964965)) (lf 8855446076609906966672) (lf 9372026984762097385646) (lf 3277151))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 16711606441) (lf 1826911) (lf 68727731888189)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 1441187618913386528) (lf 108203214755541699262988326) (lf 3252619)) (node (node (lf 1368103) (lf 13423370312) (lf 1368103) (lf 1368103)) (lf 1925315) (lf 62129722662989) (lf 3457325)) (node (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 6241820741) (lf 9445818464106941382832) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 16913465468) (lf 35737416605737) (lf 35737416605737)) (lf 5839069209) (lf 2056403)) (node (node (lf 14027202705) (lf 116558433779736) (lf 14027202705) (lf 14027202705)) (lf 68723839311931) (lf 6510321745) (lf 14093884496544902529086)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 46734412128261) (lf 57731139051561) (lf 3260687)) (node (node (lf 26940786647049) (lf 17046683715) (lf 26940786647049) (lf 26940786647049)) (lf 8707854109071898083468) (lf 139104127590605) (lf 3408193))) (node (node (node (lf 188423) (lf 1277959) (lf 188423) (lf 188423)) (lf 132503030833321) (lf 16846119067) (lf 17114783975)) (node (node (lf 1745029) (lf 13423050824) (lf 1745029) (lf 1745029)) (lf 69823216705591) (lf 6778806307) (lf 9445881518900173848766)) (node (node (lf 53330676293649) (lf 13087752250) (lf 53330676293649) (lf 53330676293649)) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3522841)) (node (node (lf 96218878664867) (lf 14362992726) (lf 96218878664867) (lf 96218878664867)) (lf 101553901350691461298487368) (lf 110620845065368920025317422) (lf 3342667))) (node (node (node (lf 6198790635083801870468) (lf 1695751) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 65425170161687) (lf 139103322218709) (lf 8523833435)) (node (node (lf 2214797335) (lf 11274838056) (lf 2214797335) (lf 2214797335)) (lf 140200551833775) (lf 107598678058756990325784612) (lf 141304224686273)) (node (node (lf 11476983971) (lf 12885549120) (lf 11476983971) (lf 11476983971)) (lf 1044949476249747592) (lf 16846266603) (lf 3326247)) (node (node (lf 90673421238057828838834188) (lf 123159530176596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5704933395) (lf 13577312605488510992432) (lf 3375461))) (node (node (node (lf 1695903) (lf 2031751) (lf 1695903) (lf 1695903)) (lf 1384601) (lf 69825364451415) (lf 14020088513050138345532)) (node (node (lf 981886983952621714) (lf 105564659515436) (lf 981886983952621714) (lf 981886983952621714)) (lf 17248559265) (lf 131407277777095) (lf 3350935)) (node (node (lf 56628003282983) (lf 14227767363) (lf 56628003282983) (lf 56628003282983)) (lf 6241787981) (lf 68726792429645) (lf 3408183)) (node (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 120960574963908) (lf 958563) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 6510157849) (lf 8389566549)) (node (node (lf 10109185075051814371347) (lf 126454038577176) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1564735) (lf 141302345490653) (lf 141304358985967)) (node (node (lf 10671579287) (lf 13893025846) (lf 10671579287) (lf 10671579287)) (lf 125907840344261) (lf 132506789404901) (lf 3490065)) (node (node (lf 10920940892388331929636) (lf 116561655005256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 909391) (lf 9298240007368016167116) (lf 3522881))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 68725718605909) (lf 16577781943)) (node (node (lf 30238247673875) (lf 14362574934) (lf 30238247673875) (lf 30238247673875)) (lf 69823216672799) (lf 15504023779) (lf 141304359002337)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 8486430125394151096454) (lf 9150666052579048063144) (lf 3326235)) (node (node (lf 129205167038635) (lf 15302516836) (lf 129205167038635) (lf 129205167038635)) (lf 132505178579145) (lf 132507192090855) (lf 3244369))) (node (node (node (lf 1207006482650996740) (lf 14228185172) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11437512780695877238806) (lf 139103322218653) (lf 16980599003)) (node (node (lf 10805780631) (lf 13892911144) (lf 10805780631) (lf 10805780631)) (lf 1581121) (lf 1062977070778040516) (lf 141303956119745)) (node (node (lf 24741763391523) (lf 123158187999296) (lf 24741763391523) (lf 24741763391523)) (lf 12175328519692063703106) (lf 15772442795) (lf 3457321)) (node (node (lf 130304007577741) (lf 16644735060) (lf 130304007577741) (lf 130304007577741)) (lf 14295916691) (lf 13577312604388730732592) (lf 3539301))) (node (node (node (lf 1140957193) (lf 17046757502) (lf 1140957193) (lf 1140957193)) (lf 16711491737) (lf 123710025195735) (lf 141304224768221)) (node (node (lf 10805813389) (lf 11543371820) (lf 10805813389) (lf 10805813389)) (lf 581699) (lf 9076843046387410583718) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 15033172035) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7315628109) (lf 132507057873125) (lf 3522871)) (node (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 122609976533143) (lf 974931) (lf 3408241)))) (node (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (lf 62125695639569) (lf 104576584825608357357961242) (lf 8523800663)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 69823350956091) (lf 1013431976714698912) (lf 141304358756543)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 125907571875973) (lf 136905372803303) (lf 3490067)) (node (node (lf 15637815465) (lf 126457259802696) (lf 15637815465) (lf 15637815465)) (lf 1958095) (lf 62129856929895) (lf 3227975))) (node (node (node (lf 22541666164741) (lf 12482723847) (lf 22541666164741) (lf 22541666164741)) (lf 3959873587) (lf 12839366271999406669900) (lf 17249018089)) (node (node (lf 84023517546408279781031942) (lf 16107405424) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 140200686117051) (lf 15504007331) (lf 141304358969537)) (node (node (lf 123708011454609) (lf 126456320278586) (lf 123708011454609) (lf 123708011454609)) (lf 44535120437257) (lf 7449976939) (lf 3359011)) (node (node (lf 1053937981860438178) (lf 16107823216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 123709085524113) (lf 140203907735727) (lf 3490133))) (node (node (node (lf 918828891648401540) (lf 15033491552) (lf 918828891648401540) (lf 918828891648401540)) (lf 1581239) (lf 139103053652125) (lf 17114816699)) (node (node (lf 50031738707987) (lf 125355600674856) (lf 50031738707987) (lf 50031738707987)) (lf 1441187619047702576) (lf 129757943210180) (lf 3162371)) (node (node (lf 55528088969221) (lf 16644571200) (lf 55528088969221) (lf 55528088969221)) (lf 1925325) (lf 68727060930667) (lf 3309867)) (node (node (lf 129753983303820) (lf 125358687682646) (lf 129753983303820) (lf 129753983303820)) (lf 1744981) (lf 9445818464107210014928) (lf 3457383))) (node (node (node (lf 9731940489) (lf 100065759117336) (lf 9731940489) (lf 9731940489)) (lf 94905178124558541550665754) (lf 123710025162911) (lf 140754468946156)) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 62129454243941) (lf 3227913)) (node (node (lf 127005338427555) (lf 15435874371) (lf 127005338427555) (lf 127005338427555)) (lf 15906513101) (lf 130307900350637) (lf 3522875)) (node (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 1108003719927611542) (lf 1007667) (lf 3539313))))) (node (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 35737416622125) (lf 16644964464) (lf 35737416622125) (lf 35737416622125)) (lf 5839167513) (lf 2023651)) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (lf 137451705688218) (lf 6510338141) (lf 69827243663455)) (node (node (lf 6375596059) (lf 138550008840236) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 57731273269289) (lf 3162383)) (node (node (lf 8486322024707362447494) (lf 2031811) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15906611405) (lf 139104396091597) (lf 3326271))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 132503030849709) (lf 14967070931) (lf 16712130791)) (node (node (lf 1745049) (lf 12886179904) (lf 1745049) (lf 1745049)) (lf 69823350956063) (lf 1859683) (lf 9445881521099734106302)) (node (node (lf 35736342700049) (lf 139650191573046) (lf 35736342700049) (lf 35736342700049)) (lf 8412670172895966150788) (lf 132506789388489) (lf 3408153)) (node (node (lf 10994736874783114616866) (lf 14227767375) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 62128917192777) (lf 69826572574767) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 1597575) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1499191) (lf 121510733455517) (lf 8389615707)) (node (node (lf 7895918115861830975622) (lf 100066832859176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551866551) (lf 107598678076773038304280644) (lf 141304224751841)) (node (node (lf 3422855203) (lf 12885450816) (lf 3422855203) (lf 3422855203)) (lf 1044949476249747652) (lf 109412288176133265261609002) (lf 3227943)) (node (node (lf 90671650296583557193433100) (lf 17046683727) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1728595) (lf 1974385) (lf 3318163))) (node (node (node (lf 1433745) (lf 16107044871) (lf 1433745) (lf 1433745)) (lf 1581225) (lf 69825498701915) (lf 14020088513050675347548)) (node (node (lf 120409073885339) (lf 139649252048936) (lf 120409073885339) (lf 120409073885339)) (lf 12953575601) (lf 108203214782563847118569510) (lf 3285391)) (node (node (lf 30239321546787) (lf 1695811) (lf 30239321546787) (lf 30239321546787)) (lf 1925339) (lf 62129722662957) (lf 3522861)) (node (node (lf 3154468903) (lf 139652339056726) (lf 3154468903) (lf 3154468903)) (lf 12544308438262509879364) (lf 9445818463007429755056) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 26941055115281) (lf 17047683198) (lf 26941055115281) (lf 26941055115281)) (lf 6510256201) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860077) (lf 53332555735073) (lf 14093884496544902398014)) (node (node (lf 10805829783) (lf 12214362166) (lf 10805829783) (lf 10805829783)) (lf 55531042021381) (lf 62129453998121) (lf 3293455)) (node (node (lf 57727649128485) (lf 17047249022) (lf 57727649128485) (lf 57727649128485)) (lf 663631) (lf 139104127590573) (lf 3440961))) (node (node (node (lf 319495) (lf 1278087) (lf 319495) (lf 319495)) (lf 106114751766673) (lf 9224371956933029675162) (lf 17114783959)) (node (node (lf 954848893111255172) (lf 1278031) (lf 954848893111255172) (lf 954848893111255172)) (lf 69823216705583) (lf 7181492323) (lf 9408965512754617893054)) (node (node (lf 10625756950164884619280) (lf 109963645616186) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 98531217821735768159698950) (lf 136905372803273) (lf 3195163)) (node (node (lf 102816082665643) (lf 15033172047) (lf 102816082665643) (lf 102816082665643)) (lf 101553310987325458780586000) (lf 110621361578709332567638062) (lf 3490125))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 11437260579116744491030) (lf 123709890928797) (lf 8523833403)) (node (node (lf 1677910025) (lf 13087604776) (lf 1677910025) (lf 1677910025)) (lf 140200551833759) (lf 107598678076771388835266596) (lf 141304224555201)) (node (node (lf 15235080355) (lf 13893107776) (lf 15235080355) (lf 15235080355)) (lf 1044949476249731208) (lf 15906726059) (lf 3375401)) (node (node (lf 90673421238059478307602444) (lf 125358553464916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6107586579) (lf 111225344864161882050265136) (lf 3391845))) (node (node (node (lf 1695919) (lf 16912449543) (lf 1695919) (lf 1695919)) (lf 2039977) (lf 69825364418591) (lf 114852565098911132447113276)) (node (node (lf 10805813403) (lf 11543273516) (lf 10805813403) (lf 10805813403)) (lf 1153027620231053472) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 56628540153895) (lf 14228676692) (lf 56628540153895) (lf 56628540153895)) (lf 7315529805) (lf 68726792429613) (lf 3424567)) (node (node (lf 7449600047) (lf 16644833376) (lf 7449600047) (lf 7449600047)) (lf 1761367) (lf 958515) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 62125695672337) (lf 1794139) (lf 7852564565)) (node (node (lf 1237139) (lf 131951596797976) (lf 1237139) (lf 1237139)) (lf 35738356244535) (lf 141302345490641) (lf 141304358985919)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 112713432342661) (lf 136904835916005) (lf 3358995)) (node (node (lf 10920940888539839889416) (lf 117661166649416) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1712335) (lf 8855504637150434525356) (lf 3547567))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 68725987057749) (lf 16577650871)) (node (node (lf 30238650343447) (lf 15033663584) (lf 30238650343447) (lf 30238650343447)) (lf 96114251522628260181950494) (lf 15772459235) (lf 141304359002305)) (node (node (lf 106113677893777) (lf 117660227125306) (lf 106113677893777) (lf 106113677893777)) (lf 8486466157489704943750) (lf 8855486620552901755048) (lf 3178785)) (node (node (lf 102816082649251) (lf 15435874383) (lf 102816082649251) (lf 102816082649251)) (lf 132506252353741) (lf 140203907735787) (lf 3342673))) (node (node (node (lf 95118293082253) (lf 14362001415) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503480342) (lf 139103053717709) (lf 16980598971)) (node (node (lf 10805780617) (lf 116559507521576) (lf 10805780617) (lf 10805780617)) (lf 35738356260897) (lf 129757943210210) (lf 141303419248833)) (node (node (lf 55528088969251) (lf 125357211287616) (lf 55528088969251) (lf 55528088969251)) (lf 1695949) (lf 9224444023324234498218) (lf 3506473)) (node (node (lf 96768634470540) (lf 138552693194836) (lf 96768634470540) (lf 96768634470540)) (lf 14698602707) (lf 132507192107241) (lf 3359079))) (node (node (node (lf 5435957261) (lf 10470227992) (lf 5435957261) (lf 5435957261)) (lf 1116998272919339160) (lf 140202833862875) (lf 139105067180253)) (node (node (lf 14832378013) (lf 13892943916) (lf 14832378013) (lf 14832378013)) (lf 680003) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 15033983072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100344827939109294114897932) (lf 139104396091627) (lf 3359035)) (node (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 1108007568553951430) (lf 974899) (lf 3441009)))) (node (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (lf 62126769446929) (lf 14967087323) (lf 8523800631)) (node (node (lf 14161240211) (lf 11275567144) (lf 14161240211) (lf 14161240211)) (lf 35738356211759) (lf 1153045214564941984) (lf 140204578824383)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 125908377247941) (lf 132506789404873) (lf 3211543)) (node (node (lf 1400875) (lf 131954818023496) (lf 1400875) (lf 1400875)) (lf 1712209) (lf 69826572574827) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 12483354682) (lf 40134925950981) (lf 40134925950981)) (lf 3691405347) (lf 123709890978005) (lf 140754200477928)) (node (node (lf 118209782161559) (lf 2031772) (lf 118209782161559) (lf 118209782161559)) (lf 140200686117039) (lf 15772442787) (lf 141304358904033)) (node (node (lf 7084274890716363292816) (lf 131953878499386) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 5436416009) (lf 7315742819) (lf 3309861)) (node (node (lf 1053944579064422562) (lf 2031695) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132505178546321) (lf 140203773485287) (lf 3490139))) (node (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 1499305) (lf 8265136760400524181660) (lf 16846250171)) (node (node (lf 1270046982769172498) (lf 126455112319016) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 1441187619047702560) (lf 1892455) (lf 3187075)) (node (node (lf 55528357404677) (lf 138551351017536) (lf 55528357404677) (lf 55528357404677)) (lf 1794255) (lf 68726792478821) (lf 3326251)) (node (node (lf 129754184654988) (lf 126458199326806) (lf 129754184654988) (lf 129754184654988)) (lf 6241820755) (lf 9445818464107210014896) (lf 3539303))) (node (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (lf 94905178124558541550600218) (lf 140202699612375) (lf 140754468946140)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (lf 1728707) (lf 57731273498697) (lf 3326217)) (node (node (lf 127005875298467) (lf 15436636262) (lf 127005875298467) (lf 127005875298467)) (lf 14027432077) (lf 139104127639725) (lf 3277117)) (node (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 1108007568553853078) (lf 811091) (lf 3359091))))) (node (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 138554572243056) (lf 35737416622121) (lf 35737416622121)) (lf 6510272585) (lf 2023635)) (node (node (lf 11879587985) (lf 10201194520) (lf 11879587985) (lf 11879587985)) (lf 137451504222362) (lf 6510338081) (lf 69826975227967)) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (lf 55530236715013) (lf 62129454227529) (lf 3211535)) (node (node (lf 1384489) (lf 16912449603) (lf 1384489) (lf 1384489)) (lf 14832738445) (lf 139104396091565) (lf 3350935))) (node (node (node (lf 1613957) (lf 10200743943) (lf 1613957) (lf 1613957)) (lf 132504104607919) (lf 14967070875) (lf 16712130775)) (node (node (lf 1286277) (lf 1278019) (lf 1286277) (lf 1286277)) (lf 34638576148527) (lf 6913040483) (lf 9445881521099733975230)) (node (node (lf 53328528744465) (lf 105565599039546) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 136904835899593) (lf 3424537)) (node (node (lf 10994736881380318609451) (lf 14228774996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 62127843385361) (lf 69826438324327) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 13422362631) (lf 110510650499205) (lf 110510650499205)) (lf 34638307680279) (lf 139103053766813) (lf 8389615675)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 107598678076773038304280612) (lf 141304224751809)) (node (node (lf 2886000675) (lf 13087801408) (lf 2886000675) (lf 2886000675)) (lf 936859236700815496) (lf 16040960235) (lf 3260711)) (node (node (lf 90673421238059478307651620) (lf 17047347326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839167571) (lf 62129856946257) (lf 3342687))) (node (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 1581209) (lf 69825498701911) (lf 14020088513050675347516)) (node (node (lf 837756402579759250) (lf 100067101294636) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953575585) (lf 108203214782563297027211302) (lf 3293443)) (node (node (lf 56627600613411) (lf 1597519) (lf 56627600613411) (lf 56627600613411)) (lf 1053962173398220994) (lf 68727060930637) (lf 3178801)) (node (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (lf 14295916741) (lf 974965) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 139654889193596) (lf 62125695672361) (lf 62125695672361)) (lf 6510256153) (lf 137455464104146)) (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 68723839311917) (lf 6510223393) (lf 14093884496544365527102)) (node (node (lf 12819112095) (lf 13087719478) (lf 12819112095) (lf 12819112095)) (lf 97926090784102505085681668) (lf 13282160193960349040712) (lf 3326223)) (node (node (lf 57727649128457) (lf 13422420040) (lf 57727649128457) (lf 57727649128457)) (lf 647239) (lf 130307497500845) (lf 3473729))) (node (node (node (lf 581639) (lf 11274616839) (lf 581639) (lf 581639)) (lf 132504104607917) (lf 1810525) (lf 17114783927)) (node (node (lf 1237015) (lf 1695900) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 6913024035) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 12482895930) (lf 123705863954589) (lf 123705863954589)) (lf 127008023060679) (lf 132506789159081) (lf 3244315)) (node (node (lf 102815948431523) (lf 15034081376) (lf 102815948431523) (lf 102815948431523)) (lf 101553901350691461298454544) (lf 110621361578709332299202606) (lf 3178833))) (node (node (node (lf 24740152582149) (lf 1695879) (lf 24740152582149) (lf 24740152582149)) (lf 11437512784544503578662) (lf 139103322218701) (lf 17114833147)) (node (node (lf 2214797321) (lf 109962437656616) (lf 2214797321) (lf 2214797321)) (lf 7084410014100092207262) (lf 107598678076773038304034852) (lf 141303956250849)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (lf 745539) (lf 16040943843) (lf 3408169)) (node (node (lf 97318390292621) (lf 126458065109076) (lf 97318390292621) (lf 97318390292621)) (lf 14430150867) (lf 13577312605488510795824) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 2039961) (lf 105784551419033653416149022) (lf 14020088509751603462204)) (node (node (lf 10537361549) (lf 13087637548) (lf 10537361549) (lf 10537361549)) (lf 1597507) (lf 9076870068535266394278) (lf 3449251)) (node (node (lf 56628540137507) (lf 14362001475) (lf 56628540137507) (lf 56628540137507)) (lf 5436448781) (lf 59930162339885) (lf 3473719)) (node (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 52232641372183) (lf 1007735) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 35737416572945) (lf 6376104027) (lf 2023543)) (node (node (lf 1269907) (lf 16644243480) (lf 1269907) (lf 1269907)) (lf 35738356244527) (lf 141302345490593) (lf 141304358887647)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 125908377215173) (lf 128108608659657) (lf 3391763)) (node (node (lf 10920940892388331929608) (lf 123158724870216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1695943) (lf 9298240007368015970476) (lf 3178821))) (node (node (node (lf 1630343) (lf 12214255623) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 68725987057741) (lf 17249018103)) (node (node (lf 47832447000599) (lf 15302099044) (lf 47832447000599) (lf 47832447000599)) (lf 106115691405487) (lf 15369789603) (lf 141304358969585)) (node (node (lf 123705863938193) (lf 123157785346106) (lf 123705863938193) (lf 123705863938193)) (lf 1646665) (lf 9150666052579047833768) (lf 3244321)) (node (node (lf 129205167055019) (lf 15436734566) (lf 129205167055019) (lf 129205167055019)) (lf 123709085556881) (lf 140203907735783) (lf 3391829))) (node (node (node (lf 95118293049477) (lf 14362402902) (lf 95118293049477) (lf 95118293049477)) (lf 12819292327) (lf 121510330736797) (lf 17114816747)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 127558718603460) (lf 9482770506746634698944)) (node (node (lf 24741763391493) (lf 126456722931776) (lf 24741763391493) (lf 24741763391493)) (lf 1679555) (lf 1941613) (lf 3522857)) (node (node (lf 129754184655018) (lf 139652204838996) (lf 129754184655018) (lf 129754184655018)) (lf 14430134419) (lf 141303419363565) (lf 3408231))) (node (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (lf 1531963) (lf 123710025195679) (lf 141304224653533)) (node (node (lf 14832345229) (lf 116559775957036) (lf 14832345229) (lf 14832345229)) (lf 811075) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 15301640259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027432133) (lf 132507057873069) (lf 3391803)) (node (node (lf 11745452199) (lf 16644866148) (lf 11745452199) (lf 11745452199)) (lf 999917328870719638) (lf 1007715) (lf 3457393)))) (node (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 91882494582086001678942224) (lf 14832853203) (lf 7986798647)) (node (node (lf 1286291) (lf 11544002604) (lf 1286291) (lf 1286291)) (lf 35738356211743) (lf 9445746397716005126304) (lf 140204578693311)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 125908377182341) (lf 136904835915977) (lf 3227927)) (node (node (lf 32438747504683) (lf 16644636744) (lf 32438747504683) (lf 32438747504683)) (lf 62127843418185) (lf 62129856929839) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 12885426183) (lf 22541666230281) (lf 22541666230281)) (lf 3691405331) (lf 139103322218715) (lf 2056315)) (node (node (lf 118209782145171) (lf 16912711804) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117023) (lf 8634112179769926238370) (lf 141304358904001)) (node (node (lf 1335331) (lf 16644522042) (lf 1335331) (lf 1335331)) (lf 99135754491495030974873608) (lf 7315742763) (lf 3326245)) (node (node (lf 1417261) (lf 2031823) (lf 1417261) (lf 1417261)) (lf 132506252353681) (lf 8855513644349823500462) (lf 3277149))) (node (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 1499289) (lf 9298167940976811278492) (lf 16846119099)) (node (node (lf 1270064574955216914) (lf 131952670539816) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 11806208975238779502624) (lf 108203214782563847118798918) (lf 3195139)) (node (node (lf 10773096719422698307588) (lf 139650862661696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1925327) (lf 68726792478765) (lf 3375405)) (node (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 5704933445) (lf 8892402629997261095088) (lf 3211625))) (node (node (node (lf 14026940557) (lf 105563317338136) (lf 14026940557) (lf 14026940557)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 139105000063196)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (lf 1859779) (lf 57731273498665) (lf 3178765)) (node (node (lf 127005875364007) (lf 16107044931) (lf 127005875364007) (lf 127005875364007)) (lf 14832738501) (lf 139104396091621) (lf 3326269)) (node (node (lf 16040452263) (lf 16644882534) (lf 16040452263) (lf 16040452263)) (lf 9076798001593970114710) (lf 811059) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d7c4af8b6511ca2834130826f124a226c14a88c1142e027c0538013027e1bdc3408ac10b16164450489fb120e086430a828902b2036c16d4741822e03aa37bc64f11822834137889b0ce22cf2377c78d0eda2cc2376c51f0c791b7602c81da81b7159428487890f161e3437b86ed0dde1c543b087cd0ea2071c0e684c7099e06640c9819f034601cc00e85fd0bfe129c02986ff0dba1b6c3a087a1000205dc1a980b301b6024a378c6f10ea52d9e03087af10121c125b2c64f16c709b45064b6186f60de43404b5f84d2193c5064b5d8c1218ec26a4b5b900e1d425acc23b052a05b45988a7b032d2d5e36289f096ab0664513c2e1144e1d423d2c7a506a52d4e44d80a311812d4654a874e969f129c2624b4d860a141c2674b3581362cd25a5c6031693149c31e4b4781ae047c07c4b4588c6127a5a1c58b09a92d0618e84d8967f055c0cc47bf85120b6a3d3c7bf0dcb0d4c37287a6967b263432889c7142e1a0450686c51677103c4f84b3980b2077259bc169054e093a585c60b16152cd608980ea943b182425a8a1d0cf12cce2598631065e145c2794af98c4a147c57c4b318c3e05b41274b2f842615a45964a7594ea199a596c647052a199c595ca3905b52ca6015802d04a52c9e2638b258bee199a555c61115552c8e27f816d032529fe2fd85f514fd2c8628a84ee963f05b42828194963b2b0433d837f15852c6e0948a670ccd058604b842301d105160a281608f07018415a870b0fd61e0a58cc111010e01ba58bc4b3062e145c26b4b1588e60f541fa4b1385420b6a522ca450ee92c46514880c961f12d42694b0d8c121a921f9c3f3068d2c2e18883ea961308d4113806e960f021c0fa806e960b1b743d0835296070874580c3a90ba52bfe14284270d592bf6320866695f7151c2e0820103f60a0a560c6810cfa15d42c28ac095f30cbc556860d09e52bde30e82a10b42140c50c4691822e109c240468f8d2217bc3474af58c9a09e2579c5f50bf61a32578c9d10d92272a3dcc8070f712bbe30e82ab04a12bb62fd866895bb2b7403780e105860a1256ec1ad15b92bae051889c95d30f2421983e495cf0cbc1ff4ae591162b8e054887495c312dc26a4adf8f460d4a56ec2c105052b6e357867c95b327bc14788fa95af0b1c164806e95ab058c0a84ad38d662b4623c862d0d4d2b3e30583f8959b06bc1434acb8caa196c50746eb8dd61eaa15cc2b705712aee233868c821f0a14143810f15750886110806e959322740518876958f14b431e4ac58762128a561c6511583194c1b34a758d1a297440647d594ea1f5255fc6230d5e18f255ec1af03ad2aee0fc806e957311e41fe4ab78966134a55ac58d09a92ace2ab85de95630e041bf8678955f193c33c4aad865e18c41fd4aab8c8215b43334aa98c4a189c19a4aa78c060a1254dc1cd1536199a552c7f910292a8e18b84d695430be417d834885730ae40374a9f83e6043c0374a9d872a0e5c1a547b78ba61edc40887f2953720543b1c7f90ec52a662e984cf152f1fcc54ac8110f992a4e2c3867a95230d2c1a4837706492a3e31683f8951b1c74396c80b0e592a2e40887609513163433d475990161d62543c31309b125b64b68012950b0ee425147cf900e1f3a495c92b107a004a541c9cb13ae1ae44e94a8184de09ac47042338466178a3a3c7eb0e8d29fe52f82da94fb189428a863c94431da451989930c2a26644b189910c26268453e867b0cfa15e45104a7d8c12194432983670b1613641bf868094f728a43a64a79896e135a53bc11701d129d640e87f094e70aac3464a7180c20d4c3838a6f90161e8a536c5230c7929ae22c867c94d3193c33d4a6794720b8a51ac3cf07f51da63b489a10c2628d2532c80f0fe5298e2e5868914c329743f84a5f90361a2a524c2e11037292440d47d9900e1f623b9c6f50ee5297640e881a94b710244ca4a578fb2201c4104a538caa183a3b4c5ed0bd2179c3b489990c2a267c4c986c30d5e1b14363863704de09b4130899d1346265c4a48885119e244410c82a10252294c1704769933e295c48886c30d5e1b14363863b0c6e09bc136899d1346265c4a48885119e0a84094821905c229243b44a598226026c0614a5784c2267a52ac5a10b951da62f685e90bce1da440d824f0d16058c0b68599133612cc2774a538f121bdc3b4881b04a21a3405780b708c626541e783f894a320843b6c8070ed9293e1e8860e949b17ac2f38a4c8b9b155c1ce85cc949b05b42704a4b82520b82524c81d0f11291e1e783f48ffb180433487fd148b2074406404580c2011438288090df1290e30f84e10bfe094a520c42f0cc928fe3ce870f80c21bac38747bb8b061352379c6f30f7528ee0948a3a947b28e416e4a3b85ba19a451cc78b101f20444074a37877e127a51ac993146702a44554a318c3e129c0ac816d098e13843e58a2f903a1f52516c24f14571e24514c81d0ed1289e403878c944b000403086df10161c1a371c0010dc31b8c3704a238ff21f423c9c6f50f25288650b88aa943f20443db4a1d887e113c1b3476780020d4c37088050f4911861b284608dd3000437586e8843f018410f870510121d9a50dc137025e01ba1b1c363002528660b684e10bfe093a50bc44708b60d9a50ac1710b461382509c31707d5284649f8903140a0a2414a821305b5) (q (ReplayFast.packedGroup 6 0x251c46049798c4a189c4ee4975913e228c45e8875113a22ac45f820b04760a2414a804105b61e243c68a2916b62cc445c8969117614340cc8159116e25c628a84b312db135c26a8381064125a631286c312cf146c31e49638c4a1b14251863d14fa0e7427c851b112222542b285d2928f1874577824f121f02bc0b18af891df05640cc48cd8c3a093a454c973135a21645124883877e1af425148678412156c538469b89461a6c24d485b835e1e8c00848538cbe10b2426c3f707f218c41994849896a183a422c0e105860a02418c2c5045b196c1414223844608b4418484191b6158446f4831857201bc0708280905b108c32f828689e313c430284f49053003c404481d8b0615dc00887e2902306b40d787ad00dd202e00787f68027219c009480590b62012401c86f1005200641488008fff21ac3ff47f990721fe23fbc8410fed2026429896c8fd7215c3f547e990c61fa23f2c82d0fc91f8e42f87e28fb721cc3ed47c990621f223e2c8350f891ef642487bc86cf213c1b34787909a1e1a17dc03705f50bbe42182ee900f0e5c5544335872e0cd2198c39706610cce1cb83328f5b213c3d6432d871e0cb2195c38f06550cb6179832c86570bcc1954367908a0d9a008c01106cd001e0038366801f003c1b340139302004a402c9750025200e4c480129003220c00947ff930a004a3fcc90f00251fde4a380128fd725c400947e992fa004a3f2c8a900251f8e4bc80128fb7263400947c9919a004a3e2c8ef00251ef64b180128f5b25a4009478792ce004a1b0c36100250bee17d801285df0bbc00942fd85fa004a1abc35700250be617c801285ff0bfc00947858f0e1e123bfc7870efd1d2e3c3874a8e7f1e1c39f47398f0e1ce2399c7870e651c0e3c387028dfb1e1c37e43538f8a0d4a030c7c500c100063e280008f531fac3f44745900a1d1238fc8050e3d1e6e402879a8f3f202c56f46df90161b7a380c80b0e011c1640487048f2b20243f247578f2a1d5a3b2c7950ec91c5e40387168e27201c389471590221c52386c8110e191dde408877688371f2420d43758f920dd2388c7c90e211c263e487088e771f243cf45458ff2151203cc7f900f11c6e3fc87f68e331fe43ed4149903a0522049c81d0125180640186008e2f200430047158ffe18022a2c7e30a89106e3de841a86eb1eb41ba43538f520d4a0a4c73b0291024e38a80928e271c6404947118e36024a386c717012501e638880788e131c4c03c40618e1a0182382c70500c11b9e384806080031b9c0004b5f971e2e4a597c02b16bd1d761c9875c963b0be458e4afb87362bea57fc65f15fd2a861478b2e95232a845484a3189fe28c2022c02900892d3630a8b4c943b0bfc50e4a158c3e2852574c61315d12bbe11d8aee8b5f0e4c2d74177805a05da0b9c02d02e505d601681748b5b0e4c2d645ab872616aa2d8c3930b6111be1c8846e861f0bc418740438052010a196c02f06590cae017832a875b0e341d643ab871a0eaa1d7c38d075d11c61c88470817700ac05d40b9805602e2583c39b160d2c661cc8b1895530bec554432185f20c82025c03100950f061ca83c087870e541e140c580660312061c0330185061601a8184830700d40c145bf873616fa0c0c035030112061cc848087b30bf41ec432385f20c8a2e0c39b0b81170e1cd85c2897f0bfc25f447f873211fa19ac2fb06690cc617d833086670bec1994b8383f62e0a0b0c0f102c11a461cc869094b300cc52c4bb387320e545d94bbf8b422ef625384e087ff0ffc4d54bbb88f212725dcc631065e13b25dbc7210e171c2c0304bb5865e24d2537c46f06a629bc3e046df8dbe00025d9c49b135d1dee3ca877a8eeb20743ba4a9f810e2a7a118c4b702a10896118822500dd2ec60d782828f471974141472f83620542370c0df00021b84397475d86a616ac3d1880b0fcd1bae0d283530dd61d725d7c421083a1a9a5d6c033006a21cc3178258975711e43564ba98cba06cc1414ba788da11ac538473580c21c144048734974b16f435243fd87320e5425043f787ee181c1fe4ba38c8219a25d0c631065e0ff2385c7eb0e152c362db8b0d16f52e7e210842305092e6e49b894308ce24d25c9cb9317350c9617c8324959f18b423c8acf0d4d2e7614982829737178c2f283850a8e0d9a5ccc41f083a0fd21bcc37f06f20d125cbc479172b0fd430586a2957318b455c4b9385f20bec1a24b9185960b3403746ab87761282354c6ab0c061aa2230c35b08c12e3e1cd83950bc52e362b6856913e92e2e1d285d2971312cc2764b878a4a134a5c2c0af08c60fe25c1c55103752e060d781d496ff06bc0a84b7d8c821a3236dc8090db6000237dc8050df52dee31585b709d92de63158b778976183a5baca030c3e24925b9c9e50c4224925b8c4e3145e1d323d5c7ab06a52bb62f68aec96df285c51582dc96db129c27f8b2316a2131a5b5c5570cfd2da65158a1696cb0d2c27a803915852d7e05a80b314492cb61458b2c969f0c145a74b3d82ce138a561c163032d2b063338aa594ca174a50bc0b70c4209423e8c32909c51f3655287d08f43160c29184d48ec31844395c5610ccd1c9e40387268deb1bd439547078e0e01823a9c4a709bd1d4632780db13ae1bde05488c081b7193c4c689c715860da432a894310e6262c43889c50ca2) (ReplayFast.packedGroup 6 0x2f9450341438eda208451487890ede1bc43b58777052a22644e0886d0c3a1934345868d025627bc3678143140d04ae207889880b7016c0958931126621f4396890f83462f4a396c6c50d5e1b0c49b8943127a04a430e82a104321cb21ffc60d09d904ae1ff888b1112243c361889504321abc44d864d0c3a1b144478295025628a43b6878910420b84243868c82571b0c44a82190d5e226c326861d0d8a223c4438827052a08ec0df8b3115de093c44980af02c605a40b28a5f104a208c3c9877b0e360b84095812300c21c2c3ad8721080202bc44680b915f20244442827f0a1a0e940d2853f0ba5297e31286af11361b14447868b0d1a16642318467111a0fe4306863b09dd243e0d18bd887ff243c1ff4963813e2022487c6c30d5e1b140df8963121d26060578aee92c70a543b5876f14521db43bb86f10f1220844b1898113e22f945044981852a1874326868b0d1a103c1c9864d052a21644f58143843216942ce82e102420494030870b0eb61f0c0a1840508dd050e11d841904fe06940b28143019e06424b1c9cb17ca2742487c6c30d5e1b1414a823b142e2cc44bc890f13ae27944f88a031412036c09482190cfe0b842ab858d0f1a1e3c4fd8b5b0e3614242e584110ba616644d1839d065e147c5b2490f852a08ec5988a170d8a1874577824f015e058c487840f04760a5430e824f02c62bbc0578b31142e27644f48af9128f10444cb490f939627244e78af917b90ffe33e86810c16180c31f86510ca61d442ab85910b0e0ffc0d1890e87ff0a5411d8399072a0e5c4dd849f043226bc09482e10f1228a45778a17015e0ffa487c295047618f427c890f07320e5c5d989bb07ea04a410c89ab16d20b82487c61d052a003c00880130432243c3b78a290eda1c6c3c488210ba60b84346839d0252118c24f8804921f08ec50b8bc6906b00043ad81a4834719f434086510ca61644003405b80b6029c451805b002a20d443a889f0d5e230414a823b0d861b145f38789145229743ba81a2906b20d443a48638c4a1bb241ac89f052a08ec3df878914522cc450b89790c7a260445884111155068e4ba861d15de2ca405980b5114e2e3a02dc94703460d54033806b06ba016c3e2c0f9013e03aa232c00f00221f120d1c465034600cc01a8037106a20f4105828904760a5416d87891452285c598885712f2218c1fd860d0c1613cc31d867c88cb21e443e820b051208ec14a82db0f121e3c5148a5d0e362cc44498963111e243c357889b0c3a1934577868d17c6042423384650122037c54680b8921f19f43408a7d0c7e155c448815917d1068e52f86c50d5e1b0c0d188e9126624dc4a1893d041604a430e82a10e5b0b843c48a29145e297457b893b0c4a1044496851f0e5a17ec579868b08c62e6c2cc832f09da1ea630683f48e5b285c1278251121e24d20d1c29517ce1e243c78a290eea29745bb81a31676275a0d1c29504762cc450b861d0c9a2bbc594824f0d161a3405780b3016a058c0b481a311f22be447f41a387261934105828917c62bd406b8419034603e406f804d0e621cb43d4870b0f8216ac01f812500f20ea42374b77852a2f9c3c7871b0f1228a45ef8b7701b6241c4f889a3141219fc10583a50a1a155c2e94be78f7e23ec4808be5825208641704b778c3a0a5411d8aef142e2cc412780af12f2058c5bb841113292dde3268b770c162134231868d104a1e4c3df8be496ef19fc5bb860d07ae0bf45f3854d02a12fa6105828917c60b6c06b878b01f22a2c02681cc96ef0fec199809f16ee0bea5f3c3d507ae0bf4008838901f2035c5f18be591e2104c47d4be384160a2416d827b17c31ddc3c54bdf93962f76209899294bf297c5ee4ac594522cc252fc67d0d02182430586030c7e193c32886530ea218f45628a5f082224b2562cb490a5a147c2ca838106f62b141c480f9013e2cd4075869107f2018c19a804b068d297e150861d048a297c514876d0f1220843468463093a2f7c5f0846711f61efe10587be97c323e44ec820b14952f7e34083f907ea296419980f912d229f41c4859494bf08ec150861d142e2cc4577824f015e058c5ef88f906622774105828909ee0b6c2cc8a5e97bf1a041fd83f9066625a453e859506f60e24251869101f12f7649988f704760a2414a820b0cfa0b6c30586030c7e1d443c4861d1452297450b8aef0d1a2e144e44947848a251a5edc67d0d021944329859113112f6633e86810ca2194c2c88bd78022003c4004bd5865e0d1a5e9c67d0d021944329859117a30044007892a979f103c45a4bcd8022003c3f24bcb92f218f45e38a011793147c4d04bc78cfa1a0430586510ca61d442c88aef0022003c05787eb05f60fea414c01110512f0e0b48bc2978b09a44934b8f847618743268af504f61a340d086e188321b824a3c947171d2626008800f0ffd261636386c512a50e3e1c7898913092f0e0b28b2e978318542b28a3093132d2431e851f0a5a26241078b9304d2255c4aa81590c2a2db25c9c5570d012e3e45e8adf84d22292554c20f0ba526365ad87f4931309a44ac498584d225221c7c6030cf90cb61c78a3f0659251e4508975128d260628f88b892fb084c2e94975913e0a24451494792ea227c45188bd10ea227445f820b04760a5416d87891452285c59888b3117225e428f863d0d5e))) (q (q (ReplayFast.packedGroup 6 0x1a3434580b3016a07ac0a3841901be05d43a38730984f103c46c4c21800e004400787c881330a6c600405b80b6026460ec92304c2282a5f4c261124526163a281768133016c4c280988ab3156425484c689131744244868e970f16742ac85ca83a30abc3464099813207443a18a0494c70c4c5c34743937e1a0433e85750b0a194c4c4438b86020e2a0e8c9d3127e026433e8651137e194c4c487510c7e24843408bdb0aae162c48189f70c2a07440ac850905361efc3c58a95098e17fc5f488bc8133248404c81d184b6256a0d0c5030b42298a04cc89713a6026450286c9121d026644b8921127e274c10c809913ee185428481d112060a2460e856502b21e2c3c6878f15162a545ad871b039a071c26384cf0326174c1b780750342067c253830d02ee1d0c380805283a3074445e4b778c362782594c4c7032612940b184ee83a302644fb850904321714169893f16ee19fc2ab81d10c5e18cc5068c2113fd074616985c516ee026449f81d116512dde4df86510ca619c44c4805901f2027c0758b7700d301a40318238965327dc4ff850913a6086444b867f0aae2ca4610c29b0b42300460dca610b9507464df81d10ca2194c4c4805901f20ffc04f8b3501d605f408a825883a326fc33f857d0b2226241ff84bb02fa054430781d1085203e204cc5c505a624fc60d89030512026444b8219184226fc4e98c23184e19fc304865309b226241898c298822267a613c897137e274c338858b09a2183c4c483d5184b10144f04c238ca215e433f409993a6225c10c8289184230743c58a8b013227fc5fb8b28813321ac4df84b309ae13541c080270aae19c42bc860f1312026421482f9015a03e40be804d02a206740e44c218c5e18cc5068bf713fd307e1ff88bc983b0a243df82e3053604a450686b313d9306e4df858d0cfe1824328865309b22624013838303b607740f781bd0472003403180eb01f202b24c2c05b130a306613089149053001c4144a558d0219f42ab8a550ea1305e0b180af04b12f2e4a68bca979b001c5e64b6596ca0fea60ac59909d9304e3c48a5d0d1d2d1615182a50dcd261602d8985168a098448f86810cfa15d42c2865318152d164c2805b168a0984134890a968b2d14608c26112112d161308b44981f193414d8aba981b05642634c07825222d25a2cc0d122e1a0433e863f0ca2194c3a88c0b0536186c2c88b6111ce1efc3c48a5d180e1a345a28918981b0864340867d0aae194432987510536302c2c8858b11ce246c14487bf02b22fdc3c5891d152a30245a689109817244c0088007001e1fe2604c6270dd9261602d8bf50d8a1b0c4c2840f13d52616362805b17ea2614524c40f126d261602d8bf51492261254bca970b952d96060848107e9292635786c517ea08645b286250c52247448c892502520a6c5248c0096cb2fd41308b64980f193455d4c058966145426a4c03881e27a2600c64d071d2ffe207899696cb086435786c512322494094864d05360b843c4878d0f1e29745ad871b071e104448e891116ca2aec48b4b658a3e1b0c357832f17f6246c2848b650aae19fc304865117fb13b427981ff0b812d962e585d30b320e745b24bfb865e12cc59984ed03fe17042a384d49533083c2b283a515312fe62ab85990b952fde326829b10370b6c40d838e97eb098443d4bf3880222325f8c40d11092aee30d8aba871f18642d0868a80b7016c1c78be714152fb630f816d09fe2fb25f7c16d17db129c2714be784d225721c7c05b071e2f1449f4bd1800e2f425f2c51f09dd0e3e02d838f17ca2f9a5f5c5870d012f9e4e98897081e27b44df867d0d021944329898906f6128a4c4c00713112f6e4df81a317b509fe030870b0eb61cc40d280df04fd2f964e9889712b61b344874be3808214340cc4bdd8c6213e428684ed065e267a5bbc9bf167200441ff438f80b60e3c5bb44af834212bc0a44bd980760652049c3cb0166024a5e9c8f512021614232c00708c92ece00787e2871f0e3c155880b17271d4433e480b8d8e1abc4af438f84d2202c5d9894f071e297e06d867c871f2f1c4a98bb3047619341c7895914be2cc44b48956871f1874475820f071e1434251849d17260e7423185d314c21a3252fc61d0eda208452f868c871f0e3c4a74bcb8022003c00387f6978f103c4a7480b90162ece3638985129d202e134867d0ca61a042c8857d129a068c008880a930b103c4c24b8f8c3a05a42d2824f14a21a2a5bbc26910fd2ca650686b3121f103c4f6405b80b60914169827487ff029c04f87fe825724c4487405b80b62504095890511320a5411d87bf0f1228a450b8b3112f228043c58a9513aa0ffc53e863d13f2146c28f8159140e26842b28b4c87ff0a5411d87bf0f1228a450b8a5d07fe27bc35c8a0f0c3a19345778be30d1a02cc05a841901be11bc39987c687ff103c4ea414387ee0fec34b83fe825722fc05389d502860a5411d8899138604ac50b8b3108222f2a095c295113228a43c4812b141e188c31e8b2913de127423c8b69880a278a594c12905c20864503852d0e5904ae3b68821052a1874326812b0d1a27bc52fc4630939050e0df88990286297c50786b9151b103c4f74a5f852a08ec5988a01142e278c30e8aef049e02bc0b18af90e5b10444d04143852a226451487890286283c35c86b713de) (ReplayFast.packedGroup 6 0x3374683412b9146344c4968cff04c2242452a893719e2342c49c8d15025623a465f8401127625e4376412b926204ac2c88cb49a2b09844848cf10afa23a465f88631275344e52a840d126d33fe67f88a29a1f102443e4cff92621a0433d844708b633fa685cd0b0cfa1a043298cda9a1724c4223845b19b62f44681c6510cf532d62238bd094ab09a452a86c5196a24ec312863c996b340c65a8d0f1a1624e2687ccb514aa1b1431e86031a0624c427d867d127a113c21f857517a1342e2bf893d0a06343265aca550d8a18f43118943124e18a448486031a0632d433e4d0591d233861058ac4996b155c498844f08a610fc5e885750afa24f447489750426168467d8b1294ab1b146708d051a1624cc49c84f91a06155c49386c5126204ac33e88e90ca6036c3288bd10b0a0dec49e84a30426047c688878b0f1e2a5438d8d0f14aa0c1465a4d1185c230461508c109a1f23a427c8cf1099e0564686c26d118d342e362844b1a0619f4498860b0ca619441f5838117a134263e9875717c5341e137887c9a071b146814d0588a6228a681c9310cf61a043298651089e2f42680c21905421bbc5894cff8ca22f42495c92b114533c6678893e99fb0ca449a4cfb99ae172a67cc41310f933c66788ce71266185449c8527125a33de137841110f93366679812b0afa336267aca29145e32ea679c67b0d02194466c4cf199e221f4137893e99e324fc6748613081e10144a08937126a33be3628a8499db10446744ceb942a2cba66cc93108863362674c93319cf02a44514abb94ba2aea58ec57f0cf62c7430484d299cb2cc451582e08e53140c10c85a10e51338e35786a485b31e3416c4ce192623384329865119b62f44227868099c319f433d843f19b5337e22586c50cf9337610c8be299b724c42bc858b17a1336622a8bd099af1c6c3c742df842615a416f8a390ccd33563138a468be717cc1e383cb09c61b7c669c799065506ee0fb81ba99a3333c5d88802999f038c14241bb829606ea666c6cf0c7a146c296833284c7189c23c83f507ee182c1eb8ad104c62e5e08c80c2947f16642d08b97141d1ca630c816d05420b8427087190f1d1c8e10c816d0c3e1c8c3948a29145e1bc450a8197007e2cbc129825516460a7c383416b89c2137c0b58a3f0655043608680c299971c643b74cc987d6331e0138322998b0ed42514cc38bf61a2a660c1b902a132fe0ac820f0aca2db2591c23d047e1b7a562c15916462db43a685ed158932f633286430c8a1eaa533ca670cdd32ee30f816d09c21664621824e99732bf465bca650b951ede1d287b6996b24b428f893a996732c42b68a23102a199a2e4c66714ca1722651c6110ac2328a658c56d181932be31284f309da32b60ff8180950b189c31e47c5896e1eea399c6cf150914fe13d809101bf09e413d853f01be1ccc3d5407b865e126c1a28b15069611ec3e2802300f52eee35c8bba958315a41078ac0993722e40538c9a9957228405387f89953029c3de4ca7817e0f5c5564ca58c461ae45a44c0194a2285a51dc613086a28ea154c23b05562cc45288c00854f0aa415386e69947191c14582191635328604f87da990326b46404c9f932e0cbc4ec4c9d84162c6a03dc07b0095326e45c809f0fd1326625987ba992f11bc3464963814e258a121c24307961c5264ac4a909892cde11d8b3698b708ec05a8c5a992716d432b86a28f0f027c0538786992320ac4538a70991f082c646c12905c5322e10382a305b532263ac8706990f08ec5984c8590e2262c5384c8390ca25fc5384c8190b225cc53847a7842e0494171443b8f4e10ea63fc10304f531f645a809f014e201263dc4390ace199261ec4ab187931e6259851709a923ce479883311da29c263bcc230ca6162c6104c7587aa183a639c6810b0a15d4638c65318412b9e3188ae698df08ec155824f142e058c59989e298db31ac3718b3f80762cfa635c15302ca064a5e1c24f17860942634c1250dcd319e25b82fe98cb00ec0ad819898c7029c4014c61833205040cb4c5f807e05dc0cb4c17982e065a62ec1c70392055c0294c5b8552094262cc5cb0ba607ac5b3cb670759315e4e18011000e003c4014c558b322ee2629c6531051314609482dc9053269c4144bd78ca61944444800717ad313e18084d8976731245d94c4d841a0662625c3b5093d311e2c38591188d31262bf858b188f26ec0088007001e004a5d9c9f51366161400880071765311610182ec98870a4c3524c41841e08644754c3f85660ac43834c3d82aa131a495c09f014e24aa5ebc8890ca2194c5eb4c3b9672004261cc1930032065a61bc09f014e20022cfc6df0dc61c1c2cf87a4986b0a6c3df4c33871a0e4c2e84c3185fa0bfc3074c2f8c62145c5fd4c2d82420a6416e47c18dbe1f0423743a9842e04941704127824e0ea20e8c64d02120742384c0ff02021a32344c39307221a221d4c03f04360ea438442ad8c9a0ab42d2868a96c30c3436f405b80b6231c46a88e311c209846168c2f14be2314616887716c21a0433e86510ca630842c2859111be230c144874696c304a446c867d0ca2194c6108b61094530864698c20985f09a44644c2d8d8a23642078876985716642774b5d8b1a2d7433f47c9814e1f223a3c64d0c3a0a5411d82dd0f1228a43ba8a5d15de093c57a827b0132)) (q (ReplayFast.packedGroup 6 0x339c499807b068e24b46838cf1107624a4497876b14521db44078789104231ec1d4868b16fa0e3c2ce85a512762e9c5da449599ce24cc2078d0680f70b5468380c704c213d449a8cd91286125460d807a892b0984484861d0256250432086270ed6207c3458b7d0b32118c1fa83f70c1a02bc276825502da24ea03dc93304c2242466c89430c3a04ac4a0864109ea24d431382d51a0e0d1c496863d19e22a5403d83f507f6118c057868d104a1dcc12a8251081e05b42ff893712762dc424a8bfb127a0d1449c83010ac21424262407b926609844848cd91286187409589410c82061c27a89350c4e0b5468380c7068e24b431e8c1508c61a3441288230ee61c64207893716e2124c24a8497127a2bdc49d807b1145305627a89350c1a24cc095894119b2250c32082610c4e0b54683863d12120fdc0578c15127a1b3c5244c158c3a30545bd882512761dcc279816304a9336627a893505aa341c51189371a3609843138d07018e2e561e788c689eb0b5468384f512863364511c623144524ae591870689eb09844848d07016e18841a3892d05aa061c063812b128219046858081127a08645bd893b0c4a24ac12a816309e613d42598599127215842848ab8925709840c38d07018e04ac4a0864105aa0d1c49689091a16020449e8621016e2dec49d86250eda208460a84bb12552dee0b68b95071d020636783b9068a0d2c011804b0102020c39984a1083a2d7a586c5b7161a2dec27a84bb03fa060260dc3cf0c4e231a5caca5104a92dc63678a849573306c3454a7b832e29ec12a4a238d7218f2391c43314e10d1e67b8ce885ab341c16a893b0a3e33b449642d589f2341c1308909107624a4497861f02da0b5449e852d0a4624b449c80410e460d1c3c987730eae0ea41278255032a065c11e823f016a056c1038a24868f13e416a893d0a5a24b429189390e46129c68384dd107a0ccc130890902da187c09589410fba209427084e30b320ca449a834712862df42318cd5082224ca1a3c6270a5a24b468386b7068e2e52391c4a71a0e0104130890902da187c41d8929125e0a4c15089430d6e0ce43ee84e109c616643548cfd068f11e4209893686730a7c14e87730eae06540cb815b02aa085c59787071646094a16ac261121205b430f84dd09f2341c41e821905aa24b41998041032e1d345ad8a29145e1fd457b89430e4617fc5988253052602bc05b89350672166465a83468e47341c1308909043213e40b682d5125a01040cb874d145228bc57b894316b61e3426e883d0666187c27084e30b320ca449a83390526095452580af068f2ae449b43398c46341c06382610c761a9430588c685ab0864130890902da187c27c8d0702562504678883b125224bc19b8527127215842538b6d02b605543918339053a0a7c1a3876f102a288c12985fb1646199c38382d5007e0342511c16d0c3e02cc05b8b2f0dbe00fc3cc819706562dc219cc5271272129c09589410ac20864130890902da187c27c8cf1144617ec598876b0ede2a5437887190e36065c27183390ba5288e09589410a4e24e42b0821904c224240b6861f09f2341c6788d1912860d1c3c7876f102a0b8452582550cca047c49b80b7085e2eec49a43478a4e24e4253812b1282158410c8261121205b430f84f919e21bc451187190e36065c26284e30ba600e41808327073a0d1a68cc38f0b42306a680c80f0e9d259e312896694ff0a8468085a1043229fa552caa50cdd345e2fb86649a2b156c68a48678412219c5388d158c86199a688c5a50b3a29c2687ca5d16f9284e1e78a128ea713ec30c85a10ea52efe27d8bbe982b0e3c3458c1512753416094821905c529e62918a7899f32bf41508a3c86730c9c01c84f9073a0ce4496852712720d1c18084c498230a3c16d4b9b8c6605f412c4a558cfe182426a412b94aa24dc095826f19f1231e1fd8d1707e904ae68688c7125a04ac31b863b0d8624f435785030a1224ec49c8d0517f609a4493812b0d8624f410c8a55126e2e6c4128793182204a46834c1182561abc4a182691a22249a5cdca5504d2249c09586af12862e6c608868e9a0b04ac361893d118e140c49d8509127212cc49686370c76295449b859909da0cbc6828934918f24b409586370d5e250c361893d04d2249c52a89371a1e09b41378261118e21f448482190252187415082e10f1228bc52e8d151a32346e20789329a330f3c1fd8cd51a2f046c04a80c29a2b0c9c197893b0b42344e1c785f709bd343e49a8a551a1709bc68789369a0b10246834cff8e0a1bfc0294cf3879e0faa670c0af07ed336e25c860e99b3102449b412b84da04aa474c5fd099904ae130812a8c2f14b4542412b918e09a44938a55126e09bc43e8129121204ac30186170c4618943138cdb128624ec49a82a102da02dc16e8a2b04a904ae66c8939121209a4493812b127a18f428d893b19e6250c3a88cff0aae17542c386a511d20a4c6704cf3825624f428d893b04d2249c1508cff0aae161c6824cdb825624f41348927126219ec33e85750b0a161c5e8844712e93366095893d1262148c58e412b8256343265ac3a50a1a1742376c5650b9504ae130890904d2249c52a8937025624cc66c8cf30aae1bb449c8cdb0ca6110c33e46ed91d20864678850902b232fc49d8863125a0e942e987fb0eae) (ReplayFast.packedGroup 6 0x363643886b910b1362e4af86b912a5362650689ed0d7a28126c3c3930e0e018436f87ed187208642d648cd855623326c2c44308aa302a6c1c58d0ca619fa566c0e50cbe2b326c0c655184619fc2c58c0a9aff1044488422d857608b254bc5a1152d297e2298a5e953318541828a989afb178c1bd85dc9af7027c6554d7981ca03e254dc6110ada056454d42b78aea1a020dbc65d056e06dc1414aa3896a2a8a6bbc269124135d620789189ae7245c20589109ae319741434d6f8ae613526b6c65f01ca0a123d1c54d0f4535ae33d8937088e15d46054d698aea19ea6aac2a10536242432e865f1816104c2078911122a2c2c22b88a09a3b27ec150891a9a1f3144668cd0f0f112f9e4e88d1d158d10de21b85e8947f16042b98c568e6b1cd409642d996b60b62401cbe70e5a1ae4311863d10062fa2437cb511699200e27c86b90c4614b4652851f0a62281c4fc8a0111c6129c0b68d690e9a35540ac89051006250414a8a3e90071ae445f865b10de270c04f80a7100633440d782c9058e2b5c1438a1b077605842514a3f82da187c253823b16621dbc38c84e109c60c9c51f89e3117e02a420289d49ad3187c5148a2f09c2138c2cc8327147e278c05b825505260a546b286a49acf0a4c14a86a71acb196c49f4d6393c6358620589a09abf129c30e816d09fe138c3ee87d90ee620846aecaf316612dfe25d8b7e91df142c4774a27944e065a6adc627150a14b428d89a1066609bc1308899172a10444ea4d5982da187c020833902da187c02087730eae2cc412a8b1f032e08f40ad8217040e2cba615c163185534fe2c4857718ad214e07288528bfb352c31e45f3805a17f2230c06508c10bd617a85f29a5f189469f4a9982b22a6216fc28f05bd31ee4038c7a998312f466049318cb6195c32c8930806b00d401b84f098b30e5c1cd84f090cf087443345fd98663162230c03708c117ce2fe85f28b3f0e4c2cf4c6f8c3a31ba54cc50d153124ae014892a9a3713f46974d118726344250cc61f1431068630c81a0974f0e445d34cb38c2232ca187c2f1061d04ae315812a990b27146424c839372320a648c8ad192133360c3805a96cb18d45b2481d8b1220720a1c631028524be2c4892e925b145c4964cb18d6e0ea2040c52d010131ee01b8ccc98eb184465844af8c2631ea120c241095d024e11f80928f2f18443cb4b4f89fa2d3a623cc75153924a6316892894c71b3c563432d8b02298a017c02f06592f4e6238bd28da3346c36849358a3a24d24b1c0a912c530de0518c36988f15f46234c498af231225e8c6271691119647a8464926324c45e84989937e26225dac65d1769201e01b8806866b00dc19a4333806e0cca49fc07b127d1f6e4e380070fb5355e30a8cbe9aab140c10c8192925700fc01d892a9aa71dcc3004d4f880a27926a5c6231a96275c31389e5080a353a549c6c3152535463ab81929a9f188c5a94d4d83660a1a6a5c0a90c4623026a4c57d0cf52c4632382951621351e21e844900211f6e4e38011001e1f6a6a2c0a70fb511862df83330776128424c813708c1350e2be8680890304742128480961f181426a452b8a562c3a63bc68118ee19f26a0c5790cf534fe25984ed17fa151c6024331806e0cc269ec4bb02f213ba3e8c4fd094e1f4269dc3050c2a132a3f1c8b7014e1f8a69cc64f0d4e1a8c69bc2010b7e151c33d4d3587b2183a699c441085934c605080ab10012d3e30a8b4e9a5f184421a8b4f0f9a17a2696c0a9116d19be20780a9129d19ae05488ba8bd319bc2f4866a9a57015407c40c58ad22bf204dc09b018934a630c82a30b521a2a27ac6410ac213d2693c4fb1a4b18442b08cb8892b184424a47e38fc6027c45b4d238caa0a12690c9ef0d8627aa68fc381064934764ea86c313a130fe4a7821311ed12562b08495187d346e36786d312b11b1e4a786c713a934361f580a105f1342e3fb809f1149341e2b0889099fb16ec3524c3f8c22158467b44698c3a30fc38384690d1933de25384fb098d1b464a986d113d533c64a78ced81522292674c40913bd339e204895099b3129c27d84e0999310144a84bf397e632644e58cad8812272264cc40f080a27625f9c88b17e6223a63ac355072a0e5c0118344822702a445040df81be2bf2062c11301892a863098aa0979b11d432c86a6962308ec1458b31162219a2011c023064922be4578bcc982b0f3c2258cc897f726fc2bc858b13112f164df85850aea26225dac6550cbe315a0fcc1f903fa0542586c6590c5a31d2524c367001e004417e82fb0fd611e431683f48f2f190c2ae8666861f1b6c3cb830e9273144c64c493788b6161433f41bd83ba07542bb81bc926b16cc25c8bb8925f08ac59c492d89662ccc6568bb8925311e435e86a2907b16dc31586a3023a1a9241dc6430abe199a131c6b904c6288c2908531066513d627d8d18892b1f3457e407b80f6343208dc11b018501ee03d8bc48753188c28d8b0c85ab11e41fa83f70c160f5c06181190d4d01ee6748d0704c20b54484807b0542250c5118a4882570cbc0a1407b85aa341c41e807b100e339c499812b127a29241a3c6cf0c7904ae16a812b1286288c24a89368257339c499807b068e24b46838261121204ac4a08641075213d449d832f080a24d227ac38f14ae2bda1d4c2611212187409589410c82)))) (q (q (q (ReplayFast.packedGroup 6 0x61419e894f001a09bc5bc887f07b22f542088948867b028c13a402f959a00442bb802f140a2b340088577005e2b740d7800b000a2b340088d7101c2088446f8da305a6216c149865d097a02a4192800d04c207540a8806303f21d540c282030106022c54f816302c2028c5bc889507b20cf45ea85c6867b18ac502860f07b22eec5ea89eb133a04a40208a26805f002c56680110aee2b740d78d7101c2088442d865d097a368c0548803005e0cf469f81d50eaa2a7c31588d5001a0584051887711c2183c1a7c3d91776309a19ec293035e07540a881f9040606144188da4805f00bc566801115ba06bc6b880e10442216c0d784bd02a207e412b8184805f2b34008857710b60a4c09685c51b5e08a425d80a9035e2b740ea81db00c601a4043808b005e196c1418287069e274c4f680a3060b103c44b412d801600bc0d7865b05062b5c56e881d000a2b346d1880309760cf40ea808b0106021c0a8828701ae0b240548d1f001a2de41ec816101462f545dd83e1025a272c209888a825b2de41e2856104321424308812d060a1b6c3db83e487c3264c5ff8884825b10bc21a812d07c21b6e00680a316f20f645dd8411111d0f8634d89ec825b01c409f816303aa020c04580c913060d344b040c9886a10e42b082190a1203243e587d30f9e28a43ab87f5032e30e42e987090759032621a84330872158410c85090c2209540648a27032e1d345ad8a290fea09342e985cb005603f41d6859f0f6a024c39c812c84ab1424308815b061a0cfa064c02901921fec2e983ad0f661ec438486fb0dc62c8c3b88043079602cc38840c980521e4c3b982e11b6a13141f08709075a174c3f887f50e6e1b6c37c80430192093612a85f504991cde11f80930e26010c07e86fb0e6e04b2384c0290f661ec437d86e31646010c059824c867b002c0d7865b05062b5c0028acd15ba368c0548d1f1a7e0754041808b067a24821a7c1610d350cf648a865b001a2de41ec826f17aa35fc43d402f9b5e08a425d8add035e00bc031c1d502a207c411c402f800a2b340d78add1b4602a468f8803103a34fc6d7822900ca018c1688bb110b60a0431f8369070a0dec06b81d500e212ec09f8087010605440b1802f122a028c43d8275007b0d346bf402f8ac208642848611005e1dac3b7877114521db440786f10e361e244108665032e30e42e985cb05c21234014803d067a2e1c30e85a50d1a1c2423184170936320219ec98b13ae028c219889b0242167c11f83cb0e2100f606480fd025a1cdc37d833d008500be2b082190a12184426e834f12d6275c4d2861d1572028c12a85a51116217405b8b2f139200bc5ea803d13250d3e1a785f50c3a36cc126434f9b6a158410c85090c22093c12a802b1b662ae442e8cd107261694178834f0e16131405187c30f96220452e80b7081e325a6d9c0a3113602dc4f28bd51a0310444d14cd18056086455c83930b4a217468887070e1e10cc5918cbd1a0230e242ec0fd02123344170481d9a7e36bc11484bb100602a40028acd035e2b746d1800d12ee21744e6891b03aa076c0a882030aae347c40e816303e227d4034823900e2020c0458db70eaa27ec68e885b0c3a0da40518db91b6609526dcc6410c261dac514876d101e1e24410866505c21a2c21987091a2136ce44880b71b66276a6dbc1af000a076c68f865b159a00345bc80a307b236ce5ea8db2869b147c1a64d3f835e12ec0be815099a719742a3860f09ee0cbc1ec4be58c4a2f92401cadd035e2b3469f81af15ba0754002800b159a06bc56e8da3015236c468f8d9d1416155c111880311c608840708281050e2a7c5da8acb870a03e2401c95d13f227540d78005030e098449180a311321cb4565880319a6020c025480384c21cb449181871b6e2804253816d10052b2e14982a115962ec26dbc4bb02a207c411c80831b71334e310861f13c62804197851f1521200e30a826112461cb46698a070a12080c0cb8039030e36dc3b5876f152a1c6426283011b72280466c85a1081e283c40189ee9b7312ec28f815103e208e4045834c9b6f033412a4cd38406281c2848db702b60cdc4c3886d0e9a28a45178db91402129c0b6861f1662138c12a8b23016e334a6dcc74f152a1d345148a070a12061c25d851f02a2058c0f882390106022c6da84c506020d326dbcb6d140212ec0a8816303261d343a78a29152a131c6dac5ff0be2093a0fac1f50b8136ce448899908222732244c78d0fea12241704d3f83b6367469f4db1835e2b740ed4985930a2d126d7c00b035e2b746d6c22303a92dfe05b846e95bb2b3402c8add10b508a60bc8b7e8443002c5c08229044136ae07e8d869b5327dc50285611415369e32a8a6a9b4b236c46f88e509ea23726d1cd9b03b52d062c78b409b43236410c89ea9b3f17142e3850711b5366e2bd8d9a95bb06bc0058acd00b2015400882b915ae12f46b8865d022a2b740fc82d09b3b16442be80109b37163c0084d9991b2233c20388d68e7707cc39d4d979b2e36644f9850313e9366627f850913f9365e46d88df09f623723aac1af001607e40ea873b84460b422e3c5c70a1214344cc45c793ea142c4ce433f8ac2133a01ec15b007a0c1c0cc874f0eaa2a5439d84cf0b8e0cfa6cac6af0c9e364e33d83850cf9364648186b9120d363e2f385ef0ccd) (ReplayFast.packedGroup 6 0x184411b856106ba0d7c1aa859b138e17cc35c82db135e1e2c407834f0bd10e6604f88ae872f1684281820f0ad232e42e587d514990e5631b822186ba0d7c1aa88af072a26bc1cb89ab081208821cbc627072e0e641fa826104de0e6a1cac39507320ff43aac0f5093112ae25581488cc7052c0c0439b872e01ac1cc839a8c73047c02d45df99ae17421f0c5150cc508de4df83e1137e0e5c0358399018e18e431b82370f6626aa1cdc3f7067b0f5c0614237846e26ec1ca839b137e18e431d85df04061adc4e386c31386190436789af067a2534130891305421d545254639937e08dc4dd83950736176c29689910f5226fc31c80c7072e01ac1cc87b387ea0fdc1eb826101851ea620589aa8ee30a3c659475595761e2239fc2a11a1d17ce1cc8355073617ca39dc06b02c20a1239cc7a909ed1cde08f849e8e2307740eb8057013e2042384c16d04991bee11d88cc8db722241a6c35d06be0d541a64237846e26fa203c3f7015e093216ac62d05a908de36d81870aae26ec1ae835f080e26cc5d98583147e148c47a8261122608dc37d89c6846f01b4033839507320e6c35b86a90bc60b9411b46fb8a46198c4db861f02da1bec37ec20b051e0a842cd8b130bda28b237dc26912991be61cb806d073618942768c5909760602203c6db137613040c38407132214b41378c47072e019c1ca8345153a0c64025440784d20e5c1cc86f9134e33544d586fb080e26ba37dc06b00ce0e541cc86cf04de12641fe844d02791be6137841111111b6e2d188d28d3708445384663872e0e6c3128b888be70a4c14a89310d59168e13689be8b372c4c51c8afc869f10d41a743e184de22221e6c23f0166094a1a7c9a7015222ba1a6c0a3115d0cf613489be845310bc24c422181462222096c45b088e0042064c6c508a619f2043c28f0c2610d45334083851e304451c8aaa807b147c5dc402f800a2b340d78add1b4602a4401802f06d2010c25d82291b5e34fc064803d1192232c41788d5118a07540ed81510406155c68f83850b120dec0b18a8111be018c43b80710106021c09688e50c3a0a846dc824d016e235c5ea81f38822233a096c8d5001a196c1a78b78807b00bc02180c91b620dec2c48005159a06bc56e8da30152347c1148daf09760754031808304de00f44a7887f08220d344a4403d819209bc0d78add03aa010c25d82291b5e00bc6d8858900c6020c1bd8005159a368c0548d1f1a7e04b448a803d10f504b6064826f035e2b740ea8043097608a46d7802f1b621624031808306f600145668da30152347c09689d1112a0d340afc411133904b656e802f008603246d881af03aa12ec1148daf0b12018c137808306f600145668da30152347c096829305422ec432d889b13ae10441a689a28193010c69f8daf04520cf2058c0a31129010e0058acd035e2b746d1802f008620c4422822102be365c064829317621824058820303b609840a8855702c628141e681f30fe228bc4ff8a0d13ee186466c43cd83e6172a179c6130c2227320f9c9ff0b4228320ecca9719ed057e112858903b1032656e81af00862114110883110062b346d18d9703aa076c13082030aae281450686411a3227fa021c00b035e2b746d6802f001606bc56e80c917022a7c021822103b6038456540438016032456e8acd035e368c401802f00862e0454f80a911aa057c2c481da82bf236c46e84a7118a232441788d1170207cc101829306d206bc0df813f1b2e237c4208da5047201c404581db070a028c43b827502be1e2c3eb87f305c228542e9812902421c3c46c87b517760eb420188d682bf129c30888cb11a22a544078cf7098a007c0af869b0e7e236421a8cbc8193010c401800b159a06bc56e8da317620a0432d80e10442232446288e50542075410182251b49010e0d781870162088c0218bb10c120542058c1af15ba0752021c0a30016010c01780a9035e2b740ed8a9f030e0e142c4837b13a201a444a873b081e1a6c4f54043830e00bc1b488030152002c56681af15ba368c09f85c503aa076c10180690aae0e141bd822302a21824141828701da028c39d8ad701ae01c4252804310fe253c34d840f12a5010e14981870b8a365c05886110086131c3e987cf0f261d5c3fa82e103260bcc52580c885e7224c12bcb6d10f5032666e81210be502c644889cd081e1a6c4f340438086224c4e7869b1805010e0ad8293008621ec48a840f0d362462021c4a70c2205b402187890f161e343c78a29152a203c5ad871b1662093426281971866174c11f802b06761b6a021c61f02da13d425382e100861dac3eb874f1662093450c84e3142a08fc01580fd0b360bcc6c3404385c205b42538611152a13141788043145228bc598824d1432285411f802b01fa0e4c5124043894e184454a84c505e2203c16d82e10c3e05b427a874d0fe2065c61985cb0ba600a419d859b0b46095c3b8877307c21b6c021848d0192198c21d83cd0c01010e0148665197a17e437e870f0e2202c402146db85e2184418786e9019232f21f0c2f10c2217ec11f866501920c3a12bc16d1662093411f8daa844707c40c2402f835e2b7401781da83f3158448d402f95ba06bc00581d5044606bc0028acd002212f40a8885b15ba07540fc8d7101c208842bb802f0cba368c054832500c6020c04582570eaa)) (q (ReplayFast.packedGroup 6 0x45618d84da81d304540744a578432168460982e089c3138452b85fb166135ae3618a6c9a9b09bc5af4a578b42140c1c784e114ae2862528c64d0df629443464cbd8cfa364c33d84470aea20a2270c76d10421dbc38c816d0a0613841c74b218c4e2bbc37d80af02c60fdc1fc83330c1a2c8241ac09110692d8628481590aca31ac5b084ce95230cc465e406595220d2c1a48005062a01940c04af785421684347882510461dcc38c8af681c7038c6a683989abb1b0c6b5867c8fb31b0c3ec4d5b864e33826a3c3d501d12ef60b68bbc9a7f05b437d4d2f9986093a65bc15b196d347e52e8a29065e2e84688c0af19f507ae0f5824e99f718c4126825102c617ec579868b08c6166439c448197422ab4348848099ef028c4504b7589662dd461747d182da1f42671c66113d634843ecc5230fb1336628b84b31569335e015802d049933460128322998f082c0414cbd8a2a32f2644c641095e3442390c20b18211c765178a29054205b45988c970e12286411e823f021216a405c871d0e42322436f4cbd896632bc0028970996f0c342654c97945229746ae490985420a6c4844b7996f2274a644c70b042e30e263fc67d0cf61e8c4df4c59828a0c822aac4b50aa9311e4ee89df187708645fb4c0388520f62240c48105092ffe25384ff18e92f561a688b0890f121c16e4685894e27da270c5f70d0a13825d2c0a311492e4605188b49713028c4584b81814622fa5bcc61513ed161e3618a930b0e1944329868108b60c7a5bbc447063d096632a867a83070b6c16e82170e6901de03b8734809309640c14031806201225bac57f0a4a135212cc25902960a0a0c1c259050607dc0c14b73991206925afc0a311792d7605489d296af1454697453f98fe14fa50dc4bb14352d464eb861b13912c764d1861b13292c2605080ab18612b765bb8a0c95af009c26b4a49828a00445244ad58cae19640084acd804e1362565c65717492aee340859117ad2a7e507861d12452a76504861b13bd2a5e4f8861b13b12a06507861b13c529ae48185890aee2622526c9bf117929261cc8800947f0a7410482da945b148c2fe4a278d6e1ae44f54811828a2042512c8fb0afa0c7a34bc60d0d2e0fd250ec64f19c5286e0be84f2809301240374a15996e199a1e1cb750c32187448e406580ca0f0a4e3cb730c3a186c48b400f8cfa364c33d88c1001e241a4e1c64f0d661a8a224c43d089126fe223845b131126ee358867c936f0b1412c483187ae183a224c449106205141cc82fb148d26ce18e8cf2900b05141cc80110fd50c7e1cc81450022201218ec31f063a26be1b389ab8732004417c49a7846a0ef45af49918b6e24a24b2c0110f792536019803707f51186230806e8e5717bc2f3872a928f1d4453549319396114c45849138cfa15f4223882891eb0a4c35348cd919a362a469c9fb0d72279a466c6d30d7627c2444c88916ae283a444c6af0d7227ba42ec9d70d5e275242dc2131919214e2db84ee83cb0794538484f95aa065a096c64f14d5046e08d83f480030004096402f800200ba021c00100852076000881c909700046ce48458002366a418c0011a8d200e00088029023000452447d980022c723eac0011875068e00081a28023000400847b780022a7a3d9c00117211eb60008ad6844b000411247a980022c2239ec0011439043e000810e8573000415c406f800201ba39dc00114351ca6485861f12ad003e223857d0fb5001e0008b9f001e001c1b38c308e2315ac21d46f987aa2fea36dc02707d517ce1f58ab1198d177e20789468a43148428f88ce8b4719443298988891b0f5442944558be2179c22a44898a12131a22ac5650a1230321fecbdb089e10fc4c483e18ca235221d1c52316e10e6e2cc8cfa872f2d4466e43958d9e356a1afc6550cfd0d764ff89e1133e2ccc4fb435593a622f422c8a0a869f275445f8457088a315a1a6c4590886115445742df8bbe0b82168c745168908de07781da8003168c00088d28443084c2b48cb8830b159c2f44145814e22ba036c3a30ba501ae10c82da80cf15a43334001937e08dc134894d04320e54110800111ea019c4e1828f04c2244c03589b707c20d3c4d9406b84d2253411083950002019c4e188f5051e098448982370ad208642818397138e17cc35c82db135e1e243c5878f1452203c38d8b310bd2174c2f685fb091a0b7a033c261046e019c1f089b70a06088435789c70d8a26bc134894d043201b4035891305a20a84154893f069a195439d88890cfe04a42ab87290bee3462033c2210d5e271c36289af000223d411b8269129a08640c389b30a121594130891305422b144db86f90a3e26441d285d30ff61e4c52586da80030984110800113861abc4e386c5135e08dc134894d043201b4035891305a20a8430e8067136e140c0b682a90b4224fc32a8285028a26cc66c87d9104212220a2c16116b9019e11081870c761be2000c1bf046e09a44a68219072a061c4b2884b00da0984489839b09820f844db81850a0605b40338a7f138e17cc16d87890f1a28a45ad8b31032630e411e823f028a000439e4067909e0d74035806706be0d5414588af127e027c05387ad102208c21cdc269129a09844898661046e086403381870b8a01b411c884f06ba01ac1af83551366164c2b08611165a24fc38888ae869f) (ReplayFast.packedGroup 6 0x1e2c2b3856914521dd440788ff0cd210cc5f8853f8a7e01ea5f8cc9b11711c7630984e10a06168411088e711422fc4145871c97e3228461d871d80f6010c6bd418397e22252080cc8b05ba04040c143ef85421e243c68a29145e325c5ad870917de0fbc38e4c9b8086326a2c3c4a70ee10b46281858684430a3c110417385a205ca40dc219103533de3648cf69a4f0a3c67d4d03889e19e267bc743089e10fc4c48bc51a05338e201888c9857084c3764ba78ad62e9a062c28f0189303e21c879e97e3028c45d4af9886619a23d0c5a11a4d161e30a81d982b215940ec44db854233da192c0cb15dd0c7e0b186fa80cb0c944f6832500ca07f613688d882af04943834065864a27b419280650b0e05644f3815302ae1a0c130891909b6061c3d089ef19c61f6427089e90c4a301428a84b30af2162c18f81fd00f619343df8789100728a452e86fb18561a2a0fec65314a62bec21484ef1a460a1c0fe86628f43082c26d8d4d064a223c4b98859135a184c1478c110b361e243c585570abe15c45148a5d101e30145be8ba313d2105c3848d870f55161e40183250f4227bc47d83db04c2246426d8d4d111e061c03d823b116a161c63e89eb1b4213844f48001199a047c170878914522bbc37d8a17082202bc0b189d915f2265a401c3250f4223ec5f8880318f92fc619288b48f430c9463e8d4d064a223c26d88b50c82184c47d8261123225cc42c89ad005e01ec145823b0a861e82032c68307b60c9426d806513de184c3208bf100f60a2c6d58d710416303a29fc23b0a7d36ae1928dab18f9150e40685431452059437d4dab864a23ec34183db00ca27bc5f8807b0516353444784db0c82184c4b98859135a04fc13089190476150c3d0cba30cce10e421987a11b031e2451487750a7f14fc57747a18aae0a2c0c3897310b226b416d8c2d19161e9c1018da114e2075c2ae814f0f42279a2a1c23b05161904406881914521dd452e879315de2cdc62d8af504f62df434587a7012209fe2a1841904fd2fc6341832509b60f6c03289ef0c82184c5f8820b0e420a3c607c0830f16279c40786670aae15a44f5852315c231f25f8c325116a36e447d44db864a0a84243c91904c227b2192c40f1a9a225c2078d4d04c221ec1368877090e136c43a8d8100f62264192889504320f6c61b8bf105c21efc08f8879199a000607b84470002212c0d881da97e3138444987891452297457786fb181e02bc0b1888d15f22fc26c0c6831a9a098443d826d10ee121c44c8875064a225427088931b8e0f6c61b80a7100621e40ac889112e236ac5f944db9b8e121c6df82a105361a0c03d826d04c2248c46288a10526348c07280f11b6636040ac8d1c804b160c29184db167207740128320890f103c2434dd391ce3746450809f1b9f00bc65544879a9a225c3308d4d04c221ec15084869b9b0a3c6e5c28b1b81371e34183db1b8d36c66d888ba85df00bc1774dc9916e1f8e01787e29b8f103c6df8d4d1b8e0a845fa4dc780ca36fc243cd4d1132184c43a8435090e2264147828b10f2192e325807a9b8b0f5c05f83f8956719043c4878b14ba203c34586650b322aca67dccfb1205370e0178c63813e318a67dccfb1179370645e890319f624fa5bbcb7710e936fe6a683049b770a2c49f4cfb805e0ffa66cc87510fa0a3c5bbc8790c9700bc61b40659b76192c5ba826d00c92dd61508261123101963258dbb00ca353466c82611232236410588b517e6104420289971b7e0b843df80cb019e01ec67d8b770e9a13840cc89e90a122dd44f34dbf932e1e243c68b5b19f602bc066819102c605b457c89e899f72974514870913d2327c67d4d8b88b6362a66cc8d9116a23ec2c389eb1b42098448c84e113d22fcc2088405132e327c66c89e70a1236fc17080cb019e06643a68a2914ba33ea6dfc7890f1a28a452e8b5b19f603340cc4dbd832606645e18169125536ee32589ec9b7300bc63e4db784da2312234c39117861dfc2fd84689b671954691809704c2239c5d88caa85df229c04f80a705dd36c64808daf805e004e04f80a700251f2644e88c3005e027c3e4477f96462f0a00bc01719fd0f865ed83e1137d192e20780648c931934324864b05221dfc3d54dad841623ba246c447091919ce3398ccc80cb353403288951b4624de43a83258d8624dc5eb845b0b0a1a02032cda31a9a223c5f9840d110a09b46d5826110ee189c2e2887b09c2224c28f832f118e183465784f317fa0014032835b064936ae43b826110f62dd46d2c4e111250c96192804b010a0d126d1cd4d112d3676149829b10fa1954691867b0cfa364c21187a31491366e2c88bca9b17162c33f4d8781661ba2690c6550cf91a6e41d869a997b195465e4b9f8cfa364c5cf4b778cc2348432a8b769af3111c6bc4b9f973e117249bc6c3126e19f433d84470aea2922633c45b0b2219fa18dc52709b6135418d8c669a2715b467c4bb78b4228bc52e8d1296ef19f45db8d9316ed2ede33089eb1a4235a2243cba3101a206452e8793090e2df24bec0a3113d0e962838565074a25f205ccbb701710e461c983910d1d2bde30882190ac2166a270c2a109c22bda264c4c90bd6133a074c28301d20a1a5c2ca29192e2e14384498193020fe2688caad065e34426b8c721186a2502609c515096618945fe85791809))) (q (q (ReplayFast.packedGroup 6 0x16c482844108a2315c2bd8c04879722fc4fc84b30a2a189460284d70702009c04f859f176a25c440e860f185e165c1b283d8852300ac00988e303a20e7c1308923140e086414882e10f1214fc5148a5d00f6193411d868d142e118c4f18d1f0e590a460158a0711c6142430a864b03a20e7c1308923018e08644e0898710da0f6c08f8121024a0a443b5876f0eda287c378882118ca133c0aa854100f6016c32682ad085e1c1c36f83cb0486130c1f244cf8a120864067819885230a44192807a852314244e0898710da09dc2a086890e9a1d3c52e8a95099e158c2b2864905221a2c3be85a50e15133e28486150912133c2ff830d17851a266328dbc8a8322fc0ac85408c9700ac341801311c607441cf82611246281c32589f9080a278c617872c8c97086416d878d16b61e2452e87751452261c436850918ca14fc03d864d0476316c37d8aef04f61a340b280b30dc114fe45f853f0aca15022cfcc63117d14fe45f853f0a83370c482453f8c2a18940ac853f10de2f2229fc5090f1e1c6c3c68b5b0f162a5410c8159185615942cc8b28873f0a845f441d18056074444c4393980a2fe427741d180562e020c1c23b0c9a086416d87890f161e3c514877514ba2a5438d8b870df62cdc577827904f61a2c346816503a2106404881830ac615943754183969a174c0ad83a7073e167a015c0130056237c0c18393051e0a2c480807b0a7736bc45d43938c261374130891f07262dfc45d82a11372219432086670b36082c48085431b5e01ea1c9c2a1117625fc4dc88650c82184c4fa8393171a15ac2ae89011b5e01ec2a1831f0cd21e242198c8b0f4e30b4641439385421904309866719f2166c4068813024204941038a2914ba1f3c38787070efe1a2c3f7830d02b616ac2a084cc863f08ec3208a290eea297459b827b0d162df420c875c8057004c325802b063e0a3c29d431f8726184c26e853f04c223145bf84b30a2a190431286670b3620341098a2914ba1a2c2cc87c909de0c7c03d453f91a220bc32086131082199c406881914521dd452e87930d160b6c16e85a504260874090806104c21d2446287c900f61bec11d817584f2051c0ba43938542042613088c480571904009821900560e341c9868914c2208c27c85090e3626c42e784b30aae1352015c64b00261374537853f051e0a2c03d826100562dfc1ed868309661454312810911fa301426b858f0af6009c1908bfd185e00dc202883691fb143434188f1185e23b620288f8906f22cc402802f013e0d82084c4b30982190410c861300ca120c55c85990b3a169427684ef02c604241708121024a20cc2578665086623cc648881d013e029c17d483390321d5c06781968213190455c85a50b3a184c3c4878b0f1a1e3c5148a5d101e2d6c38d8b7d095e19940cb85d3086600a401f804116ce0eb408487b1049a24343cf47e395720b842d28121024a23b464484330cc900ae178856100550bc645b87e311f900ae32082190c26142455c859d0b4a20cc47684af0cca10cc17882e10242049464882ef191200ac014802d14f620da178c5090c261e243c58a29152a0bc43a58cd7106d1d2e10c85090f1e1c6c2e986130f162a5461e878d16b6190455c85a511da199421984af0b3a019424184110f561e7c3d2874b0f62361c62f83ac91db142410c881910261e4c3ab87cf05c230f40908125019e065c01680610e9205dc17bccb905e30bc417b84c49067142410c861311ce23b44198cb9095e199421987a50f56361c1708121024a1c3a6c3c5090c261e243c58a29152a095461e86e3016608fc1284cb9901a206451487930eae0b846328121024a1dfc383486f90de337229fc6410432184c16d87890f1628a43ba880f018a12bc57e86690aae15842198c0512ee23f4130891b1b9214fa537c64b00260a6c150807b14de0a3c60bc2611ba529be150862509ba2614130891b0a2a29bc5bfc557180929be15084dd130a246c25982190c82184c341866710321e4c1718a6f0a1a24446178ac3880a245a537c6410c26199c40c8757197216640678ac309dd26162b082190c82184c33388190f260b8c3d388130f9e1d5c15182a10a1230f40678197005a2612325c64b143309bc43b464b8c26004c26d826f14320a3c14588790c9621d250cc21905b61e2c4078afd0aae1584602889089b70a8413084db10f5004e00988e3140e28042708be8903f01040cb453d824a1e9c01f878d0e4e2d6c60b80d08027004c29e88dc8e3b0eb42e7453d91be2344465882f0c82184c137826110ee2314150838f104a207c3c9880f018a010c29dc28b0f9201ea021c641095e0a843098b13147e0b743348d15043a048439140138e3a27f44bf89b910ca09bc1308895123e22ec065828f0516240403d80430025032e0b682a10c82184c032848314de322c16e87a702421c3c3ce87c701962dfc4068afd0cd210e4538853b0a7a1a2c41288230ee61c643848a1909ce02dc282832a96ff28a464b8b7f0e11032e30984330cd2203451480cb0e1129be32086130f121e2c5148a5d192e203c384868b0cd202dc05a85a7087210cc5374d7b83ba076c0d6823896cf00fc0208b6694c31a245308c328e3b098438e891d117235ec147828b11fe326c03d40e381c619741cc4d7b854225ec4da82190c82184c589859b0f12) (ReplayFast.packedGroup 6 0x155c63c8c2882ef1c846e582da819f27fc25988bd137a21a410c861305260a6c15082a3054a24fc6e0828f018a15a46b68819102a1e4c38d87a705c62d1438787450f6a033c27c817706d226243d184d482ef14341d685cf0b322f7461240cf90321d5c41980cf18c205da265c2190c82184c009898310d226f44fb8da90a1212543a587e2892b26f414d89851a4e24fa248c3cb127501de014807687df004c44b801316bd015e02b87fe8603004c505801306022812104c28f051608244804301802623842d086130026140c11082b71b810bd630987a70e462e8a15bc28b187509660098a0a841336bc49e41a38c2610e42b58664832b235c270891682e7168469282190059055e26a896d0b1e15ec0a241558aae2d3a0a0ca29176e356c12840fd8242055a016c4fb0b4215843208afd092a1e842e4880d043a08241c68a2f14ba2efc345802d02820a840b9401384da004a06aca010b362472009c065002603f42a080fd01aa004c03283db11be1b141378877032a01ec14d815510c62f4413088dd11ae231404c823b18010556362819500f6237c2328a7d02aa23720cac65518ee19ec6c9843f0af230820aacbf70426177446140fd81aa019400980fd113a1b142298c73019103f606a806500261b1407e807b02aa0a2444e88c308a603243248d4318e1055603280130d8a035407e807b11be05541ed8261118a031c330889d0e8e114c31c40fd8caa060c07e867b0cfa364c21f873282ab035450c40fd8caa0964324857d0cfa10fc61040d580ca004c36280fd10c603545a48b4b0a4e18143148ab502aa136c064897482ab1b1433e867b1b2610fc2bc8c49181600441cc814514fe1fa206ac01300ca1b1407e886301aa031c0408d9707b60fbc03d864d05360554144864b08a6032434086510ca6155c5e982191a3223fc32481a310960e643f441558536193403286c510c60cdc29f8615056e098439a886513fa247c253823b02da2cc43b5876f152a1c543788719196e0f141e382f517de277c0aa8c3d064e189c1fd84cb032a155c1fa830100721a0424883f28e6b0a6c326821918760b6c430897b123a1e243c6878f047628a43ba8b5b0e362e3c57a827b0df62bbc6328b87028e20d229fc9f3187627d215bc20b0536019436284830c2a14fc4fe82b708a61a042ab8ac50d13098448f453f82b2082c14d864d187615943df8a6110c22ae43c4878b0f1a1e3c2d2877514ba2a2c54a8b5b0e361a340e68c0d0332174c1b785ff16ce041413d43ef8d8a19540c1867d0cf6364c21f87330afa1a2206ac01300ca1b1407e886301aa2d243ec86290a7d035603280fd07b60fbc0408c7b01a90fbe009806501fa1cd4362873d07de192a39ec07b0d8a218c15b83ef8d8a032430180a30c7a147c13083ee8e6b1b1432a81830cfa19ec6c9843f0e6615f41378a488e6716542a68287012e03a207ec065002603f4396c3db08ca1cb42a0c6c50a81119636285dd09b601ec4ba828908a6032461186810ca6162c232472d8d8a29f426d807b056e114c0648c230d02194c2c58c4907320514008821917ee1fa22eec58d0c922a2439e84d90ca2194c62c44db8caa060c26d42b7917630ec45c40fd81fa019400985dd08221b14455845301921a0415b86530b0a0e640a289648dd7285c45946e18caa060c33e867b1b2610fc2ba86898732051405645dd80ca004c36285dd0dc21a2403d8289115623c422980c90c92068c3408d430ca6212c1cc87bc8dc3267410c8999108e25842e380fd00ca004c362848304c224441508b130f121e34514877514ba2d6c632868900f6193411d8c5b0df62bbc3468a1704f6059405984190f811a260c188aa8c9725d4324864b099f19f4267867a8c97194432988ae8c93113c2c8868088470a4c48486551a460a0c33e867b1b26108c2a68c0a8bbb104407ec26f01f9167e1058ac50aae19ea2a0c5230afe1cf426a40fd802624dc07e44cf8afa133a07ec06500261b1413080fd14fa14fe13783ee89b719ec33e8d930af2133e21f88ae87df22546d2887a81fb0984009826f01f9060e2298d2081fb171c03286c5112a209c4408887110a21ec4488d9d01fa21f40c1828910ea21e42298abb019103f632a80c910e9004e032801301fa09bc44c80810e5907ce1ca89e28203080c2ee40d5877214b41a2834b01aa008c1bc873281fb004c03280fd15d60404040cc7b0101040657581f310ed03f6009810101f90e7e0908a7081fb03f4063806500261b3c1cf852d0102201c31e439f81fa09841f786270666031c1cf828f051601ec20888ab11e200bc46383d71951130e3b980af0e110e7e208839e87df10442028994879722e464d88fe873f266c4c7891112c2211c0654347813e00bc148c0a70fd503f603280130d9e0f6c07e852316e20a44312826116922a42148c01301fa148c0328b71066a09bc0408ce3110907466da84e281fb004c07e81018a3618941a3806481fb03f4147828b00f609bc5bb40fd84c2136c032848304de224c4138881110e21ec44884ff07de0b6c16e8c8b042e040439a8b7d01fa20943b9870880570484634401383a200ac00980650d060f6c1cf826112460a444fc84c30f1228a452e83cb00f61934637868b0d1a2a442cc84631641130e34189f9018e281c471821905c2047c45f83cb1ae2)) (q (ReplayFast.packedGroup 6 0x5d2087c8bd08a621ac32a8cfb0cfe06fc57d8141026e03b4087414188a6195433f81410c620ffc25d817914a613dc66083f10b2a0dec24d41478f423444231860d18aa1a3a0a0c6310966146452986f909a9026616183ed008e055c490861d00ca0a841f7802111c226f44c18869008617144ff88bd08a610440a0893f0132209441187930ee61c640a38a1115de316c37d809f02de05c4597870f002a1e743ff832b07c21d4c4fb4141917a114c2d082a10caa33ec33f821316d6050441288230f261c6c17085cb0b9e047c27d839d04fe27da0a0c5a105420e3c34785fb08c612345fd89f709f630ac0a087f087c3308c2c685c914aa0b460cd87d484ff09fc5fd42c3808e055c29942c18c3a28a452e8cc3142d055e01080130c3a36da023c261092a008601083ef008e019405fc61d1ae9011e01083ef00861a0c023861d0786271c4908cef0a3e35fa023c02107de061c06382d3002609d2010c21900860fbc2e2868305a6098401086190c3627fc05f804713da1b642088a4b0f162a5445e83e112061154212835c808f02fc130802110d618644ff868315ba186c1f782190086198406383db008e055c2298ccd023e1cec170817f0f162a54160890308aa10441ae42c190d61cec0bf83ff097606ac0a8415784c222f2023c86b0b8a0f6c32a8046817f0084130861913fe1a0c56e804307de17141ed82d305260a6c49f865502ae1b643a58b9e80430084032826107de08640218661018e0f6c43582d10c6602fc49f864d0a6622f42298ccd023e1cec170817f0f122974346868b08c61664614832f0e7102fe168826110d6019402183ef0b8a1a0c1ed8655017e011e0ab82c3058201bc45e84530e7619fc67d855715f61094023899f07e618d44fb43f382b221ba023c63310d60eec1978ca709362c5427b87230c1a12ec17f8989155a0c5402383f2884b05f41ff40bf80861954168863304c221ac03283ef017e0b0c160806f117a114c39d867f19f617d42598bfb14a635e4212807f093517d60df86550cfe155c31985c507b627dc0ac886f133e0ffc04f84bb02fa1c8c529859506b20f6205fc3ef04c2010c16880c7017d0b46010806504c20fbc10c80430cc2031c1ed89ff05a224fc04c88250f2622f41708453023e3332168c26113fe019402186550bea0b4445e84530cfe18d65fd847309190b4610c89f705a233ea2fac2610a6730941f74021853624fc010829300ca09841f780430d0614cc0abc633018e0f6c2fa84b302ae294c1eb83d5015a2fec56645f58caa0a0c31985c513ee22f42298d6d0cfe155c3d18afb1312319c48181bb02b221bc4cf832f09ee12ec1ff45338042010c14983ef018e098405fc0bf1179027604e8c02817f348c04d8b9b07fd008614d893f052601941308533004101260a280111861008602182930042098410c8655030e18d402480bf0182348c4ff89f705a2240c5d88ba9097e1ffc52980a71a8d0086149806504c20084299c043117a055e32a84531ada362c611898880431f440c3833504c2171429989ff00860a4c13082190caa348c4fb899f05a2240c5d880970ffe009c0108348819f2b5c4b640438b8a010c30e80cf124236dc06785c50086187449086830786248c10c8157121224fc14582db0f16203c6c7872b0aae301448d41578b8a010c30e80cf1246179c0ab80c51ba5055e30e88a112421a0c4e383c30bce17141ed82930d0e35b42fa8d1d0a2a12cc61789110a1a08840ab88e68beb18742f785f10a121dc46e940cf84c2033c24ac25d11c1033e2e280430c3209844ff8a0b0bea179c1ed8219117a033c49f829b0516031416d89030f121e2c3ba880f15ea363c0ce85571b5212cc0538c7909b21b7419040cf84c217140218a0b0bce09dc06780c519f5033e1f785c5008617bc50582190c32179c24a8dc1019e15a41478b1a892b0fbc2e280431416186424a89f68fa310441f7c7eb07de18743e8826f0fd70fbc30e887b0fc7098444b47d184be24820bac23b0c9a05d437d416994ba28a42d281691a5d106e1e4841a8d37081434d477d841e1f8a391c4b90fa10e361c6877c83b3083c0ec40298c3a1c8a00bc029002d138630c84e08c73187c31c469b851e1a6a3f1c61516c1050630c81408fa30d9466947c18a1635623d0c61d1a3d1dfe30c8b7a8efb00a45b341d989fe07623aecb7513e11d2e32a8c7e8e931844593473d85622e3a39ac619176d1c8e1558a50802f01cc00b46fd8c3a1bf2331cda71979192e30a8cb68c7313fc5de45dd8c421f4219fc611067d174632789ba8b93111c6c1453f896e2d0226dc6351b89132e3118a1c870718bc4db436d8c562b2a180c63314350a9619b8d9e85470e0c66841f783ee198a13fc4730935096662783e4843b172c2e8836d075905de01980c100dd010e12c8013008628120a3c125043a0b82021c3ef0546184c0628177030e004c4c18869137a0a9449f828b04ba248411d8747024204940218a290eea09fc37d814715e9010e3c4880d008509fe11d864114521dd452e8aef04f62bd45be868b055a02cc13f42a58c260a8c062801319f50a8e0bb82a10026097449040c5851e084c59580c482ef004c505801302ee2812104c209117505de00988e107de0c0426582190c26004c032848313fe033c0bb878b101e03146e0828b15fa) (ReplayFast.packedGroup 6 0x236447d82210f1230d20d0c28b0d060b4c198859b05a206821c8c0c704c20adc1e7862718360ccc28a84b30c1e197432f831d09ad0b463128515096629f427686d70bae3012161c629079e25341998a3519aa2d9404a841d0cbe33cc36d860f096e0be215bc501132e140452d41a18d06271c145829b03423144687878908ce28a448b8c8713b9068627d899681ab0f3c58a8849136500a6136843b0546026406a893f04c2161c145829b00520b440d0866a8443187440141a184320b6c3c6878f16b61c6c0ca81a11221065610c84b30a2a1894020850d032900a6145829b0d060ccc1e18221005224744fe823b04322c4c3c48a2915de285c05783ef12f228d2014c28b056e00a2110c6830786148c1d182c30c0a1eec054822080530ccc48f899d02da102c0148635188d06560cb81630725035621d82a30132098406a828f022628cc0ca83cb07221f221d3c0a9113d0e46270840b0a160e8c33540d58d06035416885230746115c16186050f7602a444e822184420dce478840b11f10886320820b11420a84589878914ba2df434588b90542082c589878914ba0e445148cd70f1a2d6c3c5880f02da2cc438485a70dfa08fc57680b706e6105c4ca896f0f4a141463640d581aa06563128515096606520d0c61d0649065626b83e707d20f8430740d58c821a0c1e180d511be237446285a105421a2c41287931626084c3e440d58cd6190410c80d5032a266c47f891d0082143458980ab01421e343f48b5b035e12dc427419589c2206c4738293015602843fc8bb10a7e197432f8c0a81ab086434183c30ad206544cd89b512f6247406a850d05422c4c2f687890f1a1e3c5148b5b0e362cfc2e983a7178506562b482190d060f0c199864109c2140c2d081a1122208842e584630bd61fc466a8a2f07e2065231ac46319a910ee21d809917be004c30e82611ae910ee15180990db224fc145826d04c21be44c988d5122a18d44e883a308751be634180130b920e8c4e346d984da1a0c13086d911aa004c22b85c88db31a0c34383a30d1f271c009843b13251a1e2e4891513a218d41478671867e23da31ac2190c3a29fc19289ce8b930084009861d123d0a963c482dc85470a8c1528559815222fa151c2a31a5a0a92151c559051624fc151828f04da1f22151c559051624fc14782a5013209842e482a30c6702a4455841311690c8e36d8d0c8547031c60d83cf0c22190463d81130152171c33582a10c3a20ac453889f115a158410c8ab90b4a32e4332842f19e61b6c05082a306461f941c081af03b517d628580a9081222d22e4c50b081628ca2acc5590b1a0a922cdc683138e236446b88c508ce1cfa2c6c26d0b0f02a444e4559854a28cc2ac8099054a031c13085871836163420985188b1b31ec2c645878a02161c168858d8cd62bdc0894587815222e22acc0990c22190415280c709ba18641998261183615644b088471222265415080b70e121dac514876d101e1e2441086670f2e1e9c6458ba716f9156604c85538816142a28cc0a91169142e05488b28a03104c27dc40b13b1137e308828f1a250a9615284df0c3a30642ef809889eb103c4f344df81320a940098bde896b104c4e5448d8c220a3c2b68c9c8877102c4e442a584da026434182a508ae10ec04c82a50d9e031c0098851134a25ac4c989d5139a235463d804104c21904308815b0a1624541508967139e1f04205816d104a27245be8d290c4e118c1fb83f5015e0f141eb8a7b04fe030c10b8b2301f61c1a21dc099054a1a0c21d84578d9e09844b383c28877026415286cf0026264c46a8c7b04c22454150804112ce273c58f840b0e9a27245148c970e12118c67042a5854a10ec222c02100261874344443b93aa273446a89d10c2205642b0821911ee098448a8397965a24cc19fc8b1060700bc4b142a589060a942f385f10c3a1a24010899313aa273446a8561072e1222152c013134a25ac4c989d5139a23544e882a50c8218442b08cdd0e9a1d3c52e8a95101e156419f8665060610ec20b826116fa0a8448a44258d062d440108a9c87fb12d46b743f18652168428084de87df08644ee8325122d0f86305865d0cbe0cee18e83ea864b190415084b30a2a1894589878914522974345859909de058c12785ed16fe166a18fc20b042e2dca168c6cf12cd0b0e3678a6c84ff129c6a98b3083eb16145eb417982c62f92071c457088a038a0a0c56502b21e2c3c6878f152a2d6c38d84c903320cec2e94099813202940a041758c22187416d859b0f1215ac2ae831e82af29fc10c84f5123505061f78b89013100b630886190059043e27f858681330fbc572404785163362021c553029e12fa010c02100860fbc06385c50d06011c0ab892111c2187403282c3013218c445e8453021e084c48183fd02ea19c42be8591131211cc0bc410f8d0617141f78043008e055c01088e11242187403282c30132043c49f82a1028220943c98773064a0b820bac67f02ea194432983ff03ea1f520a0c6830b8a0fbc0638043008e055c01088e11242187403282c3013222f4087893f0c9a114c31884dd05420ab4345868d0b32118c0a0890307fa05d4338857d0b2226240bcc3d5085a29641fc41758cfe194432983ff05a234f20a0c93f054226f443485c5037e0a2450887470f1200ac51487750e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc145893f051e1a0c13083c3002619c205fc099005200d40168261017e23544e5891502520a8430e82dd1a1e1e243c584631452203c3d089cf16621214576402d805200d404c80c7044200b4145828f041224fc06280a9113a098408984e107960cbc60d40c58132031c0148221005a0824010828b127e235413089150d0e0312016c029006a0264063810f005a0cbc1308c1a805b02640638029044200d4087815704c200b20abc6270a4e2f44509849315461122016cd97005a055c3354173970a0a92087c2b70132031c0148221006a1a0c46a89d1021e273c1308915185e031630e80c4821f29fc60c4035864a00d42fa8098806b00a4192810f162e05cc01a88e305160a3c3e4893e806b05cc0878261064a00d42ac406d8a1201b201ac683138e026406380290442120c320828b051e082449f811305e2086428582a10c2214242b08a61016e2ae42cc85a5006a1994406881314521f3c66b82f6806b147c01a8219085e0b645f28163049a29ec3b78a290e361e242e982e106d604841c642d98c1a12ec1914173821e098419285870d06271c04c80c7005208840b989c1130e21b44f18a0713f2248c10c850905422c4c036c7890f1a1e3c5148a5d058205a45ad871b142e1674632823d15e608fc371846b08da1b9c3d2856300d905ce04c80c70052088433582190052189404c811305422bdc589885f13b61e2405b8a29058209342cc816317ca182425d8b08821f0264063802904c2088419283db066a05cc08780858a4e0c5c1a48345010a02ac025417382e6190404c828b051e24fc08984910a160a8405b82090efe1f22087cd9702e6043c016c8db11ba00b446f410f8d06271c2418099021e055c49f890913be25fc4dc891f13ea08ec1f38a1682e70b64503410f8c82055c4fe89f5021e36c20abc17302ae247457b89f2864b0264063839504c22fcc34189c70026245446a80990052031c1108425043213844e780c5064a1a1c6dd40c58026235410c82a105e627340628561072e23da246c6c3158d11162e4854088771a0c2eb410982122352210c641091a227a05fc0bf00250e5634189d51502004a16cc8e31402138449142d18c821d820b9c68307860a8468e8923123a18440b942b78132031c0148445044309b4040419580820b620c1c20b02b22d52014c39504da00a206ac54d050d00a621082b70c4e060c01484b51ad6026421d80c70d0602a427d80d5127e19341308c1b066614542598ab505a225d462887890f1a1e3c1108b5b0e3624440ca891e81ab0f3c31380d514a6306c259833289f71b14225833b0cf912d60c180290fb2026401482b70306154c27d84450969154e36283a314fa1cb41308541939e274427089148307060c210c4650213004c30e8108830700a40c182b70132031c210896904c20b0a210c541030610ec01480990abe154c49f855f00821b0c20889cd139604a416c88f717d62a4c21086511052116c45842d985120b622afc9930026187413089108aa71b0c32a867b0aea19f4208866317a9150601482b719de13e40c189690d860264063868308ae154c13080130abe264c37089cf122a23dc020893f04162d620c1c099030618cc27d8541082227422a0c0210969060e15b843b005202640c1893f0d8a09842a08553879e305422583eb07021a022a0c5c90d8a120c2e384fb122a27344e8885112d6150414488b1126223dc0648d430c92314a2a0c23b0c9a1cf410c804116261e243c6878f028228a43ba8b5b0e362bbc57a827b18ca31845c3883489f7264c010899c83071b140c1865504c2337c33e8d930cf6172421f88290afa1cca15bc029013213ec2a9893f056e235c30d801308cb161c46a433b8c161944329833a856f0adc2a0872d06621a0c23282610152304c2cd8911133613844ce446586621a0c2128b5708ca30ec4e745538aa6235c30d801311aa195466f8d988aa7195415b86c519be1cb433e8d930cf610fc2bc882889f710ec014809909f628cc2a984fa8b37102c45944fb8b3613ec15b45d7952e004c4e5459b8d062c7400989928abf1b143248a930ca2314a16cc20b05b223ba212c4250026274227dc6c50d0613ec22b80131162032422986510ca61a042c2882889f71b1424184fb0cc2031c212801311aa27344e885c7043222c449880c9199a1a043288653023e20a41708591028223da27dc4fb0caa337c15b45018152301a27dc68304c21a3a161c333183503561e786270caa294c25983330586112c06a443b813200a414d893f018e10ec15082930d06098469184fb1072296436286c30d22172442683cf122913ee1508261084510ee15082611ae5105e3e283fe87e3190451d861305ba0b6c0908125040a1c2c38787c307d211bc53a438f871e34a410f43ef8bd20fa62b8855f0f550f9e145829b0c2219043b5876d0eee203c410827b0f2e2bf45d18b7d08321c421f0c23b05160a6c308864119f20b742b58d80872b267c04c8411072500a60148393005230a404c439393a60e4605488bc854719040878cfa8053026401482a313de104c4d042a3805206860d0855913a9068634180210026281c1ca8a80805309b4014843b0c820a8c04c80c70d060b4c1c8893f05360a2c13081a10c4e306c1998515096629f436b893905a231443c4822108262442168c29b1232) (q (ReplayFast.packedGroup 6 0x3740c68127021e10e42b5830911d20f92093c6450866106a087c7cf0c2629c4087855d09521c5c1ef84cc822b09b467d41139306262c4b7897f12c21adc30b40df847a2c8c4548983131625bc06f897e821f01843f6863f0c8632142d68a711902320c31c896f132225ea06ac86910e221646c680d510a9042635c80d481bf1adc06ac65b15a1032e48388fb120223e432d80c58d7a2b42041c6130105026621c81848107191457c40818cba0352023c047113101b65708c3680cb07d4340402d8012000c40040299712222a010c24f04a205c40b78b2e8027004c1c8801313a60084502802d0052248430e8cf700c900a600989d30042281401680290d0622f467b80650c322b744ff851d065e0c041ff402d80260e4400989d300da22f40148021140a1494062806d0026282c4e98013010602640168921117a18746e680290042281429286130c8226f4434898307fe2b840408557082a199c40c8793080a0fc2016c013117a00a40108a050a4a00b4062c417120500b600984950106004c6e680290042281429286130e421e243c58a5d101e2bf42ab802d017e329c26d89ff08c618645be40bf95c204543ff408380260084502802905260a6c49f88bd1ada0ffc040c525096e0cb41fe898880db004c4e9806d0026019430c89ff0c3a24840148021140a14743418add065e0c0460f406d8026274c0108a0500520ee44fb8a0b005a0fb405f806d124222f404088e10106240c67d893f125e03144ff8631065e24d458a8988818b08ec145801311c200845028903045600a429780990c3a184c32089bd1306129c06287890f162acc5148775101e090c219843918b6037a062c23b051602643208013137a21a458982dd185a04941c7821f104a07843bd82788107187404c86130042190400989bd10d2260c14784df1556020c1028121024a03f4406881910261c3c52e87930f721fbc34583f106a210cc1e485ab094e1ff40628b228103026400989210c3a184c0108641137a21a44c18cc719f624fc14585430196068c5d1879702ea10cc1038217073e0f82036c0bf00520fb400989d3004228141dc89f7010227fc0368494818b0c34574406d8c32129c24180130c2619044de8869130600a419b8cc709fe33ec49f828b00da1e243c58a2f152a203c121864b03462e8c3cb84330f4a1e6c371832b167901b614584ff094e02643d38c8b05b630b4062880d0f2e01b2062c029066e004c43489bd0e1e1e7419587c7051618643208775145e29740b584e316fa169c0b3846f063e106413e40bf8052004c4e98021140a0ee44fb829b054224fc490808113fe125400982a281030cbc653851d06020d141a587ff062a008a036c641002626f443489830132068c17a402d8a66004e13680130b0e00a403680130c4e0f3c4a6802d01022f44509867701420c6a040c099010200b4009802900da02a460380bf04c2031c3418c1b065e04241e18327079e189c6cb80c5022608640878a4b127e1e243268a2914ba1cd4346891d08c62602089c9f5123e055c4fe410f9b2e1a0c1e182d30432292c3c4878d0f1e1e445148a5d0e6a2d6c38d897b10c224744f98c6502d211a4038803f024e2c0c0c1804d0aae35ec47f4109821227aa036c0290026020401680990d0609844e38113021e25a40a3806d02e610244ef8b1708120864525878f0e361e345ad878902d22974514879113b621544b7821902520b4c2848c6508d201c401f81271606060c026855711f2076c0ee81ef047105ce04c8409122d01b604c8029002609840408113021e051c01689690d06271c4ec89eb1b422464036850105c101b605b89ad12e621643c4806d14520b044f3824d0b3212cc0bc414780260204016802901321a0c14982a10eba24246aa8839050607dc0a38d85097215445f2414792d20b641af8afb17c9044e46c840911ad043e009802d0052043c361848d0c0619f433d85750699043e00980a90132031c0148013066a02143418261138e02046038113021e051c674821909c2292c4da89dd12f6218403689f2828f245c48f891d08ce295a089c683138e276442c8973135a1d744f58da113ce246403682e0821f0a84450410993d2138448c40c5810200b404c868305260a843ae89091aaa108c14186370086294a009c261010200a40168013017e189c04c81090cc2172422289cb122a2f9c28f82a10c3a08645258789145229740a340bf8d86185a009c09901021a0c21d8261138e004c6564081805a00a404c80c701021b1443180bf0212098422240bf8896337c30586510ca600d636d83eb062226ba016c099005a238c01480350c4e031c34182d3017e09844918a9f0542004c4ea83cf18360c9c19781131402055c4fc40bf834200b60168029006a0264063868305a6098405f8c1b0226043c145828f127e1f240148099018e306c1978327079e189c05488b7114222e406281579abe2fb423187dd09860fe2089cbd1062e1b5c05580a114f20bea087c029006a0264063802d04c202fc60d832f079e189c089810f1139044e05480be821f026460388a111720a840b940c581320a4c1508909123210846aa8bb10c1e0a0c0d984be817f1a0c0148035005a09843138099018e02fc145893f018a147c197810f0c1a182c1eb84f30902030c0fb81190505043e19788c6818b) (ReplayFast.packedGroup 6 0x20c41d80990f3e2c143d886ff00362a2c3f9805c803707240e3801b00a5017e0f381ed0ad2206440a87650e3607240e385cf00360dbc02987010f620176208801e8057006416b8293053a10140098129024a048406a802b01fa0354387870b0f8611c406a81bf02ae03340a38285050602b406b819d027e00ec028c3e90106049c40b403b8c2600ec041883b181e17a201dc80d1032024c3b286e30392006c0e3401f80be07b438e40198076184c00c82e30f16203c041883b00ba007c2b480870cce17ec31f85f9080a0b8c3c58a8b0f1a1e2413b829300260354142828301ae06740e481c7003601440a980bb0f561d9c381878501261c4c62e810700be0ad205dc98312e6043c4c5405185c61e2c5458293050606740e481c7003609dc06380bb090e023406287ab0e061e140288052818b210c4c188cb04c625ba05dc2e30f162a2c1498283033a07240e3801b01aa1e3c38d829d053e33fc03a85cf0ba6166427c81470136288c0fe409b93da27843168baa803f101400f405d8c2610e42b88a6680a3017c02e82b4803f103c00c82e30f16203c01d86130526004c028801f090e0234027c04f04c2023e6c4807995a22782027c92101be245a00fc2930026184c01d801905c61e2c4078051050a035c04780d5003e20ec041878d16b61e24517829d0126013c53386690ae215b42f785f70f3e1e943cc87df0fce31b42d684110656143c0b684e6809f004c309803b00320b8c3c5880f00a20a4c06a801f1076020c21c804e80a318fc32d866713ca27c45048a0d0ada0e8c4fd404f853e0a74171878d16b61c9c3c787890526004c142808f01ae1eac3cf8a7101261ec401f84110756034403c8249009e06440a986e8803f101401d81bf0526004c063801f018a103c022c08d090e026c06f8d8915a1007e207829f053a004c01d861300320b8c3c5880f1076020c50f8a8b0f1e1e343c481bf0526055c06a8147011e0a1414180d7033a024c056813f008a299c33480510ae217e43b3804f07ca007c0e240458526055c14181bf028e02b40da800b050a1c9c217804500e201bc070810b116a22cc5dd88bc815b055c0b582828033101400c409b82ae0a14141809b011a025c084814b070636dc490408d924a09845064019803200ec10581e30422084c10181bf002602ec20782770c260a4c1ed80c702ae03540a38487050a0a0c3c180fb020e058404b8109000a002c0da81b9015a01bc07280ef01da00441db808d007203443928a1f101e19a42f485f90aae0e2c1f2410999562e0c60f8629022502ee0f181bf04ee0a4c1ed80c7085e10d40ab80d5028e0a14141878301f6025c24380bb170607ec002800b00de02b409b88830d12281200cc03b0416078c108821300260a7c0b48109080a103c00c41098c26020c08485710bd1014614980d50032023c387808307dd006640b829302ae0354047870f050a0a0c3e387b501ae11c409383e908220ebc00c8115061601441ba411582de051a089ca270d490066387879d08220cac0a38293011e1f1c238881701ae049c1f4880d012606743f787e110321d9437a8815037e0f6c3d585390c8606ec08a85450b3216bc08980190c3e204c3e7880d145e184c124824709c61ff428883df02ba1332089c7070dbe04fc089416f901a0a4c0ab828501ae024c14180d50e0e023c0df86df027e05ae5c1811282d30a7c01d820b03c608441098613002610cc21c8109101a206440988150dea1d942028045886a055c14980d5008a0a1406b809282af196c0a3cb6311c9011638787ef087210cc21a81bf0c260a4c1ed808f050a0a0c3d583e9033a14e432181bb08220f7402281150a8a16bc30f8717048e006606880170032072a08ac4a5095212b41ae8d4b0c1e02740fe80df04da239206fca2715a10116383829301be1b7c02284b101a2092c38b411398fa307c6a586b90d49042610580cd0d3621a4136882e819b260c13688ca819709b446b40c58cb6239412e89248177031446c80bb11bd031606280bb04ba2462062c25d123d02ee35e89290d4a18bc48b408f92e6262c4b780c512fd018647d88f91b222b4201dc03b053a305c67d403b8526004c01d829f081e33ec2028061120e23ec08488f880c309846e8403b80260a4c08a87c904ee103c20280d500760ad43c1878119f61e9c01f871f0f1a1c9c06880bb04c2023c4738dcf114100ee0098293081e101406a81150f92184c67d815700760864171878b101e020c68a809911e629c41778c90807733ec0ab80130526103c20280d5082204543e48113019614ec03082f102d2203440c8813102e1e4c01d82e280c3148c0a38a2c80771f3c37a8a2f1452080c207801305261014065853b00c21d6c38382770c2603340b580d1034e00ec0c58189031e24ac25582530dbe17c404984c701ae155c1428abd0cb6115c63e416b8f9e1bd430980cd0aba12a4068818b031e131a0b4c0830f2e29c421c856b0bd1055e0098d4b048a10142078293022a1f2430983db0f4e00fc10b878b0f1a203c3938b5b01a209240cb84f90c7a051c284850311a6055c6c888fa82af2fc42598c05019e155c333863f050a2ec4307892d0139051e51389e513e22dc4504410f92de037635c8ad0819b1f3c3dc8013080a103c38587c308e21cc430980cd0496092412380b30672))) (q (q (ReplayFast.packedGroup 6 0x6616e82db0242006204dc5691b8101e632d8285050635b4070886b0d4e1aa4315855103f626242df809300dd015e50580070136191c51d861300f2004c4de898310d222f449089e113da362411d84790d7a2a844818127029a1dd413d827901ae06740ab86950d32054c4c4853900ae1e2c40786670aae15546d44057833a240c43489bd05ba0b6c51f820301fa1d640d2809f03aa04fc02b41578136248411d80070c8e01e44de898310d2004c51d8d89029a1dd413c819d04f6035c5148613117a27b45508903024e278423c862d10d6057435681531312153c2de89ff0c3e093c053860f02c60f5c0a882fc829b184c0038789101a0b6c6168018824f191c2288059029a199c2ab8b390dba080c0ce82db17c209e203cca0b121e026c03c86090cb2195c0b0869d0d3e248400380c70476191c30983db05a621ac45e898902ca199c2ab8127140a36a455080a702ae240a093c127076a1edc2f0416588a220640a6879306fa1cdc16e416180f224840aec09b000e031c11d86570cb21824323861307b60b4c45e80331312171455084511206029c02c814d0cce155c6d48157950e2ce44b6819b04e9053640688190eea1e4c13d8b4705b901e604d8079029a24820a9c3d51a65053611d86470c2609dc16980c710d622f44f0862d08f21a8c10082cf0e76046420882d5093a12841fc899f06820cbc217845108820f144ff86691622012430f881311c2151c29586850e2d026e6b2893f01360b1c2078411141621ac45e892113c227b44cf87ad08f21cec35584830c26001c009886b137a260c4348d890f5a01c467d82130ad20b6c3c4878b14522a2c4078d8f0106026468a86670f5617ec3818251049e006c05ac0b503c9052635185b50092049e2288c4a8137031c142828314b2103c20889e1013627b44cf81fb0aa22b4423c86bd174216fa00cc0990106219a003c0130032049c0038147881e2222003c00700262832007c289001d049e00980071676001c0098019022b283c52f88c082272ac42c58ab6821f1ac43a1867b088e2f12084c6af01a9041e357890e81f7104460489a081bf161422d8aae81ab1a9433e8baf01a3364c33d8547009103362a881fb0b7d01261b38048800f101400340c5829a003469a400780320a4c0098007052a103c60e80db018a245c13089e0818b2b4c24340ad8d66297a024c3990091023e2848159032502360a981670481001e00c829307b6031c046840f127e02b4003808f17e5001e3168ad3000e1abc4f640ad93c627bc06e8a0a811f278c3598d930cf619f4141854d011d001e14186a70d4a364c33e847d0aa20044003408f887e2012046c64f0cb62502019c6570cb228144f088bd00662622030c0830ecd0066009801900c2250c14a808c80671af423c808f00662b3a047c3b508a2023a043c4ff17fe05646a887d280c3021c130890f010e01841308c24811f1aa424f85bb0e7501860478087003224fc14c82970516018432b8659052611e4130898911c202b445e845104320da44de88691306180c305861308220fd44cf83b1065e126c4ff811f0a060b8c3c5880f0106345429e8a70817711e43058a8e815b11e42418013175a195c32c8989140a362435485bb159e05dc45e80938e76114451b408f84ba021e00c893f052a24846ba8061052a0a2c3098293018e09b44628ac30d7218fc23c8a8505aa1aa427c8c7b09d6166448f833304322d2c0fc8a1480c3006449f829500c2004c0464061803224fc14a8299052e0a4c030808704c20182043c293052a35d406e8261158501864878921127e191c1458c25090618bc4de88691306184c330801307da2b4424a808f0d7a086403085571b52159c2ad8c1f096e2b8430784f9078a14f453884330106205c379825880c3199c532805f87da026c2cc85cb092a140c284850d13fe0d740be8c1e80330a4c00c89bd00be103c4d6405f8026352c4e2865b07b6037435c88ad0cb601145d8878680bb166c455403b884e29da00fc02f014e328200cc40f00320a3c1498013003e196c01d887313e2241c460873b035a03b4140402b880a22ca00fc293003210141478013005500660098019023e04a400f803b05261014015405188161ef2027c26119f500ee32d865d0cbe27c448388c10fb600bc228805901f2025c6a2402b8056241c4608bb1199e3512015c061176233ec01588b3199e0a42015cbb101ba31f200fc01905ae04a40928121002600ac01d84050526013c13b80d5003e1e0a027c65b0119007e0f381ed0c260a4c05d8487011a013c2b48051010620ec04c879f0f561ec4381801b15161fcc2e5850d003d014640a871b10321d940e480510b96173c286836f075a006c38187b480a3013c243403b8056006416b8129024a048408f829300260a74202803a808b196c6b68ccf0d4a0a0c1ec8b83029e183a01dc61301aa1c2c38286e70e1e1c1c3e186ff08e200ec31f865b0cba197c4c589f1118228344f287db06d211440228a090ad2199c406881910261d943ab87cf0036067414080d7012631b43be85030a1a27ec5018c2f134501163678cc48077035405d82850506035c0ce80510c2600ec11e815302ca071c3af876302922054592402b80320b5c09481250242004c0158405018e0a4c0df8157008a15a413b861301aa02ec3c181e700be) (ReplayFast.packedGroup 6 0x12202ec6af1812017430b845d083a34e202bc013004a036c0288d4b01021abc33d867d1b2a01841ed805708ba107420f8abf0d46294c26885d509d214d202bc0250026036c0288d4b02120b1402b405d8d5e017406580ba81030094028801301b60064357867d088e032433d8d95010224fc14480dc8103009402886af0026036c33e84470cf636546a5804901e20202030c26d00a322f40128013015a243a027cccb0c7100ce1ea847d07f100960128a0b04c2009405a8a0a804b00646e68261004900ae2fb8488804b009400c828b127e2f3c015840f1b7100ae00c840f15b100960128019051624fc0638dcd0026352c1ed808b00560064145893f0066006414788ec806710141a34025804a2a340128033193100de29685fc806700646e686b7006e00960128019051e0a2c49f8dcd009e031c1108c7b0d7a00cc16a8373005e029c0288346804b024c505401f803e241a00cc02500262cec01280131a9e00940098a0d04c20fb424180250026041c5048a0d13162714003892500c22224309826d11ca01ac3c4878b145228bc40780991a2a020c3cf87990822268c19580df185e27ec39585090ec217dc00c40df924a280c1e1850302da0742030c0250026283454284f904da23940308613022901860098025124a041c5048a0d1a9610444d18b4910c627ec50183c3094e32fc4838019141e036c33d867d0c9215f421f87da803300940098a0913162714438800700d6158400c878b01be30f4262864b101e02cc1848d1500c1041e0098025141a004c0128b3b002600946a58a631a0103f603787ad19f903ee51c85e88033001c3e987cf0f26204c00c40df8f121e2c514880f04a217ec3b040d78ac2299a065c6b908f20b5454284eb138502ee35c847915a634dc4e1405d80ba18b423c8c9307da204421f867c80bb1614681402580ba2f3c02e802504c2243a012c02500ba041c00380250026036c05d867d0cf6364c223890f019609b461380d701bb103c51240d78982004c6a580db000e06fc2ca854709961a8c08e847f0bbe302420789190b3e27a2065c4f50026352c06d867d088e364c33d8579009102ee2e286b1021e357406f85d10cf609b42238575184205145d9839900222f4c2cf87e905f60ea202ec013004a1acc52f88bd04c2015e00980db0d66297c060805d11762284136889d00ae22dc30a80bb197e22ac43188b881831acc44f8d95099d015e0638ca500ae22ac16a859a80bb004c3598a5f04c200ce63d80c705aa0172012c03304c2009205dc56507e500960128033016b2a34491800704da02d44a0823b16d2238c35c8923018e0b54193805713f2026c07d8a00816b024c0098d4b07b6031c0458b688127031c0f982211ac100960198261080a009202ec0c704420172012c0930c26004c0198d4b07b6031c01288b3179e228435c82d518f6015c45d808b116e086449f8561165900960498033004a326405a8d75030e004c6a58007081e368405d82db0f1228a42088997193e302428f8143015e09340b184f30d2e13c205dc1870c2625cc4d6885913d636844f482db0a0605b43c4878b0f1a28a44078b5b1662345404c8083187208fc11e8766816b1adc01bc6170bbd00960498613002600cc6a5800707b61ae40128037122e277c10c82db0f121e2c5148a8b101e026404180b50c8e08ec3b08b3113b629f44ee40b592de26a468a8b050dfe215c42a86b900f60d1c02288f90f5a15a403886671b1e006c2fd824f016a094201bc0330126004c6a583db018e022c01b893e81372cc46658bec806f031c35c82d500ae191c01b8a8509f211e430980070026026c10c82db0f121e2c3c78a29101e1c6c68a8099010619a43b08c33085e246c4bb8bbb093208ec1a9811f0e760e7459887ed03be16c416f409b818e1ae416a8057150a11e4309891f013630240af409b830e14d44fe834304522c4202bc6b9194a29f419940258d72061c0098d4b000e0f6c0638c7b04420b546588995122e2774020816d0a0a015c323823b16b22cc4101820b0ed623e43bb8a9504f2067401281d702aa276a02bc8570d7201ec32d834711f201141058087058e1eb44ed873b077e015c29184750d42176c2b985811009024e049803304da2272049c03304c210140494051813e0142049c033081e104406380cb03fa1ae4542847905aa148419983430eaa1282045c65b01ba1ae4542847905aa0b2416386a3006e13ac23040798b0214942ed405f947a199a019c0331415015e0a48441146d00ce487840513c2015c45e849510d6184c0038013090611e40198d890d7a086416d878b0f1e203c38d805f127e191c33386690ad236a4217890307fe027c25b8b0d00f20b3416587b301d61cec69540798c26001c10c82db0f16203c32386670aae12dc57084f91a2a02644c189bd01062c143d7878f0e3618bc29e8411133e0874543859915aa1ab202fc2770cb60b1404d805e8067278423c88bd092a21ac3178079006624fc16587b30c8e1cec0498a0504320b6c3c5880f0cce19a42ab8569085e240c24f805501160772049c86b0e7628dc04984411312195c0a44033917a278423c8079127e191c435862f15a200cc3548bcd092a195c10c898905b611443c5880f0cce02ec2ab856901822cd4481805916722c1c07c4079858a01e202bc40500ad)) (q (ReplayFast.packedGroup 6 0x21dc44b826110f60a5411d80c984f21de43ba876d0f122cc4035889500160322166c00704da225a151c879000e23aa116c32f02760ada09ec1e30689042e195806f00620cbc1a540e7937a039c4d2826904de0db2049c3cf012605dc16640e7815222b2044c32d068e078c10281470689003632c83d1066a0d441518089085a003405280a90216039c09e806f036a08b2044c35101120d321b8c3190d010dbe180834d065a15fc2ec85f30c0e1a8a1b6c94b000e221a1b5c31f0d450786180867c82d301bc12c81e10bc5008630f8020808b01140b4427f8c3e09fa07fc64701fd037e32680de8283141c0a042cb8c320b2a1b4c28f191d057e30e815e80f30ecc03c4367860224c21b1c48308bd0d86241847e856f128415b435d89360ada1abc49f056d0d4624e82b6869b126415b434989460ada09dc13b056d04be09782b6826304c415b413382660ada1a3c473056d0d0622082b6867310fc15b4335887a0ada199c3b7056d0cbe1dd82b6865b0ee415b432b88f60ada194c497056d0c9623b82b6864711d415b431f88f20ada18dc451056d0c6622782b6862b0ec415b43118d7a0ada186c44d056d04de09b82b68617114c15b43098daa0ada180c44b056d0bfe36482b685fb1acc15b42f98da60ada17bc6c1056d04e609c82b685eb1b1415b42f18d720ada177c6cd056d0b7e0d681e30315052635b814885bb30fc4e8402b952a00aa16cc1ad03c6231a16bcc6d032e00fc37342d58b32063a15bc8b5056e2e4444780a9121e272a167c74f152a2ffa166cb0d06390b16016817701910ade16282b6859719042818569041e168455c42c58a32272c003826912a50b0e0d381cb149e0aba160c187001d0ae66848b4c856f2e4444742b5830a1a8a125c24b05090abe00681af005e03a207ec3cf035a183a001c00301f9051e00181468547000c19142a180060c6a14fc00316110a6e0018c308533000c17f429780060d82148c00306c50a0600182fc84fb000c1ab427b80061eda13bc0030f590896001822484c7000c583425980061ea2128c0031631092e00182b880df000c037424982ee06ec26b401f803e2742123cd77121509163f28801000e02a4404411b82360fea0aac23b052a3392021c4dd0085033626e80cc8127024c0aa40fb89ba03ea121cb1702a9032606481548227044c0aa424192ce0552114c36d02a9088e26e872884431374111403d807a055210fc4dd1b2d08765738154843725c40aa421197720552095c12b02a908264968154840b24d40aa41fd90c605520fcc83d02a907d6657815483e731e40aa41ef980a05520f6cc0902a9079e599815483cb29f40aa417b82f605520bfc17f02a9078e197815483c316e40aa41df8b7a05520e8c5b302a9072e25d81548393137429a41c589d605520ddc51502a906ce3158154835b18c40aa41a78c4a05520d2c51f02a9068e28b8154834314740aa419189ba16fa0c7c4f702a906362778154831713cc0aa418989da05520c2c5b702a9060e26e85c282fb13a40aa4179897205520bbc4b302a905d626e833482e71374199402d8a260552005c51b02a9002626e85368007002c004800302e600b20b5c00702d505ce134886a82e315cc2ed416f86fa0f020b5c9630fc900b63fb800b000600243f2800b014600b40038962812f025c08641698cb61a94353816917060a0a0b4c00d00760a12033c64700cd059e10d85d282cb122c2478a6680a30a3c217805082bb1ac45574155917205740aa41618ad22aa20afc64d14e5019e146806682bb09a44ff41578cc219ca0aac1550146224a0aac957000e02a44e740ff84f6291433340778eae1e4c16d8193033203fc0f4807682a7203c54a81590175024e3158092829b041c4ad410d884e1d0204dc3290135034e3278ada812b034c04a810c8293188c563414786320c444d540358c1a12f401a414386ce00440a2839905f20bf41f5413f8ade07341b884c8824f163c2bd8bca823f15f46cd41158a0a207a07ec7ad01fa1a9c08b8284820f041c4ac811512922e94110861710fe339c4a9411599e22e94087c41110fd041608288a48213103c43f4107974a21fc6768bc70da104165d2866f10fd03ee32d8283019a1a92078c3bd0bc5037e157827b020a1a3206ecba510fd036e00989d7000e226a065c085100e2d22064c62b10a503066a586250c52189c4ab890b12a202dc060408f841e023a060ca2f14521684281816d148502ee2b68748816b25544758159119102b6327867e81330a5464340938cae336a045c6590859020e4588c67122619ea040c6830d6e015a030c6830d6e28b202ec29504760b743c48a290dd5007e2b089cc801f003c00f889c80af352c5638967058501462b480fb10b5007e136800f1179006613688d4801f001c007826d01522352007cb5d000f004c0038a0d0026001c00c801f12860a2c50780db028e003a00fc007002623040098007141a007c06d80c90026001c59d401f800e004c00c8a0f051e007a012c28b1145001e02b80810026009406d801900a21abc33d85570cfa36546a58061000e24fc4ba828915262a242be80c1113a22ec45b88af180e0864284841d05c20e6c35140578102004c01280db00a21abc33e8d951a960f6c0638109058a015c02e8c990d5e19ec33e8d950442329421f87330afa) (ReplayFast.packedGroup 6 0x2b14351899303da0d82022c00313a2098448a865b11ee084c0308293008a03ec0f68127191a05044c94061842621444b5806b0a1205642b287890f161e345148a8b152a2d6c0e6813f08aa13246358b3f03322f8c1878073047e03aa00fc2c104d6222a001c9d30006155c19f8933003e09a44a7801313ae29a44ea86470516098448a823b052a090413688d5027a09a44a78b3114521e240098d4b13ae314431e8061139a0bcc080404f851608ec14a814a803f000c2ab804f13ae29a44ea833f1266007c134894f051607bc4e88261122a08ec14a826d11aa052e377806a820314b4005899302e609fc20583c51392020e18f83f48007274c00189d7009f004c00a400393a6000c00ac269129d000e00a8a6913aa017c48a804f13a2052c4e9833f1266086400182f31659013e19f893300be245414a823b002a274c53489d50516191c311826d11aa013c3338a6d05e5013e406881914521e4c59882db001606140804015802a27542c8857d010620a200ac9d3009e160c4e88261122a0064001c029067e24cc11d896b04d2253c145800304320a540358b2d0f12179c51480eb1662093c50b801502ee06ec0b189c905be086a027c04f0262253a027c2f3067e24cc1458647009e274433388190f26017c48a829500d6052e007802882770644351412f86b20d942c9404f809e245402fc26113a5013e097833f126604ec46a823b05e627344e98269129e004c14a89d71a96196402f832302061a8c5988599009d017e4e98269129e0a54145864700be04a409ec26f111504ee13689d2826f06b40f18b988107194c04140038026275c4e98d4b00e204ec4998277027a196c00180fb026d04f632c8285084e1a9a09dc9d30582235410b812504c224540aa81e4826f08a40f7858f105100c64e88af10cf619f46c98575006104ce17e810a826309a44e9412f8b1215dc41441278c5a0c7c353410b86ce19f205ec3390632010a018c339105100be01780bd03ce078c1fb817f021500be0d0832d040a06b40f1813d03ce08241a5831302f600440188b99026200ba011c32d0342078c087813d06920d2c1bc8022821f0c2409d813302d102261e781ad03c60fd40d08088821307440b8410383660ad207fcba5021e2522073c0e705ad01de073807681ef039c3b3402181ce008200bc0e7002d03d60738cfe81e7039c67540ed81ce0a9a075c0e71785032607383528173039c58240ad81ce1b92048c0e7165d01a6177837080c7104444b40598ea2004c32986510c120164132895b179614a45a1405980c6016432986550c1201a4134826717f6168c47084d906fe1a04175815680d3195449f87510026194c328895b1796232448581070b160aa40f740638ea2016e009825b00b5016632986510c120c7426c86750675010e0098bca805f0c941ae400181460a8c04880ad014621fc207809f014e1fdc051887f005e232403183db00022574021814b12b2256c13089270c8e184c07680ff01d6032402c81b10172075a02cc02f00221f5402c806881d7232401780eb01e600441c4837b01f204341ae40f392b2049c4aa8509005e249c1ad81b1097a152c2a381510c1e03141e281d500aa03cc0bd803d00de0f04195835c81e7242c11d84a7044609fc300871505561dcc3eb895f119a32ea075c1d300d301a407580f881db0f6c07b831b179606c425e81db03aa05442a58547044210440d38949007a0312031c0a310fe103c07988c9013e029c3fb802f124e04bc09b806f03560754112827b04c6018c3028609039603b435683290d4903b64ac895f0552242c02dc26112b5010e04f80a70fee028c081895107aa010c07a80f301da04241a3812f026e10b403786090356018c11281d48087040c051887f07b6103c0214001805e000402d40439192027c05387f7005e028c1a0805b0086052e2e2814c808725441a3834107aa0d941ac809f014e1fdc0a58609096e072c021842d0b2608da02dc66100b5052e4a8809f014e1fdc586895f12b20d1c1a083d506b200bc49380a301fe256c077826101f2242c1ae805505520b641e041038146101443f40ff924e256c1308d4b034e0aa4485406381e604bc09b806f0356018a077c4290856183a060c0c1020d032625b81cb008612f436e801081731cbc0d881f103b6015411c40ad812209b44ad409181460a8c04f80a7000e004c400889b0122226400080d3112d024605680a3000e029c04f8801005e21f40098613059a1f8c43b86470516155c44d887b04ea0324048876b101e199a048c87b04760a544138b31039605440b1824f049a1884073823b052a0a2c07f8b2d0206024410b8207017102b60518007014e027c400802f10fa004c44d832f015a226430980ef04562254101825d033621ec5708d07165903be077814a815b0004056414b800e028c44b40ef865e029c04f80a3000e2004009889b04c203bc44c864f0d5e000433e40ef800e00bc43e887b052a21dc009889b0192076c07b80ee8193191c145823b052a06740a5814f019103be017887d0c8e184c43d823b10ee073c077805900aa2b540fc8151046218340e584bd112209fc00883c7011611f444641f9844205ec11c806f0d6e07e2197c0a3000e029c04f8801005e21f4009889b03ae077459c819d0296053c07b8ad50cfe22641458647059a)))) (q (q (q (ReplayFast.packedGroup 6 0xbc41208003015222fc0e182f10482000c0068623006e24fc32d827f053d0036191800c806f02540e1826d04de07b40fc82f10482000c05482610c8e0a2c01b81b103ca228411d8295117601ac3c4878b1452203c50b8761112100de0f68095038609b413782f10482000c0548261114207e434185fd04760a54027809b0d06040c01b88ba8207102c455409b912a148c0a488910136221204ac1c305e2090400180a9038a098404a8173020622ca04ac68305e217f431188b302960c7c1e78343056e025454741c583860bc412080030d0617f4054826f04c2188c459814b038a0c7c1e786a9151e046405080c283db070c178824103da000a140c65b05010906120829784d2001c4528269000109061378269027f000443a409985e21a0c01b8241110a04fc3e58a29145e02642ee8639127e22342cc865b040107be0f7895484fb102c448426b8ca209f20e1c26f043609a40f6894f04d2070a06ac01301a9088e13584d48287088c502411f823e050a079c0f302850a26181814285030b0c0a1427f855e050a0dfc1bf05b909f66a48142816b06fc05a40e381c6050a13cc84b028509ae422814284c714fc0a141bd837a050a12ec1bf188108fe5ed8142847306fc5c1405580aa050a11bc1bf0b2d08c62be8142845f06fc2ca41db83b6050a0eec1dd028508ae2bb8142845316240a140b192b222ec4e880070161089650289d1044709a44ac800704de2252100c62d06d500fe01f8c4c83932af40a14191840206420e1c001114907061468647047605b4598876b0ede1ddc40786f104f219b40e181c10325047e534867d0672047a0b2c269112d03361428283019a2bfc0b286ac82fb28a452e86fb0d16058c16a4127841e1bb2041c89700cb01940a1826910fe004c44d82f514d2034c2be822480cb0bd4134887f00261d4403281e111150196134887f0026352c17a8065112a020c44281fd169217f444885310c2a21dc65f8bf4810709a443f80131a960bd43a8889b066e05f40f2817304c2100c446831f024e020c1fb8119067905f619b8ce304d221fc0098d4b05ea1d4444d8065063e049c54282610d4609b40e4817d038a088c5cb83f680cb0bfc1148064821f0cb40d0810e80cb019433e422985fe0c641128bd71ad1089619c822480e71604039422586322922111c64f1061010e2ba8585008508862c181428437036c00986f6842f19446b4421586720c644c44207881e0e4a0f3c0071b4503f60b681b309f209bc0b18177031a1a4c0c58207058a03f412181e7111503f60bb833101fa2744286899283cf079c1218cac840f0bc40f241f1802205141cc82fa80f701ec0a141ef800e22420d7c88d000e2722099c56902c229942f440f38156028409981af105a0d8c1c2838703b501ee0f680131a961adc0f8807b0b1a02a407988bb117e10bc1458647194634143c5880f0bd219a420985570ed207bc45b4205882626620fcc00f10ed07c632d829f035e20b415741ef81420a820f6c26919d907ae145834e83af004c4628923124a246c6518149123d0176094805c83ab02a41b141d3865a0c441a641d18c3e28a451784e509c616646218db4839f08bc0a141b18d6e09020d5c2cf1b5906a641088130c3a0aac5be866508c610bc1a8419b8416021a01bc6b7006d006e0d4801a832b17a451c806a81cf1684281816d0c3e15a410782cb0b960ac415987f10ff628a43ab83cd01cd05fe0478cbf0e9a17b467a417b842a2c020b8c6511a8105a62138165822e0d820adc29d03d5055e35186a5023a0d820a6c0590cf903ee1848139061a03ea005c00b0c79050e48182690286031c15183a711ed052e1e78082828f0594552414392fa21e200ec28d0c220b44406881910261d943e7801c82830994470413f894e13f469d413385220a5c13e8363028504c61848a04824b10741b04121828e05ca081c3cf0c5a020a080c3d3050103ee196834881eb05dc26a40f3814a2b8a06fc15b17b1035613786f701b503462b685e880e30a5411d8b6e80bf0c0433c4015888e19f2001c01513a607944e9826f111604c44a7805f122a00540098d4b04da23544eb804500060b740b680711692264c0b9840b022a27243a6831f1452359c203407193a609bc4458131129e017c48a80131a9609b446a89d7008a000c16e89d111ee25ac03a893301f604a4281816d052609dc6728a4b00e217fc11e87890f1a28a45178b5b049a30e40794075852a026451587be80e7134c1bb85da808b011400a8a2d13a50116098804480cf016433d40458026253a018c323020500564e98b89000623dc00a8269129e004c13688d5139a1714445804500ce264c0208dad0e9e2a545ff89d50ea2222c209803080cf0054134894f002600da022c241002b274c0228014803b29743ba828d0c8215940ac820f0a122b046598a9b08aa04fc26485ff00ea0ab400e80df01e901165c4888b13a60b0446a89cd13a2142400188f702b201144998289042615944288067132633743a78a8b152a071c0e6813f0992067c1838073032a049409080f480e727344e9804512660a5460c4067800623dc13081fd122a0a54562406185e6019a022c01313ae196c4e98d4b13a2000c47b82130aca007c46a8b89111622c41308915008a0a3c4ea80d302660354223812905260b2406882e10282) (ReplayFast.packedGroup 6 0x1a402180a100ca01a405380bd05fe1a02053c2ff0ca2027c33c406985fe085c0058bc500d22622050c0a70c9e0bfc0058bc506460ce41b781d3069a274c4cf85d908060282065c00f129102ae0d78950814f027c0ae40a180160bfc327820113c1027e18580368137082c12e89588133004c4ad407d80fa232204ac8e1012709bc041408b814e00da042c09f006d020e134808183f2232203ec00708c9005600a8036806300c4032407b8ace10da038c30d006d015e107856900ad01b609c803680cb2d4c50680c7043609a44af405d815200da02bc50d171500de01b88bc80a30a3c068404f901e2a5463a856d1a2d011630881d8806f09bc130804f10ea011444e800b1176014445b80370d760bc435788a5117e000414786110ac205640124037808a227400588bb00a222dc2848037009e21d402b88b103fa22ac0008269041e05644528be30e9e2d6c3fa83a500ba22fc02fc28f02a5017632781e080af015c43a4051806e01440f24057800e2b7a028c037009e21d435d82f1114a001c4588243012500de450804f10ea011444e800b117605b40008269114a001c4588057117e066c45b80370196021418b82f102ea01446794057800222843118045113a002c45d86af0c9e015c45b80cb006f00dc0b98c1a80af05b428184a702fd013e460801315bd0116139827110ea0b04452403b8c2215843b087cd0911002e2e2800b04d2041c00988c10b8a09a4083800b04de02a406d402b84d2041a005c26f0d6e011400182690b8a041c005803b008a00cc02b8435000e0004027805d0bd215b4015405d84d21714083803b008a00cc02b826d000e21dc0d88001009e204c3e78bff005721d4015852300d9015e1478000809f155c13685c504d2041c0038877009e00ec0228033001610d40d88149001e188c35b80571a3617a4105802b103216042b98793001a0b6c32c847d11e9015e2ab82211a3600aa027c045111617141348107001610040d7404584c202a4032403b84c21a0c35b803b00ae05244a380368077171413481070d6e011400389368067226400389d480170524005400f910a001c4c9400b806600ec137800104da09a4130800b006a171413481070d6e0114003826d04de07e40008683145a00ac0ac809880171714134810703f2082c31186b70d06002c02b8a2d001e056430881ab0ada010412b403b80761adc311826f0b8a09a40838899000e000c005817304c22e54027403b8d6e09bc2e28269020e193c0418007021500ce35b862304de000413685c504d2041c3418a21119e221410580070006002c1308a2d122226640b6815916da066c2ab89a10c9e017a007c27d13b50036008807c800309a4007800d00060004452800f001a000c000800f001a000c003826f10e90036007826f04d200cc007800d052e32b4006800f04c209a431d81c30d5e1adc112829713aa09b446a894f043204a413780351162258c144893f194605544e68177161a088a01ac90b122a001c43d4033827e222a015c1ef1399009610c8d05163600ac3c5400f84d233b406a80a50152022c13080131a9600cc02e8081001a00d401d807b001e01c401240818cb60204307407180ba0f3c679860f118e195c090402583f200ec35b80131a9600d40078025001900ee0098d4b0066017401a800f001a09bc01d83cf00e2020413081f9015200dc56380248103182c055827f020101c613782c115c500ee0098d4b0066183c01d803504de02a4130807100cb020403240718142004c6a5826f0156091413681f915aa098c13080a90cb624fc007800d004a046c0b98b0b070e2b8c0ee812903ae080c0aa403b8026352c137803300ba00d4007800d007601c41c0822919e60254307865b015209b4130802503f1025600680131a9600d4019805d04de01c4114803b070233cc007860b053e09b413f826103f202a4012408b858221d2038c0710cae2b5403ec399028a0912038c60f00920f3c2a381568077004c6a5803300ba0e1401d405d8cb2293a01dc0131a9600d40ea800c806b193c3578a6901a636542218231009100ce0098d4b006a09bc3068609001e0f6c00680a101520a7c25b84bd04c209b40fc805d00760204019811b043e2b8c079832702e604a449f81d7052a07ac0b681d1054900ee01a86090026352c14f805d04de09b40fc8261029e12f405480a1001e003401d8065829200da01dc025019a0a1c163803b0275017653480d3088609e2027cd63113100de455859b10e900d6304800f0026352c00686af00f60284052829f006e0984019c60d023605cc01a847d0066296404540378c12004c6a5800f001a1abc14f814f096e029405480a10d6e098413681f9004a03340748277025e072403e81da804b22fc49f8025114200dc0278894806f0174450400f84c2003401b866100ca01ec0f28d2d006e1984006806500f6004c6a5826f15c6003c03881fd194624fc055865b05020a6c0718093882622aa038c00d00ca00dc330807b0026352c005866a80d7184410c80d680cb003401b80650152228405288750252003c140893f00d622cc04083cf19e622ec16c809319460812035c28b00e1019603280a51a61019605580a102d500de2ac83db0d5e29a409680d304622f52006c26903860bc4341826f001a1d440f08065023e001c001400d8386)) (q (ReplayFast.packedGroup 6 0xe8404781990eca07a400b81cc821b027c08641858cf6364c2a3822e825704ac0c2412d826e04b40ad8174832704a4141401f80ba007c0b5800304d2353444b8c2902af3094054812b00da05ac11682b706a206cc18a804b02fa036e0968988813b00046d1401f80ba02ec064801f01033534166407782b2064c3a6874f14522a546da8c74803f353400f80808067001c04e401f9a9a02ec00f807700ba00ca03bcd4d00ee070404e40779a9a02ec0ab809d0146001c06d807682af353404e80bb000e000444b401f8ea2007c0b44039826e04b401c40bb804e256a03bc28f02b2082c03b87d3103202ea03bc79300ee0b8a07cc12902ae03e2078c145034203c46be8090837b15242a382108357053c0ba418b813e1a020b4c09f0cf90386094816f02ea04ac0b4406f8496038403740a3814627da0c4c13500dd028e051826912a904360428357021a00da048c137029206cc0838090830b02a40be40ff831201c41984091829205140ba4019800e0062038c0a90256019202ac0a90256291a008c01100e2002c4e98d4d038100460e280430016282c18481bf0392004407f818511c227dc12d892102da012c08d808700da3112008c309065a06fc00885250bc6096413d81c2802306fc07f81c90016004447084ff13ed004614982e505ce02440a781b302a606fc12d80ff03920e14021818b0456012c00880550379062e005842f03150246133825b00e2002c5bc81bf01fe0cb40e4830905a6155c02185c50c3206ac47080d503a2091c4c18029023627dc0b68a31158a2ffc2d4820d0f961f4c5148757049e093406f823d012107460058a0a8317282c49089f70c22062a0e4c1c500e2061401181aa830b0e14005857303090716133830900e2000c0a5c00b0b8a052a0e1c11d056d070600585c50052001c4ad41bf870a151c0058184836705540a9806e81ff14bc1968309046500c607d8107006204dc07f41b181160a420d5c3090006099c0d2c00b0b8a278420280288317282c49f81c111c1061602589888297267c2088028820f04dc304812f025a03fe0f8818881a7034c50540f581ea194c365801481eb1b2c10b800b13121b2c2c281850d0103c60d080f08183001c02e8018816b2564021895c815f118c057821c813b01740644027804e33c204dc60f013a0a1201cc17902b601940c780a90661009e130826d0002009c4aa80b50072041c06e88c90002002c04d8565057225240d281a701fe03d40e580c081eb062c0c481630b32023c4c68126804f00e406e83db037603d41248381004e0c840d881ab02ee06ec0d380010016052c0c4880b0a8e08da0d8c027070207f419040ff820e0374000800b0136159415c8949007206aa060c08b1a1500e606e840f174a020c0d880dd0002041c4a2883f00720bd44ae80e704c2242a01cc1070a060004005809b0362168407f80dd04c2242c0b68bc112aa149c5a4880701821d343f8819700722c3c2e6834a836303fc00081071a9623341368b4904c223244aa8d5712150646032819102f906be6a580a907e906ae0f18cc8829705dc0dd81a70016062c0c481f503fe05fc2a38ae081f3052c0ba403781f200da0d4c31b006d015602a8036826b04d401b419b88b200da0c2c45b006d0396072803681c3038401b41838d06060a0bfc6830b810196351806482fb1a9c03241758d4a01920b7c6a900c905ae17b806482bb0bc4032415b83be01920abc2c700c9055615f806482a70af4032414f857601920a5c5bb00c905260c28064828b1afc032413f8d62019209ec6b500c904ee357806482731aec032413783660192097c65900c904b632b8064825718b403241298cb60192044c6470351008e044802281c7002c07141278a12049a090c00b0e8504260168108823f000467d40b98ca202e208dc00b14d5020e1368082821f0064363410b80162f12081c269019103f603f816e819300644a740b98af2155203dc99f00162672034c8690016219202bc32300c900a644b800b112900964c1800b12fd007e17e806480370e0411b401993a6004c00c8a83000500660008013003221740014019803e235400589d10032264c02b87fb0f260da4014401984c2002c4e8828f003e2354012826f111634143c7871b0f1228a40018569101e17a46c782d3037e006c2f680190916174a00dc91500162744147801f11aa0094137888b1a0a1e24514896b000615a440785e9086201ec6c78a8b05a606fc59686671a2a17ec05c80c90dfe1d6c00c8d050f1e1c6c3c68b5b0f1228a42e58b0318d6056c00d4019922a0064293800b13a2004c03280fd0a06094c057812b00d1009600f88d50f160da409e401993a6004c03280190d5e000a00cc9d513a600644e9801300ca000c1788101051e002c4e882f3139a15940ac80250279040600089d281f70c4403240a9863e0192051c2d3006e02a405181ee815302a44e640f3881a267a074c20b00be1e2c60840238612008a071c435006e282c36582170d9626fc3a140db9122142444a40d785f207f206ac347056d034e146893e80970d0401b402f865a043c18481e3005e0d2c1a4804b026e269a068c447006d0336303860d0c9a05f205ec0fb006d02de02e8002814f00cc4ae40a18016171418480991b1101a64e480b71229010e021865305fe0052021c0a100ca) (ReplayFast.packedGroup 6 0xec0fb809e80630bbc02c8168805b05ac09b805d010204a40a7812b0135003e0408149005a03ec039832d00c60224018400580ee01bc002800e80270c2419681cf00261792039c0790102052407d8073020d01e609b8081029203ec07f405380b204f433e8051811a2932010c05d0041013e0f3895a803701dc040821100f2056c00d80508093061c035404380f2020403b804e805f01640174039807201dc01d402f8086014c024400f805e003a04fc0b9001d024e5a4800e81230794007408f829a003a046c171001d016602c800e80e701cc007406780ce003a044c109001d02060bb800e80fb044c007407983e6003a03bc1a3001d01be104800e805b00b400740698376003a031c079001d018605f800e80bf033c007405b97f6003a029c579001d014626b800e808b149400740438b16003a011c4d9001d007625b800e80270884007c05d0046007402e81011a9a007400080131242016c0074013803a047c49f823b00be19840078013017601141848da9008621a44c188970c82028c30a80510a1210444cf840513c2014c3e5880d187a095433284af08660f8c1ee8c95015a03dc3e180b315de1dac3b6870d10420364237815e808b007408f8897001e004c05d806d003a24fc03180450236018419680d51849018649f814b00c5011649f8061001e004c05d801d0146073c0a5832d008a17943ee81a10ee634fa031c061112e003c02f86410cc2028c30a8da900c610144f0805300d22034520406980be0174112806300c2028c284800f0cc236a411d82ab0c3a260c44b8013017601b430a80530f961fc41a4808904aa0e743b6816701d5018e614889680c3003c00981410175017e00e800f0026017c05d40539452003c30e8d3f00a5017e0008a0b05de09ac10a823e808b0cb42f085e50b3218e40d0404385f204c2015c0130175008e00e8001004100760078013017609a402e801d133e274c6a68062803b003c00980bb0046028c021802b003a09c404a804501ad007602e89d3003a278400780130176099c2028896803b003c02180230146014402281e30046003c0518045035a004c05d825b1242099c434801d127e142410785c5183e231c0e5860b00be063c0a88cc103f605fa02fc18702c607dc5ce807680a3003c009806b017500ae015805d001e004c05d89d304ce0c12021c00f002602ec134800f002602ec021806d14160bbc04f818b0cfa34842d1831507120432027c211037a0b7c0ff817e808701740108043021e000a021c00f002602ec019cd4d00d100ae007801304d202ea011c05100160e4c0198023018e052a011c04f0086002c01180bd13a5008e02780430066031c12d806d00be099404a802b00460692015c0a302b2013c1968043061200ac2b6861114622db42cc82030bc200441a44043801e002c04c40338016368a015c04f001e004c05a8033008600aa029c1e314ba28a4155815f15de0334057404f809e014602e8224809f002c1c98d4d081e00a2026c10313a5007e09780da801f01340078001040e007a026c00f013900ee09b817902b6063200bc41d0321003e02e800f003e005c09c80219b7e274a00bc04d003e01f4051861100de083c284856502b2005c09b800f000610d402787f302c205ec09380510742008449f828d0c8e018401d8a9b1032204c25487650f9e071c12a819f00a616c43ca86fe80fb003c04080b700fa003c6a6806f009a083c051856502b2059415c808784d2267a03ec00f0102005c03e83db03fa0d545c98a0a810304e409e8a0a80fb3534001800f003e01a62078164809b003c0158069001e005c00580a3003e01bc1c98137028a0524010893f0c8e198400580d30ada18440ac80e301e619b40d080f11032080c12c8235044e1d940e68155012201340b783b3022e09442ed8385006d01a6007803f806603d401540339416002c5034021825206aa00bc0a3001e005c010806b00fa083c12d8d7702da021c012c2691415008600b8d4d001e007c05185c5001600a450586110ada01bc5ff87cb0fa61d5c51484ff02b21714034802504b6017c30f816d16da00fc1e680df040600cc49f808d0dc608ec0768020802f003c09e825b0ea2028c00b806e80fb003c015c2d30056281200bc67d0336005c0018615028632fc6bb406f801e01ae1328094807b02140d84033828a053c094803305da2a9c09a828301c201bc0da823880670514094814f01f20bb40be81110311005e33d812101a2042a007c05d0176003c04080c8801f003c03e8ac9001f02ec0198017001e1d44035867d0cf603440cd810b0161003e02e80dd003e005c04780a30192185454c800f0276368a007c5c50ea2007c051867d1b2619ec0c2822f0a92353444b87e3001e352c43d817500ca32fc08e803d0249023e0478d4d0fc5023e0008d4d04e901ae09d813f1409005e00b803300d5005e00b8ae3014a005a02fc9210016247a028c5990292049c112401780a2005c0498494802f014403580c9003e028c02f801704be00a2028c06b0146007c04788e10146032400f805f124210d430a809d041605642b68051051e2cb440c87930eca30440e38293033a064c49f408f8192002c0498225002e09bc053406b820a007a02fcd4d014d005e10c809d02b21594284828f086a017c074805100d604cc3a788190246))) (q (q (ReplayFast.packedGroup 4 0xaa449f800700b60d7c52681b70306027c0dc803c801b09a46a6802100ba274c434898304b6282c44b806b1aee00340088a0502ae039c002401180420114036801300220182009c32d01420d22006c06b04b635dc02e89d3023e003449f8a0502ae0aa4002400d808a004a005c085003a022c14c40078cbe03941748284800b01740028069001601646a6801f004e00ac064800702761f8c136807d00760054006400b800a0984002800b0122057417c802a8017353402e800b003e032420680ca80170014005805d044a00040d38081003e009c01580c9014e00d414784350ad2008c04a801b032a2a84149893f0252026a011c26d0009007e134800580ba274c027825b0009003e028808e800b01744e9804f1a9a225c010800504ca05ac09b805d01020124025800f0352007c4c4815b007204b403880c502a60602007c021000a00b4036816b001e008c1a480fd012e00da011c0810042001409b804900da05ac1ab8043003e0dec1bb802280970084002805d02ae274a024c06d02d604bc02b804b02fa0d5c0d9807f01de00da021c005004205ac09b806502fa0d5c0ad81b306662622002cd4d00ba274c44b8c290092225c04c805d13a600840218a05000a3092021c89700ba274c2e280431849018604280608093012404c403b82b6) (ReplayFast.packedGroup 3 0x1c000816b001a05cc44b899f0816278402a84110005001e003805d0066000a003c00500d6061c000800d02720514004805d001a002c02f40019a9a35dc009800f00d600040188024800300142d08015000209a40034001800a140c0b68a0b11320004020820f032e263465a4015801a021a009c03f001f35346bb806b002a003c002801302da140c2d08569041e172c3fd875704d2045444b400f800a047c0074013800a00344b088470026221200acd4d0052003403d805d08220132009c0e70002267a006c269001900460028365002d0036006805304b600340038920801f0aa449f4007800a03d4502806b001e)) (q (ReplayFast.packedGroup 2 0xfdc130860b07ae030c08c812a801300040028009000e01740648019112e00a4109800b014e011c2b48613086a020c281814680170004002800700ba006400188971a9603240e0800900b204ec3f1826d006a21dc03a893f00ce3484008802e801302740608007800202ea001c02b0003096c6a68269000a) (ReplayFast.packedGroup 1 0xd4d0002000c003800900ba032400c88971a96057404980cb000a100c0554005800a0024003805d0032225c001815d1a96024c0b980a9035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  intro h14 h44 h60 h64 h74 h90 h92 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u94 := (R u92 (R u90 (R u74 Z1326 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z1175 71),Z4160,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u44 Z2224 44),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1494 u89 89) u94 94),Z2432,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z714 7),Z4013,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,Z2653,Z3373⟩,⟨⟨Z964,Z4096,Z964,Z964⟩,(R u101 Z1937 101),Z2791,Z3609⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3883,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1209,(R u101 Z2310 101),(R u57 Z3015 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z3963 u14 14),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1560,(R Z2486 u108 108),Z3257⟩,⟨⟨Z764,(R Z4047 u60 60),Z764,Z764⟩,Z1760,Z2682,Z3427⟩,⟨⟨Z1028,Z4112,Z1028,Z1028⟩,Z2025,Z2811,Z3661⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R u57 Z1253 57),Z2359,(R u57 Z3106 57)⟩,⟨⟨Z538,(R Z3979 u14 14),Z538,Z538⟩,Z1590,Z2541,Z3300⟩,⟨⟨(R u1 Z814 1),Z4063,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1845,(R u37 Z2712 37),Z3498⟩,⟨⟨Z1080,Z4128,Z1080,Z1080⟩,Z2060,Z2856,Z3752⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R u90 Z1424 90) 92),Z2380,Z3158⟩,⟨⟨Z628,(R Z3996 u60 60),Z628,Z628⟩,(R (R Z1631 u28 28) u64 64),Z2616,Z3321⟩,⟨⟨(R Z889 u26 26),Z4079,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u101 Z1898 101),Z2764,Z3528⟩,⟨⟨(R u7 Z1132 7),(R Z4144 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2122,Z2909,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1191,Z4164,Z1191,Z1191⟩,(R u44 Z2230 44),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z369 71),Z3950,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1502,Z2444,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4034,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,Z2660,Z3385⟩,⟨⟨Z976,Z4100,Z976,Z976⟩,(R u101 Z1941 101),Z2795,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1220,(R u101 Z2320 101),(R u121 Z3029 121)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z3967 u14 14),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1565,(R u57 Z2493 57),Z3261⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1773,Z2688,Z3436⟩,⟨⟨(R Z1049 u5 5),Z4116,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2031,Z2824,Z3668⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z1358,Z2366,(R u57 Z3116 57)⟩,⟨⟨Z551,Z3984,Z551,Z551⟩,Z1595,Z2564,Z3304⟩,⟨⟨Z833,Z4067,Z833,Z833⟩,(R Z1868 u108 108),(R u101 Z2732 101),Z3505⟩,⟨⟨Z1100,Z4132,Z1100,Z1100⟩,(R u57 Z2070 57),(R Z2880 u64 64),Z3763⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3933 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2392,(R Z3181 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4001,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1639 92),Z2621,Z3327⟩,⟨⟨Z922,Z4084,Z922,Z922⟩,Z1905,Z2768,Z3572⟩,⟨⟨(R u7 Z1146 7),Z4148,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u74 Z2161 74),(R u57 Z2915 57),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,(R u44 Z2238 44),(R u57 Z2951 57)⟩,⟨⟨(R u1 Z398 1),Z3954,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1525 u14 14) u26 26),Z2463,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4038,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1749,(R Z2673 u60 60),Z3395⟩,⟨⟨(R Z991 u28 28),Z4104,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 (R u7 Z1973 7) 37),Z2799,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1224,Z2332,(R u121 Z3039 121)⟩,⟨⟨Z494,(R Z3971 u14 14),Z494,Z494⟩,Z1571,(R u57 Z2506 57),Z3292⟩,⟨⟨Z791,Z4055,Z791,Z791⟩,Z1813,Z2693,Z3446⟩,⟨⟨Z1056,Z4120,Z1056,Z1056⟩,Z2048,Z2832,Z3690⟩⟩,⟨⟨⟨Z266,Z3921,Z266,Z266⟩,(R Z1364 u28 28),Z2370,(R u121 Z3136 121)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3988,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1604,Z2568,Z3308⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4071,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u37 Z1885 37),(R u101 Z2742 101),Z3510⟩,⟨⟨Z1112,Z4136,Z1112,Z1112⟩,(R u121 Z2096 121),(R Z2884 u64 64),Z3780⟩⟩,⟨⟨⟨Z334,Z3937,Z334,Z334⟩,(R u92 Z1438 92),Z2407,Z3186⟩,⟨⟨(R u74 Z685 74),Z4005,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2643,Z3335⟩,⟨⟨Z935,Z4088,Z935,Z935⟩,(R u37 Z1912 37),Z2773,Z3578⟩,⟨⟨(R u71 Z1161 71),Z4152,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,(R u57 Z2920 57),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1200,(R u37 Z2291 37),(R u57 Z3010 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3958,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1556,(R Z2482 u108 108),Z3246⟩,⟨⟨(R u71 Z748 71),Z4043,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1753,Z2677,Z3405⟩,⟨⟨(R Z996 u28 28),Z4108,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 (R u71 Z1999 71) 101),Z2806,Z3644⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z1233,Z2346,(R u92 Z3087 92)⟩,⟨⟨Z515,(R Z3975 u14 14),Z515,Z515⟩,Z1582,(R u121 Z2525 121),Z3296⟩,⟨⟨Z800,Z4059,Z800,Z800⟩,Z1825,Z2700,Z3475⟩,⟨⟨Z1067,Z4124,Z1067,Z1067⟩,Z2054,Z2839,Z3710⟩⟩,⟨⟨⟨Z293,Z3925,Z293,Z293⟩,(R Z1393 u89 89),Z2374,(R u121 Z3143 121)⟩,⟨⟨Z611,Z3992,Z611,Z611⟩,(R Z1627 u28 28),(R (R Z2592 u82 82) u122 122),Z3315⟩,⟨⟨Z877,Z4075,Z877,Z877⟩,(R u101 Z1891 101),Z2754,Z3519⟩,⟨⟨(R Z1126 u94 94),Z4140,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2112,Z2888,Z3787⟩⟩,⟨⟨⟨Z360,Z3941,Z360,Z360⟩,Z1469,Z2414,(R Z3205 u122 122)⟩,⟨⟨(R Z702 u94 94),Z4009,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3351⟩,⟨⟨Z947,Z4092,Z947,Z947⟩,(R u101 Z1933 101),Z2784,Z3593⟩,⟨⟨(R u71 Z1169 71),Z4156,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2219 u108 108),(R u57 Z2924 57),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1182,Z4161,Z1182,Z1182⟩,(R u44 Z2225 44),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1495 u89 89) u94 94),Z2435,Z3211⟩,⟨⟨(R u7 Z716 7),(R Z4014 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1724,Z2654,Z3380⟩,⟨⟨Z966,(R Z4097 u60 60),Z966,Z966⟩,(R u101 Z1938 101),Z2792,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1210,(R u101 Z2311 101),(R u121 Z3026 121)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z3964 u14 14),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1562,(R Z2487 u108 108),Z3258⟩,⟨⟨Z768,Z4048,Z768,Z768⟩,Z1761,Z2684,Z3432⟩,⟨⟨Z1032,Z4113,Z1032,Z1032⟩,Z2027,Z2813,Z3663⟩⟩,⟨⟨⟨Z163,Z3913,Z163,Z163⟩,(R u57 Z1254 57),Z2361,(R u57 Z3110 57)⟩,⟨⟨Z540,Z3980,Z540,Z540⟩,Z1591,Z2551,Z3301⟩,⟨⟨(R u1 Z817 1),Z4064,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1850,(R u37 Z2716 37),Z3500⟩,⟨⟨Z1083,Z4129,Z1083,Z1083⟩,Z2061,Z2857,Z3754⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3930,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1429 92),Z2382,Z3168⟩,⟨⟨Z631,Z3997,Z631,Z631⟩,(R (R Z1632 u28 28) u64 64),Z2618,Z3322⟩,⟨⟨Z917,Z4080,Z917,Z917⟩,(R u101 Z1899 101),Z2765,Z3531⟩,⟨⟨(R u7 Z1137 7),Z4145,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u44 Z2128 44),Z2910,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R Z4165 u60 60),Z1193,Z1193⟩,(R u44 Z2232 44),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z370 71),Z3951,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1504,(R u44 Z2446 44),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z733 71),Z4035,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1730,Z2663,Z3386⟩,⟨⟨Z982,Z4101,Z982,Z982⟩,Z1957,Z2796,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3897 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1221,(R u101 Z2322 101),(R u121 Z3036 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z3968 u14 14),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1566,(R u57 Z2497 57),Z3262⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,Z1787,Z2689,Z3439⟩,⟨⟨Z1050,Z4117,Z1050,Z1050⟩,Z2032,Z2829,Z3670⟩⟩,⟨⟨⟨Z188,Z3918,Z188,Z188⟩,Z1360,Z2367,(R u57 Z3117 57)⟩,⟨⟨(R u44 Z553 44),Z3985,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1597,Z2565,Z3305⟩,⟨⟨(R u65 Z849 65),Z4068,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1869 u108 108),(R u101 Z2734 101),Z3506⟩,⟨⟨Z1101,Z4133,Z1101,Z1101⟩,(R u57 Z2074 57),(R Z2881 u64 64),Z3775⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3934 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 (R u90 Z1434 90) 92),Z2394,(R Z3182 u64 64)⟩,⟨⟨(R Z651 u69 69),Z4002,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1651 92),Z2626,Z3328⟩,⟨⟨Z924,Z4085,Z924,Z924⟩,(R u37 Z1907 37),Z2770,Z3574⟩,⟨⟨(R u7 Z1148 7),Z4149,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2164 u108 108) u122 122),(R u57 Z2916 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1197,(R u44 Z2241 44),(R u57 Z2952 57)⟩,⟨⟨(R Z410 u10 10),Z3955,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1553,Z2464,Z3239⟩,⟨⟨(R u71 Z742 71),Z4040,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1750,Z2674,Z3397⟩,⟨⟨(R Z992 u28 28),Z4105,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 (R u7 Z1974 7) 37),Z2800,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1226,Z2335,(R u121 Z3040 121)⟩,⟨⟨Z496,(R Z3972 u14 14),Z496,Z496⟩,Z1572,(R u121 Z2516 121),Z3293⟩,⟨⟨Z794,Z4056,Z794,Z794⟩,Z1814,Z2695,Z3449⟩,⟨⟨Z1058,Z4121,Z1058,Z1058⟩,Z2049,Z2833,Z3691⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3922,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1365 u28 28),Z2371,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z573 74),Z3989,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1606,(R Z2588 u122 122),Z3309⟩,⟨⟨Z865,Z4072,Z865,Z865⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2745 101),Z3512⟩,⟨⟨Z1118,(R Z4137 u60 60),Z1118,Z1118⟩,(R u121 Z2100 121),(R Z2885 u64 64),Z3783⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3938,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1440 92),Z2409,Z3187⟩,⟨⟨(R u74 Z689 74),Z4006,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2644,Z3337⟩,⟨⟨Z938,Z4089,Z938,Z938⟩,(R u37 Z1913 37),Z2780,Z3579⟩,⟨⟨(R u71 Z1163 71),Z4153,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2214,(R u57 Z2921 57),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1201,Z2299,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z424 65),Z3959,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1557,(R Z2483 u108 108),Z3247⟩,⟨⟨(R u71 Z749 71),Z4044,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1754,Z2678,Z3408⟩,⟨⟨(R u92 Z1014 92),Z4109,(R u92 Z1014 92),(R u92 Z1014 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2807,Z3645⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,(R u57 Z1248 57),(R Z2351 u14 14),(R u92 Z3096 92)⟩,⟨⟨Z519,(R Z3976 u14 14),Z519,Z519⟩,Z1583,(R u121 Z2529 121),Z3297⟩,⟨⟨Z804,Z4060,Z804,Z804⟩,Z1831,(R u37 Z2703 37),Z3477⟩,⟨⟨(R Z1072 u69 69),Z4125,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2055,Z2841,Z3713⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u90 Z1421 90) 92),Z2375,(R u121 Z3144 121)⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2593 u82 82) u122 122),Z3317⟩,⟨⟨Z880,(R Z4076 u60 60),Z880,Z880⟩,(R u101 Z1892 101),Z2755,Z3524⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z4141,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2117,Z2906,Z3789⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3943,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1470,Z2415,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z705,Z4010,Z705,Z705⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3353⟩,⟨⟨Z956,Z4093,Z956,Z956⟩,(R u101 Z1934 101),Z2786,Z3596⟩,⟨⟨(R u71 Z1171 71),Z4157,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2220 u108 108),(R u57 Z2925 57),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R Z4162 u60 60),Z1184,Z1184⟩,(R u44 Z2227 44),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z367 71),Z3948,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1496 u89 89) u94 94),(R u44 Z2436 44),Z3225⟩,⟨⟨(R u7 Z720 7),Z4015,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,Z2657,Z3382⟩,⟨⟨Z968,(R Z4098 u60 60),Z968,Z968⟩,(R u101 Z1939 101),Z2793,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1212,(R u101 Z2313 101),(R u121 Z3027 121)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z3965 u14 14),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1563,Z2488,Z3259⟩,⟨⟨Z775,Z4049,Z775,Z775⟩,Z1763,Z2685,Z3433⟩,⟨⟨(R Z1046 u5 5),Z4114,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2028,Z2815,Z3665⟩⟩,⟨⟨⟨Z164,Z3914,Z164,Z164⟩,Z1341,Z2362,(R u57 Z3111 57)⟩,⟨⟨Z541,Z3982,Z541,Z541⟩,Z1592,Z2562,Z3302⟩,⟨⟨(R u1 Z819 1),Z4065,(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1865 u108 108),Z2722,Z3501⟩,⟨⟨Z1097,Z4130,Z1097,Z1097⟩,Z2064,Z2859,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3931,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2385,(R Z3179 u64 64)⟩,⟨⟨Z635,Z3998,Z635,Z635⟩,(R u92 Z1637 92),Z2619,Z3324⟩,⟨⟨Z919,Z4082,Z919,Z919⟩,(R u101 Z1901 101),Z2766,Z3534⟩,⟨⟨(R u7 Z1141 7),Z4146,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2142 u10 10),Z2911,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,(R Z4166 u60 60),Z1194,Z1194⟩,(R u44 Z2234 44),(R u121 Z2942 121)⟩,⟨⟨Z386,Z3952,Z386,Z386⟩,Z1509,Z2450,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4036,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1732,Z2666,Z3388⟩,⟨⟨Z983,Z4102,Z983,Z983⟩,(R u37 (R u7 Z1962 7) 37),Z2797,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3898 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1222,Z2325,(R u121 Z3037 121)⟩,⟨⟨(R u74 Z488 74),(R Z3969 u14 14),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1568,(R u57 Z2499 57),Z3263⟩,⟨⟨(R Z780 u14 14),Z4053,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1791,Z2690,Z3443⟩,⟨⟨Z1051,Z4118,Z1051,Z1051⟩,Z2033,Z2830,Z3677⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,(R Z1362 u28 28),Z2368,(R u57 Z3118 57)⟩,⟨⟨(R u44 Z555 44),Z3986,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1598,Z2566,Z3306⟩,⟨⟨(R u65 Z853 65),Z4069,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1870 u108 108),(R u101 Z2736 101),Z3508⟩,⟨⟨Z1102,Z4134,Z1102,Z1102⟩,(R u57 Z2083 57),Z2882,Z3776⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3935,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u90 Z1435 90) 92),Z2401,Z3183⟩,⟨⟨(R u74 Z679 74),Z4003,(R u74 Z679 74),(R u74 Z679 74)⟩,(R Z1656 u94 94),Z2641,Z3331⟩,⟨⟨Z926,Z4086,Z926,Z926⟩,(R u37 Z1908 37),Z2771,Z3575⟩,⟨⟨(R u7 Z1149 7),(R Z4150 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2170,(R u57 Z2918 57),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,Z1198,Z2276,(R u57 Z2954 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3956,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1554,Z2469,Z3241⟩,⟨⟨(R u71 Z745 71),Z4041,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1751,Z2675,Z3401⟩,⟨⟨(R Z994 u28 28),Z4106,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 (R u71 Z1988 71) 101),Z2802,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,Z2341,(R u121 Z3041 121)⟩,⟨⟨Z499,(R Z3973 u14 14),Z499,Z499⟩,Z1579,(R u121 Z2519 121),Z3294⟩,⟨⟨Z798,Z4057,Z798,Z798⟩,Z1817,Z2696,Z3469⟩,⟨⟨Z1060,Z4122,Z1060,Z1060⟩,Z2051,Z2834,Z3696⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,(R Z1366 u28 28),Z2372,(R u121 Z3138 121)⟩,⟨⟨(R u92 Z589 92),Z3990,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1609,(R (R Z2589 u82 82) u122 122),Z3310⟩,⟨⟨Z868,Z4073,Z868,Z868⟩,(R u101 Z1889 101),Z2748,Z3514⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z4138,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,(R u121 Z2102 121),Z2886,Z3784⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z3939 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1445 92),Z2411,Z3192⟩,⟨⟨(R u74 Z691 74),Z4007,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u37 (R u1 Z1677 1) 37),Z2645,Z3339⟩,⟨⟨Z940,Z4090,Z940,Z940⟩,Z1931,Z2781,Z3589⟩,⟨⟨(R u71 Z1165 71),Z4154,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2217 u108 108),(R u57 Z2922 57),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1202,(R u101 Z2304 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z431 65),(R Z3960 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1558,(R Z2484 u108 108),Z3252⟩,⟨⟨(R u71 Z751 71),Z4045,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1755,Z2679,Z3424⟩,⟨⟨Z1023,Z4110,Z1023,Z1023⟩,Z2011,Z2808,Z3651⟩⟩,⟨⟨⟨Z157,Z3908,Z157,Z157⟩,(R u57 Z1250 57),Z2356,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z529,(R (R Z3977 u14 14) u60 60),Z529,Z529⟩,Z1588,(R u121 Z2532 121),Z3298⟩,⟨⟨Z805,Z4061,Z805,Z805⟩,(R u44 Z1836 44),(R u37 Z2706 37),Z3495⟩,⟨⟨(R Z1075 u69 69),(R Z4126 u60 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2056,Z2843,Z3739⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3927,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u90 Z1422 90) 92),Z2377,(R u121 Z3149 121)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z3994,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R Z1629 u28 28) u64 64),Z2594,Z3318⟩,⟨⟨Z883,Z4077,Z883,Z883⟩,(R u101 Z1895 101),Z2758,Z3525⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z4142,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u44 Z2118 44),Z2907,Z3792⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3944,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1471,Z2420,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u7 Z710 7),Z4011,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2650,Z3359⟩,⟨⟨Z958,Z4094,Z958,Z958⟩,(R u101 Z1935 101),Z2788,Z3602⟩,⟨⟨(R u71 Z1172 71),Z4158,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2221 u108 108),(R u57 Z2926 57),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1187,Z4163,Z1187,Z1187⟩,(R u44 Z2228 44),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z368 71),Z3949,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1498 u89 89) u94 94),(R u44 Z2442 44),Z3229⟩,⟨⟨(R u7 Z722 7),Z4016,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1728,Z2659,Z3384⟩,⟨⟨Z970,Z4099,Z970,Z970⟩,(R u101 Z1940 101),Z2794,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3895,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1217,(R u101 Z2317 101),(R u121 Z3028 121)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z3966 u14 14),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1564,(R u57 Z2490 57),Z3260⟩,⟨⟨Z776,Z4050,Z776,Z776⟩,Z1765,Z2687,Z3434⟩,⟨⟨(R Z1047 u5 5),Z4115,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z2030,Z2817,Z3666⟩⟩,⟨⟨⟨Z180,Z3915,Z180,Z180⟩,Z1353,Z2365,(R u57 Z3112 57)⟩,⟨⟨Z546,Z3983,Z546,Z546⟩,Z1594,Z2563,Z3303⟩,⟨⟨(R u1 Z823 1),Z4066,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1866 u108 108),(R u101 Z2729 101),Z3503⟩,⟨⟨Z1098,Z4131,Z1098,Z1098⟩,(R u57 Z2067 57),Z2862,Z3757⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3932,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2388,(R Z3180 u64 64)⟩,⟨⟨(R Z646 u69 69),Z4000,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 Z1638 92),Z2620,Z3325⟩,⟨⟨Z921,Z4083,Z921,Z921⟩,(R u101 (R Z1904 u69 69) 101),Z2767,Z3545⟩,⟨⟨(R u7 Z1143 7),Z4147,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u74 Z2152 74),(R u57 Z2914 57),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,Z4167,Z1195,Z1195⟩,(R u44 Z2236 44),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z387,Z3953,Z387,Z387⟩,Z1515,(R u44 Z2453 44),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4037,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1734,(R Z2668 u60 60),Z3390⟩,⟨⟨Z989,Z4103,Z989,Z989⟩,(R u37 (R u7 Z1971 7) 37),Z2798,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1223,Z2329,(R u121 Z3038 121)⟩,⟨⟨Z493,(R Z3970 u14 14),Z493,Z493⟩,Z1569,(R u57 Z2503 57),Z3291⟩,⟨⟨Z788,Z4054,Z788,Z788⟩,Z1799,Z2692,Z3445⟩,⟨⟨Z1054,Z4119,Z1054,Z1054⟩,Z2036,Z2831,Z3689⟩⟩,⟨⟨⟨Z259,Z3920,Z259,Z259⟩,(R Z1363 u28 28),Z2369,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z564 44),Z3987,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1600,Z2567,Z3307⟩,⟨⟨(R u65 Z856 65),Z4070,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1882 37),(R u101 Z2738 101),Z3509⟩,⟨⟨Z1105,Z4135,Z1105,Z1105⟩,(R u121 Z2093 121),(R Z2883 u64 64),Z3778⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R u90 Z1436 90) 92),Z2404,(R Z3184 u64 64)⟩,⟨⟨(R u74 Z683 74),Z4004,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1659,Z2642,Z3333⟩,⟨⟨Z932,Z4087,Z932,Z932⟩,(R u37 Z1909 37),Z2772,Z3577⟩,⟨⟨(R u71 Z1158 71),Z4151,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2188,(R u57 Z2919 57),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1199,(R u37 Z2278 37),Z2999⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3957 u60 60),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1555,Z2471,Z3245⟩,⟨⟨(R u71 Z746 71),Z4042,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1752,Z2676,Z3403⟩,⟨⟨(R Z995 u28 28),Z4107,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 (R u71 Z1997 71) 101),Z2803,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1229,Z2343,(R u92 Z3085 92)⟩,⟨⟨Z503,(R Z3974 u14 14),Z503,Z503⟩,Z1581,(R u121 Z2523 121),Z3295⟩,⟨⟨Z799,Z4058,Z799,Z799⟩,Z1818,Z2698,Z3471⟩,⟨⟨Z1064,Z4123,Z1064,Z1064⟩,Z2052,Z2837,Z3708⟩⟩,⟨⟨⟨Z290,Z3924,Z290,Z290⟩,(R u92 Z1372 92),Z2373,(R u121 Z3142 121)⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,Z1614,(R (R Z2591 u82 82) u122 122),Z3314⟩,⟨⟨Z876,Z4074,Z876,Z876⟩,(R u101 Z1890 101),Z2753,Z3515⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z4139,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,(R u121 Z2106 121),Z2887,Z3786⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3940,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1447,Z2412,Z3198⟩,⟨⟨(R u74 Z696 74),Z4008,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2646,Z3341⟩,⟨⟨Z943,Z4091,Z943,Z943⟩,(R u101 Z1932 101),Z2783,Z3591⟩,⟨⟨(R u71 Z1167 71),(R Z4155 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2218 u108 108),(R u57 Z2923 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1205,(R u101 Z2307 101),(R u57 Z3014 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z3961 u14 14),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1559,Z2485,Z3253⟩,⟨⟨Z758,Z4046,Z758,Z758⟩,Z1758,Z2681,Z3425⟩,⟨⟨Z1025,(R Z4111 u60 60),Z1025,Z1025⟩,Z2023,Z2810,Z3658⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,(R u57 Z1251 57),Z2358,Z3105⟩,⟨⟨Z535,(R Z3978 u14 14),Z535,Z535⟩,Z1589,Z2537,Z3299⟩,⟨⟨Z811,(R Z4062 u60 60),Z811,Z811⟩,Z1841,(R u37 Z2710 37),Z3496⟩,⟨⟨Z1076,(R Z4127 u60 60),Z1076,Z1076⟩,Z2057,Z2855,Z3746⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3928,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 (R u90 Z1423 90) 92),Z2379,(R u121 Z3150 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3995,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R Z1630 u64 64),Z2615,Z3319⟩,⟨⟨(R Z885 u26 26),Z4078,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u101 Z1896 101),Z2762,Z3527⟩,⟨⟨Z1129,Z4143,Z1129,Z1129⟩,(R u44 Z2119 44),Z2908,Z3794⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3945,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1473,Z2430,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u7 Z713 7),Z4012,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2651,Z3372⟩,⟨⟨Z961,Z4095,Z961,Z961⟩,(R u101 Z1936 101),Z2790,Z3604⟩,⟨⟨(R u71 Z1174 71),(R Z4159 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2222,(R u57 Z2927 57),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
