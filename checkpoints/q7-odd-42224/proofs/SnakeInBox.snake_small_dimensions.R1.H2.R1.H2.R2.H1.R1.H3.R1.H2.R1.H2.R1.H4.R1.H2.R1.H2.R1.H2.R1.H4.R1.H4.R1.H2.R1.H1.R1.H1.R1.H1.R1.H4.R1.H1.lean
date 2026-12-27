import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2267079 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 8707709976289488486540) (lf 121510666272924) (lf 3539313)) (node (lf 14026940553) (lf 104465886920854) (lf 128108608430249) (lf 139653010145376)) (node (lf 981871590655615122) (lf 106115624304800) (lf 8523800663) (lf 981871590655615122)) (node (lf 94569275629730) (lf 132506252353681) (lf 3375413) (lf 94569275629730))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 53332690051105) (lf 105563317338136)) (node (lf 204821) (lf 104466155389082) (lf 62129722466349) (lf 204821)) (node (lf 14966595743) (lf 127008023060679) (lf 140203706269886) (lf 14966595743)) (node (lf 127005338443943) (lf 103367511405016791359471638) (lf 3547567) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 132503030833321) (lf 1603340847951921220) (lf 117659019165736)) (node (lf 118207768879251) (lf 35738356211743) (lf 140203907735727) (lf 118207768879251)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 3514795) (lf 123705863954589)) (node (lf 89464347826477860678565896) (lf 53332287348761) (lf 3391829) (lf 89464347826477860678565896))) (node (node (lf 385041) (lf 3825508373) (lf 130857387475110) (lf 117660629778496)) (node (lf 119307817394327) (lf 105015911309487) (lf 1085498367919587536) (lf 119307817394327)) (node (lf 11208532131) (lf 14027432077) (lf 3490073) (lf 11208532131)) (node (lf 129204361732267) (lf 1794139) (lf 3514795) (lf 129204361732267)))) (node (node (node (lf 10872832132) (lf 3288719399) (lf 140202833862875) (lf 3539315)) (node (lf 7674638256168252833928) (lf 35737953558569) (lf 15638012073) (lf 1966192)) (node (lf 121506840682651) (lf 1613893) (lf 7986667575) (lf 121506840682651)) (node (lf 30239321546787) (lf 745555) (lf 3506485) (lf 30239321546787))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 123709622460577) (lf 126454038577176)) (node (lf 86321931657363) (lf 4094124061) (lf 131957302051020) (lf 86321931657363)) (node (lf 14966579351) (lf 1646665) (lf 7584096321) (lf 14966579351)) (node (lf 819750800968704162) (lf 119311441649815) (lf 3375433) (lf 819750800968704162))) (node (node (lf 900812294115631236) (lf 132504104607913) (lf 1603340847951675428) (lf 139649252048936)) (node (lf 118209782210711) (lf 69823216705591) (lf 1080995317913796782) (lf 118209782210711)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 3227913) (lf 88521223381137)) (node (lf 792726454291169416) (lf 5973286937) (lf 3539285) (lf 792726454291169416))) (node (node (lf 1433759) (lf 1387141673934684180) (lf 7047274537) (lf 1572928)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 1085497268139327664) (lf 7969714099905612644488)) (node (lf 2751766563) (lf 8707854109071898083468) (lf 3178785) (lf 2751766563)) (node (lf 1417261) (lf 14967087323) (lf 3457381) (lf 1417261)))) (node (node (node (lf 4630585349) (lf 4228243495) (lf 140202699612375) (lf 3219847)) (node (lf 10403111059) (lf 3825541145) (lf 16040960235) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 112713432342661) (lf 8523833403) (lf 8117414157133615939724)) (node (lf 56628540137507) (lf 1531274456747098180) (lf 3473719) (lf 56628540137507))) (node (node (lf 9740061028098951421956) (lf 97318524526761) (lf 1013431976446263456) (lf 109961632350236)) (node (lf 1237015) (lf 106115557187757) (lf 1957999) (lf 1237015)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 3252619) (lf 53328528793625)) (node (lf 22542605918217) (lf 118761685827734) (lf 3162443) (lf 22542605918217))) (node (node (lf 42334217805837) (lf 8855301943827497287824) (lf 108203214755541699262988326) (lf 102266795671606)) (node (lf 1253401) (lf 106115691405487) (lf 7584211053) (lf 1253401)) (node (lf 123705863938193) (lf 1925339) (lf 3244301) (lf 123705863938193)) (node (lf 1044931881915941000) (lf 14564384969) (lf 3490135) (lf 1044931881915941000))) (node (node (lf 2214731785) (lf 93696104730989123407855654) (lf 7584161865) (lf 131954818023496)) (node (lf 972865490711117960) (lf 9371806279240076607646) (lf 1007715) (lf 972865490711117960)) (node (lf 3020234789) (lf 12396644407632368042000) (lf 3375401) (lf 3020234789)) (node (lf 103915460059301) (lf 6241869853) (lf 3408231) (lf 103915460059301)))) (node (node (node (lf 11074084997) (lf 11745452199) (lf 1144036915530088606) (lf 3408255)) (node (lf 172051) (lf 855787295844155546) (lf 7584194667) (lf 172051)) (node (lf 2080595991) (lf 1630279) (lf 17114710238) (lf 2080595991)) (node (lf 10847144912193109418018) (lf 1531274456746983444) (lf 3522875) (lf 10847144912193109418018))) (node (node (lf 92918464454789) (lf 132503030849705) (lf 811043) (lf 139648446742556)) (node (lf 47832447000599) (lf 103916332482716) (lf 13503584176538450182190) (lf 47832447000599)) (node (lf 53328528744465) (lf 128107668906183) (lf 3350935) (lf 53328528744465)) (node (lf 57727112241161) (lf 6510288983) (lf 3293515) (lf 57727112241161))) (node (node (lf 95118293082253) (lf 417811) (lf 128108608413863) (lf 126456051843126)) (node (lf 84628054252200188107210760) (lf 106115691372703) (lf 7583965233) (lf 84628054252200188107210760)) (node (lf 123708011454617) (lf 5167947789) (lf 3293455) (lf 123708011454617)) (node (lf 58827831877675) (lf 123709622395033) (lf 3318163) (lf 58827831877675))) (node (node (lf 11879456909) (lf 12752183462) (lf 132506789404873) (lf 131955757547606)) (node (lf 10404368998033204142098) (lf 96716463925156082222497824) (lf 811059) (lf 10404368998033204142098)) (node (lf 368677) (lf 132505178579089) (lf 3309867) (lf 368677)) (node (lf 130303739076749) (lf 12839366271999406604316) (lf 3211631) (lf 130303739076749))))) (node (node (node (node (lf 1204357) (lf 8707709974640019669132) (lf 1826911) (lf 3359091)) (node (lf 11879587985) (lf 4362543159) (lf 16175145161) (lf 131956831289446)) (node (lf 1286173) (lf 869299194305052832) (lf 8523800631) (lf 1286173)) (node (lf 94569074278532) (lf 1008921229187940496) (lf 3391797) (lf 94569074278532))) (node (node (lf 1122313) (lf 16040583343) (lf 6510321697) (lf 109961363914776)) (node (lf 1946329093) (lf 1548349) (lf 7315497005) (lf 1946329093)) (node (lf 10671579287) (lf 14362935495) (lf 8523751521) (lf 10671579287)) (node (lf 127005875314855) (lf 103367511432038389123694614) (lf 3211591) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 1603340847951921188) (lf 123156577386536)) (node (lf 100615985504407) (lf 69823350956087) (lf 140203773485287) (lf 100615985504407)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 3547567) (lf 106113677910169)) (node (lf 92919941079177) (lf 48934106505241) (lf 3424597) (lf 92919941079177))) (node (node (lf 148437157003280) (lf 1387141674337452068) (lf 1908841) (lf 123158187999296)) (node (lf 119307280507017) (lf 105015911309471) (lf 1085498367919587504) (lf 119307280507017)) (node (lf 11476983971) (lf 15906480325) (lf 3522841) (lf 11476983971)) (node (lf 102815948431523) (lf 6376104027) (lf 3375461) (lf 102815948431523)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 140202833862871) (lf 3252619)) (node (lf 1204243) (lf 31339772715033) (lf 1080992019110232232) (lf 2080894)) (node (lf 121508719730837) (lf 598085) (lf 1908953) (lf 121508719730837)) (node (lf 56627600613411) (lf 679955) (lf 3522869) (lf 56627600613411))) (node (node (lf 40133852274697) (lf 62125695672361) (lf 1013431976714764496) (lf 131951596797976)) (node (lf 86321931657349) (lf 4362575917) (lf 131957302050988) (lf 86321931657349)) (node (lf 14966841503) (lf 40136939708425) (lf 3187075) (lf 14966841503)) (node (lf 1035923583082487970) (lf 122609976533143) (lf 3408201) (lf 1035923583082487970))) (node (node (lf 1155085) (lf 132503030800529) (lf 1892455) (lf 105564659515436)) (node (lf 819742003801809042) (lf 69823216672815) (lf 1144046262788374702) (lf 819742003801809042)) (node (lf 106113677893785) (lf 181426532859980) (lf 3293449) (lf 106113677893785)) (node (lf 1044931881915957412) (lf 123709622509769) (lf 3359063) (lf 1044931881915957412))) (node (node (lf 11678236816) (lf 1387141674337337364) (lf 62129454243913) (lf 139650862661696)) (node (lf 972865490711134356) (lf 140200551833775) (lf 974947) (lf 972865490711134356)) (node (lf 303139) (lf 1712209) (lf 3359011) (lf 303139)) (node (lf 90673421238059478307651620) (lf 122060556427418) (lf 3506533) (lf 90673421238059478307651620)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 140202699579551) (lf 3416479)) (node (lf 1220629) (lf 94905178124558541550665770) (lf 16040943787) (lf 1220629)) (node (lf 8117414155484147122316) (lf 13691846853) (lf 2089087) (lf 8117414155484147122316)) (node (lf 56628540203047) (lf 1531274456747098132) (lf 3506487) (lf 56628540203047))) (node (node (lf 9740205143287027277828) (lf 106114751783085) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 30238247673875) (lf 106115557187741) (lf 62129856929895) (lf 30238247673875)) (node (lf 18143888220177) (lf 99135754527527676485861384) (lf 3285391) (lf 18143888220177)) (node (lf 57727112241189) (lf 999917878962077846) (lf 3195211) (lf 57727112241189))) (node (node (lf 9887797112474236461060) (lf 450611) (lf 108203214782563297027211302) (lf 105565330604086)) (node (lf 18143619768329) (lf 106115691405471) (lf 62129856946257) (lf 18143619768329)) (node (lf 123708011454621) (lf 15705260236) (lf 3162383) (lf 123708011454621)) (node (lf 1400875) (lf 119311441666201) (lf 3539287) (lf 1400875))) (node (node (lf 3288473609) (lf 93696104730989123407855638) (lf 7584161833) (lf 1638472)) (node (lf 32437539397651) (lf 1581121) (lf 1007699) (lf 32437539397651)) (node (lf 335909) (lf 123709085556937) (lf 3408169) (lf 335909)) (node (lf 130303739125925) (lf 6510321741) (lf 3457383) (lf 130303739125925)))) (node (node (node (lf 13221568645) (lf 12819226795) (lf 1843297) (lf 3539327)) (node (lf 1946361877) (lf 104466222637226) (lf 7315742765) (lf 1946361877)) (node (lf 4228112407) (lf 56630687899719) (lf 17114710206) (lf 4228112407)) (node (lf 100616656707747) (lf 1761367) (lf 3350935) (lf 100616656707747))) (node (node (lf 110510650499205) (lf 132504104607919) (lf 7181492323) (lf 100066832859176)) (node (lf 47832446984211) (lf 1564735) (lf 140203907735787) (lf 47832446984211)) (node (lf 53330676293657) (lf 119310502125705) (lf 3449251) (lf 53330676293657)) (node (lf 31339370061833) (lf 5973401673) (lf 3342667) (lf 31339370061833))) (node (node (lf 112711552868493) (lf 3959873587) (lf 130857454854342) (lf 1490998)) (node (lf 84628054252200188107194376) (lf 140200686117047) (lf 111225344864161882050265136) (lf 84628054252200188107194376)) (node (lf 123708011454609) (lf 14027432133) (lf 3326223) (lf 123708011454609)) (node (lf 10994736874783114616866) (lf 15101272217) (lf 3408225) (lf 10994736874783114616866))) (node (node (lf 14026940557) (lf 12752183446) (lf 132506789404841) (lf 1753174)) (node (lf 102815008792731) (lf 106115691421873) (lf 679987) (lf 102815008792731)) (node (lf 303109) (lf 132506252353737) (lf 3440941) (lf 303109)) (node (lf 6936768500368374268044) (lf 123709890977949) (lf 3441009) (lf 6936768500368374268044))))) (node (node (node (node (lf 1335429) (lf 8707709976289488437388) (lf 69825498701911) (lf 3391859)) (node (lf 14027071633) (lf 3825655849) (lf 16175145129) (lf 1884262)) (node (lf 85837127663780156267462668) (lf 106115624206496) (lf 7986798679) (lf 85837127663780156267462668)) (node (lf 94569275629700) (lf 1080978823225868432) (lf 3424565) (lf 94569275629700))) (node (node (lf 22541666164741) (lf 1450033) (lf 106389051217826615441096736) (lf 117657945423896)) (node (lf 237589) (lf 4362575931) (lf 132507057873069) (lf 237589)) (node (lf 12819095707) (lf 15436677319) (lf 8523751489) (lf 12819095707)) (node (lf 127005875298467) (lf 122610110881991) (lf 3227975) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 1603338648525766692) (lf 131952670539816)) (node (lf 118208171548823) (lf 34638576148527) (lf 140203773485231) (lf 118208171548823)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 3178761) (lf 123705863954585)) (node (lf 97318121824393) (lf 6510288969) (lf 3473749) (lf 97318121824393))) (node (node (lf 1302673) (lf 1387141674337452052) (lf 7584161895) (lf 126456722931776)) (node (lf 119307817394313) (lf 140200551866551) (lf 1085498367919390896) (lf 119307817394313)) (node (lf 93469629776035) (lf 15906611405) (lf 3326235) (lf 93469629776035)) (node (lf 129205167038635) (lf 6241869907) (lf 3391845) (lf 129205167038635)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 123710025162911) (lf 3449251)) (node (lf 1812127763) (lf 4362543145) (lf 1925227) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 630853) (lf 1900760) (lf 8117288054694580748428)) (node (lf 30239724216359) (lf 6107619411) (lf 3359031) (lf 30239724216359))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 1013431976714764448) (lf 1245208)) (node (lf 83572884127876) (lf 4362575901) (lf 130307833036972) (lf 83572884127876)) (node (lf 1318945) (lf 57729259986953) (lf 3195139) (lf 1318945)) (node (lf 1035927981531652258) (lf 122060287959238) (lf 3457353) (lf 1035927981531652258))) (node (node (lf 24740957921293) (lf 132504104607889) (lf 108203214782563847118798918) (lf 131952938975276)) (node (lf 963857191877664914) (lf 69823216672799) (lf 1144045712696983726) (lf 963857191877664914)) (node (lf 123705863938201) (lf 1794253) (lf 3178765) (lf 123705863938201)) (node (lf 1044928033423917192) (lf 15101272279) (lf 3408215) (lf 1044928033423917192))) (node (node (lf 1187857) (lf 1499191) (lf 62129454243881) (lf 117661166649416)) (node (lf 972861642219094152) (lf 140200551833759) (lf 974931) (lf 972861642219094152)) (node (lf 3020234789) (lf 62128917192777) (lf 3227943) (lf 3020234789)) (node (lf 90673421238059478307602444) (lf 1810525) (lf 3539301) (lf 90673421238059478307602444)))) (node (node (node (lf 78582687194285503361908741) (lf 12819243183) (lf 1008928926708973726) (lf 3359103)) (node (lf 1677893651) (lf 94905178124558541550665754) (lf 130857723322538) (lf 1677893651)) (node (lf 8117414157133615890572) (lf 13423386756) (lf 115457101795695841518534718) (lf 8117414157133615890572)) (node (lf 10846928735012546469922) (lf 1531272257321074708) (lf 3522871) (lf 10846928735012546469922))) (node (node (lf 9740205152083120300036) (lf 132503030849709) (lf 843875) (lf 131951865233436)) (node (lf 47830433718291) (lf 103916399599773) (lf 69826572574823) (lf 47830433718291)) (node (lf 35736342732825) (lf 119311039013063) (lf 3293443) (lf 35736342732825)) (node (lf 57727649128487) (lf 122060220711062) (lf 3244363) (lf 57727649128487))) (node (node (lf 9887797121271134814221) (lf 483379) (lf 131407277777095) (lf 109963377180726)) (node (lf 84628054252200188107210772) (lf 140200686117051) (lf 62129856946225) (lf 84628054252200188107210772)) (node (lf 106113677861009) (lf 1679437) (lf 3211535) (lf 106113677861009)) (node (lf 32438747504683) (lf 14564384921) (lf 3277149) (lf 32438747504683))) (node (node (lf 5435957257) (lf 93696104703966975552176150) (lf 7047028777) (lf 139651399532616)) (node (lf 50031738724379) (lf 4362592317) (lf 1007667) (lf 50031738724379)) (node (lf 2751766533) (lf 114912724066449) (lf 3457321) (lf 2751766533)) (node (lf 130304007577765) (lf 6510321693) (lf 3506535) (lf 130304007577765)))) (node (node (node (lf 11074183301) (lf 16040452267) (lf 53332690051153) (lf 92369177608216)) (node (lf 1946361877) (lf 104466222637210) (lf 7584194637) (lf 1946361877)) (node (lf 10805829783) (lf 179226167279687) (lf 17114579134) (lf 10805829783)) (node (lf 127004935774371) (lf 103367511432038939215151174) (lf 3408193) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 6913024035) (lf 105564391079976)) (node (lf 47832447049751) (lf 35738356244511) (lf 140203907735783) (lf 47832447049751)) (node (lf 87046201075363972919820304) (lf 128106595147913) (lf 3457285) (lf 87046201075363972919820304)) (node (lf 89464347826477860678582308) (lf 5973401625) (lf 3244369) (lf 89464347826477860678582308))) (node (node (lf 95118293049477) (lf 3959840803) (lf 130857454854310) (lf 139650191573046)) (node (lf 119307280507029) (lf 140200686117039) (lf 132507192074417) (lf 119307280507029)) (node (lf 2617548835) (lf 14832771277) (lf 3375385) (lf 2617548835)) (node (lf 10994736881380318601250) (lf 14564270233) (lf 3440993) (lf 10994736881380318601250))) (node (node (lf 10805715081) (lf 12282282134) (lf 15638257865) (lf 139652339056726)) (node (lf 102814874558611) (lf 869299194305052832) (lf 13651140118577370775602) (lf 102814874558611)) (node (lf 95119098552483) (lf 123709085524113) (lf 3457325) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 123709890863261) (lf 3457393) (lf 8707709976289488486564))))) (node (node (node (node (lf 1335443) (lf 1433647) (lf 12913288357932669026334) (lf 3506547)) (node (lf 14027202705) (lf 3825655833) (lf 132506789159081) (lf 139653412798566)) (node (lf 88521223397525) (lf 106115489988768) (lf 7986798647) (lf 88521223397525)) (node (lf 1368103) (lf 712787) (lf 3473717) (lf 1368103))) (node (node (lf 40133852209157) (lf 35737416605737) (lf 123710025179297) (lf 123155503644696)) (node (lf 172037) (lf 4094124077) (lf 132507057627309) (lf 172037)) (node (lf 12819095703) (lf 15436792007) (lf 8523620417) (lf 12819095703)) (node (lf 127005875364007) (lf 122610110881943) (lf 3342663) (lf 127005875364007))) (node (node (lf 756688309946753156) (lf 106114751733905) (lf 1603340847549022244) (lf 1376296)) (node (lf 118209782161559) (lf 34638576148511) (lf 140203773452463) (lf 118209782161559)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 3211529) (lf 123708011454623)) (node (lf 128104984289447) (lf 6510288921) (lf 3490133) (lf 128104984289447))) (node (node (lf 1433745) (lf 1387139474911428628) (lf 7047274569) (lf 131954281152576)) (node (lf 720660063086346376) (lf 140200551866543) (lf 1085498367650955440) (lf 720660063086346376)) (node (lf 1351717) (lf 14832738445) (lf 3522845) (lf 1351717)) (node (lf 1053937981860438178) (lf 8255168603) (lf 3424613) (lf 1053937981860438178)))) (node (node (node (lf 2483101701) (lf 3154468903) (lf 140202833862815) (lf 3187075)) (node (lf 10134659219) (lf 4362543129) (lf 7315742763) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 565253) (lf 8523833451) (lf 8117414157133615939732)) (node (lf 56628540153895) (lf 5570600981) (lf 3408183) (lf 56628540153895))) (node (node (lf 40134926082057) (lf 62126769446953) (lf 1013431976714698912) (lf 139648178307096)) (node (lf 85771907383428) (lf 4094009373) (lf 131957301805228) (lf 85771907383428)) (node (lf 18144022470681) (lf 99135754527527676485877828) (lf 3227907) (lf 18144022470681)) (node (lf 1384489) (lf 122060287959190) (lf 3490121) (lf 1384489))) (node (node (lf 24740957888517) (lf 8855234388183685070992) (lf 108203214782563847118798886) (lf 1409068)) (node (lf 963870386419851410) (lf 106115691405495) (lf 1974385) (lf 963870386419851410)) (node (lf 106113677893777) (lf 1925325) (lf 3195149) (lf 106113677893777)) (node (lf 1044931881915957384) (lf 123709622509721) (lf 3473751) (lf 1044931881915957384))) (node (node (lf 1140957193) (lf 34638307581975) (lf 57731273269289) (lf 126457259802696)) (node (lf 972865490711134344) (lf 9371810785588483047582) (lf 974899) (lf 972865490711134344)) (node (lf 24741763391493) (lf 62127843385361) (lf 3309863) (lf 24741763391493)) (node (lf 97318390292645) (lf 6510321755) (lf 3359079) (lf 97318390292645)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 1144037465621479582) (lf 3383707)) (node (lf 1946329107) (lf 105016045559963) (lf 1941613) (lf 1946329107)) (node (lf 4228128799) (lf 13691822212) (lf 140203773386943) (lf 4228128799)) (node (lf 10847144907794660253730) (lf 1531274456344330260) (lf 3359035) (lf 10847144907794660253730))) (node (node (lf 84122371432581) (lf 106114751783081) (lf 876643) (lf 1277980)) (node (lf 30238650343447) (lf 106115557073053) (lf 62129856897071) (lf 30238650343447)) (node (lf 53328528777241) (lf 128107132035271) (lf 3326211) (lf 53328528777241)) (node (lf 57728185999399) (lf 1777753) (lf 3260747) (lf 57728185999399))) (node (node (lf 95117487743109) (lf 417827) (lf 131407277777063) (lf 117659958689846)) (node (lf 84628054252196339615170568) (lf 106115691372719) (lf 7584194641) (lf 84628054252196339615170568)) (node (lf 123705863905425) (lf 6241755205) (lf 3244303) (lf 123705863905425)) (node (lf 32438613270563) (lf 15101272265) (lf 3211615) (lf 32438613270563))) (node (node (lf 10805715085) (lf 105015642742935) (lf 16175145191) (lf 126458199326806)) (node (lf 50031738740763) (lf 4362592289) (lf 811091) (lf 50031738740763)) (node (lf 3020201989) (lf 123709085556881) (lf 3522857) (lf 3020201989)) (node (lf 130304812884133) (lf 6241755165) (lf 3539303) (lf 130304812884133)))) (node (node (node (lf 13221798021) (lf 12819226791) (lf 6510338141) (lf 100065759117336)) (node (lf 1677893637) (lf 103366643761306) (lf 7584194605) (lf 1677893637)) (node (lf 12819112095) (lf 179227241021511) (lf 140203706269886) (lf 12819112095)) (node (lf 100617059377319) (lf 103367511432038939215151126) (lf 3440961) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 7315431461) (lf 109962437656616)) (node (lf 100615582834835) (lf 35738356211759) (lf 132507192058031) (lf 100615582834835)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 3482023) (lf 106113677910173)) (node (lf 89464347826474012186542088) (lf 53332287348809) (lf 3375445) (lf 89464347826474012186542088))) (node (node (lf 112711552966797) (lf 3959840787) (lf 127558852591782) (lf 1523770)) (node (lf 88520954929289) (lf 140200686117023) (lf 132506789224625) (lf 88520954929289)) (node (lf 87650737709102135901454371) (lf 15906513101) (lf 3408153) (lf 87650737709102135901454371)) (node (lf 102816082665643) (lf 1008925627905540248) (lf 3490145) (lf 102816082665643))) (node (node (lf 11879456905) (lf 104465886920854) (lf 15638257833) (lf 1835104)) (node (lf 120409073885339) (lf 106115624304816) (lf 8523800679) (lf 120409073885339)) (node (lf 95119098552453) (lf 132505178546321) (lf 3522861) (lf 95119098552453)) (node (lf 8707655931444491223180) (lf 123160135155916) (lf 3482023) (lf 8707655931444491223180))))))
set_option maxRecDepth 524288 in
private def p2267079 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90c14c45f38872151214cc6cd053201aa2f0c25304e5176612982708ba30804252c4a506a5161616e85848b670ad4380459b8a121f0229bc59b0a6d15962cd8564869717641a540638bb2018a000c5d90001152e2ec854a8adb182c2b645a58c1616922d0c6110b6514b6308852c8a9f18442a7453d8c1e14f22bbc5a10aed15fe2d0857e8aa7184c2a945b98bc217422d7c5e10b5d00562ff80148b5b17fc2fe456b8bfe17ca2acc5ff0b59057e30b815e89fb181c27e45578c1213f22a9c60509f90d2e2dc834a82bf15ac0af40638ab2018a29ec55300c514d62ab8062802b14f400a40018a6a000229bc53700011ca603287288e6f0f1439b47c1877a1f0225bc507096d1c0e1e886d6897f096c381447b88f612fa355c2190d551f2e1be806a8f9312d43e3c435089d1f1616d83048f87102c21647c1870e02e41cf452d8a5a00022ccc5a10b31165e30b85968d93020c36447bf89f2110a2a2c6170a8908d6122823500d51ef60f1829a8f77088c03547b9819209ea1b3c279033e1a9a1b2c36506ce08023dbc2b50f6b079414d47b386ba0d94272438f871e0e422b4c0630aa6183c2b447b180ce019417847af84a61caa23cc479097a139a3d6c321075915d6133857503790e3e27b838f08891eae1c383928dd309ec13c80c30dd11ea60cf82788f4f139c274836509220d4a3d2c01d015d0b4e15982d28f47049c03547a1808a03ba3cfc2d905ae01aa3cec40b0759147e377840f0a3d1e6e12386c28f330bac176806a8f2f031c077468f869e1a3a3cac38707411e4e1a883fe8f230684263845c8f1f13bc276877a8f1b05f40f181fa897f068425f845c8f1701640a481148f1302c41d045498c1615223c3c3dd091201141a44785897a116a3c1c6870a0e19723c0c67d0a1219723bfc3cd075d1df62f785708ef7099435883928ef3121428645bb8b760d2a3b9c3c701421dca3bbc17308e607023bac43508d21c9c3a784428ee7036c2c182648ee3095415282648edf094c13a46c784fa09ec10f86c68edb0e1c1dd830b072a17a4220443b887610f4348476b89061da61eb850c8ecf02dc05985308ecb05cc3b1c25304cd1d860c3827c8ebf0a3c135474d86161d32362c26709f60e4a2bac6c50ae91d760cd86b88eb702e4284827285a70b4c14cc0fb05311d6618d84508ac7090c119806a8a87150c2b145558aaa018a3abc31b0eab10d422647538d3209a229fc53f0ae91d460d182788e6f027439b45b58b6a0d2a3a7c5e50ae51d3621a84408e97031c1d84421884203523a4c30b08e211223a3c3c7027603523a2c0a50e870fd439e4741888a13dc1ca473d878a1cf239fc30b0bb51cf618583988e77031c13d4739857609e239bc137005e036a39ac16704cd1cce050839481bf037c0e445b7890e13a20b7c16f038114ce1a585330b6d1cc602f82048e5f063416282708ac317842b046ad854e09543564603828a180a396c0c704f91cae283818f04e11ca6033824305e20c12354c2b705fe0c1c16f86a88e4f11a40c781bc8e4b063c23781be8e470c1420787148e43028413545cb8c2e172a0c2c2cf053906060c0800503091c7e0aa824706091c76090808300d51c6e06283ae8e33030c0354239847201aa38bc1a308bd1c56126823b00d51c4e1bf806a8b63020c10b806a8a5714ac2d8834a8e230954152826289030c9c2408322843b12442658223043a0a6a387c387073d1c361988075065d1c2e05083c904ca13ec1ca47098a220a4a383c4450e0b1a64131460d8442085c0e745c38c1a170a381c503059209ca380c2e100d60b8e07d82e305390b860ef82e08b6716cc1a542e185c20a6a37fc2e705d201aa37ec58b04d11bee205851c8df3078c14f46cd85a21b3237bc29d053e1b7e08f86de8deb08c403546f385ca09ea378c14b01cd1bbe16e82df00d51bb60e7816103a11bae167827a8dd3067c03546e78d620e52372c239039d1b8e155864e8dc31ac413446df843601aa36ec24103a11b6e0d181cc8db3122436a46d786420ec2350c6a108a11b561ee850c8da7066c13e46d185b6146a367c69908891b36169806a8bd317a42ff85c48d97067c16b827e8d930854363c11f00d51b1629f85868acf150c2b3457d8bfe15f2361c23700d5179630985e48c9b07440e7816103050d6e1a3834506b60c5a2edc387072917062ed85c08c97192c11e82410ccd192e32582490c99179e30685e68d8302c42c682748d7f1a7c2b8458d81aa163430b855c8d7b018c1a585550c2216ca35dc1290a391ae613c827d024e03322efc5e10bbd176e30985da8b2b150c2ca46b78bc6185630b86148d6b02e4336458b8a86162a359c0d70b07160c309855e8d6315042c446af82ce0742301c15700d5161616d85848a8b180c27e403580c600d42a9860f0a89156e2d3853980c614e42ad46ad82da098a355c16303591aa60a7806a8d4f051c0ad806a8b0b0b7c124806b007e1612352c17304c5171e1ea866c8a8315042e346a382ae0f6c21846a18bc617be30b85ee8d3f185c2c6469d810213a2298c00100c614b430885548a5f0004298852e8d37110c34cc5870d2f17fc2f4469584a60992349c6130b811a46000834b0a5e182c2da468f86a210022c2c1cf03a205840d6453b8a761612346c6130b0505060a8814100d512de0c984b7089d) (q (ReplayFast.packedGroup 6 0x9ea2f0c14f027e1e7c2f0472388fe1c5a26bc30b09ad109e16d851d084e1c8a408c2db101f14741d3827a87f312c41fc480d88e605cc0de47f78fee0cca3aac46509fe12d43aa47c988ca1f223abc501096a1d5a3cec28b0f39202e19e815501dd1fce3f982db027e17862b182fe8b1b16342f0480982da07022a6c32707a20c9229ec53d0a9a014a403c38707392016197844d0bde16a23f2c1730fc91f761f783f30fb9173623384350b991dc612980a108421f42352c2530d4917362e685cf0bca15642b58445066206c422846c390061dc43cf813f0d860bfa401c14f048e0c1a400c38707260e743f0c6930b991e7605084210ec9182605086088ee717a41c8476d82f209aa26bc0a109ad1ce62a285808e6f0e7c3f080d48e1704dc06a45658aca1462360c2a105360acc08046a781de03b40a480ae8b831ac4132459382760a3c3b9452b843e088428d44d5861611d439e85e9089104be10c812e896f05ec13343e587661ef400443b381fa0a7211cc75b0b26166a0f3c50305060294360412f82c6079a04ac24b0471022e231809d076614ac34484d50c8e122423f86730d0a0c941e484350616134c33d83cd0b82177c34586a7080610341d880b10e1619a404586930bca0e541cc874108820f940b5817b0129022e05884ff01a217c42af8619089e061c39b865b019612dc0c8808b050e035406b8071025e009c298473784f20aec16785150e43144432f470b8792027409a828f055a035427c855e86cf0d9c18246c1855a0b0c30446a7879a0eb22efc3cd0f39170625a879d0d15134e18584350792141418d876d0bb616fc2e285ef0ab21134269832e89f31a34349870a89ab027423184d50d0a11f433983c90616135e148817309ae13e427b86e704cd13560d7852b0d120ecc04e8463089610d424582910b82196c283818f0d4e113c0b985df0eca135434d46a7852217dc2c587648bbf05cc12985748b830a4404e81730b8219a409a822f055a1c842c3853b0a7e167c0de82f9030e1ce22e0c3d702e610d42ef85810b0e17bc30a86970886127c32785c10cbe095436082bb05b60b5c3cf868b0d4e0df425a84ff0a22145420184308d8309e40c38575044a1354182844f0d4e13fc11085f58da21a2a2e0c2b10b81177e133826b04aa0a8c157865f0c9e17063f582e10d4d157622286990e4114ae2318477090a120c34286470ce610d418583c9013a0a4426bc1730a550ece26b83b30d1212142ad43b389ae0ecc32d867f07ea04dc1e3809d09b219cc244855b8522191a26cc4cf06da170439e44d78766196c33f846309b2191c242847f09ad13661d9865b0cfe118c39b8673090611f426bc6890d0a10d409b83c7013a14a429186690d160b6c13d82790da202c40c384b101aa15742af85ef0d26113c27687de8767027433f813707ea142c14383c708c60ecc32387370ce6120c23e86890d0a10d4283818f0ab61f7c3fa84fb0cf61b040c78507086a0ec41d78319080611442fa85df084a135c26c81730ee9156e0c785070b7e17242f78543096e114406a8133017202dc2ad831c87670a1c1e38485091211fc3448673064a0db439e85c90b86150c2ee80d5084a02c405c8403076619ea2e0c5c10d12109420185290a4619a43ffc68b05b614723fec56b0b211f2e2168433081e1f2a3fdc79f034f09e413d81a70e31184e24d86128ff305c4115849f0ee91596258844c8527117c22d8221035103e61bd83d70865023614a808d05260a5424780f90aca16ea2c9c5b90b25176e1de85da8fef15642e247f5877a1eaa3f9c2db06011dc63cf83008e5f0e2c1ca4613886e1f8a12fc25f0716154a2dac25b0e5d0b1e12d80b7058d04c62da84390a5d036609880b701b112ce16d827a8233046414a4169887205a20b7c4b308990096012816e8be709c430982728bab00940ba81c0858f0b1c139443f8fde1fcc24e85a0812b127424c843f0b7614dc1c58095072908a611481c0826700a409980da87f3061c22742cd84aa1f42165c2cd059615520b4c16908850f8e1f1839306ae0fe2299c5bb0a6e09742f9435787260d5c1ca43f98a6617541fc43e387120f8c1c9456981421dc209ec56902791fce3f78449061a16823f8c4970ed915b600380cc833315b40cc47ef893210dc22147ed87120fbc1c9452b888a17b42f5858b0a82099c27d873283b307b40f5805303b214ac2a647eb860e0c0416c85628fd30ea413e47e78ad6161a3f2c43508d2110a39bc09d07ea1f9439b45ab8bca16aa3f2c55f0d261cf23f1c17108851f862e5855c8fbf0f1c04e83f507251f7604c80a70d2116961858444805f02e4284825b051616042c4869f0b9615843ad82750742035c16382c5031e00bc01485350b4a0c7a3edc507031e11a43ec442181720e1c1e385810b12172c2b0854108411f6621a84508843166c21083928faf11d418587408fab11f422e47d38c0e099a09cc0290272036a026c229009a07b23e1c3cd0f851f4605082648f9f127c3a447cd88060c641d947c1800215e40ed470187a219ca37ac3210681184e0c686128c2f1d6c2cd82bb08061472309c1890ecd093e032824e8c23140c138409182460244067460f89861252305c23f0de9182612985e104ca181e346858e8c0b095c12c852e8bff0b9414d45fd8072022214cc2b10466) (ReplayFast.packedGroup 6 0x218e1838301049a1bba430c3db0a191b1634986c490bf0924183485d83be07ea189c0ff053906060c0831300411e8e1838301042a01fc3d1433b867607de0fb850c90b7102c1e7842c908319a440dc7a50cfd205e26b86728fef149434547f38a1a11dc34284850c8e120c33984630fe602c42c8865b018e1d9626b862c8b230a140b9843504a6141c0c782750b1e16442f2853f0ad61d9422247e788d21f9a3f9c8230fe51f9e21a8507031e1b043f384508fe70ec440c8324894b129c25247d387ea02941c383b90ef51dc61ed877887d703fc1f54757807e039a02bc06700ad1a961e287568c130a1c3044569850e1dc2257c2850d4912ae147856886f712ac1a784ae85170a2c1bd45f3851617ca3b2c46f103503b628280ec8eaf11c43fb45e1856e17822c6c2870b1910ae143842a89b3119426c44d3856e1fca1f2c2b507c911ae23584d28e9b11943ab4531850e14c2120c4a70481006e241801a8d830a143b2438988ce1d320b7c389071614dc0b745bb82c606aa0b7c5a70b760c740b7446d88da08bc0de442b84a602843e9827485431d6c2ca855683e70fa420c41f1886a0e1c18d83bb061611440f7c817072903b61dd831b070e10d4233830b088a178c2f585cb0b5e15041d08331072a02c4011809301d905460f2829e820302e41e0870a8113019401f80cf01dd015e264832506fa10c421581510d1d006602b8003003e00640f881ef03e60a74044836902120402091c2a102461b0241dc30b07291fa6167827886730ed419c83ae8fb30ac432f47b98f3e1ee4035475d82f2127c422475985fe0c0411b87a68a670a1c148863a884f02743a1441788ce1f621d4c0070eb90e9623384350b490d9e23384350eb10b5e13e812704f107de39181a30fd20c8a042c085108218b2064c6930e8502161ab824710a61214124850d010a0f341b383230f3e1c8c16b8381107609f2042c485049214341ef81f7074a0ea416b80c90e460c1413c883b033e021403542d784920b5c3cf8277039e117c04084e91072139a1d2c27d0a660ed20fbc485049214341d383a50d9609ec13e872305b21e7c41d841701020de4042835103a20c1c26684e303ee12b2123c3570c5a091c242850d10820a1c32d82db084e147413d83a707bd091e12386888b730b9428d44fd8b7213f242cc30705fe0b743d347f786160db43fb873c8ea716e42f54681893e05e43a9884489b3027426942478c5a0d5c4208673050e02841e4865b0d020b6c28e827b025201ac123830506ce212c096867f0c6e0fd426c4857857614722e1c4550a310986238830b0b86179c130844090ab1e1425e8323074a146235dc6bb00d5098613087488d03067c17582788cc7072c00c81ce8a5708fc01c817f03a10d5e42983570c5a122414788550d021da4331850d05b60f4429546818fbe1a0242ac4890a1a0d5c34583d1083618b414788530a560b6c334452b8912147413c827b0a3614ac0d1812900d60c9c06684150086000c1a68351062e13241bf834290a7214c31643578c5a0d5c429c2870cb51096153864e86af21443168841091214341e885130a461a2433d8249084a0d5c3618179056e193a428c489109f143417ec3d70cfd061616782b304f609e40cf82fd048e01ac0918184909b068c417433b891214340d187230676073a35dc7990d7609ea3efc4890ed117761b1831685fb0acc3d382fc8a9b0a1c32e4533834615321abc4890a1a0f441eb83b710821a2c33d867f050e02842808387080a196c21286c305460acc32f851104aa09a42c085890b9615142a0870f086e1ccc3f68357016a0c3c29944258d1610141c385010a1a0edc3648637026e0fd43ef85bf0b86172c2ee870f084a02c4291836b04fa20ec344484b85b6212613c8305033e1e9a423c2dd0982146a422c43508ca110a421c4ff0f9121061478668907f0a3c335483d80d61bbc18281210a3920ee27484e7044220e624884cc813f010c0e84027813e009c06d48378812147241ac04901dd005e075801701dd20ce22c83248c7b20cc31e828f0c3920ce14682910c41194e329863d050618ea329c28d050a194a26bc3c908ea135a333c7a50cd6148c33347a58a521a22364c47f03461c5c22e827d04f2088c093806b039a20cc05f80c7007e0c8c0e783dd0d921e9407841cd839601fc0e6483388fe068c38b827908ba088c13e812700d61434417c27d075220bc35c81cd039e000c003823f030520c61568668905f0cec191421b8436087c0b2437b86f609d2220c39509ee1102416c187039104c621b8130905712d42274829848e08dc3cf806b104f030c13f420d898e0b7428d4209841a0824227452f82d614ba412c17308911e9e0a787a68483090439847a7827e01aa389c4790a3e1c4a359c14b060d047616d830105fe04742d8451f897a1464095851a89bb093438a84dd0a3d175e12382370dde0c0438e851c8a630ef405c825301421acc3e844078bae101a0c4c18d031214c21bdc1b101ad0cfe09480ca808f11dc3c2401b87ae0dec19f83470036011c03e807f01f210c41f487a69047120c286482187aa14322d5c4410b560cba40fc47f0a1920762f886930721206e283818f0e4a0cac228481988ee143240bc56b0b8915962018564902b0b6c368845704f11efe3df826290271374368411d823a))) (q (q (ReplayFast.packedGroup 6 0x1a2c2e1847f0f220cec3c6850d07a207dc276865b0ce614dc0508395054617242eb858b060e20f43b1807d0d5d1ebe123883e8f1b170c23f833b039a1e341e887af10aa1a2a3d7c78d06760e6c33486890a52110a3c6c81f0b8514de27684ef0a6e19ca3c0c8110a19170e19d85c30d0f0f4426945c38a1a11f426945498bbe102c2e144d3902e191a19dc1cd01a2134c2a48247067620fa2a4c55b09a50cee23f87810d92068c19d86c305f609e2269c4d308fe03443ac87910a91138623f84e10a19152623f850d0d06138635d884d0e45134e3238759066a1e3434384e10d1213bc33f867b0d061f4c3e886370b0e134c34b85490c9d138617982a30e650cd623b84bd0f0a147c286851906460cd41eb841508f213841a68351046a12b23c6c6690c8e1a1c40d477588fa1da2343c4d70ce61a1c3b44759839a1a2a3a7c1410f9517862f087ea8e8f0e242f483948e6719a4341811d0da11c0e35883948d0f11f433945518aa21a1a37cc6110c8a0b941f2852b0b651546282867c833306642a846b98d0a141c32d439587920e52359c40b0df6015e28c80570f311a8e35985070d451ace32c85090ced1a86350867a8d47141432b46a18a0a1a1219fc33f07591a6e34d8262848309043d246838cb6142433d466f8dc619a2322c65f054a19a2308c8310c6d14de1e485370fa1160e050828f0e8d14de3588394839b140c32d84ff0d0a0734068853708fe068c38b845d04f20b5c41787ba839b160c28184ff039a196440f863a839b13fc342881f039a160c40c86448a6f160c32341cd81a214042c181cd0c2214dc323866788fe07da321c081010e073a308c81f0c210736320872308fe068c1d483230d721f5413c82d70006088c03581cd0086060c11f81ce8c23160c29186428b0713fc34285010b06205c33f85370cf5160e291858287d70fec1f545838a0213fc2c186770d06135c337860f87a2208a2c1c5830d1117fe32f80b10dd5160e28084770a1a15c440b457389ae19b22b8c3d10cf51526275849f08e61f8a29bc47d079a143228bc74f0889110e33f83cd0cf50e863f98688872b0c2c39943698bca1d721b2c30906850c5629b85a685a702e4304429f86360e7214cc18f0f9109461858387080a0c6c2e6839c843b00cc2a48534842b05fc432420384b61842100c2850ee907e60b98285037d07d621a831b0d420e220f1c2850f5d05f6113816d03d505960b987050fc905861558253050604963ae81790e09042615988030d9a1d6207fc2530506098a074c11b01a9032e35f8726815b0c5c43a40918b060352041c871056a078c0fc8007010603a43c681fb0c8e0584048886705a61a2c3f4865b0a06125c359865b0c5a032c05084d70d8219cc2c085870b961a5c3f2868508fa1c0c22f867b06320ef40b2409183c60ad40fc80e903f6059c3c686470d1219a4117828d0122020c0f182b503f203a40fd81610f1a191c05685ff043a0492056c2b503c60a7c0568109020e0a6c00280ff010607e407481fb02c2059c3c686470bba125c32d817d0922087426383530dfe05041af814900fa19fc31688170f3a1bd433d417d856a05f4050862d0f16053437f86670cfd02b615a81e301fe020c0fc80e90f1a191c0fd8669051a05840b38497015a0d941a983ff092207d42ff88730a321174230840b08fa0c8a0fac6690fee1a22092c45d08c211f4339832309ae1cb431640ad856a078c14f829b024a07e407481fb02c2059c3c6800501fe020c24b8007022a024c056884107b607d410e817d0e5a1064216417d8c8e19a4146817d0d1107d63238669051a17fc17387c310e61f2c21683230a2e11820bec65b10e61b0422e858708fa1a5c3a4867281d30ad40f181f90106125c14c81f501d2191c43c80fb053d03a633482250d120ad40744165870e02e41d040e988e6078c0b9828d01d205f40de818702c905f60b985710ae61a7c2f287e508861a142758165030e06942ec865a81d30aec3de4083856a078c0fc82030402059c0be822505321a243238669051a020c048c6850fee17fc14d865b057621ea041c2b503f2078c101817d0c8e080414c8161042a11f422e845f042e0c84128867b00ca020c03f8087070e0a6c14f83150bfe145c32d809106920f7435180e910ea19fc049830907720e5435886c08693196c32387690c5a1e7433f431583c60ad414d8005000e21ac43e834f062e0d241ee86b8842b0ad40fc81e3040605f41008299062a021c12882150f790c5615a81f903c6001407f831504020a6433486890df20da41a9860f0fed1be615a86f90f7921f610b84ca8df30ad40fc81e3040605f432380ff0ce6135c3168201053219a40b0821504a2019437c886b0c1e0d4c1fe881a8df301942ff872d08320c8c23084cb0d461be237ac3d10de921ee39386bf0f5d07e615a81f90f7921e6305878c90e719a4344822f10e521de19b845d064d21d61a4834108fa0c9a439c6470cb61dd4342487183c60ad414d829f024a07e407f85d1846a1742437c2530eb507e60f180ff056a017c02c83530d9a1bfc14f81250b660bbc10d822303f21252436c5230d11174610084a70ba121ae10a829905dd21a623984750ce11e4e1ea83dd0645184616486108df30d3c3c940ff856a03fc37c486785aa0a6a271c4e706be138a432c05d0409) (ReplayFast.packedGroup 6 0x110c3f9867a871f13c4287876b09e2143c323867307b61fcc33d886108ee0e3c342411182820442292c31306a514861fd83fd0901027e2438095013e01aa265c28f0995143e29286888997149427882f30a1e0f6c28684cb090a1a22287c62b010a18f220bc5ef0ec2105a27ac38707760a7a0f8c46703e10d8e21a84690fc500861b180208017002c29e44f18a4e19fa1ccc30d0731072e23f81a3039513be34686c489d713cc28783e28827104c34540998132170427041dd8d9e03fa0cbc57903b9032e065872a82bb05740cb44b7814e0c3c37380a7096d138604c872e846308c442e41a5878a0692240c0fd02a20d4a1adc18f0f8d0d161ad801f068905d60ba848089bb063c1b344a1814a1a5218ac315063d1206187844488f3121436e4347890e0d1a209c4130cfd108e27a84f10d35104e29386688757148c31a434786fe0d1a1c7c17301d90cde2e4874483df0e1c18581ef0e990cc621a830b0ee61112140c30b0b990836293868a837708642dd416382c606ea0e3c31b0c6105f6155817c82c70a040b1829a83770a0414d82190355069e1fa80a50f55069618585e50d2605cc22281a50fae10dc21c87dc834b0c2c2f28693071e1cf20c0c0a90156002208cc2ad04d5023608c808c80630cc4386803081bb037428e411d8c9e0adc31b40e386fe11e206ec41300d50146250805103d902b60d18829039d01e61d58520806f05540a1806a800b00dc08e807901ba18a407183db10c2056400286a30816177c2188337064900161ed815910c20b6c21187c504f61b4413c81c709ba085c061848b099206ac035837d069e001402080ac81c700dc314807901c60f5435040e38c52047403c80dd0a1a1ae416d827b0da209e428e80c70186088420a806b06a20554264881306090376240853706720f54063850d04f61d2c3cf880b064901e60d3862900f20f5428685490c5201e41ea850d08fa11fc23181a70c0613ac1d0867f0ce6191c32d83c506da0c2c0b984450bda17ac2c585af0a821b0419987450126008c31b814b01e101e631480dd07b60edc03c847d08ee11fc23181a705e613b427787330cfe19cc344864705460db418581730b4a15342f685eb0b1615fc2d7854104d20ccc1c88745014e00b40dd83ef07e618dc15982b70cbe193c24f81d881bb069c301868280f318a40d386830a1a1e4c22f820d0daa218416d84e10d76069428e827b00ca055405f80dd01c61054182834d0012158c03c81808c07205428641a7823a1acc0d383d50c59069e359850d0c52116419e41498a4619e201bc0370d72069c23f803702921a0a2a8c0eb01e2031401f806a834f00dc35c81a70cd10c5e1ea83a0834f191c18b81a7006e194c2a64317862e00dc314868307aa0e843148683054a197c30883d50aa219fc20586fb029a10c428c86ff10b60ddc26183fb06a5154626787a4834f00dc35c80370c521a0c23e8820806f0c5c01b81a70df218a20d3c1a70d4114063cc86e8834f069c270c47f0d4d069e23f879109c100de18b81a7006e18a4211c3cd08160ebe06383ae806f1a843348317034e18a41ed80370846132e146864688471dd4211433588ee0cd41918784866b11dc3b441a7862e069c350862909960cd419244cb87aa1d2a19ac0c707aa1cb413d82eb0f3215440d541a7866a069c23e862907aa19da0d3c3350293208431440378c8a184433782e507ca069c055803702910cd63348317066a206a0d3c799034d05260a480f0884715343234317862e0cf634585030cb50ce63c184ff0a06196218bc339023a0c5c310866b09fe140433284230cc10c5e19e862907b60c5c06384230e5a1d2c0cf83250c061e82211c1a30e590c5e1ed87710a6e11fc0d186c90e460534191842304f20b5c022822300d61b6c07884cb0c8600741a783170f0d0cf608e833d0c4e1be61ea80c707621434317c47f09120c92313c11d0c4e149c317433d8a6e11fc19e86a7903e1e4c38b45a589d611d42d246778e5a20cc3a54339867218a41ed850d0d160f6c27f85010d0a19ec22cc72d08b21d2a314c11d0c590cf631785010c490ce631486770a6e0f54063850d07620c94396827b06720cf410f81ab0256001c00286a700d519de33b86b38d16140433d467787aa031c396850d08b20ec2314c11d0c5e188429386268aa3001c00280410d4d153627584ef0ce605cc18584750e0d14de2a884ff0a0219da240c62f09fe18a2211c461090211721e5c4c308c10cee05887cc848f008c19841cd87961eb208ec1cd01a2047419d82470d150cee2ad811d8a6e1d6419d87bb023a204435c411d8f760cec21183250a6e04741d883ad0a1a04a43cd811d0a6e1d6419d86b90116212c31b4423823a122428683d10f75047629b8759067613bc32386a10d7205cc16d86d10142099c37d827b023a162433f80b1054615841e380d508461e3a29bc1cd01a214dc3d7863c8a6f1ef4285854d0d660cec0e6868b0d7219a437c85368f7b1d6419d854d064a13b435086690ce6177c1d883950cfe02c42e485430b0515362a687ba8df31be437147bb86761a822a6c3d1104615323c6c4c100d51ace2a6833b0d42170e30784d28a9b0cec33486a110360f34334875906761a8435c87a50cfe1acc2ef433b839a034419d85c308fe14341e881f70f1a091c2a6478d839a)) (q (ReplayFast.packedGroup 6 0x8e616d823110261f1442380368463143413d80e101861c541824215863601e20e6c4830da904ee142813a8363128c0f68359089105760d8815c832310d418584750a2e1c920a0c16702f2192c0e8413b8d82161c34b853f08ea05cc21a87e70e4a0cac22241358d9e09a208bc3d50a1a11dc24183250e9504061bf84e681ff09540bc82a704c503f604e810081f30d341a884ac81a717a4269406d8456114a02fc0cf082d010e17282cf00771a2c0f386688057055c01b8412804f05cc0e0402182f203fa00dc17b0a5d00660f3868b051e006c15180d105420ab431b801900420b9417183b3019a1bca010c0190cf6008432384d70ce6028401380d10086142c1a440198036008432384d70ce6028415686370dc60a84151802707a2010c17282e10b661edc1f28525007600640154043800a196c41182530d821a242c08587045e11cc34f853f0baa17cc01487768043028400d82ad0c6e1b8c15082a3004e008432d8253008619ec1c383bd01721d6c11c85270b1e100c09d86930cfe0e543fa851d0ce60fb417383d70e9d010e00d82a305421b8c15686370042196c12980a1000a009c02f848907a2034c17386ff01fa01b402181170cfe059c1a283c70ec60c842c085890b0e1a1434f85410d2e06441d0830f08ca1d02069c3e505360a740bf81df01f6045c035405f8736006c15182a10dc60ab431b80210cb602840138673079204d437f823f01f2206c041840b07d6034c02f800881f3020c26784cb090a19fc12283a102762154293852b064a02c407c8008826b006c15182a10dc60ab431b83e505360854189817f03ca09041a94117808608fc0e840fd87a20df42058141086100ae1ba83110055008617285b305c60c4c3db83e5053a00841a940f9876a104424040d382fe0174118814103f608140f284a906be0ff42fe842f081e01aa02fc0fd09e20ecc24082e700bd016e258835a8037006c02bc1e70d15006e147801b1036015c33d83bd070e006c3448027022e0284002841b065a191c117847302e616942c085890b0e14ec2e585410a7e1a5c2cf81c10fde0be4069813507c61c3a00dc02700ae045c05080050cf60e1c1de801b0cfe04ec15f82e50f32197c25582550b22016c2c085890b2619cc20f85cb0a82008c241837f100e176c18c8364803719ec0688271066a0c9c34280f905ca197c2c8801b0ce503e61de838701420afc41b851d0a3604b409a8403097618dc1a3835307fa03e433941178cb60b4c33d405786aa206c1aa802708160de402b81cd0ce6045c1ccc4d70c8d015e205841b0736110c10a80570bbd0de6205865b09ea02c43bf4355899e009c26583a1014219fc1db850b07a204ec339885509ae0c2c342864709f210d4233859d0abe0be406d8225004607440b3855c86870dfc2db42718f3209c217bc1790e910bd61f9839882c7094c12a8650820f010c1a140798e561ff43ed402783ce009c345405b84aa1dea01cc1f10ce100ae1e886f50682132403c81628043016c0838020804f0bd415d802b0142009c32d8039070e0bdc15f432d822e1f7c342846b0ce50afe14780050a3a100c11ac737016209ea01cc0270cb60aec33d82150a521e941d080390d0d00ae1e383bd0429006614e80fb0536077c0358313094a08d41bc80190e61009e14782bb094e08541e3828f0a9216242b082bb094e08542c1826f0166094c2c9813b0cf615042c085ef05820afc05080050f4a1fb43f988570a360f4420884b1097612f433983530d0a009c0158355087614e42d3832c894f15242c085cb0d3e094c30b445388e605c40de444f8c6e0ff433f42158cf61bec33f405b80b6182c10a835f0bf909161bc8245094d00e6242880f0a19008602c80390c1605fc0108730822f1f7c33340e9822e03a21a3c4d30fc213aa00dc01b07ae0d1a196c453089e0cb418e4091814215241de80b90121025604a848509d1124e2c085cb0b3509c628e851b081e1e32097c493025d044e201859a821f044c08780590ded05de053817704d504660528118832309c4139819303221d9a2d2c1730ebd16461c38703095516360b987108223096c3ad405f80be0442253c4a709d1153630381e283cf00140f3450787b6104a276c67b018e18b20b7c38702dd00661a680188663119c19841f58a0a07d21adc50706b5069e1dc81a682df13b40b7401980ca00620d2c475034907be1dd81ee801701bc005445987aa11620fac46703e9149e002858c8133096404c435b88d20d6a26ec50909b90b4e28482d2840305cc100429989fe0a62290c46f0b2107c628281f088570014215450f90ee0c8a27ac0050c1113c615a852089d7141427a434780860d1a1b3c50506cd120615a848089970f343f9441782aa1d5a1c7c0050bb10b0e27b839685430bcc32241f787761a54358873e83cf13c41c7850f0ee2132c20d862d0a4e0e1c1de80a1082e1a140fb865b0586094c27580b90eb608e415081e70b1e10dc2a6441789e20e3c29383870ee218b4265841b086a105c32d82c304a613ac15044178ee218b40508527077a1dac33983870e7e16fc18d85cb0f12105a0fbc4850ed607da275c253058613ac11c454d8d260f8a275c25301420ef405c875b03ce163c34984ea8a93094c3e8453d8126134e1dd873e871f13c4287876b071e134c31645278836) (ReplayFast.packedGroup 6 0x11020abc3a9030505560d380a50dc105261a8841481c303c4040843281bf03b40f881671059027e2d08406803f041c00f809e819319ec1ea867b0e9619ec39681a30db20a82056c38309c9018e16c8826808b095421140398072018c3394039807202b4022824309120f7415f8344815f095410e406380c6031c36580df006e117a031c0c90186018c07080ad0f361f141f183b7016200e40b3867b06361e543a983a480c705240318155015d052601f80af8f3e1ba2031c0630ef200e407880930192030c3cd8167015a03443e280af01da19f2057c5230292101433c406381e200e400e8093019202fc05680d100c602bc085842d080605261a384ec81931b2c01b80df01de0edc06f80c907b5037e01c81c3007e1e7c13f40c98d9600dc05680e7012603241248485039e061c0f8867a819312cc13e818701261bac32f86d3015a03240f8867c819302b40c080df07ea0f8c04980c90636101440040df875618e2064c03902ce052433e4039815a117406f8369030e066c13b815701de039c0498039045a105c23081810c660f6c22a80c90be1118613b80df02ae117e1ea80ee882f0f742e3422d82ae092424281d08073037c13b815701de0f6c36c822d04ee0da40c380df00c602b422f879f05f600fc20b81d10126121401c445f84f609de1b4819f04ed0da606f806306d21e6c17d882684ef030c13b871f00d508b622e85230d15037e11680de88bb140416d871e88ab19e4421867c88531d1431b4423854e1a020abc157038a20a2056c0ad007e0dd2210c0a501a502b619580ac86d307240abc0df007e0da20a2c157028a01aa15ec15706fa10c211bc18701620af2116c237006d04f60ac8304805b00b4116802681ab035409e80d687f30c9c36a436783461fa2161c4b909b5028e051830f058605d215ec0050edd08ee3cf87a90f7100ae11d80c700561b1a0d0c1a10dc90a56205824b879a0eb2102c5b907f21fa2074c24b01d107f60de877d06cd03d63cd830481e703cc07a869080ef08140fe80770dbd051e0a3815b00d507661c0842906d106ae15b85e081ef15b40d5401182e60a34211845504aa16042c385970a7e15f434b802703d607b441281b100220754005806f057a076407b829484230ac410882ff02b61b32162c0c702b203bc020879f0e750246002825504ca160434f82c708421d6c0488531058a04f6038813c8293095415480a504d216242a081a70291093e0ad879e80d301a4127434186fa0d0222dc40b0a3102de23480b688b30a1c253400f850e003a0fcc28903f10a7e282829e85ef127c17b4091850e024222bc28710dd0086155802088ab0a342c6441b850e1522015c06700550ffe20d83fe87bf106c1ef438388360e0a20ac41b082910c6218867e885b10b433f4433886619fa0abc1570cfd056e0ad867e828b051433f4147828e19fa1fdc3fb0cfd05660ac867e879f0f3c33f43d987b219fa214c4290cfd0dde1bb867e87030e0433f437d86fa19fa206c40d0cfd103e207867e8813102433f440b881619fa1b9c3730cfd05360a6867e87b70f6c33f43cd879a19fa0a9c1530cfd114e19082e285270c9c1e8829288970a3c02387930a191126430867e87d7042432f433f8cbe1634323427585620faa0eec4af0b0e14fc2c0869f02e610d419f846904ea077219fc43502e611bc18581dc85270c841498007067d037e01b819f01be1b2a21dc84701b910be0d582788857218c17f81550ddd0e7e38a839e883f10d402344138a1a1e4c171441182e21f3a1fec1430e29098e12a82a904c50da63cf8304863b0abc3b64275861e01ca10ec2a904d1082e14287f884130da42f841f9831e1cac35f846c82370c6c28287950ea60e22039c18f050a094c002827503c6046c39381f9041601cc10e40b7831e10d41428253000a028421587630fce15d405c80b70b02161c18e85ef0a7e169c10481f9005214e21f5c211047e050c2b1437b83d20dea1d8c09b0e15041e243837f020d0cfe19f83b0848b112c12240e9889603a21f2c7510d09072e0e5868481c7038c342433988960ce21f1c44b0a6d0f2e1e5868487af116434240ad815a1a120ddc44b03750f4e3ea8684876b199c34243b390aa1a121d0c6c90d090e7e389868486f3147c3424047808e1a12149c2930d090dd63fd868486cb11ec34243618dae1a120d0c1a10d0906760ce868486430c84342435f88ae1a121acc4c70d090d5626186848347068c34243498896122a19ac4550d090cb62258584865711fc342432788fa1a12192c44b0d5506ae22581aa862b112c26441ad889606b2189c4610d090c4622e868485c7117c34242e188b61a12169c4bd0d090afe22583268543112c192428f88ee1a12145c2d50a3509c615484a084cf0d841c2424584461332121c045018e08ec365803681c300dc07086ca84770f4c3cb4211860e0c0412186cc816b0acc108814f0f4e1b3405a421186020c1c0aec24d0d99037637780dc81d30dfc033848709ce20e41a1402584560092069c0d30f9d02d611d82fe80c70c1c18082d90f3500d61cf839d016a0c52007c0b90142094c00285bf0b921a7c2e5858b0a8621bc13a879504ce035c06a80e904220a2c0078071006a018c18d856f02b9090600282550a221512060c0c1076108fe18382ff02aa1b3200bc0171069)))) (q (q (ReplayFast.packedGroup 6 0x17bc02d865a80fb11a405b800c80f3001c3394041908e001c14586d10a36197c15d82df0dde1c5403e865500820e042738485051e001c31f825b00f1010628d86ef05be1c5403e86d1000e010431f848503e20b62020c51b0dde0b7c38a807d035e010415c80cc80fb120c08040418a361b440038655008202dc311407983c6163c3468285035e001c15c84af01fe01e433682a903ca071a020c2df0e2a0aec00381cd0896041c21586550c7e0a8c0714007865201f4191804102e611d40238095000e020411c865681030e942f585af0bc6172c185831b01da0eec1c384eb07b60cbc20e8330800f020404a807d008206bc003861e812b0ca403e83230082011c04a80dd0ae6189206ec07d00820ca41918047012a04ec049852101620a140b98191014a008c3788632812b063c142825308ea05cc26e821503fa17dc15d82250b160bfc15184ae810301f426b804080fb0ae41248779090a0b6442380dd076e0f543c0846700ca0214185862d014202cc040807d012a217c182849705460b540c181630fa102ce0d681ce80830ca432382490ef2121416c8847107a119c1858041068a0194233832907be18941c080b3092e0252020c847049220f40328779076e0344050808507be01040a3838105aa217c04a865f0546125c0c182cc845b0f0c1c3822c8573133c18b82b8816f05cc05b42d9851e0de428642b98b8618b2083c44b090a0cb2071c54d095d033602380e30645001e07b82db06461b4402384c1000e12cc066839f0a39001e003842e81ef0b6c0e6882304f614744078379073e09e442380f6803f01941a18107003e17720cdc19b0609025e1c580970725016e241837f01c6016c27342b785fa208a0abc1570c9d0ad62e8864e85031f6432741e983d21092108c2110c9d06ae0d5864e80ef01dc327406983d201a213ac2750c9d08f6305864e846f1edc32740f983d203e2087c10f0c9d05460a8864e825f07a4097423588f2193a119c4810c9d020e041864e84531fac32742098ac6193a102c7b50c9d07fe3c5864e83f71ca432741e58d52193a0f0c1e90c99016602c864e83bf078432741d98466193a0e5c1e50c9d017602e864e837308f432741b783fe193a0d9c1e9057105fe0bf864e834f0ad43274029805208a20d1c3db086210b41ae838483130824421418583be193a09cc1fb0c9d023e077808f01e100360c7835b02e617dc2c585950aee1b040068072824b00dc1824011893e004206dc4fd073903663cf82fe816710d405940d785ee1a6407f40c7854e0492059c389062a178a02ac3fb018d00560c280a1034606dc0d987630b0e1a5c2c485410ac206140dc818d078e1fb406d80d705ea036409c813701661af42aa8189086e153c1878447002a126c02a41a3830a06cc0db80a10ec616242b08185037206dc23a81a3076e0bf41e686b501ad068e231850c830b061c0c78463082618b20abc2bb05921f6417f413187a20c841938361046e0b8a053c86d0ce6055c202839b064603a4341865b04921de41b282e104a60f7c2588037060e0c1415182bb014e186428a85110cbe1f64084864f0c6e05e40aa40a786160e1c074865b04a60efc1cd86830d26134c3a2839105021384053863707e604c408487210aa5055e242886c81fb101407e867301d2196c1cd80d10b360f7c2e787790a1a15ac344874d065503f61cd80e90d06196c24486d90a1a18b41ab83b70172055c202870f0ba6150c2ca80fd097e0fac31b4157891214341db86d90c5a03a432d868b08b2003c15181a705b218da074c0e9007218b40ab808b0c6d03a60ab83a10a0a18dc01c862d01360614344850d049202141db8435070e068c34580e9080a0bf40ec867309d2119c3f840e9807218b40ab83a10a0a18dc04d81850d120924042850d076e0e1c0d183470ce603a4428879f026e08d20d1c2db0f8a1474259812d080602c439b418582ae18dc01c862d01360e84282843508ca11ac339835710a20e340d385230cbe16fc34585ef0409055e3618157030a197c08180390c5a04740d182490d12028402241a3820604740ab81850cbe00e4316884904aa0a8c28282db0d1614440bc8435070e028437e855682af00e41cd832b03461b0c15b82fb0396198c0ab42fb85f60f921c6c25505521f4a18ec58b0a861d8c18e80da83e3139c27183830c86019c04081ad8dda06b2063c44f06a501060f8838d0a3900ae063827b096600ac020879e8753096c1648708831710f40c5882a862b141418d85cb0bde15942754149862a04a40a4439f825212ca0e1c1c308290de6147884706f20e7c1d941bf85a6011c0df8518843b0e1c1858475086a0c6c282821c85630ac4327438d881e1e6a0a1c065028604a400b436985ce0a6a1a2c847065a1c7c41e431d80461aba16cc5d710b10af604d831c853f172c1c6854507ce0a7a0cac5590ad60652140c3ef072106560ca80310a9615ba13fc7ed0d210236164808d097d09f61ec815901e109ce1608272837f102c191400d801a004c0df427782a60c1a0f9c15907b20b14180830705b60b643cf8087057a07cc2194213830e1f1c0d14195889a1144109819484870fd404e86a4845b003c1ca421d850213ac201851909622014226841d103907c60a3830483870d4418a419b89ce13a42488244830716242c385410d2e) (q (ReplayFast.packedGroup 6 0x3962a7805281c7045431b40e1800e21a206ec0550c6d036e1aa845a81a70f3c206871a819b10d4233830b0b5501560818054816b202432340b3800e1e9433440a7814e196a056c23d02fe04e2053c2010c8d02461858269026a162427b85411075018e0038689001b1a2c291868b03ce001c1ed80630cd2056428682750cbe0244323800d064e025431b811d04ee0c0403e8208812b0c9c339830b02e609542318005014a0aa409a80af09ee10e421b85810b121a7c2cb854109a60e5c33d83f707e20f5c1a5865b0af20a141d485b503b50036323817304aa14440ac800501a210d425a83490652003432d8229058a047433d80a5070e1ce405740918d16079c334806304ea197c12a851107b614342318159000a001c01c81b910a20cac32d81fb060e0c140ab8673086a12d40d182a3023a0c2c201812b014a145403581350c361864103817b02d616642f2825f07520e2424787c0811f053431b40638d1605e41ed81e70cd205642868063064e0cac339864706160bdc2f685eb0b161504046865b00e30dd41eb80710cf5023636084af01260a8c07887a301d5018e34581e70cd20f6c286815902f2001400384b50eba178c2f685ef0c2a162c3aa831900c619cc1a480ed007219ec32d83ad04a6100c206879b060e0c1415182bb04d2145404985110aa20b4432f406387b61a2c0f38669093e143423184b50eba179c2fd85e30bde06240c381590912191c115829909b6196c1b581f3058a1fa40318431086606cc1fd8418811300fc0478088801b0a140064085800e1a2203bc14501e203ac01f871880e30e1c1dd80d30722024c1f680e080a308ac0b6805080af054c31b40498c5a19ec088865e808f197c0b9826280830b0435e401b803614d201bc1b9042100d6238863e803f124c20d401381420a1c048400780260adc3398007003e1de41cc862c803f007c0038764803f004c1e6801f0cd200d433d80e90c8d00d600983cd000e005e316865b045a19ea009c0170026010400f8669000e191c2428085049203f433d860f0ce6028401a82a3006e196c1da823b008e17b42f5858b0a82099427d8394808f133c1c483a5092e1a740a0403786160a8c27c858f01420f1c129841b0b0216242c385970a821a5c1ca84270fda0bd427984f70c6e047408481790cbe02342234035802e007c33480130c8e121402080fd0cf6028430786730492001c04283c710be0bfc0968037006a0ed41b2865b0f4e0c7419b8636806f02841e385ed0bd60c742a0865b084e1b0c31b403587120e9424b816702f201da00bc0070c59004e003862d09ae004c30786728027135c020801f0cd20014148867b078210143ce83870142196c0098637026e0e342ff873680270e1c148801f0cd202d40d5865f0d5a095428885810b1612dc2ab85cb086a10e401a4007802e1214009826d000e133c02081e70cd207343bc824907b6011c0928037014e025201bc037049202cc0cd803f07060d3c12284e2808f005c3bc83db04920734242801304da011c18280e5034218340f84047802e1de41ed8249039a1214009826d043e088c0f884128083001c3454017839a005a00ac4af0a76167c2c3853f0b021a7c144838f05f200540c6802700e2155201dc0bd04e5005e009826d000e133c00b803b0cbe0cf433980950c8e1a2c023828f0826061c14281a50b1e080a01dc03b002e004c05a8041019a057411f40418546191c25785890a8210a4339403b81c6005e00380170075007e0038056802f0f6c009826d000e0564286828f008204f400b83810f6210c421980b507d21a3c20082450f65005e26783db0a1a010409e815900fa004c1368017003e0c5c067401f80060124047401380260f6c0e6801f0ef21434020813d015a004c1ed81cd003e05643bc850d008204f403e8007070210c421983e90832045c32d40ad8f3e196a03ec065024e005a020c1590e2a137c0a18430803f0734003866903ce01f433a801f08c6121414780410c91004e003801301b9007e283850c8027004c1478007039a14343c9800505c212c432d803904620aec167865f015a007c34540ad899e025200fc511080a19cc28a8647034a1862009c0d1000e007c056865f01c6073407b865d0672195431d8511086a119c3bc83b707aa195c1858387080a0c6c04084eb068e036c00985cf04ba065207bc0390c8d038e00380dc815b001c05680dd841a19a2056c65b00720b3c13a81cd0fd21bac0dd80c3017e1c5409280670442048c1a680f90159033618083fd047d011e1df8250803f133c00f8047012901f6003865d022e19f2023c46f0081007e0e68672800f133c0038095000e01f400f839b07720c8c20f8047019a19cc18584670636020418a816702f216a41238234819b01f41cd8323008e007c1dc8673043a191a04ac3170cf501f641183dd000f001c03cc66900b70064316400d88d2003200fc2b7003e143424286470ce606fc15082950cf6001c334801f037e143400c862d08c601060b98080803f001c334801907b618b2003c007108e010425882d3003e093438a82490dde10ec28e871d081e04a413d8079039a0c04151865b00b60a1403e405b8c8215a430e401f800e19cc02d804105a6211c307883d057e007c323405b80f2211c0d780f709060104169883d06fe13a424b87e50bc6) (ReplayFast.packedGroup 6 0x19a402d80010cd2003401dc4490c5e0532006c05b001a03241ed86d9076a005403b8093006208f4035803f01be19ca018c127020d0036003844908c61a240068019035e19ec32d83870506094c1ed86d90a1a19cc195830b07760c6c04084350036026425b816b0932127429686910a8e02dc2d48030805b05e42104015833e0452000c6470cd2016c334828d002a19a40008007007600442c3853f005a010c344822f101a061c0204043879e03ac1d74041801a196c056832708a500b60038689079e03ac1d786730076161c29f822f101a1a5c0b987ef0a76167c2c48541014a00341e780eb06161d240168445093a13dc1cb83ed07e210b432d812d031a010417c403b82e6046200ac3db0cd200040b981190b12150405280070022161c29f86970cf6134c00a867302e61a24286822f064e009c0de8435057e008c0c3844504f20b5c1848109068201aa00ac0070d1205cc08c85890a82029433d84d30ce605cc08c85870a7e08bc0de85890a82029426986970b02172c34f804307e20fdc0b987ef045e0e1c00680050cb610fc05682530076168c00a809f063e09bc1d1404382e604642c3853f045e06f40c3802700461a5c2c0869f070e16242a080a5072e0c2443a837d06e608bc0b9800d0cb602b4129803b064e0c44080811f00d60d4c09383e1026e10fc15d80148067151c2fc803300c201d416140018c8e19a414680790c8e19a40038055000200462398688800300440004021893e036a008c3d90042089c047868906f6004424f8433085a17b4300837306fa049c021875d01b60d4c035811f04321252010c171001a023c06e816f0d12127c087857b02fa074c00885ed0eba047c24a4011844e05c4006858b0aee09ac0e08093004603c2000c08f00021a24006822702e2127c087857b03da012c00885ed05ee19ca008c00d02e2162c2bb802104d61c4403680930cbe061c071810d052e09e432d4001801a05c406e86890ce61234008849f05ee0c2c08785ed019a15ec2c5857704ae09640be817700da0004107819680ab191c00386690d1211cc0b9822f011e01642c3853f037a061c0e080230b5a1a5c2c085ef00aa0f6406d849709a202f4219842d06e60df4093804300d60d4c08d81df092902f61ec8173001a001404780bd015a10d4226865b088a0c64184834101de030c0a5827881b711cc3f280bd086610b41b580eb09b612c40c040bd81ba047c1e9405982e61c4402c80f90cbd0156344822f08e605cc047867300aa03e419f83db0b0e14fc34b81bd074a061c05e80dd086610b409380eb00860c8c1a9831306ee04040354055811e1a24339822f08e605cc02c85890b0e150429f8697037a0e940c380bd01ba0f6c219842d00aa03ac071853d0cf501660b9800d04d612bc38880930cbe045c07d806b00b2038c06e80db0cb500d607080350d1100ae076800707f200ac13d82790bea1ffc06182210385033e07587fe810f001c2248349019e0cd40a6407f856204ac0a3818480d3050c0b680ed0bea01a41808279042e01ac1af808700fe0d24219810b04f9063e02b80ed060a1e6c09381368317015c07e81410601036e06d820481b3047406c4189823a050c1838301022208220c2c0fd026e0c0c0938208828f04040a3412b81fa04aa007c0a1001d060e25885f48303143c189400f801e1fd20bfc0430ffd04fe114824f02c50366114813f028a082406c416385fe0c040ec8146822b042413c40fb822a03ea08bc11702c503ee07c80fb053905be003837a82db03b41824163830a0a6a09cc25504a6197c1b3865a821f14ec2f387be819f03ac09c403d8222043c035401d800600f40e4801d01e2039c1e780ce82bf07a432f415d82f202943a182af0dc1054e0a18306819b05cc3828824818f12c425a80db025502f608f8139062603ac19140bb8bde0904031c063018d0176193850c80370eec040831b00ba07d406680bb017a064c1b7801a82a30f34075850d0c5e0eb20a7c27b074e04da0a6c0eb0495052e084806a820f041c09b4103820606ca086c10d0c6d04fe09f863680b3016431b40ab815618da085c10b0c6d05160a786368287052c31b4141856618da054c0a90c6d03ee07d8636827b144c17841398a321a2a09bc51d0d1504ae28d868a824f103c345411f86aa1a2a08dc4c50d15045e173868a822b0ba4345411185be1a2a087c2dd0d150426175868a820f0bb4345410186b21a2a07ec2d50d1503b616d868a81b70b94345407382e601ca063c4f702dd020623380808027006400940b78a0a0a7a056c01903b9020e00381a2805b0a34016400f877a003a03ec255018d00ee284803a80f7047c03e4051855e0142033c4d7016d018e27f818a80bb0eec08d405580f6099a021c4090d150036003868905e61914156863700b60aac04181810546010c0ff810f01f601ac076800c8087001c15680430c6e1e9402a404385e619141568637055608dc02e80430cb5017617982ab055a18dc3228083069e0d44119800900ba072c151805b02a203ec056864702e6018c0c081ff00ce0ad43448237057609b412982ef035207e41ff83cb06aa0f4c06d832280c70ab431b82ab05e6191402d82370dfe018a07cc1a70c6d03b60c2836881d7102c3454011845e0a94239801081d305c421c81d704ba05a40af81b503d5))) (q (q (ReplayFast.packedGroup 6 0x40f3866900060014042801309ae18b4208815907b617b42c5808c8027002c3394005810a00040f38669001600540bc849f0026000c32386730cb60bdc01c83b50bc618b43a385ef01420f2427d8005055e0242009c1790016021412980030ce6191c17b85e30bda17bc2c580130656001415780a504d1004e224850d0c5a08b422140058002079c334805702f20014005808505421d34221867b075a100c206879b01ea0c1c15d81410e42004a00dc5230001005623886728027021424f8001096a211435b85148017000c17e805d00060004042801308e608ac0b8800b0652127c25a83630bda179c2c5857f0bf6136c11582af014a014402681ed04d20dc402786050b79004e00188510c8d003600084b50a22140c34f85ef0c2a12fc3aa833b0a29002e00081e70cd2000c02b82fd10a2017400280850c8e11cc115800103ce19a424f84b50fca029c2f185e70bde18542fd884309b6061c1b587e904f210c432f82bb0806144428a40038002148c042400180060034000800b0036000431683c707ea0294001800d002a191c0b9829109ae13bc339855f076202c400780ed04f5003e323862d0cb6019c0078012802b18b404580070372143400f80ed0bea1ffc1f2801504f6053c0a4401f8c5a022c04283f5014a214c32d8253001e19ec1e886730e8a090c2e480230b161cd40e8401b81a20fd4052808504ea197c00f864702e602bc2c485410e8a19cc1fc802b0036196a00fc2a904aa0fd405281b900721b6433984710e8a0f1435280910b921714011816702f605ac2b3869703a2072419583250712125c24e8499036e03cc02581048037029423486c1027616042c485870d3e150429f8697014601ca00bc11d0372054a005c003001a000400581af0032062406c862d09ae019c3ce867300270a4c33d400b801a000c08e864703720082001c0010006002c0098085002e0a44316401788e608ac24f82af02f2043c2bd862d00a207b415e804f0b12161c2a0869702d2184c1e3801a802705e4009800107f2021424f83f5014a1354339400b801a002c00b865e8017004c001801f010a11cc115849f054e06bc0bc80050c5a0a4407f810f0b02161c2bd869f0a7e1a5c07481ed03d606c405a806d004a00a40ea800b00a60b1c0cc401f800606bc009800d0002001c1fc8017006a197c042822b093e09540688673003e0f14130836d050a17ec26d81830cb5007e239822b093e05e415380ff01ae043c06685870bf615ec186830f0a7e1a5c0f680270c2601bc07280328007191c0018013001a0004195850d055e05e409c801f02aa15c200fc15d0ce5000e3238013001a021400b865f02be000c12a832b0a1a127c0bc862d014209a42c085870d3e1a5c0168749026e0f94339840310a6196c098801f0cf500b615d80ed10a6196c06b87010091000e00680130656050c2098821033a000c182813701ea071409480e7015602a40044003801a00e4088803d0f3600fc0f080030156017a010c2ff060e051401e401b87ea027404b827e8027004c006801b010a1d7410585ed0aee18b4148807d00da197c0c387e90cb5006e3238179000a004c006801b055e0214232875d0bc617b42f7858b0c5a026c022826b0cbe214c3f480c70425006e04280170cbe0114050862c802f03f40a0812b026e0c0417f81210b61004e009800d0002005c0d78469010a127c3ae822b0bce17ec339836d09b6060c053401780260004042875d0bd6150400b87450ce5005e009800d0002191c01c865b04a6050c23284350eba17ac2d7849f02f219cc1b6830b078a006c199867b00460f5407880ef0126031409a879b0546054a009c6d9001a0004042802b093e191c11580a6801b02cc000c001001a021442881510ce619ec009818f00720ed426c862c802700840a8867b10a219cc042865b002e00b40a8867b10a2015c0c580f50602197c03281270546020c009862c802f214433981b9060a056400b402182a219ec428867301da00f432d8021045a18b2010c15b07b60222006c00d005e191c01080318c5a022c26b884f0ce5008632380070d1208ac24f80a5055e00040ac80210cb603b413d817f0bea0c0413c80bf025e048c08140218c8e008410083f8805f0034000864702e60294017865b01da033c0b1867b050202bc2c4854109a619cc17e850d0062022c13c85f5041218b41108124805f00340528647000209b4360803b01a2019c26b807f0ce6197c149867b070e0ef4017403b8c8e003405286c10b0e1a5c29f85810d3e001c00880010c5a09d432f82a900420ca41fc843502ea01ca010c647050a19cc04381f70cf5003632380210522001c006800109ae1a2433982fd0316143432f807d064d0086010800d000e0004316865b07b601a4224402184a600340bc800100ae001c01d82870c8e004434484d7014208ac33986c10aea0bf42c381870d2e16b4010403b800e003400086470c5a1a2414287f903160fe432f80d70ce50036000800d0033036432d400d84da00340688001023a015c1798533000a061432f864700ce135c05086730d820a4c2c085890cf61a7c2b080b9077a0b1c2da80d4801b18b40c480018cd20064316800d008200ec00040418002010406486d9076a05e4040867280830214334800102f21b64224832b02c2195c0408654801b) (ReplayFast.packedGroup 4 0x6e4428800b002e18bc19583050ce60a8c0528435061607bc09a867b02ce034c060813d043e086c00e8008801b001404280030002079c33482750cbe09542248463000e06bc14281730032029404a82a9015e10d41a48581026a0ca4186830f0175001600081e70cd2000c002844907b609d432f8085001e191c07b81b910a20cac00b865b02ae19cc052827103de1604006867a801f001400081e70cd2021400182750cbe09542248463000e06bc00782a9008e02542c08587086a0d240b285ef0d2e09040ba8329093a018a007c00302e606bc00081e70cd209d432f825507b6056408e8019060e058c16482250412032c1fc807a800b000c00081e70cd2001400c862d000600040f386690142001402b811d04da002c32384d70d82019c2c085cb0ce6003c17e829307da10b4089867a801706e418340058002079c3348003000a0ac4005813f0cb5002e31680050016001c008826d013a1b042c0869f0b0e1a5c2c4856100ce05cc26b81af00020214339800f05260fc433d843f077a115c09982ca801700040f38669000600dc32340058cbe00c431682a9059a16242a0809d0c8e022c428850d0ce6134c2214003802a00040f38669000600140b881af00160214267801309ae196c31682f70616056422483db0bd60d242a08070802b)) (q (ReplayFast.packedGroup 1 0x156c4288853076a022c339850d08d6110a005c11d00ae036400585330c390026001800103ce19a40ac844907b609d4231865f04aa0214006864701ee) (ReplayFast.packedGroup 0 0x70d12006c00081e70cd2000c00280090c5a0a4405080850016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267079 : (runProg 6 (evenMask 217) (s2267079,get4 s2267079 0) p2267079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h62 h64 h90 h92 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u26 := (R (R (R Z4032 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have good : Claims4 f s2267079 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1126,(R (R Z2380 u106 106) u126 126),Z3832⟩,⟨(R u71 Z367 71),(R (R Z1393 u89 89) u123 123),Z2683,Z4152⟩,⟨(R Z647 u69 69),(R (R Z1655 u92 92) u128 128),(R u57 Z3011 57),(R Z647 u69 69)⟩,⟨(R (R Z912 u90 90) u114 114),Z2057,Z3563,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z87,(R u71 Z1174 71),Z2439,Z3945⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R Z1499 u89 89) u125 125),Z2769,(R u42 (R u26 Z456 26) 42)⟩,⟨(R u71 Z740 71),Z1799,(R (R Z3263 u123 123) u125 125),(R u71 Z740 71)⟩,⟨Z950,Z2194,Z3620,Z950⟩⟩,⟨⟨Z185,Z1221,(R (R u50 Z2562 50) u58 58),Z3991⟩,⟨Z523,Z1559,Z2841,Z523⟩,⟨Z788,Z1866,Z3337,Z788⟩,⟨Z996,Z2230,Z3708,Z996⟩⟩,⟨⟨(R u7 Z305 7),(R u26 Z1302 26),(R (R Z2646 u113 113) u123 123),Z4071⟩,⟨Z579,Z1590,(R Z2906 u128 128),Z579⟩,⟨(R u65 Z840 65),(R u101 Z1935 101),Z3437,(R u65 Z840 65)⟩,⟨Z1053,Z2276,Z3763,Z1053⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1135 7),Z2411,Z3841⟩,⟨Z386,Z1399,(R u124 Z2693 124),(R (R Z4163 u62 62) u126 126)⟩,⟨Z682,Z1712,(R u57 Z3015 57),Z682⟩,⟨Z919,(R u57 (R u42 Z2070 42) 57),Z3569,Z919⟩⟩,⟨⟨Z158,Z1194,Z2479,Z3955⟩,⟨Z467,(R u26 Z1506 26),(R (R Z2800 u114 114) u126 126),Z467⟩,⟨(R u71 Z749 71),Z1818,(R u64 Z3284 64),(R u71 Z749 71)⟩,⟨(R Z964 u67 67),Z2205,Z3652,(R Z964 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),Z1226,(R (R u50 Z2567 50) u58 58),Z3998⟩,⟨Z538,Z1566,(R Z2855 u103 103),Z538⟩,⟨Z795,Z1870,Z3353,Z795⟩,⟨(R Z1017 u92 92),(R u42 Z2238 42),Z3715,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u26 Z1313 26) u58 58),(R u50 Z2651 50),(R (R Z4077 u62 62) u126 126)⟩,⟨Z594,Z1595,(R Z2911 u128 128),Z594⟩,⟨(R u50 Z868 50),Z1957,Z3469,(R u50 Z868 50)⟩,⟨Z1076,(R u101 Z2304 101),Z3780,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1146 7),Z2420,Z3868⟩,⟨(R u65 Z424 65),(R u26 Z1408 26),(R u101 Z2729 101),(R u65 Z424 65)⟩,⟨Z702,Z1751,(R u57 Z3118 57),Z702⟩,⟨Z932,(R (R u42 Z2138 42) u58 58),Z3577,Z932⟩⟩,⟨⟨(R Z162 u3 3),Z1209,(R Z2486 u128 128),Z3968⟩,⟨Z493,Z1528,Z2806,Z493⟩,⟨Z765,Z1842,Z3322,Z765⟩,⟨Z973,(R (R Z2220 u105 105) u123 123),Z3661,Z973⟩⟩,⟨⟨Z267,Z1233,Z2618,Z4034⟩,⟨Z546,Z1581,(R u64 Z2861 64),Z546⟩,⟨Z799,(R u101 Z1901 101),Z3375,Z799⟩,⟨(R Z1022 u92 92),(R u124 Z2257 124),Z3722,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),Z1363,(R u50 Z2659 50),Z4110⟩,⟨(R Z598 u92 92),Z1605,(R u57 Z2923 57),(R Z598 u92 92)⟩,⟨(R u50 Z877 50),(R Z2033 u39 39),Z3508,(R u50 Z877 50)⟩,⟨Z1107,(R u42 Z2336 42),Z3786,Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1167 71),(R Z2434 u103 103),Z3882⟩,⟨(R u42 (R u26 Z450 26) 42),(R Z1494 u89 89),(R u50 Z2754 50),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u7 Z716 7),Z1765,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z716 7)⟩,⟨(R Z943 u3 3),(R (R u42 Z2143 42) u58 58),Z3596,(R Z943 u3 3)⟩⟩,⟨⟨Z179,Z1215,(R u57 (R u50 Z2497 50) 57),Z3979⟩,⟨Z503,(R (R Z1551 u90 90) u126 126),(R Z2832 u39 39),Z503⟩,⟨Z776,Z1852,Z3328,Z776⟩,⟨Z980,(R u42 Z2224 42),Z3668,Z980⟩⟩,⟨⟨Z287,(R u57 (R u26 Z1245 26) 57),Z2630,Z4045⟩,⟨Z571,Z1585,(R u64 Z2879 64),Z571⟩,⟨Z803,(R u37 Z1912 37),Z3388,Z803⟩,⟨Z1032,Z2267,Z3756,Z1032⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2679,Z4143⟩,⟨(R Z621 u5 5),Z1627,(R u57 Z2927 57),(R Z621 u5 5)⟩,⟨(R u50 (R u26 Z882 26) 50),Z2053,Z3524,(R u50 (R u26 Z882 26) 50)⟩,⟨Z1121,(R Z2353 u62 62),Z3820,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1127,Z2382,Z3833⟩,⟨(R u71 Z368 71),(R u26 Z1395 26),(R u124 Z2690 124),Z4158⟩,⟨Z652,(R Z1656 u128 128),(R u57 Z3012 57),Z652⟩,⟨(R (R Z915 u90 90) u114 114),(R Z2059 u103 103),Z3564,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z141,(R u71 Z1175 71),(R u64 Z2451 64),Z3948⟩,⟨(R u42 Z458 42),Z1500,(R u50 Z2772 50),(R u42 Z458 42)⟩,⟨(R u71 Z742 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u64 Z3272 64),(R u71 Z742 71)⟩,⟨Z952,Z2196,Z3644,Z952⟩⟩,⟨⟨Z186,Z1222,(R (R u50 Z2563 50) u58 58),Z3992⟩,⟨Z525,Z1560,Z2843,Z525⟩,⟨Z790,Z1867,Z3339,Z790⟩,⟨Z999,Z2232,Z3710,Z999⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u26 Z1310 26) u58 58),Z2647,Z4072⟩,⟨Z581,Z1591,(R Z2907 u128 128),Z581⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z3439,(R u65 Z849 65)⟩,⟨Z1054,(R u37 Z2278 37),Z3775,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1137 7),Z2414,Z3854⟩,⟨Z387,Z1402,(R Z2696 u114 114),(R (R Z4167 u62 62) u126 126)⟩,⟨Z697,(R u50 (R u42 Z1726 42) 50),(R u124 (R u122 Z3092 122) 124),Z697⟩,⟨Z921,(R u57 (R u42 Z2074 42) 57),Z3570,Z921⟩⟩,⟨⟨Z159,Z1195,(R Z2482 u128 128),Z3956⟩,⟨Z477,(R u26 Z1511 26),(R (R Z2801 u114 114) u126 126),Z477⟩,⟨(R u71 Z751 71),Z1822,Z3318,(R u71 Z751 71)⟩,⟨(R Z966 u67 67),Z2214,Z3653,(R Z966 u67 67)⟩⟩,⟨⟨Z247,Z1227,Z2594,Z4002⟩,⟨(R Z540 u67 67),Z1571,(R Z2856 u103 103),(R Z540 u67 67)⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3357,Z796⟩,⟨(R Z1018 u92 92),Z2254,Z3716,(R Z1018 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u26 Z1314 26) u58 58),Z2653,Z4078⟩,⟨(R Z595 u92 92),Z1597,(R u57 Z2920 57),(R Z595 u92 92)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2011,Z3477,(R u50 (R u26 Z873 26) 50)⟩,⟨Z1098,(R (R Z2325 u105 105) u125 125),Z3782,Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1148 7),Z2427,Z3875⟩,⟨Z440,Z1469,(R u101 Z2742 101),Z440⟩,⟨Z703,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3211,Z703⟩,⟨Z935,(R (R u42 Z2140 42) u58 58),Z3578,Z935⟩⟩,⟨⟨(R Z163 u3 3),Z1210,(R Z2487 u128 128),Z3972⟩,⟨Z496,Z1529,Z2807,Z496⟩,⟨Z769,Z1844,Z3324,Z769⟩,⟨Z974,(R Z2221 u123 123),Z3663,Z974⟩⟩,⟨⟨(R Z269 u5 5),(R u57 (R u26 Z1239 26) 57),Z2620,Z4035⟩,⟨Z551,Z1582,Z2862,Z551⟩,⟨Z800,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3382,Z800⟩,⟨Z1023,Z2258,Z3724,Z1023⟩⟩,⟨⟨(R u7 Z340 7),Z1364,(R u50 Z2660 50),(R (R Z4112 u62 62) u126 126)⟩,⟨Z605,Z1606,(R u57 Z2924 57),Z605⟩,⟨(R u50 (R u26 Z879 26) 50),Z2048,Z3509,(R u50 (R u26 Z879 26) 50)⟩,⟨Z1109,(R u42 Z2340 42),Z3789,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1169 71),Z2435,Z3886⟩,⟨(R u26 Z452 26),(R (R Z1495 u89 89) u125 125),(R u50 Z2760 50),(R u26 Z452 26)⟩,⟨(R u7 Z722 7),Z1773,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z722 7)⟩,⟨Z945,Z2170,Z3613,Z945⟩⟩,⟨⟨Z180,Z1217,(R u57 Z2499 57),Z3982⟩,⟨Z509,Z1553,Z2834,Z509⟩,⟨Z777,Z1853,Z3333,Z777⟩,⟨Z987,(R u42 Z2225 42),Z3670,Z987⟩⟩,⟨⟨Z289,(R u57 Z1248 57),(R (R Z2641 u113 113) u123 123),(R (R Z4048 u62 62) u126 126)⟩,⟨Z572,Z1586,Z2882,Z572⟩,⟨Z804,(R u101 Z1932 101),Z3390,Z804⟩,⟨(R Z1046 u5 5),(R u124 Z2268 124),Z3759,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2680,(R (R Z4145 u62 62) u126 126)⟩,⟨Z628,Z1634,(R u57 Z2928 57),Z628⟩,⟨(R u50 (R u26 Z884 26) 50),Z2054,Z3530,(R u50 (R u26 Z884 26) 50)⟩,⟨Z1123,Z2359,Z3828,Z1123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1128,Z2388,Z3835⟩,⟨(R u71 Z369 71),(R u26 Z1396 26),(R u124 Z2691 124),(R (R Z4160 u62 62) u126 126)⟩,⟨Z677,(R (R Z1657 u92 92) u128 128),(R u57 Z3013 57),Z677⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2060 u103 103),Z3566,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z155,Z1182,Z2457,Z3952⟩,⟨(R u42 (R u26 Z459 26) 42),(R u26 Z1501 26),Z2783,(R u42 (R u26 Z459 26) 42)⟩,⟨(R u71 Z745 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u64 Z3273 64),(R u71 Z745 71)⟩,⟨Z958,Z2201,Z3645,Z958⟩⟩,⟨⟨Z187,Z1224,(R (R u50 Z2565 50) u58 58),Z3995⟩,⟨Z526,Z1564,Z2847,Z526⟩,⟨Z791,Z1868,Z3351,Z791⟩,⟨Z1002,(R u42 Z2234 42),Z3712,Z1002⟩⟩,⟨⟨(R u71 Z320 71),(R (R u26 Z1311 26) u58 58),(R u50 Z2648 50),Z4074⟩,⟨Z590,Z1592,(R Z2909 u128 128),Z590⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1939 101),Z3449,(R (R Z859 u89 89) u113 113)⟩,⟨Z1058,(R u37 Z2281 37),Z3776,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1139 7),Z2415,Z3861⟩,⟨(R u1 Z398 1),(R u26 Z1405 26),Z2700,(R u1 Z398 1)⟩,⟨Z700,(R u50 (R u42 Z1729 42) 50),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z700⟩,⟨Z922,(R u57 Z2076 57),Z3572,Z922⟩⟩,⟨⟨Z160,Z1199,(R Z2484 u128 128),(R (R Z3958 u62 62) u126 126)⟩,⟨(R (R Z490 u90 90) u106 106),(R u26 Z1512 26),(R (R Z2804 u114 114) u126 126),(R (R Z490 u90 90) u106 106)⟩,⟨Z758,Z1828,Z3319,Z758⟩,⟨(R Z969 u67 67),(R (R Z2217 u105 105) u123 123),Z3656,(R Z969 u67 67)⟩⟩,⟨⟨Z261,Z1228,Z2615,Z4013⟩,⟨(R Z541 u67 67),Z1572,(R Z2858 u103 103),(R Z541 u67 67)⟩,⟨Z797,(R u101 Z1891 101),Z3372,Z797⟩,⟨(R Z1020 u92 92),(R u124 Z2255 124),Z3718,(R Z1020 u92 92)⟩⟩,⟨⟨Z334,Z1341,Z2654,Z4106⟩,⟨(R Z596 u92 92),Z1598,(R u57 Z2921 57),(R Z596 u92 92)⟩,⟨(R u26 Z875 26),Z2028,Z3501,(R u26 Z875 26)⟩,⟨Z1102,Z2329,Z3783,Z1102⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1163 71),(R Z2430 u103 103),Z3880⟩,⟨(R u42 Z444 42),Z1470,(R (R Z2748 u113 113) u125 125),(R u42 Z444 42)⟩,⟨Z704,(R (R (R Z1762 u97 97) u106 106) u114 114),Z3237,Z704⟩,⟨(R Z938 u3 3),(R (R u42 Z2141 42) u58 58),Z3579,(R Z938 u3 3)⟩⟩,⟨⟨(R Z164 u3 3),Z1212,(R u57 (R u50 Z2490 50) 57),Z3976⟩,⟨Z497,Z1534,Z2811,Z497⟩,⟨Z770,Z1849,Z3325,Z770⟩,⟨Z977,(R (R Z2222 u105 105) u123 123),Z3665,Z977⟩⟩,⟨⟨(R Z271 u5 5),(R u57 (R u26 Z1242 26) 57),Z2626,Z4038⟩,⟨Z569,Z1583,Z2863,Z569⟩,⟨Z801,Z1905,Z3384,Z801⟩,⟨Z1025,(R u124 Z2259 124),Z3746,Z1025⟩⟩,⟨⟨(R u7 Z341 7),Z1365,(R u50 Z2663 50),Z4113⟩,⟨Z609,(R u64 Z1610 64),(R u57 Z2925 57),Z609⟩,⟨(R u50 Z880 50),Z2050,Z3512,(R u50 Z880 50)⟩,⟨Z1115,(R u42 Z2342 42),Z3791,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1171 71),Z2437,Z3940⟩,⟨(R u42 Z453 42),(R (R Z1496 u89 89) u125 125),(R u50 Z2765 50),(R u42 Z453 42)⟩,⟨(R u71 Z736 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z736 71)⟩,⟨Z947,Z2191,Z3615,Z947⟩⟩,⟨⟨Z181,Z1219,(R u57 Z2503 57),Z3984⟩,⟨Z512,Z1556,Z2837,Z512⟩,⟨Z782,Z1854,Z3334,Z782⟩,⟨Z992,(R u42 Z2227 42),Z3691,Z992⟩⟩,⟨⟨Z290,(R u57 Z1253 57),(R (R Z2642 u113 113) u123 123),Z4049⟩,⟨Z576,Z1588,Z2892,Z576⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),Z3432,(R u1 Z814 1)⟩,⟨(R Z1049 u5 5),(R u124 Z2269 124),Z3760,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u124 Z2681 124),Z4146⟩,⟨Z631,(R Z1653 u92 92),(R (R u57 Z2929 57) u58 58),Z631⟩,⟨Z891,Z2055,Z3531,Z891⟩,⟨Z1124,Z2370,Z3829,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1129,(R Z2406 u39 39),Z3840⟩,⟨(R u71 Z370 71),(R u26 Z1397 26),Z2692,Z4161⟩,⟨Z679,(R (R Z1658 u92 92) u128 128),(R u57 Z3014 57),Z679⟩,⟨Z917,(R u57 (R u42 Z2067 42) 57),Z3568,Z917⟩⟩,⟨⟨Z156,Z1193,Z2468,Z3953⟩,⟨(R u42 (R u26 Z460 26) 42),(R u26 Z1505 26),Z2795,(R u42 (R u26 Z460 26) 42)⟩,⟨(R u71 Z748 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u64 Z3274 64),(R u71 Z748 71)⟩,⟨Z961,Z2203,Z3651,Z961⟩⟩,⟨⟨(R Z188 u67 67),Z1225,(R (R u50 Z2566 50) u58 58),(R (R Z3997 u62 62) u126 126)⟩,⟨Z529,Z1565,Z2850,Z529⟩,⟨Z794,Z1869,Z3352,Z794⟩,⟨Z1003,(R u42 Z2236 42),Z3713,Z1003⟩⟩,⟨⟨(R u71 Z321 71),(R (R u26 Z1312 26) u58 58),(R u50 Z2650 50),Z4075⟩,⟨(R Z593 u92 92),Z1594,(R Z2910 u128 128),(R Z593 u92 92)⟩,⟨Z864,(R u101 Z1940 101),Z3458,Z864⟩,⟨(R Z1072 u69 69),(R u37 Z2290 37),Z3778,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1141 7),Z2418,Z3866⟩,⟨(R u65 Z415 65),(R u26 Z1406 26),(R u37 Z2710 37),(R u65 Z415 65)⟩,⟨Z701,(R u50 (R u42 Z1732 42) 50),(R u57 Z3116 57),Z701⟩,⟨Z926,(R u42 Z2126 42),Z3574,Z926⟩⟩,⟨⟨Z161,Z1200,(R Z2485 u128 128),Z3959⟩,⟨(R (R Z491 u90 90) u106 106),(R u26 Z1517 26),(R (R Z2805 u114 114) u126 126),(R (R Z491 u90 90) u106 106)⟩,⟨Z759,Z1839,Z3321,Z759⟩,⟨Z970,(R (R Z2219 u105 105) u123 123),Z3658,Z970⟩⟩,⟨⟨Z264,Z1231,Z2616,(R (R Z4015 u62 62) u126 126)⟩,⟨(R Z545 u67 67),Z1580,Z2859,(R Z545 u67 67)⟩,⟨Z798,(R u101 Z1892 101),Z3373,Z798⟩,⟨(R Z1021 u92 92),Z2256,Z3721,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z335 7),Z1358,Z2657,Z4109⟩,⟨(R Z597 u92 92),Z1604,(R u57 Z2922 57),(R Z597 u92 92)⟩,⟨Z876,Z2030,Z3505,Z876⟩,⟨Z1103,(R u42 Z2330 42),Z3784,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1165 71),(R Z2432 u103 103),Z3881⟩,⟨(R u42 Z447 42),Z1476,Z2753,(R u42 Z447 42)⟩,⟨(R u7 Z713 7),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3257,(R u7 Z713 7)⟩,⟨(R Z940 u3 3),(R (R u42 Z2142 42) u58 58),Z3589,(R Z940 u3 3)⟩⟩,⟨⟨Z178,Z1213,(R u57 (R u50 Z2493 50) 57),(R (R Z3978 u62 62) u126 126)⟩,⟨Z499,Z1540,Z2813,Z499⟩,⟨Z771,Z1850,Z3327,Z771⟩,⟨Z979,Z2223,Z3666,Z979⟩⟩,⟨⟨Z285,(R u57 (R u26 Z1244 26) 57),Z2627,Z4042⟩,⟨Z570,Z1584,(R u64 Z2873 64),Z570⟩,⟨Z802,(R u37 Z1910 37),Z3385,Z802⟩,⟨Z1028,(R u124 Z2266 124),Z3752,Z1028⟩⟩,⟨⟨(R u71 Z362 71),Z1384,(R u124 Z2678 124),Z4142⟩,⟨Z615,(R u64 Z1616 64),(R u57 Z2926 57),Z615⟩,⟨(R u26 Z881 26),Z2052,Z3515,(R u26 Z881 26)⟩,⟨Z1120,(R u42 Z2347 42),Z3792,Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1172 71),(R u64 Z2438 64),Z3943⟩,⟨(R u26 Z454 26),(R (R Z1498 u89 89) u125 125),(R u50 Z2766 50),(R u26 Z454 26)⟩,⟨(R u71 Z739 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z3262 u123 123) u128 128),(R u71 Z739 71)⟩,⟨Z948,Z2193,Z3616,Z948⟩⟩,⟨⟨Z184,Z1220,(R u50 Z2560 50),Z3987⟩,⟨Z522,Z1558,Z2839,Z522⟩,⟨Z787,Z1865,Z3335,Z787⟩,⟨Z994,Z2228,Z3707,Z994⟩⟩,⟨⟨Z293,(R u57 Z1254 57),(R (R Z2644 u113 113) u123 123),(R (R Z4063 u62 62) u126 126)⟩,⟨Z577,Z1589,Z2904,Z577⟩,⟨Z833,(R u101 Z1934 101),Z3433,Z833⟩,⟨Z1051,(R Z2271 u106 106),Z3762,Z1051⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1392 u92 92) u123 123),(R u124 Z2682 124),(R (R Z4151 u62 62) u126 126)⟩,⟨Z635,(R (R Z1654 u92 92) u128 128),(R u57 Z3010 57),Z635⟩,⟨Z902,Z2056,Z3534,Z902⟩,⟨Z1125,(R (R Z2376 u106 106) u126 126),Z3830,Z1125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267079 ok2267079)
