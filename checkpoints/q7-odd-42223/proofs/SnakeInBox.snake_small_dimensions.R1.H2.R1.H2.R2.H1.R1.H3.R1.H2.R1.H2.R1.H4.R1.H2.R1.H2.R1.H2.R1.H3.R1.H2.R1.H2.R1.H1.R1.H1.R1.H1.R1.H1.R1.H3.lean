import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449485359) (lf 6376087579) (lf 16980590828)) (node (lf 10109185075051814371347) (lf 35737953443865) (lf 1144036915530088606) (lf 3490073)) (node (lf 10805813403) (lf 55531042021381) (lf 128108608659657) (lf 3490133)) (node (lf 1876141) (lf 123709085524113) (lf 140203907735783) (lf 1376296))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 68725718605853) (lf 8523849841)) (node (lf 47830433718291) (lf 68723839311917) (lf 7181475939) (lf 3522857)) (node (lf 12819095703) (lf 1646665) (lf 15906726115) (lf 3490145)) (node (lf 127005338427555) (lf 14698569875) (lf 132507057660081) (lf 127005338427555))) (node (node (lf 9887797121270329483268) (lf 106114751766673) (lf 139103322218709) (lf 3350935)) (node (lf 963857191877664914) (lf 140200686117051) (lf 1603340847750594628) (lf 3359035)) (node (lf 87046201075363972919820304) (lf 181426532859980) (lf 68726792429645) (lf 3359083)) (node (lf 89464347826477860678582280) (lf 103367511405016791359471638) (lf 2023635) (lf 89464347826477860678582280))) (node (node (lf 3288473609) (lf 1499191) (lf 69825498701855) (lf 3260687)) (node (lf 50029725442067) (lf 4362592305) (lf 9076843046387410583718) (lf 3342663)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 139104127393965) (lf 3375485)) (node (lf 102816082649251) (lf 53332287234073) (lf 16577781943) (lf 102816082649251)))) (node (node (node (lf 1327250) (lf 11879702695) (lf 14832853203) (lf 2089087)) (node (lf 10403111059) (lf 11584825526706189451290) (lf 123710025212113) (lf 3440925)) (node (lf 2214846487) (lf 116561924391109) (lf 132506789388489) (lf 3424599)) (node (lf 56627600613411) (lf 1080978823225868432) (lf 131407411994799) (lf 1523770))) (node (node (lf 110511187435657) (lf 35737416605713) (lf 68725987057693) (lf 8523751489)) (node (lf 47832446984211) (lf 35738356244535) (lf 15504023779) (lf 3440941)) (node (lf 18144022470681) (lf 99135754527523827993837576) (lf 16846282987) (lf 3424613)) (node (lf 1035923583082487970) (lf 1531274456747122770) (lf 1085498367919390896) (lf 1035923583082487970))) (node (node (lf 112161729937549) (lf 132504104607913) (lf 139103322218653) (lf 3514795)) (node (lf 10330573015638421454856) (lf 140200686117039) (lf 1892455) (lf 3522875)) (node (lf 106113677910169) (lf 15705260236) (lf 132507057873125) (lf 3285391)) (node (lf 15637749927) (lf 9076770979996205891734) (lf 137455464104146) (lf 15637749927))) (node (node (lf 10805715085) (lf 93696104703966975552176150) (lf 12913288357932669026334) (lf 3490065)) (node (lf 102814874558611) (lf 12953567408) (lf 62129454243941) (lf 3490121)) (node (lf 10699552943005631823907) (lf 8707854109071898083468) (lf 9298240007367613317292) (lf 3473789)) (node (lf 1417261) (lf 123709622509721) (lf 16980599019) (lf 1417261)))) (node (node (node (lf 1170973287317045253) (lf 12819226795) (lf 16846151899) (lf 140204578693311)) (node (lf 1286291) (lf 137451504222362) (lf 1013431976714764496) (lf 3359011)) (node (lf 6375596059) (lf 56630687899719) (lf 1049465172316979368) (lf 3359067)) (node (lf 56628540137507) (lf 5704933395) (lf 1144045712696983726) (lf 1753174))) (node (node (lf 109961364504713) (lf 62126769446953) (lf 68725718491165) (lf 8389402689)) (node (lf 100615582834835) (lf 34638576148527) (lf 15504007331) (lf 3178801)) (node (lf 35736342732825) (lf 128107668906183) (lf 62129722712165) (lf 3359079)) (node (lf 57728185999399) (lf 121510599237843) (lf 974931) (lf 57728185999399))) (node (node (lf 1302673) (lf 8855301943827497320616) (lf 9298167940976811344028) (lf 3211529)) (node (lf 10330573028833030774792) (lf 140200551866527) (lf 108203214755541699262988326) (lf 3440961)) (node (lf 106113677893777) (lf 7315496973) (lf 139104127639725) (lf 3359091)) (node (lf 32438613270563) (lf 53332287348821) (lf 8523800631) (lf 32438613270563))) (node (node (lf 14026940553) (lf 104465886920854) (lf 123710025195679) (lf 3211543)) (node (lf 837756402579759250) (lf 12953452704) (lf 62129454243881) (lf 3342667)) (node (lf 11476983971) (lf 62127843385361) (lf 69826572574823) (lf 3383707)) (node (lf 11068532865973856059404) (lf 123709622395033) (lf 17114816731) (lf 11068532865973856059404)))) (node (node (node (lf 40133852209157) (lf 16040583343) (lf 1810525) (lf 1148555360443678910)) (node (lf 1745053) (lf 33539064438813) (lf 1013431976446263456) (lf 3408169)) (node (lf 14966595743) (lf 127008023060679) (lf 7449960491) (lf 3211615)) (node (lf 100617059377319) (lf 14430150867) (lf 132507192107217) (lf 1966192))) (node (node (lf 24740957921293) (lf 132503030849709) (lf 123709890977949) (lf 3227907)) (node (lf 118208171532435) (lf 69823216672799) (lf 57731139264581) (lf 3424567)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 68726792478765) (lf 3506535)) (node (lf 10920724719606218145800) (lf 1761367) (lf 679987) (lf 10920724719606218145800))) (node (node (lf 1187857) (lf 3691405347) (lf 53332690034775) (lf 3244301)) (node (lf 972865490711134344) (lf 9371806279240076607646) (lf 135805726941383) (lf 3211591)) (node (lf 123705863905425) (lf 15906513101) (lf 139104396091597) (lf 3252619)) (node (lf 58827831861283) (lf 48934106505241) (lf 17114783975) (lf 58827831861283))) (node (node (lf 7674638256168252833928) (lf 1107989974220062870) (lf 140202699612375) (lf 3375385)) (node (lf 18143888236557) (lf 46734143692805) (lf 57731139051561) (lf 3375445)) (node (lf 1417379) (lf 132506252353741) (lf 13503584176538450182190) (lf 3244417)) (node (lf 1062946280693907596) (lf 1794139) (lf 2072701) (lf 1062946280693907596))))) (node (node (node (node (lf 286739) (lf 3154468903) (lf 6107586587) (lf 16980590812)) (node (lf 1237139) (lf 1531963) (lf 1843297) (lf 3522841)) (node (lf 14832345243) (lf 117111747322053) (lf 132506789404873) (lf 3539285)) (node (lf 125355869667490) (lf 132505178546321) (lf 132507192058031) (lf 1409068))) (node (node (lf 40134926082057) (lf 35737416605737) (lf 53332555767885) (lf 8523849825)) (node (lf 30238650343447) (lf 68723839311901) (lf 6778806307) (lf 3326251)) (node (lf 14966579351) (lf 48933703852103) (lf 16846266603) (lf 3514795)) (node (lf 127005875298467) (lf 981902380739747986) (lf 1085498367919587536) (lf 127005875298467))) (node (node (lf 112710479126669) (lf 132504104607917) (lf 123709890928797) (lf 3391749)) (node (lf 963870386419851410) (lf 106115691372719) (lf 1603340847951945796) (lf 3391803)) (node (lf 87046201075363972919787536) (lf 1794253) (lf 68726792429613) (lf 3441003)) (node (lf 10920940896786848227336) (lf 9076798002144061571270) (lf 2056419) (lf 10920940896786848227336))) (node (node (lf 5435957257) (lf 93694038668630720082395158) (lf 69825364451415) (lf 3293455)) (node (lf 50031738724379) (lf 4362592289) (lf 9076870068535266164902) (lf 3408201)) (node (lf 8265006124671624773784) (lf 15906611405) (lf 9298240007368016167084) (lf 3391869)) (node (lf 129205167055019) (lf 123709622509781) (lf 16577650871) (lf 129205167055019)))) (node (node (node (lf 872488965) (lf 12819243183) (lf 16846135515) (lf 14093884494345342271550)) (node (lf 14161207443) (lf 104466155389082) (lf 123710025212065) (lf 3522845)) (node (lf 6375612447) (lf 125358017413317) (lf 132506789388457) (lf 3473751)) (node (lf 30239724216359) (lf 1728595) (lf 140203773452463) (lf 1572928))) (node (node (lf 110512261177481) (lf 62126769446957) (lf 68725718556749) (lf 8523620417)) (node (lf 47832447049751) (lf 35738356244527) (lf 15772459235) (lf 3457325)) (node (lf 35736342749213) (lf 99135754527527676485877768) (lf 16040943787) (lf 3457381)) (node (lf 1035927981531652258) (lf 1531272257522516036) (lf 1085498367650955440) (lf 1035927981531652258))) (node (node (lf 112161730035853) (lf 132503030800529) (lf 139103053717709) (lf 3522821)) (node (lf 10330573028833030774806) (lf 140200686117023) (lf 108203214782563847118798918) (lf 3350935)) (node (lf 123705863954585) (lf 1679437) (lf 139104396091627) (lf 3441009)) (node (lf 1044931881915957384) (lf 9076798002144061472918) (lf 2023543) (lf 1044931881915957384))) (node (node (lf 14026940557) (lf 93696104730989123407757334) (lf 12913288357932668993566) (lf 3358995)) (node (lf 120409073885339) (lf 12953567392) (lf 57731273498697) (lf 3195211)) (node (lf 1368227) (lf 1712209) (lf 1957999) (lf 3506557)) (node (lf 59926672416811) (lf 119311441666201) (lf 16980599003) (lf 59926672416811)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 14967070875) (lf 140204310388927)) (node (lf 1745043) (lf 1126004372998013082) (lf 8302034753247350751392) (lf 3457315)) (node (lf 10805829787) (lf 179226167279687) (lf 1080992018976014504) (lf 3539291)) (node (lf 56628540203047) (lf 6107619411) (lf 1974385) (lf 1835104))) (node (node (lf 109962438246537) (lf 91882494582086001678942224) (lf 105181121531399715726917660) (lf 7584096321)) (node (lf 100615985504407) (lf 34638576148511) (lf 15772442787) (lf 3309873)) (node (lf 53328528777241) (lf 128106595147913) (lf 62129722712109) (lf 3408231)) (node (lf 57727112241161) (lf 121510330785989) (lf 974899) (lf 57727112241161))) (node (node (lf 1433745) (lf 8855234388183685070992) (lf 9298154428528259072156) (lf 3227913)) (node (lf 10805780631) (lf 140200551833775) (lf 108203214782563847118569510) (lf 3522881)) (node (lf 123705863938193) (lf 100344827939109294114897932) (lf 139104396091621) (lf 3391859)) (node (lf 58827831877675) (lf 48934106603593) (lf 7986798679) (lf 58827831877675))) (node (node (lf 11879587985) (lf 135252682399910) (lf 140202833862871) (lf 3227927)) (node (lf 981871590655615122) (lf 1613893) (lf 57731273269289) (lf 3440973)) (node (lf 15235080355) (lf 12396716473473078755344) (lf 62129856897071) (lf 3408255)) (node (lf 11068532865974057410572) (lf 1008925627905638552) (lf 17114816699) (lf 11068532865974057410572)))) (node (node (node (lf 40134925950981) (lf 1450033) (lf 53332555817045) (lf 1148555360443547838)) (node (lf 116558702772370) (lf 68723570860077) (lf 1013430876934635680) (lf 3424553)) (node (lf 10671579287) (lf 14362935495) (lf 7181459499) (lf 3277151)) (node (lf 127005338443943) (lf 14698586323) (lf 132507192107185) (lf 2064508))) (node (node (lf 24740957888517) (lf 106114751783081) (lf 139103053766869) (lf 3252619)) (node (lf 118209782145171) (lf 106115691405495) (lf 13134568226422340206660) (lf 3473719)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 68727060930661) (lf 3539303)) (node (lf 10920940896786848227366) (lf 103367511432038939215151174) (lf 1666396739890462770) (lf 10920940896786848227366))) (node (node (lf 1140957193) (lf 3691405331) (lf 69825498701915) (lf 3162383)) (node (lf 1269787) (lf 1581121) (lf 9076870068535266394310) (lf 3227975)) (node (lf 123708011454617) (lf 14027432077) (lf 139104396091565) (lf 3449251)) (node (lf 10994736874783114616866) (lf 53332287332425) (lf 17114783959) (lf 10994736874783114616866))) (node (node (lf 1204243) (lf 35737953558569) (lf 140202699579551) (lf 3408153)) (node (lf 51129237069837) (lf 55530236715013) (lf 62129453998121) (lf 3391829)) (node (lf 1876131) (lf 123709085556881) (lf 132507192090855) (lf 102264782405656)) (node (lf 1433647) (lf 6376104027) (lf 8389501021) (lf 1433647))))) (node (node (node (node (lf 141839281831940) (lf 91277957943850287122169894) (lf 12765570287955625000986) (lf 139105000063196)) (node (lf 1269907) (lf 11584834534455804051498) (lf 106389051217826615441096736) (lf 3375389)) (node (lf 990879889489084556) (lf 125907840344261) (lf 132506789404841) (lf 3359063)) (node (lf 1368103) (lf 132506252353681) (lf 140203907735727) (lf 1490998))) (node (node (lf 9740205143287027277828) (lf 26941055115281) (lf 68725987057749) (lf 8523849793)) (node (lf 47830836387863) (lf 68723570745373) (lf 7181492323) (lf 3375405)) (node (lf 14966841503) (lf 44535120453641) (lf 15906726059) (lf 3375461)) (node (lf 127005875364007) (lf 1744981) (lf 1085498367919587504) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 132503030833297) (lf 139103322218701) (lf 3482023)) (node (lf 1253401) (lf 106115691372703) (lf 130307497681093) (lf 3440955)) (node (lf 106113677910173) (lf 1925325) (lf 59930162339885) (lf 3539307)) (node (lf 11879653543) (lf 8191327264458147414166) (lf 2056403) (lf 11879653543))) (node (node (lf 5436088337) (lf 93696104730989123407855654) (lf 69825364418591) (lf 3326223)) (node (lf 102815008792731) (lf 96716463925156082222497824) (lf 9076870067985174806694) (lf 3424585)) (node (lf 8265006124671490523280) (lf 14832738445) (lf 8855504637150434525356) (lf 3416479)) (node (lf 1053937981860438178) (lf 119311441764553) (lf 1144050110474928310) (lf 1053937981860438178)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 14832853147) (lf 140204578824415)) (node (lf 14161240211) (lf 137451705688234) (lf 123710025113761) (lf 3178785)) (node (lf 2080595991) (lf 125358554316997) (lf 132506789159081) (lf 3490135)) (node (lf 56628540153895) (lf 5839167571) (lf 1080995317913796782) (lf 1638472))) (node (node (lf 110512261243017) (lf 62125695672337) (lf 51132995575837) (lf 8389533793)) (node (lf 10256777031044749778962) (lf 35738356244511) (lf 15369789603) (lf 3522861)) (node (lf 35736342749209) (lf 99135754527527676485861384) (lf 9224444023324234498218) (lf 3506533)) (node (lf 1384489) (lf 1531274456545771588) (lf 1085497268139327664) (lf 1384489))) (node (node (lf 385041) (lf 132504104607889) (lf 139103053652125) (lf 3547567)) (node (lf 10330573028832560988168) (lf 140200551866551) (lf 108203214782563847118798886) (lf 3375425)) (node (lf 123708011454623) (lf 6241755205) (lf 132507057873069) (lf 3482023)) (node (lf 1400875) (lf 9076798001593970114710) (lf 8523800679) (lf 1400875))) (node (node (lf 10805715081) (lf 93696104730988573316399126) (lf 123710025195735) (lf 3424531)) (node (lf 102815008776339) (lf 106115624206496) (lf 57731273498665) (lf 3244363)) (node (lf 1400995) (lf 62127843418185) (lf 62129856929895) (lf 3539325)) (node (lf 59926672416781) (lf 123709622493385) (lf 16980598971) (lf 59926672416781)))) (node (node (node (lf 40133315338245) (lf 12819226791) (lf 14698569883) (lf 140203773386943)) (node (lf 1286297) (lf 35738222026797) (lf 1013431976714764448) (lf 3309863)) (node (lf 10805829783) (lf 179227241021511) (lf 1925227) (lf 3277149)) (node (lf 10847144907794660253730) (lf 5839151123) (lf 111225344864161882050265136) (lf 1867876))) (node (node (lf 109962438312073) (lf 91882494649641645491191824) (lf 123709890978005) (lf 1729451533659799616)) (node (lf 118209782161559) (lf 69823216705591) (lf 1053968771944571042) (lf 3359031)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 68726792478821) (lf 3424615)) (node (lf 57728186064937) (lf 14832804051) (lf 811091) (lf 57728186064937))) (node (node (lf 1433759) (lf 8855301943827363070096) (lf 9298167940976408625308) (lf 3178765)) (node (lf 10805780617) (lf 140200551833759) (lf 108203214782563297027211302) (lf 3547567)) (node (lf 123708011454621) (lf 14027432133) (lf 132507057823949) (lf 3424627)) (node (lf 32438747488291) (lf 48934106603545) (lf 7986798647) (lf 32438747488291))) (node (node (lf 14027071633) (lf 135252682399894) (lf 123710025162911) (lf 3277079)) (node (lf 981886983952621714) (lf 55530505183301) (lf 62129454227529) (lf 3178833)) (node (lf 15235113123) (lf 123709085556937) (lf 69826438324327) (lf 3441023)) (node (lf 11879686315) (lf 977398781112287384) (lf 16846250171) (lf 11879686315)))) (node (node (node (lf 22541666230281) (lf 26941189365801) (lf 68725718605909) (lf 1148555359906676926)) (node (lf 1237015) (lf 68723570860061) (lf 1859683) (lf 3457321)) (node (lf 12819095707) (lf 15436677319) (lf 13355938164705535475754) (lf 3318163)) (node (lf 127005875314855) (lf 14698602707) (lf 132507057856721) (lf 2080894))) (node (node (lf 42334217805837) (lf 132503030849705) (lf 139103053766813) (lf 3285391)) (node (lf 118209782210711) (lf 106115691405487) (lf 1603340847951945826) (lf 3506487)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 62129722662957) (lf 3178857)) (node (lf 10920940892388331929608) (lf 103366625961301253300994070) (lf 2056439) (lf 10920940892388331929608))) (node (node (lf 3288473613) (lf 3959840803) (lf 69825498701911) (lf 3211535)) (node (lf 32437673631771) (lf 4362592317) (lf 9076870068535266394278) (lf 3260743)) (node (lf 123708011454609) (lf 14832738501) (lf 132507057627309) (lf 3187075)) (node (lf 102816082665643) (lf 53332287332377) (lf 17114783927) (lf 102816082665643))) (node (node (lf 1812127763) (lf 35737953558553) (lf 1008928926708973726) (lf 3424537)) (node (lf 10478164998020239958042) (lf 55531042086981) (lf 13282160193960349040712) (lf 3424597)) (node (lf 1417385) (lf 132505178579089) (lf 140203907735787) (lf 1245208)) (node (lf 3288719403) (lf 6241869907) (lf 1711436585126035516) (lf 3288719403))))) (node (node (node (node (lf 1335443) (lf 11879702699) (lf 14967087323) (lf 16980476124)) (node (lf 1728659) (lf 11584834534455804051482) (lf 123710025212121) (lf 3391773)) (node (lf 1302559) (lf 125908377215173) (lf 128108608430249) (lf 3408215)) (node (lf 30239321546787) (lf 1008921229187940496) (lf 140203773485287) (lf 117660227125306))) (node (node (lf 9740205152083120300036) (lf 62125695672361) (lf 53332555767837) (lf 8523751521)) (node (lf 47832447000599) (lf 1564735) (lf 6913024035) (lf 3391789)) (node (lf 1318945) (lf 57729259986953) (lf 16040943843) (lf 3391845)) (node (lf 819750800968704162) (lf 12544200349672429731908) (lf 8892402629997261095088) (lf 819750800968704162))) (node (node (lf 112160656195725) (lf 106114751733905) (lf 123709890863261) (lf 3490053)) (node (lf 48930482233353) (lf 140200686117047) (lf 1062977070778040516) (lf 3473723)) (node (lf 123705863954589) (lf 1925339) (lf 68726792233005) (lf 3211631)) (node (lf 11342766217) (lf 9076798002144061571222) (lf 1859795) (lf 11342766217))) (node (node (lf 82209907429036952849055752) (lf 93696104730989123407855638) (lf 12913153249393756520478) (lf 3440913)) (node (lf 120407194837147) (lf 106115624206496) (lf 1908841) (lf 3457353)) (node (lf 1335331) (lf 15906480269) (lf 9298226494919463764140) (lf 3441021)) (node (lf 1053944579064422562) (lf 123709622509769) (lf 17114833147) (lf 1053944579064422562)))) (node (node (node (lf 4630618117) (lf 11745452199) (lf 14967070931) (lf 140204578824383)) (node (lf 1253523) (lf 137451705688218) (lf 123709890896033) (lf 3277089)) (node (lf 4228112411) (lf 1630279) (lf 1080992019110461608) (lf 3539287)) (node (lf 56628003266595) (lf 6107603027) (lf 1144046262788374702) (lf 1736788))) (node (node (lf 92369178460297) (lf 35737416572945) (lf 68725718556701) (lf 8389533761)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 15772475619) (lf 3457327)) (node (lf 18143888220177) (lf 119311039013063) (lf 1941613) (lf 3539301)) (node (lf 57727649128487) (lf 1531274456747122756) (lf 974947) (lf 57727649128487))) (node (node (lf 148437157003280) (lf 7084346957107568115856) (lf 8265136760400524181660) (lf 3178761)) (node (lf 84628054252200188107210760) (lf 140200551866543) (lf 108202919607636519910162470) (lf 3408193)) (node (lf 106113677893785) (lf 5167947789) (lf 139104127639781) (lf 3539313)) (node (lf 32438747504683) (lf 1777753) (lf 8523800663) (lf 32438747504683))) (node (node (lf 11879456905) (lf 105015642742935) (lf 140202833862875) (lf 3522835)) (node (lf 120409073868947) (lf 106115624206496) (lf 62129454243913) (lf 3260747)) (node (lf 1859747) (lf 53331750363153) (lf 69826572574827) (lf 3359103)) (node (lf 11068532865974057410602) (lf 123709622493337) (lf 17114816747) (lf 11068532865974057410602)))) (node (node (node (lf 22541666164741) (lf 16040452263) (lf 9224371956933029675162) (lf 1148555360443678942)) (node (lf 1745049) (lf 68723839311931) (lf 1013431976714698912) (lf 3375401)) (node (lf 12819112095) (lf 179227241136199) (lf 7315742763) (lf 3162463)) (node (lf 100616656707747) (lf 12470404365078758055954) (lf 132507192107241) (lf 1884262))) (node (node (lf 1155085) (lf 106114751783085) (lf 139103322218715) (lf 3195139)) (node (lf 100615985488019) (lf 69823216672815) (lf 1876069) (lf 3408183)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 59930565189677) (lf 3457383)) (node (lf 57727649128457) (lf 990910679573217476) (lf 811059) (lf 57727649128457))) (node (node (lf 11678236816) (lf 3959873587) (lf 1826911) (lf 3195149)) (node (lf 14563877001) (lf 7084410014100092207262) (lf 131407143526599) (lf 3162439)) (node (lf 106113677861009) (lf 14832771277) (lf 132507057823917) (lf 3539315)) (node (lf 58827831894059) (lf 53332287348761) (lf 7986667575) (lf 58827831894059))) (node (node (lf 14027202705) (lf 135252212498582) (lf 140202833862815) (lf 3326231)) (node (lf 1286173) (lf 55531042054213) (lf 62129454227497) (lf 3227987)) (node (lf 1384611) (lf 132505178579145) (lf 13503521126143666995246) (lf 3211649)) (node (lf 15906218155) (lf 1008925627771322520) (lf 16846119099) (lf 15906218155)))) (node (node (node (lf 40133852274697) (lf 35737416622125) (lf 51133398294557) (lf 1148553160883421374)) (node (lf 30238247673875) (lf 35738221912093) (lf 6913040483) (lf 3506473)) (node (lf 14966579355) (lf 15436792007) (lf 16040960235) (lf 3440993)) (node (lf 100617059360931) (lf 14430134419) (lf 132507057856689) (lf 100617059360931))) (node (node (lf 9887797112474236461060) (lf 132504104607919) (lf 123709890928845) (lf 3326211)) (node (lf 819742003801809042) (lf 106115691405471) (lf 1603338648727339076) (lf 3522871)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 68727060930605) (lf 3228009)) (node (lf 10920940896786378440712) (lf 103367511432038939215151126) (lf 2023651) (lf 10920940896786378440712))) (node (node (lf 2214731785) (lf 3959840787) (lf 53332690001951) (lf 3244303)) (node (lf 32437539397651) (lf 4362592313) (lf 8781695141208057757862) (lf 3293511)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 139104127590605) (lf 3219847)) (node (lf 129205167038635) (lf 48933972287513) (lf 16577781975) (lf 129205167038635))) (node (node (lf 5570224147) (lf 31339772715033) (lf 1144037465621479582) (lf 3473689)) (node (lf 10478164998020239958028) (lf 55530505150469) (lf 132506789404901) (lf 3473749)) (node (lf 1876137) (lf 132506252353737) (lf 132507192090799) (lf 1277980)) (node (lf 3288719399) (lf 6241869851) (lf 139105000063196) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd223cfc307076d 0x223d0c43d089a 0x5dc00447a382da 0x54c0a380568f4b) (w 0x196c3ae86b0828f 0xe1412585aa82a7 0x1e9e1a384528d63 0xd0431c87590dd9)) (q (w 0x11141a447a9800a 0x1d9437d47ab886e 0x10ec22583488f5b 0x1b4e32686d28897) (w 0x18e23d7c74d0e55 0x196431cc0050c76 0x3fc07e804101be 0x18dc3af865c8c77))) (q (q (w 0x37432cc005009e 0x3fc07e803b01be 0x1ece3ad86d08f63 0x60a0b7c16f0969) (w 0x20c13b47b5800e 0x1ad23dbc0090352 0x99436687b98ee2 0x9ec111818d05ca)) (q (w 0x1dc439847bb8baa 0x12f426687250e63 0x1ef62ea849f031a 0x1d8a3dfc385092d) (w 0x5b40f347638eca 0x192438047c183f2 0x1c0610d85ac8c93 0x199602786410cc9)))) (q (q (q (w 0x16dc13447c38dc2 0x193a3e2c5d5099a 0x13c013865b0eba 0x193e3a885ba804f) (w 0xf0a3e3c7650cf5 0x63426647c98732 0x1dd43ad87088f97 0x1ae63ad86b88e13)) (q (w 0xe641e347cd8eea 0x1f460bd80088f9f 0x1f4e08d8089017d 0x1afa3b7c7710edd) (w 0x1d6c39a46bf8c9a 0x1f561cc83c88e6b 0x302390c7230e41 0x1f5e13982770242))) (q (q (w 0x19743ecc75f0dd5 0x19e23edc04f0682 0x1a5a35ac6b50ee2 0xaa43dd47dd8f72) (w 0x1f8612485aa8fbf 0x1ca23f1c3eb0f21 0xfc43c947298eb6 0x1f961c685ba87e3)) (q (w 0xf1a353c7650d4d 0x23c3e847e78bb6 0x1fae1c683aa8fd3 0x180430385e90895) (w 0xcec1aa830c8fdb 0x156c300433b867a 0x1c9e3b287268fdf 0x1aaa11dc23b00ad))))) (q (q (q (q (w 0x193434546ab8e9a 0x1fc616182708d17 0x1fce105811700ad 0x1bfa3f8c1990fe1) (w 0x15a3fac72b0e9a 0x45c17447f7857e 0x1d343b447f985e2 0x1fee2de828e8ed3)) (q (w 0x1d6c34447fd84ea 0x177c1e447ff8dfa 0x1d2436e48018632 0x1862401c6750dbb) (w 0x179c2ff48058b02 0xd7c1ae85fe900f 0x177416a82749013 0x1a1e3b286869017))) (q (q (w 0x15a406c4a9098d 0x8f40e5480f8422 0x204e15d82749023 0x205616482cb00ad) (w 0x17a440bc5eb0691 0x206e16682749033 0x203a40ec6310f35 0x44c1478291022e)) (q (w 0x1fde15e87f6901f 0xf1a320c6410de1 0x176c30d481f8b8a 0xb4402b482188e6) (w 0x177413a4823859e 0x209e3758340904b 0x9d2414c3190799 0xc1c263482b8bc6)))) (q (q (q (w 0x174415a8266860f 0x1bf63ad86fc905b 0x8f42d5482f8ece 0xe341df48318b0a) (w 0x58c02881649067 0x152c2ac881682c7 0x15a0b2c6070c06 0x15a40bc073041a)) (q (w 0x8fc02b48358706 0xc0c1db4837849a 0x20162f388049073 0x186241cc44b1071) (w 0x8f402b483b8b86 0x20f63dc8760847b 0xf0a41fc0b300ad 0x136a420c46d073a))) (q (q (w 0x15a421c57b095e 0x211e08c884580e6 0x214424c40d01e5 0x1c163b887049097) (w 0x594300835d1031 0x63427981be909b 0x13b40c681ba909f 0x17540c6826490a3)) (q (w 0xc6428084e090a7 0x9da42ac4a90bbe 0x1ecc33e4857816a 0x1a0639186808f67) (w 0x79e107817103cd 0x21660c582b104c9 0x18f61a0863d0ddd 0x20e2377c19704e5)))))) (q (q (q (q (q (w 0x20e640c85e90b8a 0x16b242dc50d0b59 0x8c068485d8492 0x217a430c3df10bf) (w 0x2d413a485f8266 0x219617b83ae90c7 0x1212433c2f70fd5 0xf6c432486988ae)) (q (w 0x12fc2da83aa90cb 0x127c29e84bc90d7 0x21be213886490db 0x21c617b84f50985) (w 0x1f9437c87710ea1 0x127c1c685d30756 0x1f9624f84ba8ea3 0x1bea439c7270d31))) (q (q (w 0x1bb41a046fb8f8e 0x1f1e2f3879c8ddb 0x1a6a43ac0bb04ed 0x85413a469b8eb6) (w 0x20c3dbc7b704ee 0x9ca43bc5bd000e 0x191434e4879833a 0x1a7608f80f48c8b)) (q (w 0xc4443dc49f0995 0x197632e804e90fb 0x19f2326c64d0d05 0x1da4395467d8eb6) (w 0x54e0a9804e8d07 0x1cae120823700ad 0x1da605385d704cd 0xea20cbc1970fad)))) (q (q (q (w 0xea2417c5fd105e 0xbdc3f2487f8b72 0x28c04f86588fcb 0x220e21283a89103) (w 0x221625284a70f51 0xbdc1d587f50975 0x12f2443c38d07a6 0x22262db85fd0d06)) (q (w 0x13b442888730979 0x1bc41a04851893e 0x1b406a80308de3 0x3563ac86528063) (w 0x72a329c09f0199 0x29c066402d805a 0x223628184dc9117 0x223e125802b0395))) (q (q (w 0x1722448c52b03c9 0x12ac2c848938bc6 0xd0c22844ab8952 0x1424263445188aa) (w 0x22561c683c088ab 0x18723d3c3450f4d 0x15a30ec61f0b7a 0x8ea30fc2d305aa)) (q (w 0xa9c429423b848e 0xb141618056912f 0xd741ab83349133 0x102420383c29137) (w 0x53c0ad8450913b 0x228628f8348913f 0x228e2d585ad06c6 0x20ba452c19904e5))))) (q (q (q (q (w 0xe341d448a7871a 0xf9c40f861a9153 0x114a40fc5db08e6 0x16042d5445381ee) (w 0x15742d448ab8a06 0x102c206828e915b 0x19863a48660915f 0xf161e285c10795)) (q (w 0xf2e029805105b1 0x13c32d875d0d19 0x119423187da8b83 0xd5c1b185a888cb) (w 0x22c62be86188e93 0x7e2459c0b50789 0x186a45ac36306ca 0x9d245bc40b080e))) (q (q (w 0x1a8a45cc5e3017a 0x1d1a320c3410c82 0xd042bb86eb0ebe 0x1a8e2fa828c8aef) (w 0x8e6122823900ad 0x1242327c7710c9d 0x11cc375c37f07ce 0x22f605d82749177)) (q (w 0x1b023f9c0730fe5 0x1b5436446c18ee2 0x22fe17b83288d93 0x1e1a31bc6370009) (w 0x1f6438c4787814e 0x198402743418682 0xe3405383be8cc3 0x177c18c84da8e33)))) (q (q (q (w 0x230624f84cc8fb3 0x40c42548c38ae2 0x224610988909097 0x223a416c2571059) (w 0xf5438c488f8a1a 0x1ef627687bc8e33 0x217a3efc2950fbd 0xa643d8485f87b6)) (q (w 0x1631f80048f63 0x4231fc6430021 0x192c00846438c8e 0x191e32f804e8023) (w 0x13a325c65b009d 0x19a4033404f8cc6 0x19e33380668cb7 0x20232fc66d0101))) (q (q (w 0x19bc04046638cd6 0x199e34981688103 0x8120b4c69102d1 0x1bcc1a942058d5e) (w 0xe5e37b839686a7 0x1012334c7130809 0x1d1428e44058e22 0x19b63a0851c8cd7)) (q (w 0x16ea28ec7430a39 0x1d542dd466f8ea6 0x16ee3ab85ba8d23 0x5a2331c7710cc5) (w 0x1dc420241698ee2 0x19b63b8866c880b 0x1cda349c74d0dcd 0x1d3433346af8e9a))))))) (q (q (q (q (q (q (w 0x8163a682048ccf 0x1c32373c7230dd1 0x1c8c32146e98e46 0x196e391865a8c87) (w 0x18fa361c7650d85 0x1d94337463f8eca 0x1b963ad86e48cdf 0x1a4232fc75b0cbd)) (q (w 0x1b5435646918eb6 0x1a8636a86a08d5b 0x202008c6d50021 0x1d7436b40818daa) (w 0x1b5e3ae87168dab 0x195a325c75d0c95 0x1d7c31b46578ebe 0x1bce3af88268c6f))) (q (q (w 0x19ca36dc7590db5 0x1d6439f46738eb2 0xe5e3ac83968def 0x13a36fc71d0dbd) (w 0x1b2c33b404f8e3a 0x1636580048cef 0x1f7a365c5d70e31 0x15341a4470d84ae)) (q (w 0x1c4e07780088e23 0x137e26f85bf09c5 0xa32271c4a10c9d 0xa3a2dfc2cd0be6) (w 0x1e2389c5f70e26 0xc7238bc0290706 0x1c661e283c70bbe 0x99238ec3850b59)))) (q (q (q (w 0xdbc32d47238ba2 0x144129436f8072 0xc5e3e1831684a7 0x196e35e86e90781) (w 0x20b239bc2f9075d 0x1ef239fc0cd0d6a 0x1d0e2b887418a7a 0x19623a2c1871101)) (q (w 0x8c39f474d839e 0x1d160c587448ea7 0xec17c801b0c7d 0x17ac2b083488c7f) (w 0x1d5630186070bd2 0x9fc416874504c9 0x1d5e15a85d104ae 0x1d6642987dd0375))) (q (q (w 0x3d6082809101e9 0x21c23adc4f9117d 0x244004475d8a7a 0xa123b2c1790ebf) (w 0xe441d4477183a2 0x89401c81f28f87 0xe4404f86628fbf 0x209e2b587bc8cc7)) (q (w 0x5a245fc017037d 0x1dfa253c1d1094e 0x70a462c7830eca 0x342463c02309f6) (w 0x1f6a09ec01d027a 0x1e0a22dc45b08c2 0x156c30344618eaa 0x232e2f586029193))))) (q (q (q (q (w 0x1f1c30148cd8692 0x13b424f84d0919f 0x1a32468c5d5031a 0x42c0a084690dae) (w 0x32c36583fb003a 0x1a0437483a9019a 0x9fc35b86bd0f5a 0x42e053838d07aa)) (q (w 0x85c346c16b034d 0x1c04d46d789b6 0x22e04585c891a7 0x23561ee84270751) (w 0x30246bc7050cf1 0x9dc09088d98106 0x147c2c648db84e6 0x237e3d6886491bb))) (q (q (w 0x1cbc25f48e18cf6 0x109c470885e91c7 0x61404e827890bf 0x124e249879291c3) (w 0x1e5a472c5cf0f21 0x5ec3af48e78962 0xc1428084c691d3 0x1156182845491d7)) (q (w 0x106e1c7841b0751 0x14c4476c4a10979 0x23be16288368a63 0xea20a0c5c10281) (w 0x10141fdc38f07f6 0x17061c780e3083e 0x10ce31e87150865 0xd361d4834d0755)))) (q (q (q (w 0x4ec06847158de6 0x86c17648f1803a 0x23d62af834891e7 0x23de00e812f01a1) (w 0x70a47cc379092d 0x154c2ff48fb844a 0x1774163827291fb 0x2406159826691ff)) (q (w 0x193a481c0170385 0xc4c268490584ba 0x242609d8646920f 0x1d16132874504cd) (w 0xbaa485c1870375 0x20a2477c2f111de 0xe742e448298bbe 0x243e25184bc921b))) (q (q (w 0xe9a488c2c71049 0x1acc11a4913871e 0x1eb4180886a846b 0x68c26e46b38e4e) (w 0x140c435c5e10962 0x1bb42518638922b 0x15f42f78616922f 0x246e2da84d09233)) (q (w 0x240612b80a31201 0x12ea42cc25710b1 0x424066491d8942 0x974251866e8213) (w 0xbc412088148cdf 0x1bf41d7491f85d6 0xf43ed49218ece 0xe842e4492383a6)))))) (q (q (q (q (q (w 0xacc1588646924b 0x220e1ee8882924f 0x3f2494c7290985 0x22a2495c0dd0252) (w 0x1a4c37f48a987aa 0x1fae1ea87ea8d27 0x24b605d839f1001 0x2182497c6e90d79)) (q (w 0xe9a498c2810262 0x13e4499c4bb0b6a 0x1bec066493585ee 0x85c0d349378756) (w 0x24ee2a184bc9273 0x213a49ec24305e1 0x90c176484f8046 0x25062e283c2927f))) (q (q (w 0x22c24a1c27f109d 0x22c62fa82cd0bba 0x22b6122837d1159 0x96612c825b0c6d) (w 0x2516113853d10a1 0x251e05280a10cb1 0xe4e1c983950f51 0x20fa476c53711d9)) (q (w 0x22641398275034a 0x252600b80d0907f 0xcfa4a5c6af0d75 0x45405f494d86fe) (w 0x10432b865c929f 0x43e07e80ff021e 0x79211ec24b0479 0x24bc365495182e2)))) (q (q (q (w 0x3a4147492f8ed2 0x2546107895081d3 0x13e443287f50985 0x1b64189486585ee) (w 0xe341c884d10c6e 0x1a443b349538b62 0x255e3e388fc92ab 0xb924acc54f11e9)) (q (w 0x170c263495b8da2 0x21362a98601109a 0x32a4aec1330195 0x32a4afc3bf11ae) (w 0x1bee09883a90df6 0x258639786a1118d 0x258e25d87f5074d 0x1af24b2c22310a1))) (q (q (w 0x1eb438349678c92 0xe341d483bb12d3 0x9a435a80cc92d7 0x25be2f4860092db) (w 0x2332123c24705e1 0x1fb42a585590896 0x1fb63d683a88897 0x1d12466c3110995)) (q (w 0x12aa3a2c5b90b62 0x12ae2d685a3041a 0x16b42d1820d0b21 0x13062da84c0841b) (w 0xeea4b8c399076d 0x195401f4973871a 0xc24263403f8c96 0x25de1ae830c92eb))))) (q (q (q (q (w 0xf0c0918083017d 0x20ec27243c98792 0x21f241dc5d90b02 0x230a43ec5cf0ae2) (w 0x15c443d48c389d2 0xeda43dc4e90b9a 0xcb24bcc2f30832 0x1abc37f46938d26)) (q (w 0x117c22c87da92f7 0x117e2dc83c088b3 0x220a4bec2590cb9 0x9fc3a2497f8716) (w 0x2fc090861a8e8b 0xf0c1e285c5073e 0x16dc268498188e6 0x1c2c35f86af04d2))) (q (q (w 0x1342385c5d50e1e 0x16e42da82691296 0xf64188870b0782 0x1962385c5d5014e) (w 0x34232cc18b030e 0x1d8c2fe4983824e 0x261e1b585aa930b 0x214c0c685b70999)) (q (w 0xe1423b80569313 0x18624c5c5a90c3a 0x16042ec8617024a 0x263e2398616931b) (w 0x20d6455898d1069 0x12a442a89390fb1 0x5160a280569157 0x24e62bd84af09b9)))) (q (q (q (w 0x26462bd84af0fb1 0x18120a2c1510289 0x2032302c44d0ab2 0x1764402499389fe) (w 0x8040ff84cc900b 0x162c164861883ff 0x20fe2f0883e8403 0x245a100c5d90401)) (q (w 0x16d425d49178942 0xa6414349958756 0x17c42ed890c932f 0x26662a58348921b) (w 0x10bc454499b8ab2 0x267e01980d8933b 0x13924d0c1a304ed 0x186a4d1c4af0af6))) (q (q (w 0x191a4d2c46f0be2 0x13920ebc6ed03ae 0x3024d3c4dd0662 0x11743c849a98236) (w 0x26ae2ee85e30f3a 0x9b24d6c0b704e9 0x15a4d7c257056a 0x22a24d6c899135a)) (q (w 0x173446149b18f5a 0x127c27484bc9187 0x26d615d82e89367 0x22108c21103c9) (w 0xd7c18649b78126 0x26ee20c86029373 0x13524dec5ed051d 0xd7c2d649bf8e62)))))))) (q (q (q (q (q (q (q (w 0x22604489a89383 0xf024d4c19d04ed 0xb4c139491b9236 0x10e420b49c38332) (w 0x1bf43948932938b 0x1cb2499c5fd0ece 0xe8c2e449c78dd2 0x163428f86009393)) (q (w 0xe34217882e9397 0x15b40e9851c939b 0x17cc16686188a3b 0x273e09283cc8adb) (w 0x274613b812104e5 0x1ea24e9c2f7097d 0xf324eac2f505f6 0x19b24ebc39f0176))) (q (q (w 0x1c0cb49d983a6 0x1a4e34983a6832f 0x15a4edc0830011 0x180245cc8991172) (w 0xcc41e349dd8a9e 0xaec1394331879a 0x278617b83aa93bf 0xd1c38982110521)) (q (w 0x792108c0ef000e 0x5b615e829102da 0x1c4e24f84eb0979 0x278e3c783990f21) (w 0x362385c4f30e15 0x63438549e58186 0x1a0e34185fc8e17 0x257605383d712b9)))) (q (q (q (w 0x6ea2a8c5510c01 0x25ec1d549e78d42 0xc441e982f709a2 0x12024bdc49f071a) (w 0x10bc37d49e9880e 0x27ae35f85ba8df7 0x5c4be49ed8ed2 0x23c613e80cd11e2)) (q (w 0x26424bec5531325 0x178c4eb49918a06 0x21d62f188749327 0x1152407c051101d) (w 0x12a447544558aaa 0x263e2ed898e91d7 0x26ba4e1c5dd1385 0x13ac3f249af8ba2))) (q (q (w 0x8462fb82108fcb 0x198a385c27f0e15 0x974253466384b6 0x22ae28088aa894f) (w 0x1c42274c4e910f9 0x4dc1b747118aba 0x21f62ea898886df 0x9524a9c5b512a5)) (q (w 0x15a2128c25100a6 0xa4a12ac563068a 0x14b22b1c5f50a4a 0x77e0ef854d0af6) (w 0x1e22296c4f90385 0x1a6c4ad45698be6 0x1ad635a826692b7 0x26262aa85490691))))) (q (q (q (q (w 0x19d63308675015d 0x26624ebc54b0c01 0x27be3008605087a 0x1a8a4f8c43d0c05) (w 0x3ac14746a38a4a 0x5e400440eb8bee 0x150c17b893293e7 0xaf40f1828c93eb)) (q (w 0x27de21283ae83c7 0x16924fcc31d0799 0x7e24fdc5ab06b2 0x11244674045808a) (w 0x1c8e15a872293fb 0x27fe30083630c05 0x1e6a500c53b0985 0x280e3ca87990a76))) (q (q (w 0x28162db85af04c9 0x2652503c1a304e5 0x98a4cac7ad0e4e 0x2802131c26b0b66) (w 0x1a7a135c4f70602 0x1b0c35b4a018c92 0x96c04f82689413 0x35e06b802e813f)) (q (w 0xf324c0c5db1301 0x95c3914a0b813a 0x218e2f188628e47 0xa3a06ac0d50049) (w 0x1964134416d82da 0xeee18883ba941b 0x1e52339c673015d 0x1e5c3c8878d10aa)))) (q (q (q (w 0x104620885c8941f 0x1542508c3df0f19 0x111421b83490bd2 0x13dc25e47558eaa) (w 0x12bc2fa81de9427 0x2856203834883bf 0x140c18c87c91136 0x1dc0e54a179322)) (q (w 0x1d543c1407180e2 0x1d562c084dc8397 0x186423d858500ad 0x168a50cc61f0c36) (w 0x172250dc55906ee 0x140c2d14a1d8be6 0x68c3eb4a1f8b02 0x16b440b85a28faf))) (q (q (w 0x288e2c0898e9443 0x180c4ff843b0691 0x9341c188a28877 0x12b625685c8944b) (w 0x1722513c55f100d 0x11145134a298732 0x28ae18c8980944f 0x1722516c3e70931)) (q (w 0xb3413c4a2f873e 0x1e442e987969463 0x28d62c383489467 0x185a51bc62f0f31) (w 0x1ac430f4a398bce 0x28f64d283489477 0x22515c3e71455 0xa402b48bd917a)))))) (q (q (q (q (q (w 0x29060d184e0947f 0x18e40ea81d90fb5 0x7561a7800f03ae 0xe1a0ecc7a10efd) (w 0x168c2d2880900ee 0x12a427f897d0fb2 0x17c423c8616870f 0x1c4638887829487)) (q (w 0x29160ab814900ad 0x16b2503ca070011 0xfc43c64a47849a 0x2ce059880a9493) (w 0x1e721c3c553070d 0x1c3eb480b91ca 0x12c62588a408faf 0x22472c5ed0c01))) (q (q (w 0xc244be4a41811e 0x26862f089a08613 0x25ca184c35d0611 0x1b7c34a4a4b88ba) (w 0x4ac09a86468d2b 0xa3410781a8826b 0x5c4146420f84f2 0x1dfa107c20f04f2)) (q (w 0x25c3c746df812a 0x293e0bb8a40949b 0x1b12528c49f0f29 0x13b449d4a538d22) (w 0x10541d14a55893e 0x2d44d08a40882b 0x29661c1833c94af 0x296252dc0870b91)))) (q (q (q (w 0x1a8c3d04a598a1a 0x1e6252ec6030c02 0xf443c74a5f8c4e 0x298e371832894c3) (w 0x1962532c301097d 0x196613282670152 0x1e3236bc6d709c1 0x9ec3c24a6789e6)) (q (w 0x29ae3c08a698f16 0x29b63c181791481 0x1c8a537c1810f05 0x6344604a71831a) (w 0x29ce1af85649183 0xe9a53ac17d0f05 0x130639486fd0982 0x1b1a185c30b12e1))) (q (q (w 0xbf41d746ab8d56 0x54e0a982328d8f 0x8ce4ff88af089d 0xc2647e830912f9) (w 0x180a47ec3910c9d 0x84c2c8497d8bda 0x1cb432483ae94ef 0x29ee28187d894f3)) (q (w 0x1e5a53ec2230a59 0x2443d24a7b94f6 0x2a063d2878094ff 0x5f43c04a838122) (w 0x235e46b80cc950b 0x84c3e04a87912a 0x22d645a83650e92 0x1e92544c50b0f29))))) (q (q (q (q (w 0x1e0a545c2750176 0x2ec1e34a85950a 0x14143cb4a8d873e 0x2a463af877e951f) (w 0x1e22549c2810ef9 0x18ac3c94a9584ae 0x2a5e536877c8c57 0x12f243cc5e110f1)) (q (w 0x1e8a54cc49f09da 0x1e8e4de828d010a 0xeea4bdc4eb12f5 0x12f21ddc38d07a6) (w 0x13cc3c04a9b893e 0x2a7e527877c953b 0x25ba52bca570f2d 0x111421b83491336))) (q (q (w 0x82c2d5496f82ca 0x2a8e4b787989543 0x18a4312879b0c56 0x18a60bf87808c4b) (w 0xa9c13a86ef13b5 0x29fc3bf462b8f02 0x2a962f18a8a94ff 0xec00c801111c5)) (q (w 0x16b42a5859091c7 0x20241864aa78b56 0x2aae01181c09553 0x2422556c69b0385) (w 0x28142684909825a 0x2abe33d80cc89a3 0x219a232c465077d 0x148425a486787a6)))) (q (q (q (w 0x2ac62ad88e4896b 0x231242bc5e310ad 0x33a559c2a10546 0x1b7c3be48e191c2) (w 0x2ade09880ca956b 0x1e5a55cc0bd00ad 0x16d41d64abb8bc2 0x12c62f084b0957b)) (q (w 0x28c240dc5dd1035 0x176c5214a318bba 0x2a362f18a8c9487 0x180a50ec5dd1439) (w 0xac52c4abf8bce 0xeee2e983ba94b3 0x292a4bdc5d312f5 0x13b44604a4b8b9e))) (q (q (w 0x28662ee8a189183 0x22f2503c5e1140d 0x177c50b48bd8bc6 0x29762f68a5c942f) (w 0x27b2471c2fb11c5 0x175c32c49ed8bae 0xd5c1ac86068cb3 0x1f5e2f087d686b3)) (q (w 0x2302525c3d11495 0x14cc28e48c18baa 0x285e1f28a168a3b 0x1f4254fca9f0f01) (w 0x21d43d24ac18422 0x1e0a561c781033a 0x23420a4ac593e6 0x10561f3831c811b))))))) (q (q (q (q (q (q (w 0x2ada563c34d0681 0x1dfa35ac27d0d6a 0x17844d44ac99506 0x43403e86748bc3) (w 0x142452884ca9353 0x150425d4a5189ce 0x2b360478a809597 0x27ae24f89eb10a5)) (q (w 0x132a567c55b0f05 0x9c2265c57109de 0x117c3b4419f833e 0x13be2ae85ac88bf) (w 0x29c3dc870508bd 0x192c37a837288bf 0x1e0c0bc89b686e7 0x1bd60498a8082f3))) (q (q (w 0x2643bf4ad18f1e 0x2b5604987a495a7 0x2643c74ad78f1e 0x23a43bf4ad98efe) (w 0x2b6e318879291d3 0x1bc62a385390de1 0x14b256ec17b136d 0xa5614a822312b6)) (q (w 0xa524adc5250521 0x97431b42958046 0x2bc0e78671050a 0x17407f4adf8cea) (w 0x2b86181834880bb 0x20043cb4ae3876e 0x285e50b87969003 0x1e02572c9930011)))) (q (q (q (w 0x86c11185ad0a1a 0x1ad4053879095cf 0x2a12574c3cf07ce 0x1e02118c2310456) (w 0x5ac46d4aeb8056 0x64c0c8888095db 0x16aa577c26504ce 0x10744894af18a1a)) (q (w 0x244c48b84be9227 0x256e2fa895a95e7 0x180257ac02b00f1 0x9743b84af78aa6) (w 0x29c2eb895e8ee3 0x2bee22b86ca95f3 0x7c257ec5f30f39 0x3943bf403f807e))) (q (q (w 0x1e42580c05715ff 0xd042344b039042 0x9f613e87848683 0x1722582c52b12a1) (w 0xa341d1889102ea 0x17cc07580e90c32 0x28c457c878482eb 0x2241c683d508ae)) (q (w 0x5c40f080570f7e 0x243cc88211606 0x40c08080c50f26 0xa3c072828d01d2) (w 0x22a2080c2a701d3 0x10bc58180fd0ffe 0xa3c06d877f0f26 0x18bc31882a70202))))) (q (q (q (q (w 0x1e7417182dd05be 0x4063128afd0c4a 0x111c021c04301e9 0x51c02b834901eb) (w 0x20aa081c5850afa 0x2bac03c40bb8176 0x2bd20b8c21b0446 0x11dc08142dd847a)) (q (w 0x1e6430d8619134a 0x9d406288d88207 0x1774410861b08ee 0xa9c31887850f26) (w 0x1e7408087890552 0x16f454547ff8c4a 0x171440f89f89057 0x1efa40fc4730b7a))) (q (q (w 0x1e5a4fcc147088e 0x16140a34a07940e 0x1e0a518c61d092e 0x88c2d48a8b8aba) (w 0xc3c41d4aeb8436 0xe3441983bd1466 0xf5437d8a90877b 0x9d43c8809d071a)) (q (w 0x20ee2de86ef1056 0x17f400786f1021d 0x1eb43b180ff075e 0x1bec33d838f0d0e) (w 0x43a57ac42f156e 0x1a84394890314aa 0x2be63b687670d16 0x38c202868501f9)))) (q (q (q (w 0x17f429a87db071e 0x1154273879515f2 0x12443c680731146 0x2bd41e783df0932) (w 0x1dfc38d842f08d6 0x1644fc86610cca 0x1e5c40f809d1572 0x11cc30e85850b02)) (q (w 0x170c15386250772 0x1e1415682ab052e 0xd241bc834b0552 0x10163c985f10bde) (w 0x27ec2d485550a21 0x126c0a38209034a 0x11ae223837907ea 0x13b452a89e70e5d))) (q (q (w 0x157411c804493cf 0x1e5c48a875e808b 0x1e54022878313ce 0x6140f3846b08aa) (w 0x1e043cc83a5018a 0x19bc4468a32808b 0x1e3431c84550f2a 0x33c00e80230c8e)) (q (w 0x1c3c383864d1292 0x27406083bd00f6 0x11dc306804504f2 0x3142238a3108ae) (w 0xde43c485bd0b86 0x1e642f885ef0692 0x1e441ea838d0f02 0x199407186f0808b)))))) (q (q (q (q (q (w 0x252447b80fd021e 0x20bc381864d0d16 0x1143bf842f1152 0x10143c8838d07aa) (w 0x1e641a5883b0f02 0xa9c1a487850f26 0xa5c3ff85ef0be2 0x1e2415482ad0556)) (q (w 0xb7c31786310202 0x28c2080c2e105c6 0x11cc087c379088e 0xa5e11c85a883cf) (w 0x1e7216fc4770c1a 0x1f6a080c6250202 0xc4a170c3490696 0xb8e26a84cd064e))) (q (q (w 0xc9e43389690775 0x1e443bf81e70691 0x79e2f785f10f32 0x13ba013c00b004d) (w 0xd22122c37d048a 0x27fc23c83bb8afa 0x1e6a202c61b0c32 0x109c07e41018202)) (q (w 0x13be410879288d7 0x1802253c189094d 0x19be23c86479336 0x1f1c2ed84050f31) (w 0x13dc0dd44058c4a 0x101431987928ebf 0x101631287c71042 0x2afc30c88b70775)))) (q (q (q (w 0xe3c1d446058c0a 0x40415384048fff 0x13bc3c844058f22 0x5cc00389c89077) (w 0x2236098895e82e7 0x2afa4e4c9ef157d 0x1e2452e896f0466 0xe943c287990552)) (q (w 0x8ce31287c7054e 0x28cc3bf84571119 0xee440286050c36 0x17743e383d5071a) (w 0x209404e87990c4a 0x1e22119c2a70466 0xa9c3c282a90f46 0x1802302c6250f8e))) (q (q (w 0x16523d1c9ff1142 0x26943d148258e96 0x177430c86330f26 0x181415386250f8e) (w 0x84c2c642338466 0x103c2e446058a56 0x10141198100911b 0x8ce55187928203)) (q (w 0x1dfc3c9829f0395 0x10160418a808397 0x1e4c30d847711b1 0x177431544ef89de) (w 0x406080828104fa 0x2032315c3dd1075 0x201a404c8090abe 0x26a241dc4450ac2))))) (q (q (q (q (w 0x2adc07e80ff00b6 0x2286098864d0d16 0x4044b7c6250f39 0x193445080d08203) (w 0x26a609880fc9143 0x1e6a4f7c67d156d 0x1e444108a3195b6 0x10e44fc83ba94bb)) (q (w 0x11cc4c781470f7e 0x18c431787930f32 0x1e6c3bf87911046 0x111c47c43bb859e) (w 0x185c2be834911f3 0xeee1dd8a5c9547 0x125a55cc3dd0f25 0xeec3c44abf86c6))) (q (q (w 0xe744e243bb8ad2 0x51c08e88f90692 0x263c2be821905ae 0x1dfc3c8879908e6) (w 0xa0c58182db0c5e 0x18bc0f3411d8776 0x16a22b4c11d03cf 0x271647c83790fe6)) (q (w 0x1e0c3ca82951505 0x49c3c6855d0aaa 0x111c47c86eb138a 0x1dfc3c883490f32) (w 0x15a430786110c5e 0x40408e85f10bde 0x1e6c31887930776 0x16344fc8056823b)))) (q (q (q (w 0x176429582130692 0x3ac072861b0c3a 0x3962f9828f051a 0x22a2075c50d0d61) (w 0x208c0a387bf0832 0x1b2c22b80e5059e 0x1d843b387050dfa 0x3401f42138f0a)) (q (w 0xeac06681930bf6 0x4ec3cb834d0752 0x5d407485d9025a 0x1eb413187650f06) (w 0x1c1c32686bf0d5a 0x73422b83bf0e1e 0x4041d2828d01ca 0x18bc1ea838d0772))) (q (q (w 0x175c31887930efe 0x2a0a006c5f3014e 0xfe08082e50446 0x1e143c0818b11e1) (w 0x1e543f2879681cb 0x142c282878d0a5e 0x8f435880eb0b52 0x1afc393826301ca)) (q (w 0xefc38787070c9a 0x40422b8615125e 0x29c2eb83d5071a 0x1e52072c3850f0a) (w 0x150c30985a30a12 0xfd42fe8aa30a5e 0x1efc24c84190872 0x1b4c01f40e9870a))))))))) (q (q (q (q (q (q (q (q (w 0x3941df812d0e1e 0xe9406280e908ae 0x175c1ea838d0772 0x51c4628785014e) (w 0x3416882cf1046 0x1e143bf85f30426 0x18bc3cc86310f26 0x146c5638468801b)) (q (w 0xa1c14284010222 0x27b435b86c30f5a 0x95c4978769007f 0x18c43c2800d0f12) (w 0xf541c681010c4a 0x2a8a006c79b023a 0x27e421c83490bde 0x29ba072c1470f7e))) (q (q (w 0x12bc4a840e98a7e 0x23413c820f143a 0xb343b2828f0112 0x6b42ee85f30b7e) (w 0x79c41040899506 0xb4c072861e81d7 0x17743c8847301d6 0x1e6431887930efe)) (q (w 0x6944d340eb8c5e 0xef448189468223 0x6140c487050d42 0x29544f387250e5e) (w 0x47627683d50772 0x4b61bc855d05bd 0x7ec088811d0f2d 0x3141dc83f50bba)))) (q (q (q (w 0x10c02b4111874a 0x11543ca81110087 0x49c09d849b07ea 0x3141d283b90112) (w 0x115c22385dd134a 0xde4575810f08ee 0x69451941119506 0x1140528833077a)) (q (w 0x115c1ea83b903f6 0x26942f78349021e 0x10a022c7990bba 0x1b343828045028e) (w 0x4b43c1811105ca 0xde4306847715d6 0x17bc1a48447021e 0x4044d281030b86))) (q (q (w 0x1e6454181ad0bba 0x3141d283b90112 0x1162a687828087 0x2441d141038692) (w 0x12cc548410f8b92 0x3d41a4877f021e 0x51c072861108de 0x10c16a82d30c3e)) (q (w 0x1e6407583b90112 0x1dfc318862f0f26 0x342ee83a5018a 0x14242d1400d8f36) (w 0xfc49740438aaa 0xe34053825704ce 0x252c468403f87aa 0x175c01f408990a6))))) (q (q (q (q (w 0x396278886c807f 0x6600f801915dd 0x3ae1bf84731459 0x199a015c02b0671) (w 0x3d644284cd0a32 0x189400689fd0efd 0x4463198798821f 0x1f1c08ec9c90f26)) (q (w 0xb5a006c00d0c4a 0x175c22f412d822e 0x1dfc087800c8277 0x43e21186c6801b) (w 0x2b220a3c3670691 0x1ad2006c00d0502 0xe2c2dc83cd013a 0x2a2438e41758202))) (q (q (w 0x1f9a0c4c52f0a86 0x1ad418e809d15d2 0x4041c585b902ea 0x1e5c2ea84730bb6) (w 0x10bc0c4882e82eb 0xb8c12c86d88313 0x2c0c98aef140a 0x34407f818902a6)) (q (w 0x1b4c326868b05ca 0x1be438187b90e62 0x5d437d83a90146 0x1e5c11e80590baa) (w 0x288c16888230ad6 0x4041dc8821131e 0x6b421787990262 0x29c37d41538be6)))) (q (q (q (w 0x54c3c8838d0313 0x79e26289b882a7 0x228c2d6833f121a 0x143441187f300da) (w 0x2c0c1bf80eb1176 0xf7c1ea878d0f22 0xe942f98153079e 0x54e3cc8785001a)) (q (w 0x19343c6801901a1 0x1be438180eb0f72 0xb5c2ea83a9022e 0x288c2c2879702ea) (w 0x40416d8b03131e 0x95c21787990262 0x663c887850f12 0x18742d187f3157d))) (q (q (w 0xde42c0850513f6 0x1f9c574831c83f7 0x175437d809d079a 0xd240fd879702ea) (w 0x40400c85c50be2 0x24643c2878904ae 0x1e442ed879908e6 0x228c08a8816841f)) (q (w 0x29744d2881f0c3a 0x22ec2868831025a 0x1e3418c837f01d6 0x83c1e783df1302) (w 0xfc3c885db08e6 0xb6c06281530f12 0x120c00681010c4a 0x3ae3cd87990f0a)))))) (q (q (q (q (q (w 0x21f417281b701a1 0x1ee439886d30c9a 0x5d41d486f90e06 0x4b63cb81310202) (w 0xb942db89bf0d99 0x6342ea82230f76 0x27cc0b78a5a82a7 0xc3c0a987830302)) (q (w 0x1e5c09683cf1302 0x17cc4c78a230ad6 0x10bc3c281310202 0x3ac3c0800d0f36) (w 0x1e642398919018a 0x259c1d4412d8bb6 0x4043cb817510a6 0xb943d9893082a7))) (q (q (w 0x16045158aeb0f1a 0x17c41a4837902a6 0x4c408080c50032 0x11cc48c83b9085e) (w 0x1e2412b85db0f32 0x1c0417240198f0a 0x1e5436685570a12 0x214c04487830f72)) (q (w 0xc641bf87970e1a 0xf7c4c0878d061e 0x1e2412b8019079e 0x4c408080c5025a) (w 0x1e6c3cc8785001a 0x62200cc0eb0f02 0x643c8838d07aa 0x8cc3c2800d0f36)))) (q (q (q (w 0x10541e340198906 0x4b621b860281d7 0x1e8a0a9c62f0f35 0x28e431287c7025a) (w 0x640a985db08e6 0x1eb44dd88a8825b 0xf540538ab70cf6 0x18943e387850f22)) (q (w 0x640a9812d02eb 0x87c1724019801a 0xebc38186d31142 0xda43e082f30f06) (w 0x24ca096c1310202 0x15543ca82f709d6 0x1a409681898a5e 0x22ec3df878d0fe6))) (q (q (w 0x24641dc842f04c2 0x1e5c16985dd08e6 0xb3450c83851446 0x1e92096c79b1042) (w 0x88c18e87811326 0x86c3e0878315ce 0xe3c33981d6836f 0x2adc3d683a90f86)) (q (w 0x1a1c33e82851256 0x1b3436786d10d82 0xc720ebc42f0202 0xb92107c3cd0662) (w 0xd8c1b281d7036e 0x9840988101025a 0x11cc48c83b9001a 0x1641698a230bba))))) (q (q (q (q (w 0xb343c48a19070a 0xd2c3cd80191042 0x87c005863a825b 0x228417280d101fe) (w 0x1c0c369864d0d16 0x4b42dc825d0752 0x98409881010696 0xee4006879b085e)) (q (w 0xb343c48a1900b2 0x1a22096c0191042 0x83c07f809d13de 0x86c0db85ad006e) (w 0x17f2109c42f0262 0x1a1c3b180ff06a2 0x10bc09886cf03ae 0xa56109879a83af))) (q (q (w 0x1b0445081fd0509 0x14bc2fe87610eda 0x4040eb82e5052a 0xee421782610262) (w 0xa563cd878900b2 0x1bec04e80eb0799 0xd241ce82950b72 0x24643cd800d025a)) (q (w 0xb4c51185dd08e6 0x28641c28821059a 0x14d417040eb8032 0x26a42fe822101c6) (w 0x1a2c3b182e51256 0x294439d87330da6 0x142418787810f2a 0xd7445183370a1a)))) (q (q (q (w 0x10bc09881010686 0x16b4284816e825b 0x165c0f3894c852b 0x79e1a4890d052a) (w 0x1e343f9806d025a 0xf3c1ef84990922 0x1641c2878901d6 0x2864166856b0f2e)) (q (w 0xe94410898f1446 0x11cc48c879b001a 0xb8214ac0190bba 0x24ac2fe81fd0a2e) (w 0x1a1c3b182e5050a 0x19ec02c81d70d82 0x15c2dc838f0cf2 0x2f42c286fb156e))) (q (q (w 0x40440f861d013a 0xee421782610262 0x17c42ee84731232 0x1e3216fc5f30f12) (w 0x84c3a481891176 0x17cc2e2842f0436 0x24642f8834906f2 0xb4c3cb85dd08e6)) (q (w 0x3400c82df0c1e 0x75c3d6887e8313 0x6240ebc2e50d9e 0x40416f861f00b2) (w 0x1e6c21782610262 0x17cc3c483b9001a 0x1640eb41898032 0x18743c0861f15d6))))))) (q (q (q (q (q (q (w 0x4040c4858103f6 0x1e6c21782610262 0x17cc3c483b9001a 0x24642f8834906f2) (w 0x62600c85dd08e6 0x1cc3a4856b0259 0x57c3cb833300b2 0xd8c05e83191442)) (q (w 0x12443f383c30f1a 0x6241e783df0932 0x17c43c4834906f2 0x31414a85c50be6) (w 0x1e6c00680f705b6 0x642ee84731232 0x38c10182e0825b 0x133c49585fd0a2e))) (q (q (w 0x1a1c3b18285050e 0x1b3436786c10e62 0x139c18781b705ca 0xd8c1ae88a3066e) (w 0x10bc09881010686 0x6de3c487970f36 0x1fcc036806903ce 0xf7c24c84910f1a)) (q (w 0x15ac02c8385079e 0x286407582d3059a 0xe94410898f1446 0x17742398919001a) (w 0x6409685af0b66 0x1d242b581b681d7 0xccc02c805300e6 0x2f418c8a2102be)))) (q (q (q (w 0xf0c3c6836506c6 0xde424c84910fce 0x6241a483cf07be 0x3ac2e285f30be2) (w 0x246409685b30b5e 0x3dc16d80c508e6 0x1ce00c85dd001a 0x1bec04e881b0031)) (q (w 0x1e6c3c8838d07aa 0x3ae3cc8073001a 0x7b4327825d0c75 0x1e24071882f110a) (w 0x28437c834b01d6 0x1844d4838d0df6 0x2c08086d305ca 0x3fc1ea864d01a2))) (q (q (w 0x1e4445487030d16 0x34098879b085e 0x1e5c3cc80731466 0x22c41668a3c81d7) (w 0x2214482412d8bba 0x20bc0f683510c76 0x3ac096878901c6 0x1be400c8a330f2e)) (q (w 0x26a41c686fb0142 0x40436982e500c2 0xf5432680d10016 0x22a4381868b01fe) (w 0x10bc3cc80730f22 0x3ae00681310f36 0xe142d4852f105d 0x3ac2c086190c3e))))) (q (q (q (q (w 0xf541c680190bba 0x1c0c36982e50436 0x1e6403987911152 0x34098879b085e) (w 0x7f432540eb8202 0x10412e8655050a 0x1e240f683510c76 0x2c07585f3105e)) (q (w 0xb9406880ff00c2 0x1b04369864d0d16 0x1bec37c8703014a 0x1e441c683d51152) (w 0x4043cd842f00e6 0x8cc3cc800d0262 0x135c48640618906 0xe7420b80f11326))) (q (q (w 0x185c16989ca80e7 0x164c2ee84731042 0x6403081530f8e 0x233c0a940eb8c4a) (w 0x1b3a078c62500c2 0x8c4096c2e51362 0x3ac3c880f10832 0x3403081310202)) (q (w 0x73c0c7820481d7 0x13d417b89948313 0xf9c172878d0d9e 0x1e543c184910456) (w 0x11cc513883b06f6 0xd220c7c8070a5e 0xb3416a818f00e6 0x185c2c388210c3e)))) (q (q (q (w 0x161c3d585dd08e6 0x1ce2ee84730c2e 0x8c417287ed0d9d 0x1e441c680f10832) (w 0x4c407b810100e6 0x6403081530f8e 0x1ce0758625001a 0x124430b84451469)) (q (w 0xc641c084731082 0x18ac3c687910c3e 0x1cc1e783df07aa 0x54c3e385dd01d6) (w 0x66312801900c2 0x18943e3866f02e9 0x18600680191462 0x28c431287c713fd))) (q (q (w 0x1f1c30040738032 0x3ae00c8a310c4a 0xc74078c04b02e1 0x1e0c10880bf079a) (w 0xb44075855b0b32 0x3dc06281631046 0x1f1c30b861b05b6 0x1cc1a4839d0c4a)) (q (w 0x5d42ed80611232 0x54e00680191462 0xc043d884c10d11 0x17541328aef0322) (w 0x64426a417184ae 0x1aec34386af0f62 0x8a424f81710d6e 0x154c3c18795043e)))))) (q (q (q (q (q (w 0xcbc2d6852f0ab6 0x83c1e3830f063a 0x1e2416b8121079a 0x40416d821b02a6) (w 0x1e4c2138ab90262 0x15ac30d87850baa 0x18943e386170b0a 0x24640398349073a)) (q (w 0x5d42ed879700c2 0x18600680191462 0x16c57785b911a9 0x19f407f80d10016) (w 0x1b443dc86870f5a 0x18417286cd0d9e 0x4c408087970baa 0x643c984271572))) (q (q (w 0x1e02005c785001a 0x287c11e878d10be 0x266c22783570e92 0x26341c38a430f2a) (w 0xe94301800b0b02 0x18943e3879301ee 0x3400c8a3102ea 0x2e00c87930222)) (q (w 0x28c43e3866f0f31 0x1e3202dc6250032 0x2284381886f01e2 0x16643c18795043e) (w 0x3ac2ad85590aa6 0x2ae4098805b0c2e 0x109c16d80c502c6 0xee42ee82610f26)))) (q (q (q (w 0x1f1c00587991432 0x3407b80191462 0xb344de405b8c4a 0x195c0208adf0f12) (w 0xd3c00780af0ce2 0x2adc06d810d00fa 0x19f423580ff075e 0x1b4436086870f5a)) (q (w 0x16c17286cd0d9e 0x4041dc8a1900b2 0x1e4c2138ab90262 0x3400c8a310f8e) (w 0x1e6400582610c4a 0x1f940528026801f 0x1ebc55b80d101fe 0x1c0c37f864d0d16))) (q (q (w 0x22a4111821f0452 0x14bc2ad87950f06 0x4c4312880712ae 0x28c43c984271572) (w 0x1e32013c00d0032 0x1bfc52c87af0fca 0x88c454861f0f02 0x266c3c18795116e)) (q (w 0x3ac297855b0aa6 0x28c43c98427004e 0x1e6400585dd001a 0xe9406283f30f2e) (w 0x3c18f87910032 0x4040078791025a 0x643c984270262 0x261c242400f801a))))) (q (q (q (q (w 0x1bf43c0871f0a0a 0xc243ca886f10be 0x109c1d288350f1a 0x22a456f40278b02) (w 0x24ac55b894900fa 0x1a1c3d6867d08d6 0x1b3436786d10d82 0x8e417287810f06)) (q (w 0x115c013821b047a 0x187c30b878900b2 0x16044c682d3059a 0x4043cc800f100a) (w 0x1e4c2138ab90262 0x3400c8a310f8e 0x2c2ee82610c4a 0x2e00c87930c66))) (q (q (w 0x16b2007c82b1605 0x15f41a483790392 0x17744d282731316 0x177413981c51386) (w 0x1bfc3d784be8033 0x1e5424f82f7075e 0x139c286850b0f1a 0xb5430f823d0e3a)) (q (w 0x10bc3c0827d0032 0x3400582810f36 0x229c00787908033 0x24ac0ea83ae801f) (w 0x1a2c37e828501fe 0x16e41c783910d82 0x20bc3b0876d0ece 0x187c3c480590bfa)))) (q (q (q (w 0x64297800f059a 0x4c4080879b085e 0xa043c0827d001a 0x120c3cb82330016) (w 0x141451d400f8b26 0x1e04007858110f2 0x3e005827d0502 0x662ee84ef04e9)) (q (w 0x11cc2e485271471 0x22a41d487910716 0x10dc22283490832 0x1ea42b98188804f) (w 0x38c01d803d0fb6 0x26a407f892b01be 0x40438186ff0d16 0xd2428a80270262))) (q (q (w 0x17fc20c8445086e 0x1e6411887970bba 0xb343c4817d0f06 0x1f1c00c861f00b2) (w 0x3c51b879b0c4a 0xa043c08483001a 0x36005827d018a 0x12d42e480870745)) (q (w 0x11cc237819712b2 0x1f1c00688dd0c2e 0xe940628a370f36 0x9f44e185dd0c4a) (w 0x2c00782810f02 0x67456188da801b 0xa043c080c5001a 0x36005827d0bba)))))))) (q (q (q (q (q (q (q (w 0x2a34540400f9462 0x9e1c1885a8033 0x1bbc30d84b51119 0x5bc48640418bba) (w 0x1e34275888680b7 0xfcc3c8831f14b2 0x127c020861f00b6 0x154c2a5899b0f2a)) (q (w 0xe9406286010a5e 0x1f1c08887810f2e 0x9f41408625001e 0x3e005800d0f26) (w 0x141411e80710b55 0x274430f81110b02 0x1e4c007819d10f2 0x1e0413e85dd001a))) (q (q (w 0x62006c00b0502 0xf5455c879108e6 0xa0413e800d079e 0x1eb44ce400b8016) (w 0x2c3ce400d8cf6 0x1e6c559800b8c4a 0x662b588c0801f 0x472020c67b019d)) (q (w 0x189400787c713fa 0x1fbc08881ca80b7 0x16c3bf829f0f06 0x189400787c70016) (w 0x2b5c005c6250f3a 0x10ea02dc781001f 0x15542d640618aa2 0x1ce08a80c080e3)))) (q (q (q (w 0x1d7a057c4f91275 0x1fd443340c1844e 0xd0c1a3856681d7 0x73c10e81ee81e3) (w 0x1a2c35687df0f62 0xa642a185fd0eda 0x1592080c1330852 0x1d52086c343068e)) (q (w 0x1fdc351411d8bb2 0x54e2ef8a28825b 0x16aa0b1c5f50b91 0x25542fe41718706) (w 0x1c1c3d6888282eb 0x5f622e838d0d96 0x25720c4c085051d 0x1afc134400d801a))) (q (q (w 0x13cc555418f8b76 0x19ec3d688d4832f 0x28320dbc38d12ba 0x21320e5c2571202) (w 0x16042b641d58a12 0x127c0c6818e83af 0x171c2598ae2831f 0x7b64c286b683cf)) (q (w 0x7ee0698083129d 0x2bc0fec5430d05 0x8160ab82f08407 0xa1406e80df0e99) (w 0x55c3fb420f850e 0x2952109c2f105d2 0xd8418641fd83fa 0x8a6209869c843f))))) (q (q (q (q (w 0x8ae29d84f50975 0x1eda118c3db13e9 0x8ea11cc0070162 0xa5617882eb058a) (w 0x7d60fa820703c9 0x128c0c381d102d1 0xb7e11f82e8840f 0xb86028806f13c9)) (q (w 0x5b2171c12f01fd 0x5b615f884b12b6 0x1d72197c6b70ed1 0x4a406540eb81d6) (w 0x37c33140a38146 0xcc611389028253 0xbc4199c24d0fed 0x1fdc16f434f85d6))) (q (q (w 0x5161a78151028a 0xbc417582410fed 0xd4602f832a85bf 0x8a21abc2190b21) (w 0x1a540ca4361810a 0xd6c1c44195862a 0xd9620e87fe86b7 0x17921c3c5490b45)) (q (w 0x13fc3cb43898992 0xc76264831c8777 0x16421dec4c90a1d 0x132418f43bf8992) (w 0xf6e2548796863f 0x5ba200c4af0f2d 0x13643cb416f8992 0x108e2c08796882b)))) (q (q (q (w 0x1e5a21dc4db0f2d 0x13743cb445f89c2 0x11ae26f879688d3 0x6aa242c4e50f2d) (w 0x13242c641ab8992 0x6a626481a88953 0x1e5a257c5030f2d 0x132428844b38a02)) (q (w 0x13162838796896b 0x1e5a267c5df0f2d 0x6743cb44d58bb2 0x13662c48796833b) (w 0x1e5a26bc4d70f2d 0x161c3cb44db8af6 0x137e2c5879689bb 0x1e5a270c5830f2d))) (q (q (w 0x68c3cb43198632 0x66e0cd87968347 0x1e5a0d2c1a50f2d 0x21543cb41a18342) (w 0x13be264887689cb 0x1e5a27fc86b0f2d 0x23ac3cb4501922a 0x141649687968a07)) (q (w 0x1e5a283c83f0f2d 0x24e43cb450b931a 0x14464c887968a1f 0x1e5a28bc8ab0f2d) (w 0x20d43cb45198fb2 0x836264820c8a37 0x1e5a100c2010f2d 0x20a43cb45279346)))))) (q (q (q (q (q (w 0x77e0ef87968a57 0x1e5a258c4b10f2d 0x21e43cb454d901a 0x156e2648a328aa7) (w 0x1e5a2b4c7d70f2d 0x1b5c3cb456d9342 0xc2618487968ae7 0x2a9a2bdc5e10f2d)) (q (w 0x210c3cb45818992 0x161e40487968b07 0x1e5a08ec11d0f2d 0x75c3cb415382a6) (w 0x1626264860483af 0x29da11cc4c90471 0x13241ab458b8992 0x132622b860a86af))) (q (q (w 0xae28683830055 0x83a1e1c3e50785 0x8240d3420f8532 0x9560f482548b1b) (w 0xb7c10981490e55 0x82408a88448b23 0x1cc448d459785d6 0xdc418b45b38e0a)) (q (w 0xba41618a448b77 0x1fdc14745bf91de 0x177e08a82ec8bb3 0x117a2f0c0bf0242) (w 0x4bc44045e58636 0x83a2fdc0d1019a 0xf94400420f8ee2 0x183621186168c0b)))) (q (q (q (w 0x15b2307c3bb1099 0x1ed40c1809b01a6 0x52441b40d38c1e 0x21c22b6c5bf0293) (w 0x19e406745bf92c2 0x184621789f48c1f 0x130a30fc27f14e1 0xbdc27c862b8d06)) (q (w 0x135421186188c77 0xeec1ed811c8c97 0x223c44c85528cab 0x1c9c52a419d833a) (w 0x82434645538d32 0x146e41b851a8caf 0x17f2331c2570c9d 0x199e3b182a5085e))) (q (q (w 0xb0e43a82c30351 0x19be26783190791 0x45608a81130ff9 0xbdc1d685b50455) (w 0xb6124802c8457 0xeb6267831908bd 0x1e4a2afc55f0a05 0x5543c943ed87da)) (q (w 0x1106220879282ab 0x1e4a1f7c3ef0f25 0x11243c94487890e 0x110e22187928893) (w 0x1e4a1bac3750f25 0x111c3c94445888a 0x10fe21f8792888f 0x1e4a1bcc3790f25))))) (q (q (q (q (w 0x11bc3c9447388e6 0x11c6238879288df 0x1e4a23bc4770f25 0x12243c9447588ea) (w 0x122e24587928913 0x1e4a1bfc37f0f25 0x12343c943818702 0xe161c28792891b)) (q (w 0x1e4a1bdc37b0f25 0xf9c3c9448f891e 0xfa61f4879287cf 0x1e4a1f1c3e30f25) (w 0x10d43c9415b82b6 0x10de21b8792886b 0x1e4a21cc4390f25 0x5343c9446d88da))) (q (q (w 0x52e0a58792829b 0x1e4a0aec15d0f25 0x126c3c9415982b2 0x124624887928937) (w 0x1e4a24ac4950f25 0x12643c94497892e 0x114624184508933 0x11fa23ec48308f9)) (q (w 0x120c227447f8906 0x5862418160889f 0xfda1f9c48307e5 0x17343ce43f78906) (w 0x19c61f688388907 0x452021c3770085 0x14340164115822e 0x132e2e684ca805b)))) (q (q (q (w 0x259216ec05105b9 0x17544f5427b84f6 0x63e2ea818e8ce7 0x72a33ec5d515dd) (w 0xa6410741cb84fe 0xe00180f48d07 0x3d61f8815b0935 0x15c41b84e10b55)) (q (w 0x126c08c815d0d13 0x110430146958922 0x16b2338c6710d3b 0x111430346b186fe) (w 0x125403a84908d6b 0x12cc1ed83068d8f 0xde421f8490860f 0x144457083348daf))) (q (q (w 0xdfc1f6846d0632 0x1bbe21f849a8dd7 0x15c51f83810679 0xcd21f5c3eb08ea) (w 0x126237dc31907ce 0x1042380c38102ba 0x11c4249440f881e 0x124e2b688ee8823)) (q (w 0x15b62f585e911e9 0x1dea129c05504a5 0x1c3639182690f0e 0x1f1c38ec6250f15) (w 0x9d40588a068e3f 0x1d3634c88c68163 0x131c1a4835d0c0d 0x15b42f585e90b86))))))) (q (q (q (q (q (q (w 0x1d5656e878e8adb 0xad40c6827f0eb1 0x13bc3c2475984ae 0x1df43cc82270eb2) (w 0x1e3404784b30a12 0x1e243e887810f06 0x6040bf87c70bda 0x19aa3acc56d09ce)) (q (w 0x1ea40e9856f0a66 0x1dc434185b70b82 0x1a8436087ad0c7e 0x89c0de86970d32) (w 0x22640c2879900b2 0x9dc1dd8299054e 0x20c2778a9104ea 0xf7c03d84e70b7a))) (q (q (w 0x1e04047877d0046 0x23dc31f868289df 0x1b0434c83df1522 0x95c34f86810d2e) (w 0x9fc2f68789056a 0x1e62299c08f0efa 0x213c0e183bb044e 0x13bc3c2827f0a66)) (q (w 0x23c1a5877d0046 0x1f4440c87810f06 0x5fc3e385ed0f12 0x15b4273818102f6) (w 0x2262277c7590eaa 0xde424d453382ba 0x15be0b581a88adb 0x1c7a2e0c6250f8d)))) (q (q (q (w 0xf4c1d4463f89de 0x17c0a043a9871a 0x50621a834880bf 0xbb2306c4d50c19) (w 0xe1a38fc15d049a 0x1b7438d438789b6 0x1d6655d85c88dbb 0x1baa3afc0df01f9)) (q (w 0x133c18c83c3095e 0x10d43cf43c38732 0x53434446eb8736 0x226c186468982ba) (w 0xc6434486fb0936 0x1d961bf84af07ce 0x11fa3bdc37f0d11 0x52c208447f8826))) (q (q (w 0x6841a48a3f113a 0x139428b833d060a 0x144426783190df6 0x68625783f106fe) (w 0x364014889910c5 0xfaa182c0b502b6 0x139418c83c5034a 0x2d60d083f1016a)) (q (w 0x1ac20d0c23d0b55 0x10e424b43c58a1a 0x1f7413243eb82aa 0x63412b827f109e) (w 0x145e31f8af68823 0x1ac60a6815d00ad 0x1bee3dc87310f89 0xb7c17481150e55))))) (q (q (q (q (w 0xf9c24842df8576 0x133c18c889c8f0f 0x1e5e18c85128f27 0x574395881505d1) (w 0x642d4479f829a 0x53411d40198d5e 0x1ea23d5c2e905d6 0xa523d9c0df01c6)) (q (w 0x7d23dbc89902ba 0x44c2fa828b02ee 0xba4175823b101e 0x53423a84988227) (w 0x10dc222834883eb 0x806100851a8f77 0x9c228dc46f0c19 0xa32306c2c5016e))) (q (q (w 0x45441b47bf8fee 0x125a08ac8ef136a 0xd542d147c18832 0x66c40847c5898e) (w 0x226445288b88faf 0xf6c23447d98bc6 0xa4415f88488fcf 0x2af453242bf851a)) (q (w 0x3b402b47ed8602 0x61c2fd40ed8bb2 0x15e62bc85948bf7 0x9fc52a8873109d) (w 0x32c02f80cc8fdf 0x53411d82e880bf 0xbba14ac2950f6e 0x73c3ed47b782b6)))) (q (q (q (w 0xdfc2d147f583a6 0x1ffe34484968ffb 0xdfc24d480186fe 0xfd2403c3ed100b) (w 0x202624b849506fe 0x126a3f3c4cf0fcd 0xe0424c480d8702 0xe0402b480f82b2)) (q (w 0x5640a580569023 0x2056313879c8297 0x18843cd481b8f32 0x11f2410c79d103f) (w 0x1f8c3c64823880e 0x127c27589d28fc7 0xc4444a89c71053 0x20c6447881a9057))) (q (q (w 0x20ce44c82c704de 0xa1a0acc15901b1 0x3743ed48358b6e 0xfec1a0483981c6) (w 0x15bc55d4341869a 0x25ba1fdc27104ea 0x28fc0ac40b38166 0x566137821500ae)) (q (w 0x209241dc31b0909 0x10142bd482586d6 0x3c3c544058f02 0x1df402d878a801f) (w 0x2dc3d2457b959a 0x71413840b78476 0x1e0411d82c5016e 0x46e08d8416816f)))))) (q (q (q (q (q (w 0x1df43c080b7001d 0x115c24c400f959a 0x1e344198294816f 0x9cc13b809d1056) (w 0x1e5420288ff0906 0x21d43c883d502fe 0x1df43c0857b1502 0x150c4e64271959a)) (q (w 0x20c43c6427787aa 0x15c14a89ab064e 0x23fc13880830fe2 0x18340bf8795080a) (w 0x15ec54088750f22 0x9c63c08ad70f02 0xb72193c3e30fa9 0x1ac417742dd8706))) (q (q (w 0x120e03a8580882f 0x15ec4888acd11b1 0x15ec3c082c7154a 0x177c02b458180a2) (w 0x3c13881991222 0x16042bd8781058e 0x1604311879c8b03 0x206c24182f08bbf)) (q (w 0x1f642ef879b0392 0x6642bd800f080a 0x3e2c0878104e2 0xfcc19d897b0f19) (w 0x71c0e48ad50f1e 0x1e440c2817f0f2a 0x1014566800f063e 0x15ec14a878104e2)))) (q (q (q (w 0x1b24142400f8f02 0x6662ba81d30cd6 0x1a443b083fd0bf9 0x5d20e3c6c50d82) (w 0x71c14383ff0806 0x71e12b820e82eb 0xe5a0e4c03b0072 0x17f203fc07f014e)) (q (w 0x1d9c14481f101f6 0x1cbc39486c10d5a 0x83e14d84bd0e4a 0x58a138c1251045) (w 0xfc40ac41638802 0x239c25783ac82b3 0x17cc32542958346 0xe5e1f189708677))) (q (q (w 0xff60aa8443100d 0xba21ffc14d106d 0x27a424d44038b2e 0xb1444c8077101e) (w 0xc1417582f1058e 0xba2182c15b07e2 0xcfa1ffc2eb07fe 0x18fc3014405843e)) (q (w 0x15ee41b82ec8907 0x2bca12dc25b11f9 0x16062da83911596 0x17142f48a73076d) (w 0x11fa2cbc69d0c0e 0xabc133447f823e 0x177e1f686ea855f 0x11042f9c77b100d))))) (q (q (q (q (w 0x126c23b88108c1b 0x11f2325c6b1092a 0xeda209c413023e 0x27fc2b2466b887e) (w 0x1bae2e184010c02 0x1e1220dc41b0f51 0x17a44ee477b801e 0x2aec280883a8fab)) (q (w 0x1eca280c8e70346 0x1f6614c89970ee2 0xbaa3e4c3e30f91 0x88c4f347f182b6) (w 0x1d6c2dd832c901f 0x16ee01184f507be 0x1e0a2a9c55314f9 0x1eb443348118486))) (q (q (w 0xe9e2c083a69057 0x1eb439386b30b01 0xbdc349832d0dc6 0x160601184f907be) (w 0x1eb439386b3074d 0xe9e27c83df05ee 0xad453887cd0c15 0xc2631f83088d27)) (q (w 0x1f3612b82b50509 0xd42418c14b0931 0x129428e406580ca 0x1296473800886a3) (w 0x290228ec3d5150d 0x1e6408e883391ce 0x614273879509ee 0x8043c5483b831a)))) (q (q (q (w 0x4fc09d860e8403 0xd2209fc0a707ae 0xfb4570860f8cd6 0x2c3c7813f08de) (w 0x185c28582a70402 0x1e4441d877d0c32 0x171c235830f0632 0x474211850f0b86)) (q (w 0x13dc27c87990f1a 0x6c427381850f2a 0x4fe0c684d50366 0x29c0d981b111ad) (w 0x1e6427d8a0f07ae 0x4fc25b818d0caa 0x22543aa4201830a 0x117c18783d70402))) (q (q (w 0x175c27384d507b6 0x1e6427d8a0f014e 0x4fc25b818d0caa 0xd8c1a44201830a) (w 0xc1c1f685df0c96 0x147628e878e8a17 0x6c405382010a16 0x137422f830f0366)) (q (w 0x13541ed846909be 0x175c3c6878b09ce 0x19543cc84fb141e 0x61409f84b7031a) (w 0x142e3f4877c8403 0x1722100c13f0402 0x1954088464b8812 0x8040c2818d027e)))))))))) (q (q (q (q (w 0x19ae4f8877e8223 0x1df40a583f10929 0x11bc21b878f0016 0x179c2c383490bbe) (w 0x177e51b879a8b0f 0x13ec3c681110b0e 0x137426f86550f32 0x13540c283db08d2)) (q (w 0x80409f818d09ce 0xe1c1bf89748223 0xfd209fc3db068a 0x125c24d84750fd2) (w 0x20dc344854d06ba 0xd2422a83790b5a 0x139c3cc8989027e 0x4fe1ed86250f16))) (q (q (w 0x24da100c9591041 0x1df41ea80a7071a 0x61425b8a0f011e 0x139c3e8854d05e6) (w 0x1e3c09f84fb0402 0x6cc0d8818d15ba 0x205209fc1110f3a 0x1e62100c13f0222)) (q (w 0x139c3cd8201109a 0x4443ce813f0c46 0x8063108798827f 0x1e6c31f84370c05) (w 0x213409f81111036 0x7ca2c3c4e70f36 0x1b0435685e78392 0x161a32ac7610eda)))) (q (w 0x1d56088879d0c46 0x17f240ac0a70a15 0x25d429785990f82 0xf1c27083e30d62) (w 0x13941ce846d08d2 0x27440a8791099e 0x272c34307b6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4739395658645471614633780871412543817129418756),(2,224852409729028),(5,5704785945),(6,309514329482587029066072956953),(7,1499176),(8,1950096022852141061),(12,8620620839985193478958033700053033),(19,8892393603552794452113),(21,8892235975917911220369),(22,8892235973167320187033),(24,13423091849),(31,20937288260361634355585152394927202329),(32,125731532119097580047220744),(33,1085498367449604297),(34,132507057872940),(39,222654191878160),(45,4362403865),(46,85837127663791151786467345),(47,46524927181690797905577226827859173398),(48,139104999874733),(50,99135754527523827993550865),(51,126940162754778232313184264),(56,8892375604549595537584),(57,963858841145106578),(63,119989208389033215431745559),(64,15975249690491451785235),(68,255046176052557030302132092969),(69,1126035161940680851),(70,117661972979867),(79,93696104703966974746763283),(81,84628054252212832893640729),(87,107599010086637867270250537),(88,1107989974219956326),(89,100615985504321),(90,4888635187877217166823950459388000),(91,972891879459520607),(93,118210252169363),(96,89464680070537568997154854),(105,5132046380902628893168985598820454),(106,14647039066893768007684),(107,119308287082633),(114,13134590743870720811049),(116,125902470914157),(117,4169419072055183745069),(118,9224241334398873657488),(120,1135037413527871660),(122,8117504251668567629920),(128,2535551293663022493948916749541401),(129,1085497816955584556),(132,84628054252200738265702408),(133,51676294157459449485213300933339086873),(134,1080994217999425708),(135,12544240887017079742541),(136,1148475633031258151),(137,106115624296617),(138,132504104689847),(141,75566055071195379098968215),(142,9408924972660584398950),(148,124824727087445609443172371),(150,1067482317256614032),(154,1783461189653897245),(157,1022565072027804383796517068825),(158,84628386437721898168295441),(159,8449590628205793189927),(160,1053963823135424608),(162,132504104689821),(163,130307833151629),(164,1085473624947957913),(165,95668317397088),(166,106113677910112),(169,1126024166086713446),(170,106113677893728),(172,60755569916121824711876704),(173,106113677860960),(174,106113677795424),(176,5940563246247708852321),(177,1108014715043799142),(178,16980517084),(180,15237451985138181521443),(182,75566608478006895086887084),(183,128658163130471),(184,8892402627796157202577),(185,75566940505900969257918627),(186,2535593386950343254033372371443762),(188,1744940),(190,38388006895679902000275481),(196,137451705688211),(199,255046176495251865923305676822),(202,30830265051100523125858338),(203,732891635790277062173288349721),(204,21103685198273035725521273528028381229),(205,96218610196582),(206,8892235973168259735654),(207,855784546259722390),(208,8892402627796626907294),(209,100616522457190),(210,100617059360870),(212,783718705347706983),(213,819750800901554279),(219,29319661241960341291900953),(227,6368830138247560158016380206186500),(228,777445085235297870851608911885),(229,51509978307092269850572739081467461636),(234,139104396026057),(235,9408947495603906469990),(236,139103926198300),(239,1085496715363328102),(241,1126029112412430511),(243,68614657812426118185689251),(246,1400688210837471292),(250,7969961828124573556832),(253,12215132311),(254,37782732347150489803399209),(255,108203214755541699262816303),(256,16107167869),(257,309515538814266547860433903657),(258,106114684493969),(259,1022569000003632902621381337123),(262,76775681939150651088568423),(263,20771378191898562058659716501596356637),(264,120409074008211),(265,106115422879897),(271,125358554259597),(276,122608030015634),(277,881516071278052979924819157065),(280,2535558722513586190088171604639789),(281,16979460192),(282,122105640140007374858846224),(284,9076622335366153789543),(285,106114751733918),(286,132503030800542),(290,1085495067303846033),(291,106114214789265),(296,1080969475564863656),(297,1080961228892078239),(298,1135039063399366701),(300,216057726263300),(301,15237542083521893818387),(305,11437260579666835849238),(309,107599010140682712871411717),(312,1004424227301351521),(315,309515538408406645893599830041),(317,32644797613773472068378665),(318,100059920670745),(330,8892299027961089384550),(331,8892402629995650195614),(343,767558490066943363399410769942),(351,75566018056092446870438034),(353,532372554610990411323010080871),(366,8892235959972576501900),(367,106115422937261),(368,534854781218045729352788885649),(369,85837127663780156200329228),(386,905329640255725664),(387,1062975420436652134),(388,9335137994715539505254),(389,68916889258322026468835528),(395,3763523139640452431888),(396,118210990497894),(398,13423403111),(399,14362927207),(403,9076766475296261193824),(407,125731495252644226545369113),(408,732894659248524229666949767173),(409,1085473625887695025),(413,1148550408882839654),(416,6896331258171544282511514196918302),(422,1531272257522516045),(423,132504104689824),(424,15495773987504701005869),(425,126941195970631135958433804),(427,1144045712696664167),(428,16980254925),(429,1080978822956974221),(432,14966800539),(434,1531292598890332245),(439,1062181872851422762905601449992),(441,33853465088905123471802384),(442,114912724066400),(444,132505178579040),(445,114912723607648),(447,132505178546272),(448,114912455172192),(450,132505178087520),(451,8892389116999154401382),(452,1144050109400924263),(457,3911101602428839280644),(459,990910129817288800),(467,1032479775422526787216770146329),(468,1531274456680013897),(470,8560307181928007909478),(477,132506789388390),(478,1080992018975752295),(479,1144045712696524903),(481,8892299034559366611040),(482,8892393603552794452064),(484,74356907868128918665347224),(485,1144019321196298385),(493,15369789542),(497,119311441764448),(499,119311441666144),(500,119311441272928),(501,8191340771407597641824),(502,119311307448416),(503,119311307055200),(504,119310501748832),(505,977398781111894113),(507,977397680794959969),(509,855784546192654486),(510,8892290020762505683040),(511,132504104714336),(512,15772442726),(513,106115624132759),(514,574473094970082798742380060808),(519,135255098646747),(520,292184981804708711955217850393),(521,122609909063777),(522,135805726679142),(523,869299193499730016),(525,6896281737849594580219826469486596),(529,140203907735654),(537,37480611550193828399513628),(538,121510733455456),(539,139103053766752),(540,121510732996704),(541,9076870068534930620518),(543,121510330736736),(544,139103053717600),(545,121510330343520),(546,139103053652064),(547,121509793472608),(548,139103053258848),(549,16980517077),(551,8154442781860312612961),(552,1135028616360591457),(553,9298154428528259072029),(554,1085493419445952713),(556,32040113316027771239383056),(557,38387305919409498479771664),(559,9076843043636752203878),(560,16980344876),(562,465527381835863706676182555875416408768528),(564,9076870068534930358374),(565,1071984267951915110),(566,122610245099616),(567,140202699612256),(568,122610244640864),(569,140202699579488),(570,122609976205408),(571,140202699120736),(574,1004422578033639521),(575,139652943274081),(577,16980418780),(578,9076870065234516426854),(579,122610379333728),(580,122610379268192),(581,122610378874976),(582,122609573568608),(583,121510061940832),(584,999920078052524128),(585,132504104657049),(586,999920078052130912),(587,999920077515260000),(588,999917878492004448),(589,990910679237263456),(594,15234908262),(595,15237474508084322050083),(596,1080995317913337959),(597,76775681939149551375769808),(598,1126035162142490787),(599,132506789159014),(600,1044943977483362406),(601,128108474212454),(602,1049464070926041191),(608,127243427466073787706548292),(610,128106594902118),(612,14094316844857909166142),(613,108203546837467422681276486),(615,16577650790),(616,59489240650537402473281080076882337830),(618,17114783846),(619,131406874861670),(620,131407411535974),(621,132507192090726),(622,140203773485158),(623,140203772993638),(624,132507191599206),(625,15237542088470770106418),(626,34713351442225457343761905371850722094211102334999),(628,108203546837467422882717769),(631,139105067114689),(639,1071984266945257574),(640,8892402617899344486502),(641,1062975419899781222),(642,7969961824275611672678),(643,869295343665283174),(645,1875992),(647,9076883580983482564710),(648,1085496717242605670),(651,16980517093),(652,8781695138458540515430),(653,9408965510004562772064),(654,524922243178728619705263898632),(659,9076883580981200863334),(661,8191322758109136601190),(662,89464237222579010602868744),(664,1603343596932366437),(665,869299743725199456),(678,1062977070777794662),(680,139105000054957),(681,2535556246632622053998949011103752),(685,14362271847),(687,1139536613565079654),(689,1067482317055287450),(692,963870936511217766),(694,8892321554207039815776),(695,95668787273831),(697,74357498213472275128451174),(699,33854018603831622046941230),(700,500956458844291995273170048441107347800110),(701,1085473625820364958),(704,309515538592874097627690770457),(705,9076883580983482826854),(707,8449167289840820363303),(708,131957435752551),(709,1144045712696500327),(710,819752450236145826),(712,106115422855321),(715,626470203840285505140567670880),(729,8376927351593282970459234346778646),(733,3657476037138576141976368564556372117553397785),(735,2292179710789637620600897236443161),(736,16980598849),(748,1126006022265323664),(751,16913399873),(752,7121262964351293382802),(754,74357498213481072429416550),(755,52178283824852832562322808884760518685),(761,596757224750617710660214898784),(765,381130873595355838266556172011138212495364),(770,7933059333877948137574),(774,626470506219282827942466207840),(775,70730204200766575679668320),(776,2535558722513254117163049498812445),(782,140203706269886),(783,93696436957031684169343001),(786,1040449),(788,1876008),(789,37782916828106975731023932),(795,216056316706820),(796,218255339962372),(797,309517654545131344501689253929),(798,220459195646028),(799,16980599013),(800,164384102629452),(801,1932081624342659077),(802,3481897),(803,139105000104154),(804,3514709),(805,1126035161941254363),(806,3547417),(807,1860051523867394098),(809,84628054252212832490905608),(810,7727865472780336152721496111161373),(811,100067437772967),(812,51509349559822499632578216524083494916),(813,93998336303003415255498774),(814,215507366297616),(815,15532527832722422546451),(816,220455168622608),(817,15237542083521692524599),(818,224853215133712),(819,15385147566806519881757),(820,15938410268633667878938),(821,139104999923740),(822,15237506060223909740586),(823,65289927305008105422782566),(824,139102516748384),(825,255046176495278888071161331753),(826,25993897577256564964868112),(827,3350807),(830,6287802011520527106848753769906180),(832,3514649),(833,777445085198363844808911486980),(835,3416349),(836,72846340857886445178503264),(837,3547421),(838,100067236446375),(840,1896080320886358066),(841,2576158206762293985638467903086633),(842,596757224750631225307387707488),(845,3449129),(846,139104999874656),(848,3547433),(849,130307900031163),(851,3416365),(853,2580781),(854,3547437),(855,3481959),(856,106114550341728),(857,15385052987366256058373),(858,139104060285024),(860,3449143),(863,3547447),(864,3383611),(865,3416379),(867,999920078052008032),(868,3547451),(869,12617996332616766644249),(873,3547457),(874,3187015),(875,8892330561406831796320),(877,3252551),(878,2875719),(879,1253404),(882,3449161),(883,3514697),(884,3514711),(885,9335133490567162724454),(886,217710416576588),(887,7969952820926124130400),(888,1837537374759501869),(889,216061149134924),(890,1744936),(891,3252585),(893,1022571721747150178252203802646),(894,3449173),(896,8191327256760424734816),(898,3383639),(900,3137879),(901,3800421132487614603289),(902,51511925732880310013804516737024409638),(904,132507057733676),(905,1603340847884836937),(906,118789506040538483340779602),(907,72845197015620544632070284),(908,8191327264458147430550),(910,1572991),(911,1085473625820242016),(912,3514721),(913,11437553315291949621286),(915,3416421),(916,3449189),(917,106114751766686),(920,3383655),(922,3449191),(923,12544200349672429658117),(927,314463368523486144181328592904),(928,34156213151735780934524969),(929,38387564200851425303306281),(930,767547911855336759653988171780),(932,1085498366912733360),(934,125732454532875654873292825),(936,31133566493744192247332914),(937,2576083919175749546769181778845718),(938,8449081717049853812775),(939,767561209928672056132652630020),(940,1126024165750923366),(941,812119194395164532798566768648),(942,13134590742770135670829),(943,85837127663796649344606227),(945,3416445),(946,596756015640326151694317305952),(948,93694961032856553415655449),(951,3383679),(952,11584834534455804010531),(957,442408),(963,8191345278856522702944),(969,8154447287659701805158),(971,72544146386555025029922918),(975,1148524019462709344),(976,139103926198429),(977,139105000087770),(978,1384594),(979,1135036313546424476),(980,3911115109376611991556),(981,106115624149088),(982,3416405),(983,3481957),(984,5760432126237656052822839486816272),(985,32039338390617948640468996),(986,125355869667475),(987,869299193499557984),(988,3383607),(989,139103926198368),(990,4058770141607484645417),(991,1126006022265454736),(993,1531274456747122707),(994,72846562344937564300656845),(995,16980598910),(996,9076798001594171441248),(997,886400735498763035597200613417),(998,11585127268431583174698),(999,9076798002144061595798),(1000,1876114),(1001,100065961246871),(1002,16980467941),(1003,8892375574860163776614),(1004,6368939081806831248420678647652356),(1005,3911115109377417396240),(1006,2548009),(1007,90673421238057828771667985),(1008,8892402627796627103913),(1009,119307279974472),(1010,13134568225872584286281),(1011,8781695140107807670374),(1012,1876121),(1013,1531271707766587417),(1014,107606942200102011802394629),(1015,309516143387771241327747211289),(1016,106115624018016),(1017,12819243169),(1018,27203635112165480195145744),(1019,106115691405456),(1020,12953452703),(1021,135802438246554),(1022,8892402629997261037664),(1023,596757224824436216000735395936),(1024,596757224824436212152444698720),(1025,2679063),(1026,8892321554206771380320),(1027,8892321552557503938656),(1028,596754202436073183732005273696),(1029,17047404663),(1030,8117540280463371935840),(1031,309516143387735213080484061222),(1032,132504104607788),(1033,1107991623756079254),(1035,131403519107230),(1036,16980598988),(1037,17047617633),(1038,16912228417),(1039,16912474225),(1040,17047715953),(1041,1004424227301081185),(1042,126944922307526112217727024),(1043,8818030112624548962345),(1044,1603338098971418697),(1045,1878056575789867081),(1046,11437553315291949621270),(1047,37782916774056632907350076),(1048,8191327260607440429152),(1049,15234965606),(1050,11585001168741595570202),(1051,132504104607902),(1052,32039338390624545710235664),(1054,3121463),(1059,122607426191521),(1061,14832353435),(1062,139104396050661),(1063,89464311009555305910837273),(1064,32644797613768524266078249),(1065,93695551328666912121307177),(1067,118209782268057),(1068,93696104717478324525719593),(1070,8892393620597372362921),(1071,250093207523047756379608817689),(1072,84627943648310134728556569),(1073,118210252169369),(1074,32644723808797624141160489),(1076,106393699810843989130215456),(1079,12544240887016878317597),(1082,118209782268051),(1085,13208440776058035019846),(1088,16624427273292065200537604),(1092,37782916828106975730958387),(1093,84628054391824972708519944),(1095,1085478022457639057),(1096,131403183644834),(1097,1126024166086688951),(1098,103367511405016791560798230),(1099,93698798140271469724581929),(1100,106115691372688),(1101,8560284664479895593158),(1103,9298154425228448768153),(1105,8892375600152220139696),(1107,37782916774056633041592380),(1108,1531274456680013849),(1110,1085498365838729361),(1111,121510733267131),(1113,8191327264457341984921),(1114,596758434192982190348830113965),(1116,968380035039084688),(1118,118210252169378),(1119,89464347826474012186451973),(1120,13208364209366676987945),(1121,13208440776058035019814),(1122,360476),(1124,139104395952301),(1125,16980345051),(1126,886400735498763035597200875593),(1128,13208332683067693391913),(1129,116559172567192),(1130,12544222866021097381913),(1132,117658348617879),(1135,15385039474368619126857),(1136,46527969795707080394128591874676695048),(1137,257522057164194992526507319301),(1138,16980476091),(1139,15235047526),(1140,1875996),(1142,1603340298196131885),(1143,132504104657056),(1145,106115624075313),(1147,84628054252205136177995793),(1149,89464347826476211410968584),(1153,89464347826477860678475781),(1155,7261909810680061145035885890830374),(1156,1783461189653897241),(1157,89464347826481709439066147),(1159,1603340847951945763),(1161,12544348970109601751108),(1163,3726688208735562776580),(1166,13134568228071808999492),(1167,140200685969568),(1168,1715922041469313092),(1169,1825562955157593339233838678802445),(1170,1126035161941237907),(1171,1783460091014864912),(1172,1896074823731028036),(1173,85837127663796649277497369),(1175,232759024658453856363122933785),(1178,7221379650771432515789579843346473),(1181,13134644787616005505069),(1182,132504104575136),(1183,1085473625820471456),(1184,9261373532570816012486),(1185,10920936402533539455001),(1186,34155954888286810734436393),(1193,7261360160768445546277880891457540),(1196,139104127590618),(1197,130307900006554),(1198,84628386433218299480481817),(1199,2393557092557860895834081910267926),(1201,2190757759251544686370865824809028),(1202,267426182052032283734584959017),(1204,2810197),(1205,35666780080896968118411334),(1206,2393542227604802178607948161531912),(1207,2080833),(1209,103367511432038939215175750),(1210,71335183677961896250147016),(1211,125359158362309),(1212,972894631594008645),(1214,16980345019),(1215,12544736298369857265689),(1217,10330901809199625478152),(1218,1878069771338743868),(1220,132507057823962),(1227,94902964501753399024525338),(1228,1139543212782469324),(1229,139104396091610),(1230,12544348967910376710169),(1231,65289373713512167852130448),(1238,9076667379610173989008),(1239,11437553315291882373142),(1241,1603343596999467109),(1243,1745058),(1244,130307430449349),(1248,8892375593004522053808),(1254,37782916756041684641873949),(1255,74356870952116175569674390),(1258,32040260867454665727688722),(1259,139105000104171),(1260,124825649645354268595019821),(1261,1327255),(1263,1107991623756079270),(1264,12544240882069076066377),(1265,14160674900),(1267,309516143387694676285791215654),(1268,1144036915731415198),(1270,242662544862056434120058617881),(1273,1417362),(1274,2535558722513401704633035999641645),(1275,12544348973408136634436),(1277,1085498367650930864),(1279,16980590797),(1280,2793769),(1281,138554573095021),(1282,11437427216151650689062),(1283,104465886756966),(1284,2580791),(1285,9076798001593970114583),(1287,747653619948109896),(1288,109957136162841),(1289,13134590746619500314665),(1290,128657827537100),(1291,8892326057257448579174),(1293,9335137999664684048585),(1298,72846340916446986914766993),(1303,1126035161941205139),(1307,16107151425),(1311,905319193217540233),(1312,1327257),(1314,106114550341785),(1315,8892393620597372362897),(1316,119307280056392),(1317,12618144956902162473030),(1318,1253460),(1319,1384601),(1321,1418698760385085490),(1322,13134644787066249257001),(1323,118209782161510),(1325,137455464104083),(1327,16107167841),(1328,116554742833239),(1329,125732122559045669837373448),(1330,13134550210374361849861),(1331,109958210052137),(1332,105565330546729),(1333,105565331456057),(1334,1253420),(1335,1876012),(1336,93696436957031684236566569),(1338,1384492),(1340,1607835650412421188),(1341,8892402624498562048102),(1342,732891031327407791653662302216),(1343,1384476),(1344,1196072),(1346,360488),(1349,132507057627180),(1351,132506788896870),(1352,1327132),(1353,83567246254121),(1354,12482699315),(1355,360472),(1356,1603340847884836905),(1357,1603340847951962213),(1358,92366024007753),(1359,327704),(1360,8892402627796627087535),(1364,1139548159980765381),(1366,15532626915214236131336),(1367,15348087416881559027720),(1368,139104395681965),(1370,229400),(1373,16577388646),(1374,1531278305306255428),(1376,125908779753644),(1378,1196076),(1380,327708),(1383,139104396091436),(1384,688168),(1385,1744924),(1386,1745065),(1387,1384532),(1388,688156),(1390,1876181),(1392,1053962173867958469),(1394,999917328065290402),(1398,1108003168359571608),(1400,8892402614602017669289),(1405,12618577296968697438233),(1406,16845856894),(1407,102815008776220),(1408,842268798232952860),(1410,131403183644839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7243bf84390209 0x1dfa3e0c2b5006e 0x7243e0881582aa 0x1f0615a86250f16) (w 0x13f419089b712e9 0x151c0bd86ed0dee 0x36c3e081f30a5e 0x1b0c142828703a6)) (q (w 0xa6c272882d0d6e 0x61435281810f06 0x1e2c0d781b109ce 0x6341ed84b70c4a) (w 0x161c09f83f90686 0xad412b87550b26 0x13922a3c1110f3a 0x20b4312878b0536))) (q (q (w 0x6142a38a6f0f72 0x4fc0c681b109ce 0x4443ce87550b0e 0x14179801089cb) (w 0x7cc29786f10a9a 0xa1c06d807d0f82 0x20b40c087830536 0x1db43dc86c10d5a)) (q (w 0x95c15a84e50ec2 0x6bc0d884e7030e 0x4fc1fc818d0366 0x1d54088879d0b0e) (w 0x125c23888368023 0x2b020c0c6890b5a 0x151e3c484e583d2 0x4609f801114de)))) (q (q (q (w 0x4409fc8210f31 0x4608885870bf2 0x239c2e389db0c09 0x1e8c10882be8b0f) (w 0x239c23584511122 0xeb418c87650b86 0x11ac2cd82128b8f 0x1b2c187877d11ca)) (q (w 0x1e2c22e84511496 0xd3a228c3a50c4a 0x1e44228837f0d12 0x1e2c07b83a50b8e) (w 0x17d43df44518c4a 0x10d421f8a250692 0xec0e685fb07ae 0x193435681f303de))) (q (q (w 0x1e442a185fd0eda 0x112c50b877d0f36 0x614228878f012e 0x6c4273818d0316) (w 0x13dc3cc81b3035e 0x443ca84f90f1a 0x18943c5841903d2 0x17f2228c1110f3a)) (q (w 0x73415f45c78a86 0x14bc4cd81ef0422 0x171c3cd85ed11ca 0x1c3c38386ad0ec6) (w 0x13dc3cc81af08a2 0x10640f480110f2a 0x1e74312878b01ee 0x5b445742bf8222))))) (q (q (q (q (w 0x1e6c2f688e51336 0x18943c582bf054a 0x13dc3cc81110f3a 0xafe0f480110f2a) (w 0x114614286ab03dd 0x298432784b90981 0x2742958791071a 0x1a9435487b9105a)) (q (w 0x17d63c782570ba2 0x116c36187730c15 0x7cc01e81c90aee 0x11440e985f50fbe) (w 0xfe421b8409080e 0x6340c5852f1336 0x1e342e881af0362 0xad412b841909f2))) (q (q (w 0x112c15f87890532 0x13dc3cc81110f3a 0x182a228c0110f2a 0x1174525845b8e12) (w 0x1ad43c8830f0ad6 0x20641d6845f08d2 0x114430085c30b7a 0x6340c2844b0f1e)) (q (w 0x13dc3cc85d109ce 0x443ca84f90f1a 0x1e7415f8789056a 0x19542e344518222) (w 0xa64228879b0a86 0x6bc15f8789056a 0x443ca81110f3a 0x136c1a442bf8832)))) (q (q (q (w 0x254053877c88a3 0x188c1fe87650f22 0x171c3b087b9105a 0x1e54312878b0536) (w 0x18940a2878a8aef 0x17d42bb87888beb 0x275a2bbc79d0832 0x1e6c3d085f58bd2)) (q (w 0x63415f877f0aee 0x13dc3cc81110362 0x443ca84f90f1a 0x15de0b2879a857f) (w 0xc3c05380990a39 0xeb422f877d0f22 0x17442e185bd012a 0x2824143451d8f3a))) (q (q (w 0x95c15a829b105a 0x17ec0a287888bf7 0x516312878b01b6 0x4140788525028d) (w 0x9341c181510b5a 0x1e3a0a3c5d90522 0xff440486e915f6 0x20b431186bd02aa)) (q (w 0x29c0a281470f12 0x7a4312878b0efa 0x2a420a2c7910bf2 0x14740a283ad11ce) (w 0x15dc3ce809501ee 0x1e3c31185f2828b 0xa94312878b04ee 0x14763118764828f)))))) (q (q (q (q (q (w 0x51c3c883ad0b0e 0x51e3ca86250f16 0x188c07ac37f01e9 0x1e2c2bb81470efa) (w 0x1e740a2877f0c4a 0x139c0c68185057e 0x1e6408881b30362 0x1e5427c878d09ee)) (q (w 0x2543be41458022 0x1f4c23f852a828f 0xeb41cf85c3051e 0x3bc0fb8290857f) (w 0x16b4077c3490bee 0x90c3fb8383048a 0x1e0c312878b03be 0x11fe311879a848b))) (q (q (w 0x1b2c3c785778896 0x29c06786790e0a 0x49c3c8845d07ae 0x98412282ed057e) (w 0x16443be8243030a 0x1e0c3ce86250f16 0x16b42ae80ee848b 0x77c121824506fe)) (q (w 0x1e0c3ce86250f16 0x196a077c78313e6 0xe34053876907aa 0x9160a28ac483bf) (w 0xc3c0ef80930f1d 0xbc19c42bf8ba2 0x125c1f683cb12ee 0xdfc344849905da)))) (q (q (q (w 0x15ac305845708ba 0x1ae43ba82bf08d6 0x174413080c50ed2 0x95c312878b0486) (w 0xafe3ce8789056a 0x19e41e6876f0991 0x49c39f80d1013a 0x273a068c2b50ba2)) (q (w 0x34417682d90172 0x1d942b584e107ba 0xe7c2c3846b0f1e 0x1e4426783ad0632) (w 0x914047877d057e 0x9840d680ef0f12 0x6c4273818d030a 0x90c27c878d0366))) (q (q (w 0x18943c581450f06 0x13dc3cc81110f3a 0x182a008c0110f2a 0xf5406640d1856a) (w 0x9342d340ef814e 0x3d420384988223 0xdfc1f88689028b 0x12143cb84688363)) (q (w 0x1004267854b0a3e 0x198434781428367 0x9161bf88308287 0xafe1c18029067d) (w 0x1bc21e5c5570f05 0x22b43c143d78cee 0x152e2aa87c48993 0x11143dd881913ad))))) (q (q (q (q (w 0xdfc2578688888b 0x111622281648aaf 0x158412188b51191 0x13e02782348487) (w 0x8d61bf85090b59 0x56c2aec93d0f05 0x161e04180d88ac3 0xa142fe81eb0375)) (q (w 0x1aec36187630c8a 0x95c0c688530d6e 0x7743c141eb8536 0x20438783c083bb) (w 0x164612f80df072a 0x17f22d3c2190951 0x7447d45f39242 0x17de3a288d4803b))) (q (q (w 0x204a2fdc7ad13ed 0x181615d89df0806 0x1e0a120c2410f05 0x7a40f241f983f2) (w 0x93e0f4824e83cb 0x60a024c1e90091 0x7a42b2418383d2 0x7de0fb87828acb)) (q (w 0x12a2b3c1e90acd 0x8dc3c1404b83d2 0x19560f48890846f 0x1e0a32dc72b0f05) (w 0x7a41084661923e 0x9460f482508423 0x1e0a33bc1e91609 0x7a43da406180c2)))) (q (q (q (w 0x3c60f480f08d1f 0x5b22a8c5510f05 0x7a4069416d83d2 0x94e0f4825281a7) (w 0x1e0a16fc2df0f05 0xa5c3c146a59562 0x1aa63cf8782852f 0x432355c1e90dd5)) (q (w 0x7a42cb410d83d2 0x165e49f878283d3 0xeda121c2430f05 0x16ea1dbc35f06c6) (w 0x29c39f45bb85ee 0x17a42a846b584fe 0x10ac32987a88aa3 0x1a04489890f123a))) (q (q (w 0x1eb439383a70d66 0x8c1ef86990d3e 0xbd41b9465385ee 0x9fc42f40a5814a) (w 0x1ba613f800c86e7 0x9e01389b90055 0x1e2279c4f31199 0x5241094405880a)) (q (w 0x4844cf414985d6 0xcc2c3412180a2 0x52419982128067 0x2ae05582ae8293) (w 0x84e2a0842b0bf9 0x9da157c9690d95 0x5741a74277854a 0x63440743338fee))))))) (q (q (q (q (q (q (w 0x10ae33286f0869f 0x248a038c37900e1 0x7cc0f782ad0556 0x1ab417287df0557) (w 0x11b41fa42ad8da6 0xfd2332c49b092e 0x126c24b883708ea 0x150c15289848dd7)) (q (w 0x1e2c12188188de3 0x2b3c30085c10bd2 0x170610c814a8487 0x2cc431815910ad) (w 0x1d6404387d08def 0xffa043c3db0c7e 0x14340b843338666 0x165e35885968e13))) (q (q (w 0x2012352c6a50485 0x1dfa395c3ed0aae 0x123c2d544438886 0x126c4f484988e7f) (w 0xb862c382e08e8b 0xeaa015c02b00ad 0x23ba1d5c5b50972 0x1e72069c6a501a6)) (q (w 0x21bc3bf44b98a36 0x3742154095812a 0xa1c2fe81cf01c6 0x10ae3628767050a) (w 0x16ca19acaa90669 0x73c41c45878622 0xbc22d9c285132e 0x54321475582b6)))) (q (q (q (w 0xbdc2a287d90b66 0x1dce267831a802b 0x7443bac1d30f51 0x1e1e23687868f07) (w 0x16b42d484b509c1 0x1e7e27085a48f2f 0x1e2228dc5f10a35 0x1e2c15382a90676)) (q (w 0x190219dc71d0f3a 0xa1414381db01c6 0x10f621e877e83b7 0xf6c22a81b10691) (w 0x2892320c37f070e 0xcf424d802f0f26 0x155c18c83e7016a 0xe0c08840b586fe))) (q (q (w 0x1e6427d878c8223 0x1e3427c87948f47 0x7bc01e87f489f3 0x2b7427c47a983e6) (w 0x1f0614d87888f6b 0x13b43e2cadd0f29 0x1ab415a85e68fa7 0x1d843b687890d82)) (q (w 0xa942d185fd0ac6 0x86c40884db0a86 0x47c09288a30692 0x1e6c20c8435087e) (w 0x201c3a284990efe 0x155c1bf83fd0c1a 0x1df21fec79d07da 0x15dc1fe4563812e))))) (q (q (q (q (w 0x2b743ca84f70f32 0x1f4c2678abb0f0a 0x1e2c3da879d09ce 0xe6c2e4457792de) (w 0xf6c183863f12b2 0x112c3cc84f70f2a 0x1f12183c5770f6a 0x1e721cdc79909ee)) (q (w 0x1e52183c30708fe 0x1e522f3c79909ee 0x1e141e18add07fa 0x25bc3c584e70736) (w 0x9d21fec7b5060e 0x1d1424c82c50246 0xff41cd83c30aae 0xfb42bb896f0f16))) (q (q (w 0xe6a162c7b5060e 0x1ed418382c506fe 0xe0c52342c58fa6 0xd240f180ec860f) (w 0x145c23f40ed89ca 0xe6e3ef87a883c7 0x1e7427881e30f31 0x23bc29983fe87fb)) (q (w 0xfc44ce877c89cb 0x11c43b384990dfa 0xdfc29789890bfa 0x20f45384471885e) (w 0x9fc3c485338bfa 0x1dfc3be8293054a 0xfac0ad8419081a 0xd5c23684990922)))) (q (q (q (w 0x14bc2a489890b16 0x7d441b82350b56 0x13943c2838907ce 0x16f453783fd06fe) (w 0x1e2c28b879b09ce 0x1e74278879912de 0x1e2406d828a8713 0x1ee43458a7101fa)) (q (w 0x1e143b0876d04fe 0x85c15282730bfa 0xf2c2a4858b06ae 0x8d42d5842f0a5e) (w 0x5543be88370efe 0x49c0ad814d0d62 0xdfc3ce85170f36 0xf9c236849882ab))) (q (q (w 0x1df41f887448517 0xa2c3c8899d08e2 0x26242fe87670dfa 0xd5e217837f0a5e) (w 0x1be43c287b90c3d 0x4943c483af04f2 0x3b43be83cf0246 0x14a407a849b092e)) (q (w 0x11542b782f30f4e 0x168c41b823f1022 0x12ac2638307041a 0x10bc1ab87d1046a) (w 0x1e6c3ce81ad01ee 0x1e3c0aa837f0a2e 0xf2c408823481db 0x1e6c47480ed054a)))))) (q (q (q (q (q (w 0xb141c486230a2e 0x25bc3c585170f36 0x139c3ce84f10f32 0x246048877e81db) (w 0x102c3cd86231001 0xe8420785c909de 0xf6c55d8a5a82ab 0x1364234420d81da)) (q (w 0x20821abcabb034a 0x25bc3c5820d09de 0x4444d6420d8f32 0x26241a484db06ae) (w 0x5541ed84551576 0x1e2c1ed879d041a 0x139c0768abb12de 0x55628080088223))) (q (q (w 0x22088c1110fa1 0xc642b9420d89fe 0xd5e1ed81ad099e 0xade15c82b700bd) (w 0x1eb40be8263133a 0x1c1c3cd864d0d7e 0x29c44a85170e1e 0x9fc1ab879107aa)) (q (w 0x1e3c4b784e70efa 0x1e142e88011058a 0x1b5418a879d0222 0x12dc2c984fd0e7a) (w 0x1902088c32101da 0x1e74273811103c6 0x4464b7878b01da 0x120c3ea84370691)))) (q (q (q (w 0x44409f855f1036 0xf5c05640ed81da 0x38c03e80dd03e6 0x7244cb827f036a) (w 0x1b24356872304da 0xad42e880110d7e 0xd542d6407d84ae 0x4461ed854d12ea)) (q (w 0xf7c0dc8a01075d 0x1534179850b0046 0x1e6c3c7842f0f1a 0x23a4088821b109a) (w 0x1ee439185468223 0x14bc4c485fd0ec2 0xa943c7842f0222 0x1e6c474879d14de))) (q (q (w 0x9fc2854111909a 0xb1427380110222 0x44607687a314ce 0x1e6c3c2862309c9) (w 0x1e2c3ce84e7109a 0x44407687a312de 0x446341877e81db 0x4fe2fa87a102c9)) (q (w 0xeaa0dcc53713b1 0x1c344f686b70f5a 0x9fc1ea838d018a 0x1e140088257056a) (w 0x1d94405879111de 0x25bc3c584f90aae 0x1e6427682c50f1e 0x1e24076879509ee))))) (q (q (q (q (w 0x4fc3cd41e38f3a 0x4fc0888242827f 0xebc18086230f36 0x4fc3bf41118f12) (w 0x442121c427084a 0x1b0c3d68681027a 0xad439186b70d7a 0x1e74008827f04ae)) (q (w 0x78c12183dd0f12 0x3b43ca84f70f32 0x34a088c2c50f1e 0x188c069c79b027e) (w 0x78c0888785027b 0xb144b7878b0f3a 0x1e5427b879909da 0x1392088c1ad01da))) (q (q (w 0x2209ec78b027a 0x69c1d685c30312 0x8fc0b082e68313 0xccc0c4805300aa) (w 0xa440fb83068313 0x170c0048183010a 0x1fdc15e81a7075a 0x6dc3c888d30312)) (q (w 0x1e14062878f0666 0x1e1413f878b0efe 0x13dc3cc8111027a 0x3b427c879509da) (w 0x139c3ce896f058a 0x5f41994183835a 0x1e420bec7850f3a 0x4f43c7817d0a3a)))) (q (q (q (w 0xb1427c84ed0222 0x13dc3cc8183027e 0x1e2c0d680ed0f2a 0x51c088c79d12de) (w 0x1e4c44d844e827b 0xc843c887e30632 0x1174213896a827f 0x138410a846a828f)) (q (w 0x166c32b846a82fb 0xba20c1ca4505e2 0x15ca0c4c23f02fa 0x6240c186010b7a) (w 0x4fc5308147061e 0x5943c288330ba2 0x139c3cd80d3088a 0x291209fc77f0f1e))) (q (q (w 0x4443be84e70312 0x1e5427684f70f32 0x51e076896f0f16 0x1c8c0e481b503e5) (w 0x1db43dc86c10d5a 0x15742a185c70ec2 0x10bc14e82b5028e 0x1e64088877d027e)) (q (w 0x1e2c3ca84ed09ee 0x1e7407684f912de 0x1dfc162878f035a 0xce20a3c011027a) (w 0xa41268717043e 0x1e14283838302ae 0x13e416284e7028e 0x1df40a4878909da)))))))) (q (q (q (q (q (q (q (w 0x1e5427b87990222 0xa64b7878b01da 0x7440a1c1430f61 0x1ab40f787df039e) (w 0x1db4083821b0d16 0x150c2e387451146 0x15741f880f50362 0xc64311855706fe)) (q (w 0x5243c4829d0052 0x1e74273813f085e 0x13b4162878f09f2 0x3b43ca84f70f32) (w 0x1df409e877f035a 0xa64b7878b0222 0x472076c7e90bcd 0x3b427388e702d6))) (q (q (w 0x1a42014ca410052 0xd22076c5d704ae 0xd2207ac29706f2 0x1aa433041118992) (w 0x1e2c2fc862d1042 0x108a08ec799146e 0xe1414b85ad096a 0x4f63cc80510f3a)) (q (w 0x1c42014c4ed0051 0x4fe3ce87990a36 0x4c421082ab05c9 0x1dfc35389850da2) (w 0x29f404c86990d36 0x88c00580230f1e 0x51e3c582a10a86 0x28dc0a381d70f11)))) (q (q (q (w 0x1a643bf86a70fbe 0x1e3c2a98a7d0132 0x1e742ee800b0046 0x1e2c15085430e3a) (w 0x1e3427c82308133 0x51e212829b096e 0x243c0b481af03dd 0x55e25181d104ba)) (q (w 0x95c0e482e30d05 0x6be124875482d3 0x9920d8c4730f39 0x56c0a241b58552) (w 0x3fa0a2c3f106fe 0x18043cd41d78266 0x27020f1c52f0a86 0x100c13a41f786f2))) (q (q (w 0xec3d9421f84e6 0xf1a07fc0fd01fe 0x8c62f180bd08ea 0xd22132c46f0f39) (w 0x22c06142ab887e 0x1ae035835a8117 0x1e2a0e2c1c50cad 0x10dc465427d84fa)) (q (w 0xaf61ef87368573 0xe1a162ca8f0fad 0x17b434e42e38776 0xd5612483c485cf) (w 0x81a1abc24b0e11 0x17543e5420784ba 0x9161f8824484bb 0x2aa090c1170241))))) (q (q (q (q (w 0x174c27940ab8bae 0xe1e1e1876486b7 0x75a0dac2570369 0xf544e641d7884e) (w 0xe862ea84108713 0x16420efc5d703bd 0x153c0d940a18142 0xeae2e686928367)) (q (w 0x18421e1c5d30b0d 0x120c0f443d7854a 0x72614c81c883d3 0x9a107c543041d) (w 0x2c08540278496 0x71e14c81c68217 0x10aa125c27f0ca5 0xa642d9429b8536))) (q (q (w 0xf961f287ce87d7 0x1e721fec5dd0f39 0x17bc3ce44038bb6 0x10462f8879c881f) (w 0x1e72212c4d50f39 0x18543ce42cd859a 0x10de309879c8857 0x1e72211c4230f39)) (q (w 0x16143ce446f8afa 0xb1e163879c88e3 0x1e72160c2c10f39 0x11ec3ce447389be) (w 0x11e623c879c88eb 0x1e7216ac2d50f39 0xb243ce42d385a6 0xb2e165879c8593)))) (q (q (q (w 0x1e72168c2d10f39 0x13743ce42cf859e 0x11de23b879c88f7 0x1e72241c61d0f39) (w 0x186c3ce44a38c32 0x132630b879c8957 0x163a240c6090901 0x18241df44d58c12)) (q (w 0xb6630482d8877f 0x1dfa073c0e70efd 0x53c3bf444d889a 0x5460a8877e829f) (w 0x1dfa21cc4390efd 0x11243bf4447888e 0x416082877e8893 0x11a079c0f701e5))) (q (q (w 0x3dc025404781ee 0x26e07b809a8097 0x113a0afc0f702bd 0x3dc0b0444f81ee) (w 0x58623884a281ef 0x2bc226cc045052d 0x11dc02b423d847a 0x13242d384aa89b7)) (q (w 0x12140d8831a89bb 0x137e200847b0992 0x2362e4808d051d 0xf7c011810910c1) (w 0xe641db830a8213 0x10643788442876f 0x13ce1ec888a89df 0xca227ec2cd0945)))))) (q (q (q (q (q (w 0x1ff227fc31107b2 0xf9438c450b895e 0xe641f184030362 0x5c6257817087cb) (w 0x181a28dc4190c0d 0x4dc1f5444d889a 0x23b412b82b501fe 0x2a7c3c2816709f2)) (q (w 0x111406284931482 0x3fe35282990f2a 0x3fa09bca8f10b9 0x1bfc360868b0f5e) (w 0x111404a86f90e06 0xdcc3be40958f2a 0x34c3c08785012a 0x1e343ca8789026e))) (q (q (w 0xd6428d844d11ca 0x11142fc834b0ab2 0x17d41a4878f0612 0x1a940f18864812b) (w 0x1e3c21384450f2a 0x17ac33540d3888a 0x2542f5830901a6 0x5b416c40d38f1a)) (q (w 0xc41748117058a 0x180c300824905e2 0x17ac3c0800f0d4a 0xdba018c0d3012a) (w 0xc2010c021044a 0x156430040318896 0x292c15a845a812b 0x1e243c285cf08ba)))) (q (q (q (w 0x87a069c78f0f22 0xc6406980ff9132 0x112c0188445061e 0x12c42b940d38ad6) (w 0xc1c09b85a301a6 0x17a41a483770ab2 0xc425785bd0bda 0x34a112c64711ce)) (q (w 0x168c20a80950bda 0xd241bb8559060e 0x25601884af0bea 0x18042e185bd08bd) (w 0xce40178493034e 0x181c09b84e106ba 0xddc2ac8a1b060e 0x89404a85f50692))) (q (q (w 0xbb204ac031095e 0x35c028806d05b2 0x166c1a1830d0672 0x239c27081e50522) (w 0x103422f8acf068e 0x11ac2cc83350c06 0x75422584af0c02 0x1b604a85eb0062)) (q (w 0x1b42498ae507e5 0x239c3018407088a 0x11ac2cc833508be 0x75422584af0c02) (w 0x1b604a85eb0062 0x178405c830d0055 0x67401683f30a56 0x166c2cc833500da))))) (q (q (q (q (w 0x12bc222846b09c2 0xd0c225803103aa 0x180c20384090c02 0xba2015c0950bd6) (w 0x45c178402d8492 0x15a016c249005a 0x7540cd802d004e 0x9e015844b0062)) (q (w 0x69a016c8e70b91 0x1b601884af0312 0xfcc19a838301fd 0x2e6222849303aa) (w 0x2f4137883705d1 0xb403680b90a56 0x1024203802b004e 0x112c01884af0c06))) (q (q (w 0x15a013c0950bd6 0xae1c185a10ff2 0x291417882490305 0x624015833507e6) (w 0x9c2678abb0c02 0xc40ea84af088a 0x9e04a85eb0896 0x1e4422e8a6112d5)) (q (w 0x12942e4806d8b96 0x112c222878f011e 0xc40138319061e 0x17ac30184090832) (w 0x1a3c04d40b9812a 0x75412480b9017b 0x10f456780310896 0x2e604a85eb0c06)))) (q (q (q (w 0x23c252806d08d1 0x5c401580f7042a 0xc3c25784450b56 0x180c21e84190632) (w 0xba408b80950bd6 0x9c05c878f05e2 0xb62015c44b0062 0xac27084d70eb2)) (q (w 0xbc4174811702da 0x17ac30184090172 0x18045678027012a 0x1e7a013c0950bd6) (w 0x48c08d402b847e 0x15641be85a88063 0x1804203899880db 0x20dc02b806d0c06))) (q (q (w 0x128c26482cb0592 0x9c21287c70846 0x1b63e0879a804f 0x1a32047c81505e1) (w 0x108c21284a30592 0x2e62078348812b 0x25604a80d38822 0x108c04a81c50e91)) (q (w 0x1e042c0877c812b 0xbc206bc7950f1a 0x85417440ff891e 0xbc208dc16b034e) (w 0xe243be407580ea 0x212a09bc79b0f22 0x1efc148816b80a2 0x14416c871e8307))))))) (q (q (q (q (q (q (w 0x7ac3c0405180a6 0x1df20c4c79b0f12 0x4da0cdc79107aa 0x6763cd8789053a) (w 0x1b445341c58a5e 0x1b7c0cd879b0f22 0x106422288150aba 0x756199878f0a5e)) (q (w 0x157407887e90389 0xccc3c78445022e 0x227c0e241e587fe 0x114c0f2883705e2) (w 0xccc1b18445074a 0xdfc257833e83d7 0x1e2c2728784844b 0x9be3c0828104fe))) (q (q (w 0xb1c25542818efa 0x124c3c2429187fa 0xfa41d48790858b 0x26bc0c687e68613) (w 0x15c06182c9042a 0x267c0198121013a 0x16642d0838505de 0x1bf418484990b3a)) (q (w 0x17f43b087670f72 0x514078878f0f1a 0x1e042978419086a 0x29b4036826102b6) (w 0x11143cd81490f12 0x30e04b84528067 0xce1b184450066 0xcc090c4070185)))) (q (q (q (w 0xa041b182c50dbe 0xd8c0614145888a 0x12b411c80088187 0x102c20480f10972) (w 0x1b7a11cc3fd088a 0x29ac53682390186 0xa0422281450e3a 0x56c09084988187)) (q (w 0xfa40f284528243 0x20dc2d0812107de 0xd8c22286df05e2 0xff4264412182b6) (w 0x30c0d6800e828b 0xa06238848283cb 0xbbe06984b90691 0x128c24481250341))) (q (q (w 0x68654784250992 0x1f8213ec27d0ef9 0x30a184c50d06fe 0xb2402b4339949e) (w 0x2b54061433f8596 0x9f4124808f08a6 0xd8c22283470672 0x12620f2c1e50186)) (q (w 0x100c358838507ea 0x120c26482c9067e 0x15740bf856684fb 0x159c53a4339888a) (w 0x2854241434b82fe 0x30c0f2834a86b3 0xd2a0f2c44506c6 0x15721b7c51f088a))))) (q (q (q (q (w 0xffc38e43738d62 0x1e2a1bec21908e2 0x1e3c1c1c77d0016 0xdf41b98349086a) (w 0xdf6536851f06c6 0x1e3c38e82390705 0x8e600781ad086a 0xd8c28f834909ca)) (q (w 0xaf450743a986fa 0x1e044298169030a 0x12dc1b782b50e46 0x1ee412b851f0ace) (w 0x1db434587610d82 0xe242fe87670dfa 0x14bc222879b054a 0x99c18e8a0a82d3))) (q (q (w 0x105c2ea828b054e 0x11c421184030d62 0x166c1c4879102d2 0x95c28f83490b32) (w 0x1e242fe87610f72 0x11143cd82a50666 0xd2c01941698a5e 0x79420c81690efa)) (q (w 0x1024203844506fa 0xd2421a878f0872 0xea43c283630a3e 0x134c333873282d3) (w 0xdbc3c08a9d031a 0x1e341f487910622 0x52c12285d50932 0x1c741c184710846)))) (q (q (q (w 0x1e3c1d4878502d2 0xd2420384350872 0x16642b5852f0f36 0x147c222836306fa) (w 0x1e2414e853282d3 0xdbe1b18140857b 0x148429183b50eb1 0x8c020437d86de)) (q (w 0x1e3405383d909de 0x1df43c089e30f2a 0x49c1d284450f36 0x12040f283b10932) (w 0x1e142e4843500aa 0x8543db80bf064e 0x2a3c04a868d00aa 0x149c2cf859d095e))) (q (q (w 0x11429185490b06 0x1061be836f0a42 0x148c25781530635 0x256020836f0a42) (w 0x2205fc58d0235 0x46e18d8399005a 0x894017c097005d 0x2fc512802d0766)) (q (w 0x11a408d830907da 0x10d40b48041012a 0xdf41b785210a46 0x2894017833c805b) (w 0xbe21a837f07da 0x1e543c884ef065d 0x95c15a81e50efa 0x1e14222879b0f12)))))) (q (q (q (q (q (w 0x133c21280970306 0x1142918549005a 0x24c1be836f0a4a 0x114c1a3834a805b) (w 0xd8c2228249011e 0x168407f4041805a 0x126426783f4808b 0x26c203840b124a)) (q (w 0x262204ac3db08a6 0xd8c22280950872 0x114344802d0fd2 0x1b427c89f4812b) (w 0x1e6c3c087950f1a 0xffc0928499079e 0x1a244088837012a 0x111419980450b56))) (q (q (w 0xb43c781690832 0x71421c40418082 0x146419986410692 0xd8c222854907b6) (w 0x12bc0b4802d0f1e 0x3c422981d4808b 0x16ac4088045070e 0xd8c222837f095e)) (q (w 0x23a022c02d02d2 0x1e3204ac34708a6 0x1df43c087890ea6 0x1e3c19981c48137) (w 0xd8c2b38561005a 0x11402083bb088a 0xbdc0118a62817f 0x1e043ca878d074e)))) (q (q (q (w 0x1df207fc79b0efa 0x274557411b9422 0x1e341e683a70046 0xc3c3be87810f2a) (w 0x2fc267879b01fe 0x139c20384090872 0x46c20c81e5151e 0x11141b185670ac2)) (q (w 0x1e3c02280410776 0x2541b18349005a 0xb402280410b3e 0x29e2016c363088a) (w 0x1e543c687e505ee 0x46c016852f0832 0x92439f83388083 0x299c0b483630f02))) (q (q (w 0x1042a4802d09ce 0x19d40ff8aac808b 0x250c066810911ee 0x1a642da83910ece) (w 0x17f41c487330cf6 0x8c1528985105e 0x1df43c687810872 0x1140bf879b1312)) (q (w 0x111408d80410796 0x17340f2852f0832 0xa941014041805a 0x1e543c68711093e) (w 0x110c37a879b1312 0x1114020878f086a 0x106090802d0832 0x2264022c1890f09))))) (q (q (q (q (w 0xccc22283ff054e 0x10640ae810309ce 0xc2401681e506c6 0x167c178843502d2) (w 0x7d418f802e812b 0xc241bf85ab106e 0x5a4016809507da 0x111420c8044805f)) (q (w 0x5a4184802d03ca 0xa740f640458666 0x1df43c287890c3e 0xdcc04782c90f36) (w 0x111402285611022 0x1e0419982a7005a 0x106429781690612 0x1e042768794808b))) (q (q (w 0xc2401684e5008a 0x7ac0ea404582d2 0x1fcc092849907ce 0x11428485ab106e) (w 0xbc3c7837f02d2 0x25621c8348808b 0xa2c12283330339 0x1ac404a8453080e)) (q (w 0x14243c785ab047e 0x14bc222837f005e 0x2560b4854906c6 0x5a404a804106b1) (w 0x1ac204ac54906c6 0xaf205fc48b0502 0x103421c8483051e 0x14bc20c84070816)))) (q (q (q (w 0x279c40a88f2819b 0x634066871108a6 0x1e043ca84e50f0a 0xbc0228309012a) (w 0x7941b18169005a 0xca022c4450f36 0x51413e8785035e 0x10d421c81690082)) (q (w 0x1144c484070816 0x1adc39984d08067 0x1e0454e818d130a 0x1e6c3c6817f0622) (w 0x14245504095888a 0x1e4404a837f048a 0x1e1415385cb0806 0x5a411c84830992))) (q (q (w 0x101c0f2852f0832 0xe0c21c879b054a 0x1c7425c84350f1e 0x11141b185670066) (w 0xe0a019c40b068e 0x158413e409594da 0x10dc0198095008a 0x10d43c7840b080e)) (q (w 0x101c0b484830992 0x11402040338816 0xce01980418e3a 0x92404786f508a5) (w 0xcc1b184450f02 0x33616086a2812b 0x33403682030129 0x114016878d093e))))))))) (q (q (q (q (q (q (q (q (w 0x1c44222879b0832 0x26243ca83630692 0x137a016c0410066 0x88c21281bb030a) (w 0x25615081fd09f2 0x2543c087130341 0x147c29181e50f1a 0x1a8402083630692)) (q (w 0x17f43b387290eda 0x1c44016878b0542 0x1e6c01989890f2a 0x2562978419088a) (w 0x1df41c1807f1211 0x5d4133819305ca 0x6d410d8663048a 0x11dc2ea82570552))) (q (q (w 0x1e142d5849f00aa 0x3c28681a1047a 0x147c29181e50f02 0x1ee402083630692) (w 0x17f43b686d30ec2 0x1c44016878b0542 0x1e6c01989890f2a 0xdfc2978419088a)) (q (w 0x110c3c74055812a 0x5643be83830262 0x11dc15382d705ca 0x132425184690412) (w 0x88c25784250b56 0x2541bf805503fa 0x1e242fe876d0da6 0x148c0f2852f0832)))) (q (q (q (w 0xd8c1a485210a3e 0xa8402089890f2a 0xcc388802d0f16 0x58a02ac4450f36) (w 0x1bc112830d0766 0x11a41048487049e 0x12bc21285ab0992 0xff427e407f86fe)) (q (w 0x1e044b2807e812b 0x14bc2648477047a 0x1e54290871103ca 0x1e14016878b1312) (w 0x147c0208055012a 0xd8c01983490a46 0x8f43c0407f86fe 0x1e02066c2d104f6))) (q (q (w 0x120c23b823d069e 0xdfc03f8425019a 0x11143cd81e50a5e 0x1e2c4c487950e22) (w 0x15404a8785005a 0xd24291851f0082 0x17f203fc3630066 0x1df41ec813b0ec2)) (q (w 0x33620c8311012e 0xbdc1c683d312c5 0xa3415380cd0f1e 0x100c275849f0f22) (w 0x7942978419084a 0xa844c487950a4a 0x1e6c388802d0f16 0x15404a8785088a))))) (q (q (q (q (w 0xd24291851f0082 0x1fc3c683630066 0x114c36f8382819b 0x29c4af41038f1e) (w 0x25c3be813107b2 0x40c22185c90716 0x115c0d887910bae 0x1fc3c680cd0992)) (q (w 0x1e2c02a80950f0a 0x147c2908041005a 0x111401983490a46 0x1f22016c1e506c6) (w 0x1322019c1b10806 0x1560d880418806 0x1fe1fe82d30945 0x3362418477106d))) (q (q (w 0xfaa081c2b507d5 0x48615a81c705fe 0xa3209dc3e3076d 0x108c251415383ba) (w 0x10ec02a831a82b3 0x1e5427a878c82d3 0x112c3cc41758f32 0x6260d884aa8307)) (q (w 0x1ec20c9c02d04a9 0x34c0ac41a18562 0x7e20dac425067e 0x2bfc1474047808e) (w 0x2bf41678152838b 0x2bf416881c482a7 0x71e33b8272838b 0x24424b82290209)))) (q (q (q (w 0x756086844e8123 0x15a0eec15d048d 0xff410f41e582a2 0x2c042ec41eb858e) (w 0x128c201841283db 0xbb20fccafd0906 0x71432d805702a2 0x162421241c582a6)) (q (w 0x2bf4241828d0956 0x2bfc40a857a83ff 0xbb424685a88453 0x125c01685a88473) (w 0xbc41658836847b 0x8120a7c14f05d6 0x5b44724205906e 0xa420b6c5ed12fa))) (q (q (w 0x1124303424784ca 0x95616084aa849f 0x128a13dc33f05d9 0xf9c240427d8582) (w 0x148428f85188503 0xa4623b865a8517 0x2054150c2c105d5 0x142c0168694857b)) (q (w 0x124217fc37f095e 0x27ec0da430d805a 0x5820b8c4af02e2 0x15a0b0cafd059e) (w 0x252167c21905a2 0x103c26f409595fa 0x2c3be42d1884a 0xcbe1698482864f)))))) (q (q (q (q (q (w 0x2b6219cc7c70d39 0x201219ec6df0706 0x1704255434b87e2 0x1f1c0d88055092a) (w 0xa5c5458348869f 0x120c208840f05aa 0x13640884145828a 0x103c23780548223)) (q (w 0x1254363815e852f 0xd2420884350062 0xe641f186d7052e 0xda2018c1b107ca) (w 0x11bc1a48ae11516 0x57c13280690222 0x1a6403837f0232 0x9402680630af1))) (q (q (w 0xcba012c6510e8e 0xa4a026c24508e2 0x2bf404a82cd038e 0x2af425f406387fa) (w 0x1e5427c878d05ee 0x57e1e989f4812b 0x143c285835f0acd 0x109421184af044a)) (q (w 0x1e341f881fd038f 0x70c0c2801302be 0x17e437886990376 0x8963ca8a6d085e) (w 0x18ea014c0290f29 0x10bc53685430546 0x71c0c68784848b 0x4c122878d0dee)))) (q (q (q (w 0x6ec0e183e9030a 0x1bc411286990f22 0x88c31787990052 0xa8c2fc879514da) (w 0x1e3c3c5833d085e 0x8961b58498838f 0x15ac10c85950296 0x6c41f480550956)) (q (w 0x1d2c07587910806 0x3ae29e875d0e52 0x7cc09a803b01a9 0x1b4c35682e50fbe) (w 0x19a206ac29f0446 0xbf4379863701c2 0x1fb429884c3004a 0x354381872f0e9e))) (q (q (w 0x3040e1890b0316 0x251429e82230016 0x16dc0958658804b 0x1f7c3f68a1305ca) (w 0x1a9c3d687270da2 0x1a5c34c869b0f72 0x128c22b82a7004a 0x14f414f82230992)) (q (w 0x964a28425071a 0x17fc24d83750ac9 0x11cc23d814b0f76 0x1e341f88945004a) (w 0x1f1c222879901d6 0x239a012c7950446 0x10142e48a41077a 0x28fc02b83a30702))))) (q (q (q (q (w 0x132403f82650296 0x29b434783fd07e2 0x15c3dd880c80ff 0xfc4239847b0296) (w 0x1ca4412833481ab 0x35407283bd063e 0x88c059807f0ad6 0x11143cc853d0f8e)) (q (w 0x1fe1f88a6d0f2a 0x1ee435680ab0735 0xa7c11187250e5e 0x1b1441a40ab84ae) (w 0x18e43d980a90cbe 0x284c26186ed0602 0x95c055890f0a62 0x10b44be87890552))) (q (q (w 0x1e140128419083e 0x14f43c8838d00fe 0x11143cc80eb0f1a 0x29b4111829f0f8e) (w 0x251423d40258f2a 0xd3c02a87850f76 0xfc401284030dee 0x9442f380eb0f1a)) (q (w 0x88c3e384450f32 0x1e2c19e8a6d0f36 0x960e387950f1e 0x3ac3c686f700fd) (w 0x944317879b0f8e 0x1e3c3ca859309ee 0x94536822314d2 0x52c1a5407f8f16)))) (q (q (q (w 0x16ac23480c30412 0x7f4257850b1066 0x1e6c53483fd14da 0xcda054c37f088a) (w 0x28fc18f856d06ba 0x11c421183490296 0x13413280a908de 0x57c3c683f106fe)) (q (w 0x10bc5368a690f22 0x295a026c4450f36 0xfa437b88b3063a 0x1e64014804d0362) (w 0x29b4059829f00fe 0xcf43ca802514d2 0x2c3be878f0f16 0x25c012c78b0f1e))) (q (q (w 0x1fe119879a809b 0x24ea054c1790049 0x2ae13185b70022 0x1b3c3dc87270ed2) (w 0x1e4417280a70d9a 0x21443cc80310676 0xa8c05482230a86 0x94317877d0262)) (q (w 0xcf43c5804d0f2a 0x108c28089b68153 0x943cc80310167 0x3d2061c33d009a) (w 0x104420784770e22 0x126206ac4a30906 0x24c46c807308ee 0x6141f6837f04f2))))))) (q (q (q (q (q (q (w 0x1e641ad84cd0f1a 0x1ce2ad879107fa 0x8c1ec88e1032d 0x99415580688127) (w 0x12ac208834880d3 0x1e341f680690dae 0x1cec32686a10126 0x3542b5846f00e6)) (q (w 0x1e441fe877d0262 0x512049c7990062 0x15c1c2811104ca 0x1242070c2d305aa) (w 0xfb4072c6d70282 0x11bc215835b0f1a 0xe1439880e10ad6 0xb4c17280570d9a))) (q (q (w 0x4c404982a705aa 0x1e6401887910efa 0xff407080d48127 0x33c052832a81ab) (w 0x8c1ec831109fe 0xdfc03480e4814b 0x1b9c052406987da 0x8bc39d87390c9a)) (q (w 0x1e34049835b0442 0x15ac237806909da 0x1e44061849f01aa 0x1e543c287990062) (w 0x1343be8131004a 0x1e12034c33d0f16 0x2a43cc80310166 0xcf43c5804d0c5e)))) (q (q (q (w 0x15ac0394093804a 0xcdc18180d30946 0xb940e182a70026 0x1b4c35083ed06fe) (w 0x1c94397878d0e62 0x127c52a831f0132 0x1e141fe809309da 0x1a411187990062)) (q (w 0x18bc3be81310152 0xa8c0128795009a 0x134549833d0f16 0xce43cd40138f16) (w 0x4e3c08013004a 0x2bf402a82cf0955 0x1e3a012c1b10806 0xc341e24031864e))) (q (q (w 0x293c009404d86fe 0x16e02d877c80d3 0x1a43c58013035a 0xcb422b82248027) (w 0x20ac38386e30d96 0x1e341fa802305ee 0x13dc3c883d5018a 0x1ce16081c480d3)) (q (w 0x24e13f810b0ed1 0xd242238375092d 0x11dc2558411081e 0x24c15382ed0cb6) (w 0x29c0c78425102a 0x9ea049c27f071a 0x1e6409f8811027a 0xe340c7809300d2))))) (q (q (q (q (w 0x20543ca8791014e 0x1a63c0827f0026 0x4c165865b011d 0x125c37288248127) (w 0xd240c584470b76 0x15ac25481c1020e 0x196c11b8411081e 0xbb425584830436)) (q (w 0x1e34011824b0126 0x100c1dc827f102a 0x1e2412b80690362 0x2a5c009878f00e6) (w 0x13dc3cd853b0b26 0x12aa049c7810f2a 0xcfc1ba84390172 0xf9c3808499092a))) (q (q (w 0x2660d88403102a 0xe1409e802d092d 0x1e6440882ed067e 0x1a40d880990126) (w 0x1e3c039878904ae 0x1a654b8013102a 0x1a4039c1eb0f09 0xb82034cad30026)) (q (w 0x108c17f409380de 0x9fc2df40a58f32 0xfc0d887908153 0xdac3c4806d047a) (w 0xcb415382c10846 0x89c37382ed0f32 0x130c0e1872d0436 0xbdc3f783df0496)))) (q (q (q (w 0x4c3c684f90046 0x9fc3ca879b0a86 0x19241a086ca8167 0x1c94396870509c6) (w 0x95c1ea838d0bae 0x1f6c322801c8173 0x20bc02f841d0cfe 0x2e447684c305fa)) (q (w 0x1b401f82b10566 0xb6c27b82bd0f12 0x29c13f879b0a86 0x1e3c3c883d5071a) (w 0xb04114828e80bf 0x33417640b995fa 0xfc0c782a70846 0x2e43c4806d04ae))) (q (q (w 0x29c1c6805f0f32 0x9fc05980990f22 0x1e3c3c086df0efa 0x1a400988150f2a) (w 0x17e569801300e6 0x50a034cafd04a9 0x2ce10382b30562 0xa9c05980b10f09)) (q (w 0x23b426182fd07d6 0x1a2c35687290fbe 0x1db43b384250d82 0x1e242fe81fd0ec2) (w 0x56c01488890542 0x2a5c3be8543054a 0x10bc00982db0f2a 0xbb414881fe8167)))))) (q (q (q (q (q (w 0xb040a986b10b2e 0x12ac18c89408173 0x1c04189833f11a2 0x1e3400283e70dc2) (w 0x13dc115826b121e 0x163c881b10806 0x1e3c3c6811b1269 0x124419f80be8187)) (q (w 0xf9c1bf87010932 0x1ca400287990186 0x6c439881290dfa 0x17f43c887610ece) (w 0x1e3c062842f0712 0x1e5c20b4005853a 0x35c09e836b067e 0x225a05fc0131022))) (q (q (w 0x1ac439d82ed0d7e 0x12bc2b584711182 0x2fc1bf85ad0b52 0x14bc29d8a031022) (w 0x2e43c48257000a 0x1e540f5878504fe 0x2cc062842f0026 0x17c3c0879b0f1e)) (q (w 0x1e4438386ca817f 0x7fc22b81b1130a 0x9413b87908187 0x1e2416080c30e3e) (w 0x150c3c7842f000a 0x1c0445c4005854a 0x1e440d281b107ce 0xb1c139827703fa)))) (q (q (q (w 0x1e34002878507fa 0x2fc2a182a50c76 0x1e6c3c7842f0166 0x17c00987950f02) (w 0xf940fd8494800b 0x1e441f180258362 0x1d9c2fe841909e6 0x98439787290c9a)) (q (w 0x103c23d80548167 0x9421f84350692 0x164c08e402587c6 0x1c2c0198790817f) (w 0x1e42061c78d063a 0x33604e80a707ca 0x4f419f82390905 0x2044211813f02e2))) (q (q (w 0x17f2067c0130f32 0x1c9c3b184bb12f2 0x9a41f6838b0d6e 0x63427680c3031e) (w 0x2fc067849f0baa 0x95c3c0827f0f2a 0x4c05c8789053a 0x6435d40bf819a)) (q (w 0x634061826906fe 0x280c06788110baa 0x33405f852f0a76 0x9fc05c878904ae) (w 0x1402f80130f2a 0x1cc54b879b0f02 0x158c00240198026 0x1a7c34084f280e7))))) (q (q (q (q (w 0x2ba05cc02304fe 0x108c242849d0166 0x14b40c282270f32 0xc6c01180b9037e) (w 0x1e542a1878d09f2 0x1e44212827f054a 0x1da2059c261004a 0x2fe15382c1152a)) (q (w 0x202061cafd0519 0x95c0e5839501be 0x73405f80c30f12 0x1a843ef81ef0662) (w 0x1c9439787b90d5a 0x33e11385d704fe 0xe0435b84ef0935 0x9fc19f80bf02ba))) (q (q (w 0xe0437740bf87da 0x99435880570692 0x12ac239847b08ee 0x3561f684250946) (w 0x1714208840f0c1d 0x130c17980bf01aa 0xa942a184f7019e 0x9840128791019a)) (q (w 0x2cc1f680a507da 0x18d2012c0130f2a 0x9a445f82590eee 0x1c9439787b90d42) (w 0x251452a818d09da 0x9fc06680250baa 0x1e543c0801305b6 0x9cc0d189b6804b)))) (q (q (q (w 0x29600982c707fa 0x2042d88393120d 0x8c36d863904be 0x6f4376803b01f6) (w 0x1ab4113835103e6 0xec31c40818d42 0x74c10781f104be 0x18d43bc87770de6)) (q (w 0x1cc425386ad0102 0x1cbc39484210862 0x295427681fd0e4a 0x61404e80a5093e) (w 0x181413982750f12 0x943c283fd058e 0x642a182a500e6 0x17c00287810f36))) (q (q (w 0x1600982db0f2a 0x128a00cc43f0ad9 0x96212840f08f6 0x1202fc1d307d5) (w 0x1ce009833f03ba 0xba2040c4710611 0x4c23b823b00e6 0x31c3214005800a)) (q (w 0x3e417e8637075e 0x73c3d883eb0cba 0xa1c49581d103a6 0x1b04094868b050a) (w 0x1bf43b0876d0ed6 0x95c217829b0bfa 0x10c402f40a58a86 0x1ae4361829b050a)))))))) (q (q (q (q (q (w 0x77419f405f8d6e 0xba40a688168167 0xbdc2f940bf85d6 0x120a063c42f07be) (w 0x4c0028073017e 0x1ce2018188800b 0x33647289ff0ac9 0x1e07980070ca9)) (q (w 0x18044ff851f0ac9 0x2462248090819f 0x2fc241848b0c05 0x1df205fc7c705d6) (w 0x115c243892f01b2 0x251421284c90116 0x22e3e380550c06 0x1df404980eb1491))) (q (q (w 0x179c12b808b04fe 0x1e043cc87850f22 0xb0415387950f12 0x1a743c782cb058e) (w 0x1594290806f0436 0x33c02a860113fe 0xcfc0ae82f10482 0x143e38445017e)) (q (w 0xcfc05f406f8026 0x4c002806f03ba 0x14319878a800b 0x1440e878a8027) (w 0x22e0bc878e80df 0x113c2e4834502dd 0x5bc2e440938746 0x24e04983470812)))) (q (q (q (w 0x286a05fc42314f5 0x56206ac423095e 0x75430140d9884a 0x132206fc9ff0c02) (w 0x38621180d904e2 0x39611181e310a1 0x25f4187817d05ad 0x3841e885d712e6)) (q (w 0x36409287850f22 0x1f1c21184c908ae 0x14441a440eb884a 0x12bc06a80eb08f2) (w 0x1b3c38288df0f1a 0x132415382e50d9a 0x394212842301b2 0x35611187c70f0a))) (q (q (w 0x14049c09301c1 0x108c0aa40d987fa 0x2a64156872e81c3 0x14bc4cd83f901c2) (w 0x3644be85ff0f12 0xa7c09c82230f8e 0x295a06cc0050f2a 0x1b4434d81bb09da)) (q (w 0x215c153818505ca 0x35434780d910c6 0x88c3c78799084e 0xa7c00281390f2a) (w 0x1df43c58a97156a 0x4c0c1806f0026 0x1f1c04940d580de 0x2902049c00507fa))))) (q (q (q (q (w 0x1dd206cc4230a02 0x1ab432481ef0f86 0x1cb417e8301094e 0x2a644b187250e5e) (w 0xfe406c849f09da 0x17fc3c4852f1336 0xf441c6809312fa 0x109c3ca87c70f22)) (q (w 0x15bc52b4093800a 0x24c431885705a6 0x88c3c7879914d6 0x1a3c3c58ab5053e) (w 0x1df454b806f01aa 0x24e3be80970026 0x2c3c780130305 0x1e04049806f0f16))) (q (q (w 0x11e418c83cc8027 0x1e42037c425073a 0x293c00940938806 0x4e00981ad00b6) (w 0x1f94396864910dd 0x1bfc3d7882880b7 0x4c3c540d590de 0x4c0a787988027)) (q (w 0xb2c102833e81b3 0x1ef4203856b0906 0x1804301852f1336 0x293c3c087950f8e) (w 0x10a40fe40e18026 0x38416240e58532 0x5243c480e50f36 0x143ca87810f32)))) (q (q (q (w 0x36652780d90026 0x1f1c36f809701bd 0x25e06c8593000a 0x25c070c62d0f35) (w 0x266a04bc0d9000a 0x3663008165087a 0xbb4255811903c9 0x3ae57e82c102c2)) (q (w 0x3ce21387c30835 0x7e40f681e10ca9 0xbb43fd8151051a 0x3ae1608afd01d6) (w 0x6ac44780d50f19 0x1e3c174833f0592 0x143ca844b0492 0x4c53f817703d6))) (q (q (w 0x35437a80de81ab 0x1f1c002878114fe 0x1e1413f894481ab 0x1e4206fc0d90f32) (w 0x1ef40db856b0082 0x1e143c7840704fe 0x14bc301844b1336 0x1df406a80df0c02)) (q (w 0x4c3e381eb012e 0x2142020c795000a 0x1e64113878504fe 0x1e543be80d50082) (w 0x1f1c300852f012e 0xcfa020c01303d6 0x35617482f102a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4739395658645471614633780871412543817129418756),(2,15301853280),(3,72241361272592638654390301),(5,5704785945),(6,309514329482587029066072956953),(7,1499176),(8,57728051781671),(9,15302393982),(10,321044594821625692974093784932372893589709044523966476),(12,8892303538159262892128),(14,89464347826476211411034129),(16,129660873150806793201623057),(18,129205367980134),(19,139104395731046),(20,125354594082857),(21,8892393620596365582438),(22,132507057758304),(23,72846525383884975231213664),(24,14228324417),(25,968391031161602144),(31,20937288260361634355585152394927202329),(32,1139536058506862637),(33,1085498367449604297),(34,8892398118149216018528),(35,71334150421572197374328861),(36,112159850864685),(37,112159648751645),(38,72845971959038167060127840),(39,33852284353152725176008720),(40,72844901912763455643836512),(42,1126030763155767392),(45,32644797613791066267918365),(46,85837127663791151786467345),(47,6308138890486054925971786110836752),(48,139104999874604),(49,842273745968021549),(50,99135754527523827993550865),(51,126940162754778232313184264),(52,1108007567077367934),(53,131955422724237),(54,138550947848237),(55,8080642288715654217830),(56,8892375604549393973344),(57,1126018117094326368),(58,114911918555281),(62,589390163537059698116874897606029726785565),(63,8322416736),(64,72845197092189985708163168),(67,139103590342758),(68,255046176052557030302132092969),(69,688172),(70,75566940541929766277071035),(71,106114684026908),(72,76472232773917459490799644),(73,16576921686),(74,107606942758602791421911081),(75,1026904836136558637),(76,7933005281331537248284),(77,4056942485205441052270080718987286),(79,93696104703966974746763283),(80,292180448849430019954954149907),(81,84628054252212832893640729),(82,170157966688074355305910345212479806840848),(84,2292179710789637620600347480629273),(85,484613600615804320546731400404387580157974),(87,107599010086637867270250537),(88,1107989974219956326),(89,869299742785388640),(90,4888635187877217166837695361368160),(91,972891879459520607),(92,10957757833086920630297),(93,118210252169363),(94,8412670153101735731229),(95,8892348575254779510886),(96,89464680070537568997154854),(97,104466155389054),(99,309517654545099812706355224601),(102,76473782543654718807695405),(103,9335178533161311961133),(104,115457101777677043888513079),(105,16845996158),(106,106114684272668),(107,564561110403904761448157061200),(108,139105000103964),(112,16912359521),(114,309516143387879329917827358749),(115,120407194820636),(116,125902470914157),(117,596745436506224684736589439004),(118,15532599910661183987767),(119,84628017489329626034675720),(120,1135037413527871533),(121,6896281737849594580219826469576708),(123,5940563244048148340765),(127,41875306751841278784181130109502791750),(128,2535551293663022493948916749541401),(129,52174774963043871869655090817893900304),(130,990879889287643164),(132,84627943648310134728548377),(134,1080994217999425581),(135,12544240887017079742541),(137,106115624296617),(138,132504104689847),(141,109961364054101),(142,16107151404),(144,427415756497317298380640918503842390450192),(150,1067482317256614032),(155,76170222526791708387541021),(157,71637267518374519974199392),(163,495213798372694265907747594281),(164,132504104689817),(166,106113677910112),(167,1085473623337058332),(171,68628616563011850228200275941207121955),(173,106113677860960),(174,106113677795424),(177,1108014715043799142),(178,16980517084),(180,5071211539351892587326175722651744),(181,14832328849),(182,1139516821416140845),(184,72846562187290133308358758),(185,75566940505900969257918627),(186,131956697792617),(188,1744940),(192,4888645092304410363104644838506592),(201,9298226491620458233901),(202,30830265051100523125858338),(204,21103685198273035725521273528028381229),(205,117657945448533),(206,76170222679938286517657629),(207,855784546259722390),(208,47189459988046328076905912989814857744),(209,100616522457190),(210,100617059360870),(212,783718705347706983),(215,1085473624411021408),(216,122609975935072),(217,76473302905780354835333222),(218,8892249483964524249190),(219,29319661241960341291900953),(220,124825649640847370432765997),(228,94902964501756147803594765),(235,85837312243827926678839308),(236,139103926198300),(237,427412266665259512823777056977336614010909),(238,106114214666336),(239,215427259092146402988661293081),(243,68614657812426118185689251),(244,76473413518691355457224749),(245,12953510014),(250,7969961828124573556832),(251,8892375591354717569120),(252,8781505965829687066721),(254,37782732347150489803399209),(255,1080985969111818366),(256,16107167869),(257,309515538814266547860433903657),(262,1071984266945118310),(264,120409073803309),(265,14020088501503722627132),(271,135252883783863),(280,7969961829223414095968),(282,8892393618947635019872),(286,72846562281873971820626016),(289,132497661468757),(291,9224358431288323981408),(293,49350124912141942523934099249593393177),(295,139104059392028),(297,1080961228623568941),(300,216057726263300),(301,15237542083521893818387),(302,108202919607636519910039593),(306,122610244370528),(311,1085459875615940633),(318,9224480053217946198142),(320,67405658201323344516604000),(325,8744815164408538407014),(330,8892299027961089384550),(343,12581102844469347541017),(347,381137354393213383361074151707152497188886),(348,16980336736),(351,72846340893919642593206417),(352,106115691405438),(353,532372554610990411323010080871),(355,106115691372670),(356,106115691307134),(357,106115691176062),(360,8670870525836885016672),(364,7047494005754975993983),(366,8892235959972576501900),(367,106115422937132),(369,1085496718182187110),(371,139102516633696),(375,8892384597999451160672),(383,72846562254848526906081376),(386,905329640255725664),(387,8892393620596902600849),(388,8892402610753190043744),(389,68916889258322026468835528),(395,3763523139640452431888),(396,118210990497894),(398,13423403111),(409,132504104689760),(415,106115691053182),(422,1531272257522516045),(425,126941195970631135958433804),(426,8892393603553935302752),(427,1085498365570261137),(429,108202919603130170765549609),(432,14966800539),(434,1531292598890332245),(442,114912724066400),(444,132505178579040),(445,114912723607648),(447,132505178546272),(450,132505178087520),(451,72846193315463453087678560),(452,37782916751536983824900121),(459,990910129817288800),(464,31132533358967079024533529),(467,1032479775422526787216770146329),(469,314470019238978642115173998633),(470,8560307181928007909478),(475,71637267518375069864337608),(477,132506789388390),(479,1076488965479981159),(481,1022569908321459731210250272790),(484,74356907868128918665347224),(485,132507057823788),(491,309516445619293715474004942877),(493,15369789542),(497,119311441764448),(499,119311441666144),(502,119311307448416),(503,119311307055200),(504,119310501748832),(507,977397680794959969),(509,855784546192654486),(510,16577388670),(512,15772442726),(513,16577650814),(519,16846250110),(520,16846119038),(529,132507191197798),(530,16576921702),(537,37480611550193828399513628),(538,121510733455456),(540,121510732496924),(541,9076870068534930620518),(543,121510330736736),(544,139103053717600),(545,121510329843740),(546,16980516960),(547,121509792972828),(548,139103052759068),(549,16980517077),(552,1085498916467212390),(553,9298154428528259072029),(554,1085493419445952713),(556,32040113316027771239383056),(560,16980344876),(562,465527381835863706676182555875416408768528),(564,9076870068534930358374),(565,1071984267951915110),(566,122610245099616),(568,132507191599230),(569,131403384602726),(570,122609976205438),(572,122610245099646),(573,131407411134566),(574,1004422578033639521),(575,16912474209),(576,1004422578033639551),(577,130856783429758),(578,9076870065234516426854),(584,999920078052524128),(585,132504104657049),(587,999920077515260000),(589,990910679237263456),(593,1126035162746306686),(595,15237474508084322050083),(596,1080995317913337959),(597,1126035161672564862),(599,132506789159014),(601,128108474212454),(602,1049464070926041191),(608,127243427466073787706548292),(610,128106594902118),(612,1126035162746568830),(613,108203546837467422681276486),(615,16577650790),(618,1080995317913337983),(621,1004398384079945824),(622,75566940604991156847100007),(626,132504104656992),(628,108203546837467422882717769),(631,126038671115041117970366509),(633,84628017435286430506229768),(636,125357748199465),(639,812120101642940573180854738952),(641,1062975419899781222),(642,7969961824275611672678),(643,869295343665283174),(645,8892402629995179851872),(651,16980517093),(652,8781695138458540515430),(662,89464237222579010602868744),(677,8892402627798036660429),(680,16980467756),(683,8892235973166782791776),(685,14362271847),(690,8855504637150434525229),(692,963870936511217766),(694,8892321554207039815776),(715,8892199942721368752172),(739,14020088501504192249901),(751,16913399873),(754,74357498213481072429416550),(763,462835528564917175901534564938796434063364),(765,15385147560759407583300),(783,93696436957031684169343001),(786,1040449),(788,1876008),(789,37782916828106975731023932),(796,218255339962372),(798,220459195646028),(799,16980599013),(800,596757225082605056390727516256),(802,3481897),(804,3514709),(805,1126035161941254363),(806,3547417),(807,1860051523867394098),(817,15237542083521692524599),(818,544759813796547567840174211168),(819,15385147566806519881757),(822,15237506060223909740586),(823,65289927305008105422782566),(824,139102516748384),(825,255046176495278888071161331753),(830,6287802011520527106848753769906180),(835,3416349),(837,3547421),(838,100067236446375),(839,125355601059885),(840,1896080320886358066),(848,3547433),(850,16980516908),(853,9335133490567162150957),(854,3547437),(855,3481959),(856,106114550341728),(857,15385052987366256058373),(858,314463369556517323109019361288),(860,3449143),(863,3547447),(864,3383611),(869,12617996332616766644249),(878,2875719),(879,1253404),(883,3514697),(884,309514329482587028515377618969),(885,40047456028082842217908574889962569824),(888,15385147562958698946589),(889,216061149134924),(890,1744936),(893,1022571721747150178252203802646),(894,3449173),(896,8191327256760424734816),(898,3383639),(901,3800421132487614603289),(904,132507057733676),(906,118789506040538483340779602),(910,1572991),(912,3514721),(913,11437553315291949621286),(915,3416421),(916,3449189),(917,72845898158551074480111712),(920,3383655),(922,3449191),(928,34156213151735780934524969),(929,38387564200851425303306281),(934,125732454532875654873292825),(936,31133566493744192247332914),(939,767561209928672056132652630020),(941,812119194395164532798566768648),(943,85837127663796649344606227),(945,3416445),(946,596756015640326151694317305952),(948,93694961032856553415655449),(951,3383679),(952,11584834534455804010531),(953,135803109433446),(957,442408),(961,27203635112165480195047428),(963,8117553798962057125984),(971,596758433971562711919709511848),(978,1384594),(981,106115624149088),(982,3416405),(983,3481957),(985,32039338390617948640468996),(988,3383607),(989,139103926198368),(990,4058770141607484645417),(995,16980598910),(998,11585127268431583174698),(1000,1876114),(1002,16980467941),(1004,6368939081806831248420678647652356),(1005,3911115109377417396240),(1006,2548009),(1007,90673421238057828771667985),(1010,13134568225872584286281),(1012,1876121),(1013,1531271707766587417),(1014,107606942200102011802394629),(1015,309516143387771241327747211289),(1016,106115624018016),(1019,106115691405456),(1023,596757224824436216000735395936),(1025,2679063),(1027,8892321552557503938656),(1028,596754202436073183732005273696),(1032,132504104607788),(1033,1107991623756079254),(1034,106113677393948),(1036,16980598988),(1039,16912474225),(1041,1004424227301081185),(1043,8818030112624548962345),(1044,1603338098971418697),(1046,11437553315291949621270),(1051,132504104607902),(1059,122607426191521),(1063,89464311009555305910837273),(1064,32644797613768524266078249),(1065,93695551328666912121307177),(1067,118209782268057),(1068,93696104717478324525719593),(1071,250093207523047756379608817689),(1072,84627943648310134728556569),(1076,106393699810843989130215456),(1082,118209782268051),(1085,13208440776058035019846),(1088,16624427273292065200537604),(1092,37782916828106975730958387),(1097,1126024166086688951),(1108,1531274456680013849),(1118,118210252169378),(1119,89464347826474012186451973),(1120,13208364209366676987945),(1121,13208440776058035019814),(1122,360476),(1128,13208332683067693391913),(1132,117658348617879),(1135,15385039474368619126857),(1137,257522057164194992526507319301),(1138,16980476091),(1142,1603340298196131885),(1147,84628054252205136177995793),(1153,89464347826477860678475781),(1159,1603340847951945763),(1163,3726688208735562776580),(1170,1126035161941237907),(1171,1783460091014864912),(1172,1896074823731028036),(1173,85837127663796649277497369),(1175,232759024658453856363122933785),(1185,10920936402533539455001),(1193,7261360160768445546277880891457540),(1196,139104127590618),(1197,130307900006554),(1198,84628386433218299480481817),(1206,2393542227604802178607948161531912),(1209,103367511432038939215175750),(1210,71335183677961896250147016),(1214,16980345019),(1215,12544736298369857265689),(1217,10330901809199625478152),(1220,132507057823962),(1230,12544348967910376710169),(1238,9076667379610173989008),(1239,11437553315291882373142),(1241,1603343596999467109),(1243,1745058),(1258,32040260867454665727688722),(1263,1107991623756079270),(1264,12544240882069076066377),(1270,242662544862056434120058617881),(1275,12544348973408136634436),(1277,1085498367650930864),(1279,16980590797),(1281,138554573095021),(1282,11437427216151650689062),(1283,104465886756966),(1303,1126035161941205139),(1312,1327257),(1318,1253460),(1319,1384601),(1321,1418698760385085490),(1322,13134644787066249257001),(1327,16107167841),(1330,13134550210374361849861),(1331,109958210052137),(1334,1253420),(1335,1876012),(1344,1196072),(1346,360488),(1351,132506788896870),(1352,1327132),(1355,360472),(1356,1603340847884836905),(1357,1603340847951962213),(1359,327704),(1373,16577388646),(1380,327708),(1384,688168),(1385,1744924),(1386,1745065),(1387,1384532),(1388,688156),(1390,1876181),(1392,1053962173867958469),(1398,1108003168359571608),(1405,12618577296968697438233),(1406,16845856894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x37e12b89270cf9 0xcfc1b588690905 0x92428683570b56 0x19b415887da81eb) (w 0x3d43c180a50ad6 0x24ac3c683010072 0xd944fb81d7021e 0x1bf43b083dd018e)) (q (w 0x1d7c3b587210ece 0x150c2fe876d0d16 0x2b4415284290266 0x1e043bd824901aa) (w 0x25c3be80410f36 0x1e540028013093e 0x1e2416081128073 0xe600987810072))) (q (q (w 0x1e24253863901bd 0x27c45f821b01d6 0x9fc0c68851003a 0x13b40f587850baa) (w 0x209c0fc409f8f72 0xb0408a828f0f0a 0x27c072878915fa 0x2954392872f0d42)) (q (w 0x1df43cd85430072 0x25c00980050f2a 0x3843cc40398082 0xe600280410072) (w 0x2a02020cafd04f9 0xb2c2648823145e 0x1430180cf0946 0x4c01386ab084a)))) (q (q (q (w 0x6d204bc7c70072 0x9244fd85ab00ea 0x1e0401c8423151e 0x18b400240758026) (w 0x1d43cc80970f36 0x25e013879880eb 0x25ca04fc0390026 0x73c18783d108b2)) (q (w 0x2fc144843b0f22 0x51c17e87b3095e 0x222421184250fda 0x1d8436086f10e0e) (w 0x1db435687df0dfa 0x1274261890f11da 0x1d9c39484bd0b5e 0x150c15284290bfa))) (q (q (w 0x5240148789149a 0xe40098005029e 0x1e6c3cc879500ea 0x25c3cd409f813e) (w 0x41204bc0390026 0x47c42385a306c6 0x74c241837701e6 0x55c18082fd006e)) (q (w 0x7cc0f782cb036a 0x1ab437e87290982 0x86c41b824d047e 0x5c43b0876d0ece) (w 0xf740a385fd095e 0x17e403685430486 0x109421180410f12 0x1e54002807515b2))))) (q (q (q (q (w 0x1df404b80130072 0x55c0804037813e 0x1db43b386ad0e52 0xdc21485fd0ec2) (w 0x108c020878900da 0xe42128013000a 0x17e404f877d00ea 0x1e643ca80970a86)) (q (w 0x11f434681b2806f 0x128c26482cb0592 0x27fc067810d0aca 0x109400287c70c02) (w 0xdc2c981ad0072 0x1e6c00981eb00ea 0xde01b80050c5a 0xe62a881d90c05))) (q (q (w 0x1d6211881102e1 0x11a204bc40709b9 0x27e212840108f6 0x24a052c0371509) (w 0x24e13f84dd036e 0x32c3c8809d00dd 0x1be1ee813312ba 0x1ee43d686b30bed)) (q (w 0x16403786790cf6 0x109425582a7067e 0xf7442f878d0126 0x1e3c203827f09ee) (w 0x2a5c01c87990f0a 0x143ca80610692 0x180c2a881eb0d4a 0x1f1c009803713fe)))) (q (q (q (w 0x169201cc79b014a 0x13b403a406188e2 0xdc009879509f2 0x2fe40880d480df) (w 0x2a5a06ac2f70bf5 0x1abc4a940df806e 0x1adc35d80d50d66 0x9fc0c688530ce6)) (q (w 0x1e6405f801281ab 0xc37940bf806e 0x1d8c35786d90426 0x1aec1c783130002) (w 0x19cc04480d50d6e 0x1e2414e825710a6 0x217c1ee82a70582 0x6342ea827f001a))) (q (q (w 0x104423c84aa8003 0x417440038806 0x1e5442f878d00ea 0x1bc4088039000a) (w 0x1e640f5878504fe 0x29406f8013006e 0x18b401b808b017e 0x1e3a000c0050072)) (q (w 0x1e42002c7990896 0x59c4a9400d95f6 0x1b1439a86911482 0x299447685450fb2) (w 0x13b42e6849f1532 0x43ca80c5153e 0xc4c40180ac8027 0xa1c468838d01ba)))))) (q (q (q (q (q (w 0x1cc412d864f04da 0x4c39287b90d82 0xa642e68795093e 0x63400082b504ae) (w 0x52009c0c5153e 0x97402d81c90aea 0x1c9439687330d82 0xad4009882911be)) (q (w 0x1e243c2829904ae 0x124c24f84ed0486 0x2a7c01380050292 0x4312878b0f2a) (w 0x2002c6df018a 0x4843ca40138c46 0x4c3cd40158002 0x762002c799000a))) (q (q (w 0xde0b280d90bd2 0x45c16c805301ed 0x92417882e902da 0x1e2c01b8781001e) (w 0x2f201cc79b0c4a 0x112c01b8039035a 0x188c00280010f36 0x1f32002c7990002)) (q (w 0x1fa01bc2990f06 0xe5c2404039800a 0x201c2488ae1029a 0xbc1f680f10a3e) (w 0x41bf830906aa 0x2017c005088a 0x140d740538e3a 0x12bc15f850680b7)))) (q (q (q (w 0x543c6878507e2 0x23b426182f305ee 0x1b0435687290fbe 0x22243b0876d0ece) (w 0x150c21785c703fa 0x17e40a4806d0f12 0xe43c080290f2a 0x2934002805b0dbe)) (q (w 0x23a00ac0530efa 0xa0424d40298492 0x8f401680f1024a 0x15ac10d85a905da) (w 0x17e400087bd10a2 0xdfc02980390a86 0x142a02dc795000a 0x64c223843908a2))) (q (q (w 0x1be00280390bf2 0x99a03ac2db056d 0x1afc39380750156 0x1b2c38787070c9a) (w 0x29c03787ff08ae 0x12bc1c387910336 0xa43c0826f00b6 0x139440a87850ba2)) (q (w 0x31401c80010f2a 0x141bf8053002a 0x15ac068878880b7 0x13418484570666) (w 0x20dc3b787810ef6 0x7d43b085cd03fa 0x4dc2fe838707ce 0x17e402d82a5085e))))) (q (q (q (q (w 0x401c87950a86 0xdfc0298015018a 0x110c403404d800a 0x23443c2405b902a) (w 0x1b6429183131126 0x14542bf86f30b52 0x11b44db8ae103ce 0xc841dc8399072e)) (q (w 0x1be1bf83ed0922 0x8643de819f0f09 0x16a44db88d90ad6 0x20dc037848101e2) (w 0x1244398814d0d62 0x10842188725100e 0x17e40fe8a550832 0x31400087950a86))) (q (q (w 0x1e041f6837f002a 0x1e3c02d82a5005e 0xe40028053009a 0x6421a8450805f) (w 0xbc2ab872b05fe 0x14c026878f07da 0x250c3c04019800a 0x139401486a10f0a)) (q (w 0x13ac3f283d70e5e 0x42418b402f8a86 0x1b2c1fa80b6809b 0x1d6c1b5804d0772) (w 0x1c1432686e7065a 0x1cbc396801d043a 0x130c125852d0e4a 0x1e143c084f90046)))) (q (q (q (w 0x139440a802904de 0x46c01782f70a86 0x643c680c5074a 0x1401c801500a6) (w 0xa9406340298f2a 0xe43ca85430052 0xa600c878d002a 0xa456b402f95b2)) (q (w 0x8c441b81f6809b 0xf8c1cc83970616 0x2842ba89d480b7 0xf6418884ff06b6) (w 0x1e24253805b0f22 0x108408a87310dce 0x1e14392872d0832 0x1fbc0118a5503fa))) (q (q (w 0x13ac0268781096a 0x43ca849f0b9a 0x1e340028053002a 0xa94014878f0032) (w 0x1e5a026c039005e 0xde40a686b1106e 0xf8c1db830b0ada 0xa9c0d1827280b7)) (q (w 0x1e243ab87d90f0a 0xbd417d89b702c6 0x1ab439487df0986 0x1d843b687670d82) (w 0x22241a486b70942 0x10fc27782030bfa 0x133c02d8419086a 0x5400085430732))))))) (q (q (q (q (q (q (w 0xe401782a50f1a 0x2b543c084f90f2a 0x14c014878f009a 0x13ca002c019000a) (w 0x16e38780538c9a 0x8c05780530e5d 0xbd4315405384fe 0x874232406f8862)) (q (w 0x7402d85b50942 0x2e405380530a5a 0xf642e7802304fe 0x150c00082a500de) (w 0x15a44db401d8f2a 0x1e4400e8785018a 0x13e400a802f000a 0x13456a87810072))) (q (q (w 0x643c680290f1e 0x189c00040058f32 0x85c26a4015800a 0x6628c828b075a) (w 0x20641ba83670121 0x1124127860312fa 0x1e2c00a88150f36 0x200ec0010c4a)) (q (w 0x76002801d0c42 0x119a014c3e70cdd 0xe3c06e83130dba 0x198c143887b0c16) (w 0x174436087310ede 0x127c000857104ae 0x1c944d9402f8f2a 0x14f419083b9005e)))) (q (q (q (w 0xbe3ca8299000a 0x1b1418082fd0fb1 0xe341ea80ed0ea2 0x127c0cc802f0f22) (w 0x43ca80050a7a 0x7414c877b04ae 0xa42e28600805f 0x6626280010032)) (q (w 0x12843d687150db1 0x27b435b8463062a 0x1e543b4892f03be 0xa61ea838d0002) (w 0x1dc41e081cf0329 0x1b0438289af0f9a 0xda01cc5d10f72 0x1e9403d891714a6))) (q (q (w 0x1fac1a6841f0602 0x29c01c86f91152 0x643c8838d07aa 0x95c14c802f0d56) (w 0x1eac153816d0f12 0x1e3c5278a9f002a 0x1e2c00285930f2a 0x1e6c00e83210c4a)) (q (w 0x1dec2e8800f0f02 0x2f200cc6f50002 0x1d0c3ca402f860a 0xb6201bc0050002) (w 0x1fc417882530416 0x17a426a403982b6 0x164c00080cf0432 0x1f74391404d800a))))) (q (q (q (q (w 0x1400087950182 0x33c2e283c880a7 0x133c0298185090a 0xa43c883e70632) (w 0x95c01c877d04fe 0x1aac1908283056a 0x6b40178785006e 0x164c00c878f003a)) (q (w 0x18943c58015000a 0x256a00cc79b0002 0x2394066812d02d6 0x643c485ed12fa) (w 0x1e2c3cd80050b26 0x19c200cc0010c4a 0x143cd80190c4e 0x1400086210002))) (q (q (w 0x6e43d982868033 0x1e242dc842d0532 0xa9c0b689e1075e 0x2a7c47187ab07be) (w 0x1e043bd81911592 0x15c417b859302ea 0x1cb432486c1093e 0x189c39287311186)) (q (w 0x643c6878f0fca 0x1e6c3ca80050a7a 0x7600086250f16 0xebc05e838f0865) (w 0x1e240dc885713c2 0xdb419185e313be 0x89c3a085950f0a 0x6143c8801d035a)))) (q (q (q (w 0x132c46184e90c4e 0x1ca439886490e96 0x127c3f287250e5a 0x18943c5853d0ae2) (w 0x142c981750002 0x643c6878f05ee 0xdb41a9401d8f2a 0xdc40334029885a)) (q (w 0x40c097822d003e 0x72414281d30052 0x1e2436282570532 0x1eac3fb82a71252) (w 0x545648a9f03ba 0x1e2c29e87810ef6 0x164c0ba80010c4a 0x1e343c782f7000a))) (q (q (w 0x1fc200fc7950032 0x1df2014c03902da 0x164c13080290152 0x6b4312878b0a7a) (w 0x643c680010c4e 0xa600282270f2a 0x87c347804d0419 0x144c01487851576)) (q (w 0x1e6c00e801f035a 0x18943c580050b26 0x18843c780190002 0x1bd400ec0050002) (w 0x1ad45768784803f 0x26dc3c8877d0046 0x16f409d83cf07de 0x180c30381e90f12)))))) (q (q (q (q (q (w 0x7c00a844105ce 0x400285930f36 0x188400e80190f1a 0x29b4002c001000a) (w 0x660028a84802b 0x17200ec00502f1 0x7e495804f025e 0xa601183d90d69)) (q (w 0x16b42b588c1095d 0x1182017c37f0b52 0xde3cd85510f76 0x61c0ed4039800a) (w 0x1ee436088590e46 0x415a85d1000a 0x15ac1d5404d84ae 0x2542d48467070e))) (q (q (w 0x11c31e83790e36 0x1f3414381cd01c6 0x1c9412b82b51022 0x1e4421786851256) (w 0x1e1402686f9133a 0x4312878b09ca 0x11e0028a97053a 0x46c48188f71101)) (q (w 0xbc00f8011030e 0x1cd442c882d0e46 0x1a5c02386c50d72 0x174402686790d0a) (w 0x204427280510f0a 0x14ec29a85411406 0x17e400c87950a5e 0x1e2401c829d085e)))) (q (q (q (w 0x2a5c00086250f16 0x1d941004011800a 0x74312878b0c3e 0x1ee40028a970002) (w 0x1e142728200803f 0x1e443b0878d003e 0x441c485fd018e 0x18943c58005152e)) (q (w 0x10bc00c80010f2a 0x463c48039053a 0x18943c583331405 0x200fc0010bf2) (w 0x62c50240478402 0xa9c3d783170976 0x1bfc47b80a309e6 0x1adc33d84b50b2e))) (q (q (w 0xe9c2d68797075e 0x3fc1b5832505ee 0x35c08d84f90f1a 0xe421785f90f2a) (w 0x20443be8019035a 0x4312878b000a 0x12bc3938a9a809b 0xbc2d6873309ce)) (q (w 0x11c408804d06fe 0x18943c580050f2a 0xe400c801f0002 0x19ec4c1401f8022) (w 0xdac19283a70cca 0x46c27c878d01fe 0x10bc2fc879501ae 0x1c44016801d035a))))) (q (q (q (q (w 0xe400c877d008e 0x125a00cc01f000a 0x1b2c0658457024e 0x1be438187050c9a) (w 0x66c3c8899d014e 0x1c4400c837f0f0e 0x1400f8047005a 0xb7a00cc77d0072)) (q (w 0x4312878b000a 0x4600c80110f0a 0x29b400880051189 0x139408e4011800a) (w 0x1e2c002827f0f0a 0x543be80110c4a 0xdc0028a850002 0x4600e878f000a))) (q (q (w 0x4200ac2950ad1 0x1a943cc40138026 0x4002879b0c4e 0xca2000c0110026) (w 0x18a400040058036 0x4e56e80008023 0x200cca6f0001 0x1044123401b82fe)) (q (w 0x7e1e58000803b 0x2017c4c70001 0x142400040378aaa 0x11e0bd80008073) (w 0x2026c9590001 0x1f44000404f88aa 0x16e4ba800080a7 0x2021c0430001)))) (q (q (q (w 0xeec000405d8a06 0x1be259800080cf 0x203ac3db0001 0x145c000407b85c6) (w 0x2262a5800080ff 0x2045c63f0001 0x1fa400040918faa 0x2860748000812b)) (q (w 0x2051c2350001 0x1c400040a59312 0x21e043800080e3 0x2054c6410001) (w 0x21d42f24001816a 0x27a055cabb00ea 0x41204fc2d100de 0x126024805701ce))) (q (q (w 0x5c4021824d0369 0x2543be40ad8846 0x2d60238a90815f 0x2b405bc62d0f31) (w 0x292056c47f0f36 0x34c02d84c908f2 0x19c21d80890636 0x109400980750846)) (q (w 0x1e6c23f80ad016e 0x2b4318878a815b 0x9c52f40ad8f36 0x762013c0ad0e3a) (w 0x2de04586030122 0x1804301864b0099 0x2e6212808b00ea 0x2e205ec92500a5)))))))) (q (q (q (q (q (q (q (w 0x5a2013c0ad004e 0x2e621280750846 0x1d4211808901a5 0x7c2d640898172) (w 0x1200fc37f1022 0x1bc000400585f2 0x10c03d82ee8173 0x108c033808906fe)) (q (w 0xb04039808c8087 0x1094009807515fa 0x1403287568113 0x844029400587be) (w 0x1ec1a440658032 0x1d43cc837f009e 0x2363cd8621004e 0x1ac437540bf80ca))) (q (q (w 0xac1bc807106ba 0x19c052805b005e 0x9c00980750f32 0x19405f86210057) (w 0x10e2017c79b0e3a 0x1adc3ff87ad133a 0x1e44497876908ae 0x207c3cc80b906fe)) (q (w 0x1c74009878f004e 0x1e043be827f0f36 0x1e2415a82570036 0x2340378785005e) (w 0xd0c10a804880cb 0x11ac3b984688093 0x16842cc82ed0092 0xbc40a866500a2)))) (q (q (q (w 0x16c01680190e3a 0x1d41a1801300ce 0x126013879900ca 0x218403e830f0009) (w 0x1b8c04e876d079a 0x11b41ce86b70cf6 0x199c04d85fd099e 0x124217819d0052)) (q (w 0x6402d806d0a5e 0x9c03a879900ce 0x1e043c2827f0f36 0xf7c01787890036) (w 0x1e3c3be80650f1a 0x1640f83430026 0x194002881f0055 0x1802002c0950e3a))) (q (q (w 0xa604582b9009a 0xd22002c027000a 0x125c23d833f06f6 0x9c21284c90956) (w 0x1dc047402b800a 0x10e42558497067e 0xbe40a841104ca 0x1b401f82a705d5)) (q (w 0x1e3c04c80190f22 0x1e043c2827f0026 0x2243c488150036 0x14a01fc027000a) (w 0x125c0358105010a 0x9c00288150086 0x1ac1b081048093 0x1240d883f50936))))) (q (q (q (q (w 0x22440a80430026 0x69a024c027000a 0x9402a81730592 0x34c1a4847b013e) (w 0xbc01f8049088e 0x1400d84250026 0x2f2012c77d004e 0x1421280750822)) (q (w 0x125c1ba80d2805f 0xae00280270056 0x1ac419f84730905 0x14013802b02ba) (w 0x1e44157899c8057 0x17201fc4570362 0xbc015845306c6 0x1e6c3be8025007e))) (q (q (w 0x4c3c78785000a 0x199c3a6402b804e 0x1e340508019044e 0x1df413f80250056) (w 0x1e643c280130f1e 0x6c3c0879b0086 0x9604a8027000a 0x10c01285df0f15)) (q (w 0x9c0148005004e 0x1e2c00580ae800b 0x204c0418a068017 0x960028abb0576) (w 0x2494205852f0301 0x541a4819d0012 0xdfc027807b0002 0x1e3c55d80750f32)))) (q (q (q (w 0x2b400781ad0026 0x9400280b500de 0xf9c28280528003 0x429f83890f22) (w 0x2b4009878f0efa 0x1400c80b5054a 0x2a410040018f36 0x1bc056879b0002)) (q (w 0x14fc1c487908003 0x281c3cc877d0176 0x416380430162 0x2aec05a8019054a) (w 0x1e6c00280130f1e 0x4c3c7800b015a 0x1e4038804a8003 0x1ac44d68385049a))) (q (q (w 0x14c01a80ab034a 0x3c0d68abb00ce 0x6405a8001015a 0x2543cd8201000a) (w 0x89c01181bc8013 0x17f43b686a109f6 0x56152842f0a7e 0x61400a80b10ef9)) (q (w 0xb1c02182730f32 0x2aec05a80190012 0x1400780130f1e 0x43c680ad0f36) (w 0x21c009878f0016 0x170c0274001800a 0x20dc0308056800b 0x2e01c801e8013)))))) (q (q (q (q (q (w 0x126c24b83e70019 0x14069400d86fe 0xc23a8006800b 0x1a402080c3051e) (w 0x1e20182c115fa 0xcfc429805900bd 0x412b82a5054e 0x11d400284aa801f)) (q (w 0xc05283070012 0x640038789001e 0x188c3cc84030072 0x1e143c0827f0c5a) (w 0xe05a801b0efa 0x188c16380bb00a5 0xe22001c79b0006 0x1e2425387b30a72))) (q (q (w 0xec01e80db00c6 0xa9431181d701fa 0x1a2c37487850032 0x4cc4ce86f90e06) (w 0x1df43c787810f22 0x2d4214801b0026 0x2543cd80010006 0x125c16e84da8007)) (q (w 0xd5435880370096 0xdfc00580b50102 0x1e1c05240058006 0x7d441b85ad008a) (w 0x2601c837f07ce 0x48c09283fb0f09 0xd1c2298809001a 0x20dc35883bf068a)))) (q (q (q (w 0x28c2d18705047e 0x4dc4ce852f0df2 0x6c15280090f22 0x1e64005837f0072) (w 0x1e3c3be8003016a 0x1e12005c0010026 0x1884005400d84fe 0xd5401680048017)) (q (w 0x8fc0d440058006 0x3e00080a3008e 0x3bc134801704b1 0x56000818d014e) (w 0x7413980a5001d 0x52007c2c707fa 0x1ddc007878504fe 0x1c0c3dc864d0c6a))) (q (q (w 0x144ce87810df2 0x1e64004855b0f22 0x2c3c7877d05b6 0x405a80130006) (w 0x1d840c686fa800b 0x9cc27885fd0f0a 0x27410b87810142 0x15ac1e384a90036)) (q (w 0x120c14e85c5081e 0x1a419f878900e6 0xf9c0d884030e02 0x2d4001878f085e) (w 0x142c980130016 0xfc3c240098002 0x3e16081eb03fe 0x85c3c082730019))))) (q (q (q (q (w 0x120c20784a90036 0x24380833f00e6 0xc1f381b10806 0x142c9800b0efa) (w 0x14fc08e40098002 0xa7400487910712 0x142c9800f0f12 0x4c005878f0efa)) (q (w 0x1e6c04a8003016a 0x416188bc8007 0x2603f8a5e800b 0x24c3c0400b8006) (w 0x1343c2801b080e 0x180430181eb0122 0x4c3c7800b016e 0xc045807f0efa))) (q (q (w 0xe00180290002 0x2e0008347012d 0x1e34001c0950005 0x1e2415a83a0801b) (w 0x1a644a1400f8002 0xccc00740158002 0x1e343c2877d0f32 0x25400886230006)) (q (w 0x1fc3cc400f8c42 0x1e6a00bc00f0f36 0x5c00786270052 0x1aec322884e801f) (w 0x2cc3d540178002 0x1a1c01081a0803b 0x1a5c34c869f094e 0x1e2412b88531286)))) (q (q (q (w 0x1e4400c8017000e 0x9fc3858429001e 0x4cc001878d0022 0x1e0008ad30efa) (w 0x543d6897f0791 0x1c2c1fb87910806 0x3c001831d0efa 0x34003878f0022)) (q (w 0x100c00540078002 0x18043018791009a 0x1e34385808b00fe 0x3c001877d0f36) (w 0x1c000801b0f02 0x2e007801d000f 0x2741e6839f00a5 0xf7c3c4825712da))) (q (q (w 0x6c4201878f00d2 0x8c38587910066 0x2c3c0818d04fe 0xc18e877d0f1a) (w 0x400780070baa 0x14a003c0950f0a 0x1dec0d68047000a 0x1e6a002c00704c2)) (q (w 0x322004c6230012 0x143c883c30cf2 0x299c1f081330046 0x2d43bd877d0f1a) (w 0x9cc0c282610006 0xff41638275013a 0x25400080070012 0x427280068003))))))) (q (w 0xe00381eb0402 0xc3cd80010051 0x4c01840018f16 0x950002) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h60 h61 h64 h89 h90 h92 h94 h122 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1139 7),(R u37 Z2291 37),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R Z410 u10 10),Z1411,(R Z2434 u103 103),Z3437⟩,⟨(R u74 Z679 74),Z1732,Z2676,Z3713⟩,⟨(R u90 (R u82 Z908 82) 90),Z2055,Z2837,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z160,Z1187,Z2339,(R u64 Z3266 64)⟩,⟨Z497,Z1515,(R u57 Z2493 57),Z3515⟩,⟨(R u71 Z748 71),Z1818,(R u101 Z2732 101),Z3762⟩,⟨Z956,(R u121 Z2109 121),Z2901,Z956⟩⟩,⟨⟨(R Z270 u5 5),Z1222,Z2367,Z3328⟩,⟨(R Z541 u67 67),Z1583,(R (R Z2566 u18 18) u58 58),Z3589⟩,⟨Z782,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2770,Z3801⟩,⟨Z995,Z2194,(R u121 Z2937 121),Z995⟩⟩,⟨⟨(R u7 Z340 7),Z1341,Z2392,Z3386⟩,⟨Z606,(R u64 Z1615 64),Z2644,Z3651⟩,⟨Z806,(R u101 Z1938 101),Z2799,Z3873⟩,⟨Z1060,Z2241,(R u121 Z3040 121),Z1060⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u71 Z1161 71),(R u101 Z2307 101),Z3211⟩,⟨(R u65 Z424 65),(R Z1472 u61 61),Z2463,Z3454⟩,⟨(R u7 Z710 7),(R (R Z1760 u66 66) u97 97),Z2685,Z3719⟩,⟨Z921,(R Z2060 u103 103),Z2845,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z185,Z1196,Z2345,(R u64 Z3273 64)⟩,⟨Z509,Z1554,(R u121 Z2516 121),Z3530⟩,⟨Z759,Z1842,(R u101 Z2740 101),Z3778⟩,⟨(R Z966 u67 67),(R (R Z2140 u10 10) u58 58),(R Z2909 u128 128),(R Z966 u67 67)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1226,Z2371,Z3337⟩,⟨(R Z568 u10 10),Z1588,Z2594,Z3596⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2780,Z3823⟩,⟨(R u82 Z1000 82),Z2220,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u82 Z1000 82)⟩⟩,⟨⟨(R u71 Z362 71),Z1365,(R Z2406 u39 39),Z3397⟩,⟨Z631,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2648,Z3658⟩,⟨(R Z833 u18 18),Z1957,Z2805,Z3877⟩,⟨Z1076,Z2256,(R u121 Z3136 121),Z1076⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R u71 Z1169 71),(R u101 Z2316 101),Z3253⟩,⟨(R u90 (R u74 Z472 74) 90),(R (R Z1498 u89 89) u94 94),(R Z2482 u128 128),Z3477⟩,⟨(R u7 Z720 7),Z1773,(R Z2697 u124 124),Z3733⟩,⟨Z932,(R u57 Z2074 57),(R Z2858 u103 103),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1200,Z2349,(R u64 Z3280 64)⟩,⟨Z522,Z1564,(R u121 Z2529 121),Z3545⟩,⟨Z770,Z1852,Z2754,Z3784⟩,⟨Z979,Z2144,(R u57 Z2921 57),Z979⟩⟩,⟨⟨(R u71 Z320 71),Z1230,Z2378,Z3352⟩,⟨(R Z572 u10 10),Z1595,Z2618,Z3616⟩,⟨Z798,(R u37 Z1915 37),Z2788,Z3833⟩,⟨Z1028,Z2224,(R u57 Z3012 57),Z1028⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1388 u89 89) u92 92),Z2412,Z3424⟩,⟨(R Z646 u69 69),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2654,Z3670⟩,⟨(R u65 Z849 65),Z2030,Z2811,Z3881⟩,⟨(R Z1101 u18 18),Z2267,(R u121 Z3143 121),(R Z1101 u18 18)⟩⟩⟩,⟨⟨⟨Z156,(R u71 Z1175 71),Z2329,(R Z3259 u128 128)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1508,(R Z2486 u128 128),Z3509⟩,⟨(R u71 Z740 71),Z1799,(R u37 Z2716 37),Z3752⟩,⟨Z948,(R u121 Z2093 121),Z2888,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z261,Z1212,Z2359,Z3321⟩,⟨Z532,Z1572,Z2544,Z3575⟩,⟨Z774,Z1867,Z2762,Z3791⟩,⟨(R Z991 u18 18),Z2170,(R u57 Z2928 57),(R Z991 u18 18)⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2383,Z3375⟩,⟨(R Z597 u92 92),Z1605,Z2637,Z3644⟩,⟨Z802,(R u101 Z1934 101),Z2793,Z3854⟩,⟨Z1041,Z2232,(R u121 Z3036 121),Z1041⟩⟩,⟨⟨Z386,(R Z1393 u89 89),Z2420,Z3432⟩,⟨Z654,Z1727,Z2663,Z3707⟩,⟨(R u90 (R u82 Z895 82) 90),Z2051,(R Z2832 u39 39),Z3889⟩,⟨(R Z1126 u94 94),Z2276,Z3158,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1141 7),(R u37 Z2294 37),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1447,Z2435,Z3439⟩,⟨(R u74 Z685 74),Z1749,Z2679,Z3715⟩,⟨(R u82 (R Z913 u66 66) 82),Z2056,Z2839,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z161,Z1193,Z2340,(R u64 Z3267 64)⟩,⟨Z499,Z1516,(R u57 Z2497 57),Z3525⟩,⟨(R u71 Z749 71),Z1823,(R u101 Z2734 101),Z3763⟩,⟨Z958,(R Z2112 u97 97),(R Z2906 u128 128),Z958⟩⟩,⟨⟨Z288,Z1223,Z2368,Z3330⟩,⟨(R Z545 u67 67),Z1584,(R (R Z2567 u18 18) u58 58),Z3591⟩,⟨Z783,(R u101 Z1891 101),Z2771,Z3805⟩,⟨(R Z996 u18 18),Z2217,(R u121 Z2939 121),(R Z996 u18 18)⟩⟩,⟨⟨(R u7 Z341 7),Z1362,Z2394,Z3388⟩,⟨Z609,(R u64 Z1616 64),Z2645,Z3653⟩,⟨Z807,(R u101 Z1939 101),Z2801,Z3874⟩,⟨Z1064,Z2250,(R u121 Z3041 121),Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1163 71),(R u101 Z2310 101),(R Z3237 u61 61)⟩,⟨(R u65 Z428 65),(R (R Z1494 u89 89) u94 94),Z2465,Z3458⟩,⟨(R u7 Z714 7),(R (R Z1761 u66 66) u97 97),Z2686,Z3721⟩,⟨Z922,Z2064,Z2850,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z186,Z1197,Z2346,(R u64 Z3274 64)⟩,⟨Z512,Z1555,(R u121 Z2519 121),Z3531⟩,⟨Z761,Z1843,(R u101 Z2742 101),Z3780⟩,⟨(R Z969 u67 67),(R (R Z2141 u10 10) u58 58),(R Z2910 u128 128),(R Z969 u67 67)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1227,Z2372,Z3338⟩,⟨(R Z569 u10 10),Z1589,Z2615,Z3613⟩,⟨Z791,Z1905,Z2781,Z3828⟩,⟨(R Z1021 u92 92),Z2221,Z2999,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z364 71),Z1366,(R Z2407 u39 39),Z3401⟩,⟨Z635,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2650,Z3663⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,Z2806,Z3878⟩,⟨Z1080,Z2258,(R u121 Z3137 121),Z1080⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1171 71),(R u101 Z2317 101),Z3255⟩,⟨(R u90 (R u74 Z476 74) 90),(R Z1499 u89 89),Z2483,Z3483⟩,⟨(R u71 Z733 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2699 u124 124),Z3741⟩,⟨Z935,(R u57 Z2076 57),Z2859,(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1205,Z2353,(R u64 Z3284 64)⟩,⟨Z525,Z1565,(R u121 Z2532 121),Z3550⟩,⟨Z771,Z1854,Z2757,Z3786⟩,⟨Z980,Z2148,(R u57 Z2922 57),Z980⟩⟩,⟨⟨(R u71 Z321 71),Z1231,Z2380,Z3353⟩,⟨(R u74 Z573 74),Z1597,Z2619,Z3619⟩,⟨Z799,Z1931,Z2790,Z3835⟩,⟨Z1032,Z2225,(R u57 Z3013 57),Z1032⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1389 u89 89) u92 92),Z2414,Z3425⟩,⟨(R Z647 u69 69),Z1712,Z2657,Z3674⟩,⟨(R u65 Z853 65),(R Z2035 u39 39),Z2813,Z3882⟩,⟨(R Z1102 u18 18),(R Z2272 u124 124),(R u121 Z3144 121),(R Z1102 u18 18)⟩⟩⟩,⟨⟨⟨Z157,Z1182,Z2330,(R Z3260 u128 128)⟩,⟨(R u74 (R Z488 u66 66) 74),Z1509,(R Z2487 u128 128),Z3510⟩,⟨(R u71 Z742 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2719 37),Z3754⟩,⟨Z950,(R u121 Z2096 121),Z2889,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z264,Z1213,Z2361,Z3322⟩,⟨Z535,Z1580,(R Z2562 u58 58),Z3577⟩,⟨Z775,Z1868,Z2764,Z3792⟩,⟨(R Z992 u18 18),Z2191,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z992 u18 18)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1251 57),Z2385,Z3382⟩,⟨Z599,Z1606,Z2641,Z3645⟩,⟨Z803,(R u101 Z1935 101),Z2794,Z3861⟩,⟨(R Z1046 u5 5),Z2234,(R u121 Z3037 121),(R Z1046 u5 5)⟩⟩,⟨⟨Z387,Z1399,Z2427,Z3433⟩,⟨Z661,Z1728,Z2666,Z3708⟩,⟨(R u90 (R u82 Z899 82) 90),Z2052,Z2833,Z3944⟩,⟨Z1129,(R u37 Z2278 37),(R u64 Z3172 64),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1151,(R Z2299 u61 61),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1469 u61 61),Z2457,Z3451⟩,⟨(R Z702 u94 94),Z1750,Z2680,Z3716⟩,⟨Z917,Z2057,Z2841,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R Z163 u3 3),Z1194,Z2341,(R u64 Z3268 64)⟩,⟨Z500,Z1520,(R u57 Z2499 57),Z3527⟩,⟨(R u71 Z751 71),Z1825,(R u101 Z2736 101),Z3775⟩,⟨Z961,Z2117,(R Z2907 u128 128),Z961⟩⟩,⟨⟨Z293,Z1224,Z2369,Z3335⟩,⟨Z546,Z1585,Z2573,Z3593⟩,⟨Z787,(R u101 Z1892 101),Z2772,Z3809⟩,⟨(R u82 Z997 82),Z2218,(R u121 Z2940 121),(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z343 7),Z1363,Z2401,Z3390⟩,⟨Z628,Z1627,Z2646,Z3654⟩,⟨Z810,(R u101 Z1940 101),Z2802,Z3875⟩,⟨(R Z1072 u69 69),Z2251,(R Z3050 u124 124),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1165 71),(R u101 Z2311 101),Z3251⟩,⟨(R u65 Z431 65),(R (R Z1495 u89 89) u94 94),Z2470,Z3469⟩,⟨(R u7 Z716 7),(R (R Z1763 u66 66) u97 97),Z2692,Z3722⟩,⟨Z926,(R u57 Z2067 57),(R Z2855 u103 103),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z187,Z1198,Z2347,(R u64 Z3278 64)⟩,⟨(R Z515 u3 3),Z1556,(R u121 Z2523 121),Z3534⟩,⟨Z764,Z1844,Z2748,Z3782⟩,⟨Z970,(R (R Z2142 u10 10) u58 58),(R Z2911 u128 128),Z970⟩⟩,⟨⟨(R u7 Z305 7),Z1228,Z2375,Z3339⟩,⟨(R Z570 u10 10),Z1592,Z2616,Z3614⟩,⟨Z794,(R u37 Z1910 37),Z2783,Z3830⟩,⟨Z1023,Z2222,(R u57 Z3010 57),Z1023⟩⟩,⟨⟨(R u71 Z365 71),Z1367,Z2409,Z3405⟩,⟨Z637,(R (R Z1656 u94 94) u128 128),Z2651,Z3665⟩,⟨(R u82 (R u65 Z843 65) 82),Z2023,Z2807,Z3879⟩,⟨Z1092,Z2260,(R u121 Z3138 121),Z1092⟩⟩⟩,⟨⟨⟨Z154,(R u71 Z1172 71),(R u101 Z2320 101),Z3257⟩,⟨(R u90 (R u74 Z478 74) 90),Z1502,(R Z2484 u128 128),Z3505⟩,⟨(R u71 Z736 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2700,Z3746⟩,⟨(R Z940 u3 3),(R u57 Z2080 57),Z2882,(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1206,Z2356,(R u64 (R Z3289 u60 60) 64)⟩,⟨Z529,Z1566,(R Z2537 u97 97),Z3572⟩,⟨Z772,Z1865,Z2758,Z3787⟩,⟨Z988,(R u74 Z2150 74),(R u57 Z2926 57),Z988⟩⟩,⟨⟨(R u71 Z330 71),Z1234,Z2381,Z3372⟩,⟨(R u74 Z583 74),Z1598,Z2620,Z3620⟩,⟨Z800,(R u101 Z1932 101),Z2791,Z3837⟩,⟨Z1034,Z2227,(R u57 Z3014 57),Z1034⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1390 u89 89) u92 92),Z2415,Z3427⟩,⟨(R Z651 u69 69),Z1724,Z2659,Z3689⟩,⟨(R u65 Z856 65),Z2048,Z2817,Z3883⟩,⟨(R u82 Z1103 82),(R Z2273 u124 124),(R u121 Z3149 121),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z158,Z1183,Z2335,(R Z3261 u128 128)⟩,⟨Z493,Z1510,Z2488,Z3512⟩,⟨(R u71 Z745 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2722 u61 61),Z3756⟩,⟨Z952,(R u121 Z2102 121),Z2897,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z267,Z1215,Z2365,Z3324⟩,⟨Z538,Z1581,(R (R Z2563 u18 18) u58 58),Z3578⟩,⟨Z776,Z1869,Z2766,Z3793⟩,⟨(R Z993 u18 18),Z2192,(R u121 Z2935 121),(R Z993 u18 18)⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1253 57),Z2388,Z3384⟩,⟨Z602,(R u64 Z1610 64),Z2642,Z3647⟩,⟨Z804,(R u101 Z1936 101),Z2795,Z3866⟩,⟨Z1051,Z2236,(R u121 Z3038 121),Z1051⟩⟩,⟨⟨(R u1 Z398 1),Z1400,(R Z2430 u103 103),Z3434⟩,⟨(R Z675 u10 10),Z1729,(R Z2668 u60 60),Z3710⟩,⟨(R u90 (R u82 Z901 82) 90),Z2053,Z2834,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u7 Z1132 7),(R u37 Z2281 37),(R (R Z3183 u58 58) u61 61),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1158 71),(R u101 Z2304 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u74 (R u65 Z422 65) 74),(R Z1470 u61 61),Z2462,Z3452⟩,⟨Z705,Z1752,Z2683,Z3718⟩,⟨Z919,(R Z2059 u103 103),Z2843,Z4057⟩⟩,⟨⟨(R Z164 u3 3),Z1195,Z2342,(R u64 Z3272 64)⟩,⟨Z503,Z1553,(R u57 Z2503 57),Z3528⟩,⟨Z758,Z1828,(R u101 Z2738 101),Z3776⟩,⟨(R Z964 u67 67),(R Z2138 u58 58),Z2908,(R Z964 u67 67)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1225,Z2370,Z3336⟩,⟨Z564,Z1586,(R Z2588 u122 122),Z3594⟩,⟨Z788,(R u101 Z1901 101),Z2773,Z3820⟩,⟨(R u82 Z999 82),Z2219,(R u121 Z2942 121),(R u82 Z999 82)⟩⟩,⟨⟨Z360,Z1364,(R Z2404 u39 39),Z3394⟩,⟨Z629,(R (R Z1653 u92 92) u94 94),Z2647,Z3656⟩,⟨Z811,(R u101 Z1941 101),Z2804,Z3876⟩,⟨(R Z1075 u69 69),Z2254,(R u121 Z3132 121),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1167 71),(R u101 Z2313 101),Z3252⟩,⟨(R u90 (R u74 Z469 74) 90),(R (R Z1496 u89 89) u94 94),Z2476,Z3472⟩,⟨(R u7 Z719 7),Z1765,(R Z2695 u124 124),Z3724⟩,⟨Z930,(R u57 Z2070 57),(R Z2856 u103 103),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1199,Z2348,(R u64 Z3279 64)⟩,⟨(R Z519 u3 3),Z1559,(R u121 Z2525 121),Z3540⟩,⟨Z769,Z1849,Z2753,Z3783⟩,⟨Z977,(R (R Z2143 u10 10) u58 58),(R u57 Z2920 57),Z977⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1229,Z2377,Z3351⟩,⟨Z571,Z1594,Z2617,Z3615⟩,⟨Z796,(R u37 Z1912 37),Z2784,Z3832⟩,⟨Z1025,Z2223,(R u57 Z3011 57),Z1025⟩⟩,⟨⟨(R u71 Z366 71),Z1384,Z2411,Z3410⟩,⟨Z644,(R (R Z1657 u92 92) u128 128),Z2653,Z3666⟩,⟨(R u82 (R u65 Z847 65) 82),Z2029,Z2808,Z3880⟩,⟨(R Z1098 u18 18),Z2262,(R u121 Z3142 121),(R Z1098 u18 18)⟩⟩⟩,⟨⟨⟨Z155,(R u71 Z1174 71),Z2325,(R Z3258 u128 128)⟩,⟨(R u90 (R u74 Z482 74) 90),Z1504,(R Z2485 u128 128),Z3508⟩,⟨(R u71 Z739 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2710 37),Z3750⟩,⟨Z945,(R Z2086 u33 33),Z2886,(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z247,Z1210,Z2358,Z3319⟩,⟨Z531,Z1571,Z2541,Z3574⟩,⟨Z773,Z1866,Z2760,Z3789⟩,⟨Z989,(R Z2164 u122 122),(R u57 Z2927 57),Z989⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1248 57),Z2382,Z3373⟩,⟨(R u74 Z587 74),Z1600,Z2632,Z3642⟩,⟨Z801,(R u101 Z1933 101),Z2792,Z3841⟩,⟨Z1038,Z2230,(R u57 Z3015 57),Z1038⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1391 u89 89) u92 92),Z2418,Z3430⟩,⟨Z652,Z1726,Z2660,Z3701⟩,⟨(R u90 (R u82 Z892 82) 90),Z2049,(R Z2829 u39 39),Z3888⟩,⟨(R u82 Z1109 82),(R Z2275 u124 124),(R u121 Z3150 121),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z159,Z1184,Z2336,(R Z3262 u128 128)⟩,⟨Z496,Z1514,(R u57 Z2490 57),Z3514⟩,⟨(R u71 Z746 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2729 101),Z3760⟩,⟨Z954,(R u121 Z2106 121),Z2898,Z954⟩⟩,⟨⟨(R Z269 u5 5),Z1217,Z2366,Z3327⟩,⟨(R Z540 u67 67),Z1582,(R (R Z2565 u18 18) u58 58),Z3579⟩,⟨Z777,Z1870,Z2768,Z3795⟩,⟨(R Z994 u18 18),Z2193,(R u121 Z2936 121),(R Z994 u18 18)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1254 57),Z2389,Z3385⟩,⟨Z605,(R u64 Z1613 64),Z2643,Z3649⟩,⟨Z805,(R u101 Z1937 101),Z2796,Z3868⟩,⟨Z1058,Z2238,(R u121 Z3039 121),Z1058⟩⟩,⟨⟨(R u1 Z402 1),Z1402,(R Z2432 u103 103),Z3436⟩,⟨(R Z678 u10 10),Z1731,Z2674,Z3712⟩,⟨(R u90 (R u82 Z905 82) 90),Z2054,Z2836,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u7 Z1135 7),(R u37 Z2285 37),(R (R Z3205 u122 122) u128 128),(R u7 Z1135 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
