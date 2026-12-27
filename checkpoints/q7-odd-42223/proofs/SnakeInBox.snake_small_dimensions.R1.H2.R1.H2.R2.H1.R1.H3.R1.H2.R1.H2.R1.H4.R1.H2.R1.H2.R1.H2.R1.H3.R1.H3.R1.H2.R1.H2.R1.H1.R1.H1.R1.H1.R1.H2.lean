import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 100066832859176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823216705583) (lf 1008927827197264028)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 11953940561512800755716) (lf 57731139018789)) (node (node (lf 963857191877664914) (lf 3342663) (lf 963857191877664914) (lf 963857191877664914)) (lf 11745452199) (lf 14832771277) (lf 7449960547)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 8523800663))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 12913288357382577635358)) (node (node (lf 14027071633) (lf 3424553) (lf 14027071633) (lf 14027071633)) (node (lf 1053937981860438178) (lf 1884262) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 179227241021511) (lf 61029942616103)) (node (node (lf 119307280507017) (lf 3227987) (lf 119307280507017) (lf 119307280507017)) (lf 97318524526761) (lf 123709085556881) (lf 7315693613)) (node (node (lf 35736342732817) (lf 3449251) (lf 35736342732817) (lf 35736342732817)) (lf 94905178124558541550600218) (lf 136903762026649) (lf 206716307161192))) (node (node (node (lf 92918464454789) (lf 3178765) (lf 92918464454789) (lf 92918464454789)) (node (lf 100617059377319) (lf 1490998) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228145) (lf 1585320401457348640)) (node (node (lf 14295441555) (lf 3359031) (lf 14295441555) (lf 14295441555)) (lf 90673421238059478307651620) (lf 12101532526851584983048) (lf 9076870068535266164902)) (node (node (lf 981871590655615122) (lf 3277149) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499315) (lf 14698569875) (lf 140203773485287)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 33539064438813) (lf 104576584825608357357961242) (lf 1007675))) (node (node (node (lf 42334217805837) (lf 3277079) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 136352327729216) (lf 26940786647049) (lf 26940786647049)) (lf 869299194305052832) (lf 6913040483)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (lf 8707709976289488437388) (lf 181426532859980) (lf 128108608659625)) (node (node (lf 2214846491) (lf 3391845) (lf 2214846491) (lf 2214846491)) (lf 34638307680295) (lf 990910679573217476) (lf 2023651)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 106115557073053) (lf 6241869853) (lf 208914457788476)))) (node (node (node (node (lf 1335429) (lf 9445881518900173848766) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 116559507521576) (lf 11611185315) (lf 11611185315)) (lf 96111964126363120197550110) (lf 53332690034775)) (node (node (lf 2214731785) (lf 3391779) (lf 2214731785) (lf 2214731785)) (node (lf 32438747488291) (lf 1753174) (lf 32438747488291) (lf 32438747488291)) (lf 112713432342661) (lf 13134550210374361710628)) (node (node (lf 31338296188951) (lf 3490121) (lf 31338296188951) (lf 31338296188951)) (lf 16040452263) (lf 13758931085) (lf 109412288176133265261609002)) (node (node (lf 14966841503) (lf 3309935) (lf 14966841503) (lf 14966841503)) (lf 31339772715033) (lf 119311441764505) (lf 7986667575))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 126455380754476) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416811) (lf 2080894) (lf 59926672416811) (lf 59926672416811)) (lf 15436677319) (lf 108203214782563847118798918)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (lf 97318390276241) (lf 1728595) (lf 130307900350637)) (node (node (lf 53328528744465) (lf 3187075) (lf 53328528744465) (lf 53328528744465)) (lf 138001528627387) (lf 136903761928345) (lf 206716307046456))) (node (node (node (lf 92919001391241) (lf 3162383) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298467) (lf 109963645616186) (lf 127005875298467) (lf 127005875298467)) (lf 96716463925156082222497824) (lf 123710025179297)) (node (node (lf 1286297) (lf 3506487) (lf 1286297) (lf 1286297)) (lf 90673421238059478307602444) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 51129505521691) (lf 3277151) (lf 51129505521691) (lf 51129505521691)) (lf 12550856883) (lf 1531274456545771588) (lf 1007735)) (node (node (lf 106113677861009) (lf 92369177608216) (lf 106113677861009) (lf 106113677861009)) (lf 4362575917) (lf 14832853147) (lf 8255266875))) (node (node (node (lf 112710479126669) (lf 3424537) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826477860678582308) (lf 123158724870216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153027620231053472) (lf 6913024035)) (node (node (lf 47832446984211) (lf 3506497) (lf 47832446984211) (lf 47832446984211)) (lf 4228259887) (lf 15705260236) (lf 136904835899593)) (node (node (lf 2080595991) (lf 3359079) (lf 2080595991) (lf 2080595991)) (lf 93694038668630720082395158) (lf 12618104422856248672326) (lf 2056403)) (node (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 6510321693) (lf 69826438225983)))) (node (node (node (node (lf 872488965) (lf 141304358772929) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 126455112319016) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405495) (lf 53332690001951)) (node (node (lf 5436088337) (lf 3162407) (lf 5436088337) (lf 5436088337)) (node (lf 10994736881380318601250) (lf 126458870415456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 125907840311429) (lf 128108474425509)) (node (node (lf 1261038683667218440) (lf 3244363) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 35737416622125) (lf 1712209) (lf 16846282987)) (node (node (lf 35736342749213) (lf 3391859) (lf 35736342749213) (lf 35736342749213)) (lf 66524816023593) (lf 136903762043081) (lf 16712130743))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 102266795671606) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 140202699579551)) (node (node (lf 1237139) (lf 3375405) (lf 1237139) (lf 1237139)) (lf 26941055082509) (lf 40136939708425) (lf 131407277777095)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 864788446912544912) (lf 6107619411) (lf 130307430383788)) (node (node (lf 87046200935750735069642768) (lf 3416479) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9224227824150620029082) (lf 6376104027) (lf 140754200477928))) (node (node (node (lf 756688309946753156) (lf 3293455) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1035927981531660455) (lf 1523770) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11806208975238511067168) (lf 141302345441441)) (node (node (lf 1745049) (lf 3440955) (lf 1745049) (lf 1745049)) (lf 130303739125925) (lf 128107132035209) (lf 57731273269289)) (node (node (lf 10478164998020239958028) (lf 3408225) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12550824083) (lf 186923151433796) (lf 1007715)) (node (node (lf 7084274890716363292816) (lf 105563317338136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559227) (lf 14698569883) (lf 17114816699))) (node (node (node (lf 918820095555379332) (lf 3195163) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104447402149) (lf 136352864600136) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 15772459235)) (node (node (lf 100615582834835) (lf 3195205) (lf 100615582834835) (lf 100615582834835)) (lf 4228243495) (lf 7315529805) (lf 1117020816129425608)) (node (node (lf 6375596055) (lf 3506535) (lf 6375596055) (lf 6375596055)) (lf 93696104730989123407757334) (lf 119311441748119) (lf 1728691)) (node (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (lf 35738356211759) (lf 105180088500219139439820828) (lf 14093884496544365527102)))) (node (node (node (node (lf 4630618117) (lf 141304291655872) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 100067101294636) (lf 11611185285) (lf 11611185285)) (lf 106115691372719) (lf 69825364418591)) (node (node (lf 10805715081) (lf 3309863) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276964839556) (lf 1062975421309026468)) (node (node (lf 10268893321) (lf 3457357) (lf 10268893321) (lf 10268893321)) (lf 35737416605713) (lf 1513254010118275088) (lf 7315742821)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 136904298930389) (lf 16577781975))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144912193109418018) (lf 117659958689846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1581121) (lf 1843297)) (node (node (lf 14161207443) (lf 3359023) (lf 14161207443) (lf 14161207443)) (lf 59926672416781) (lf 44535120437257) (lf 9076870068535266394310)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (lf 3691405347) (lf 14698586323) (lf 69826438291503)) (node (node (lf 106113677910169) (lf 3539325) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 6376087635) (lf 2056315))) (node (node (node (lf 24740957921293) (lf 3391763) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 117660629778496) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744829) (lf 9445746397716005126304)) (node (node (lf 1745029) (lf 3211583) (lf 1745029) (lf 1745029)) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 10805813389) (lf 3514795) (lf 10805813389) (lf 10805813389)) (lf 1499191) (lf 14295916741) (lf 811059)) (node (node (lf 2886000675) (lf 125354526933016) (lf 2886000675) (lf 2886000675)) (lf 12685107357) (lf 6510321755) (lf 208915397443676))) (node (node (node (lf 1302673) (lf 3391773) (lf 1302673) (lf 1302673)) (node (lf 1044931881915957412) (lf 125358553464916) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 118209782161559) (lf 3211591) (lf 118209782161559) (lf 118209782161559)) (lf 11879702699) (lf 7315628109) (lf 1925227)) (node (node (lf 10805829783) (lf 3391851) (lf 10805829783) (lf 10805829783)) (lf 1107989974220161190) (lf 8191327264458147414166) (lf 8121147495)) (node (node (lf 24741763391493) (lf 1277980) (lf 24741763391493) (lf 24741763391493)) (lf 69823350956063) (lf 123709890928797) (lf 141304358887647))))) (node (node (node (node (node (lf 286739) (lf 9445881521099734106302) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 995415378645057692)) (node (node (lf 1140957193) (lf 3211553) (lf 1140957193) (lf 1140957193)) (node (lf 32438747504683) (lf 123159664394326) (lf 32438747504683) (lf 32438747504683)) (lf 11953940565911115702276) (lf 59930162274341)) (node (node (lf 963870386419851410) (lf 3408201) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819226795) (lf 15906513101) (lf 8255299691)) (node (node (lf 14966579355) (lf 3211631) (lf 14966579355) (lf 14966579355)) (lf 35737953558569) (lf 123709622509781) (lf 8523800631))) (node (node (node (lf 13221568645) (lf 3227907) (lf 13221568645) (lf 13221568645)) (node (lf 25841275035683) (lf 117659287601196) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309487) (lf 123710025195735)) (node (node (lf 14027202705) (lf 3457321) (lf 14027202705) (lf 14027202705)) (node (lf 1053944579064430763) (lf 136354877866086) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 179227241136199) (lf 61029808365639)) (node (node (lf 10805780617) (lf 3375445) (lf 10805780617) (lf 10805780617)) (lf 106114751783085) (lf 123709085524113) (lf 59930162339885)) (node (node (lf 53328528777233) (lf 3473785) (lf 53328528777233) (lf 53328528777233)) (lf 94905178115550791936065562) (lf 136904298930377) (lf 1693419988264484920))) (node (node (node (lf 110510650499205) (lf 3195149) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228129) (lf 1585320401457250336)) (node (node (lf 1286291) (lf 3408183) (lf 1286291) (lf 1286291)) (lf 90673421184014633310388236) (lf 12101532530700077023240) (lf 9076870067985174806694)) (node (node (lf 981886983952621714) (lf 3162463) (lf 981886983952621714) (lf 981886983952621714)) (lf 1532083) (lf 981902380739747986) (lf 140203773452463)) (node (node (lf 106113677893777) (lf 3506559) (lf 106113677893777) (lf 106113677893777)) (lf 4094124077) (lf 14967087323) (lf 8523833451))) (node (node (node (lf 9887797112474236461060) (lf 3326231) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57728186064937) (lf 139650862661696) (lf 57728186064937) (lf 57728186064937)) (lf 1153027620231151792) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3375425) (lf 30238650343447) (lf 30238650343447)) (lf 1433647) (lf 1794253) (lf 136904835915977)) (node (node (lf 2214846487) (lf 3424613) (lf 2214846487) (lf 2214846487)) (lf 34638307680279) (lf 1761367) (lf 2023635)) (node (node (lf 11476967587) (lf 92369446043676) (lf 11476967587) (lf 11476967587)) (lf 12684992669) (lf 6510321749) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 117659019165736) (lf 125905692565667) (lf 125905692565667)) (lf 96114251527134608856825886) (lf 69825498701915)) (node (node (lf 3288473609) (lf 3178789) (lf 3288473609) (lf 3288473609)) (node (lf 58827831861283) (lf 136353804124246) (lf 58827831861283) (lf 58827831861283)) (lf 125908377215173) (lf 13134568224772871192612)) (node (node (lf 10330428900450345598984) (lf 3539273) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16040583343) (lf 15906611405) (lf 16040960235)) (node (node (lf 8191210140627843104918) (lf 3342703) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136297) (lf 123709622509769) (lf 17114800375))) (node (node (node (lf 13221798021) (lf 3326211) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1409068) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 33538124898341) (lf 139654620758136) (lf 33538124898341) (lf 33538124898341)) (lf 15436792007) (lf 108203214782563847118798886)) (node (node (lf 32437673631771) (lf 3490133) (lf 32437673631771) (lf 32437673631771)) (lf 106114751766673) (lf 5839167571) (lf 130307497500845)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 102816351084699) (lf 9150593986187843240136) (lf 141303956300009))) (node (node (node (lf 110511187435657) (lf 3211535) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 116560715481146) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 141302345490593)) (node (node (lf 14295474329) (lf 3522871) (lf 14295474329) (lf 14295474329)) (lf 97318390292645) (lf 128107668906183) (lf 57731273498665)) (node (node (lf 51131384602653) (lf 3318163) (lf 51131384602653) (lf 51131384602653)) (lf 12282388643) (lf 186923151433810) (lf 974947)) (node (node (lf 123705863905425) (lf 94568200896536) (lf 123705863905425) (lf 123705863905425)) (lf 4362575901) (lf 14967070931) (lf 8255135803))) (node (node (node (lf 95118293049477) (lf 3473689) (lf 95118293049477) (lf 95118293049477)) (node (lf 89464347826474012186542088) (lf 125357748158536) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153027620096835744) (lf 7181459491)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (lf 7449485359) (lf 1679437) (lf 136904835899561)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (lf 93696104730989123407855654) (lf 12618104422856248672278) (lf 2056371)) (node (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (lf 35738356244527) (lf 6241820749) (lf 14093884496544902529118)))) (node (node (node (node (lf 2483101701) (lf 141303956119745) (lf 2483101701) (lf 2483101701)) (node (lf 11342749829) (lf 1376296) (lf 11342749829) (lf 11342749829)) (lf 106115691405487) (lf 69825498701855)) (node (node (lf 5436219409) (lf 3211559) (lf 5436219409) (lf 5436219409)) (node (lf 96218878664867) (lf 1835104) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182341) (lf 1062977070778040516)) (node (node (lf 10330428900450345598984) (lf 3260747) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737416622121) (lf 53331750395977) (lf 16040943787)) (node (node (lf 53328528793629) (lf 3424627) (lf 53328528793629) (lf 53328528793629)) (lf 66524816023577) (lf 119311441666201) (lf 17114783975))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (node (lf 10846928735012546469922) (lf 105565330604086) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9371810785588751483038) (lf 1008928926708973726)) (node (node (lf 1269907) (lf 3391789) (lf 1269907) (lf 1269907)) (lf 59926672416805) (lf 57729796874311) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864788446912512144) (lf 5839151123) (lf 1957999)) (node (node (lf 87046201075363972919820304) (lf 3441021) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9224227824150619963546) (lf 6241869907) (lf 140754200477912))) (node (node (node (lf 900803498022609028) (lf 3326223) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1035927981531652258) (lf 139650460008506) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11806208974138999439392) (lf 9445746397716005191888)) (node (node (lf 1286277) (lf 3522875) (lf 1286277) (lf 1286277)) (lf 130304812916909) (lf 8560262142083443769540) (lf 66527500738633)) (node (node (lf 10805813403) (lf 3440993) (lf 10805813403) (lf 10805813403)) (lf 1548467) (lf 119311307530437) (lf 1007699)) (node (node (lf 8264866511433774596240) (lf 109961363914776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 9224371956933029675162) (lf 16846250171))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (node (lf 128104984289447) (lf 139651399532616) (lf 128104984289447) (lf 128104984289447)) (lf 55531042054213) (lf 15369789603)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (lf 7449468967) (lf 6241755205) (lf 1049465172316979368)) (node (node (lf 6375858207) (lf 3539303) (lf 6375858207) (lf 6375858207)) (lf 93696104730988573316399126) (lf 122610110881943) (lf 1126035161941164210)) (node (node (lf 24741763391523) (lf 123155772080156) (lf 24741763391523) (lf 24741763391523)) (lf 35738356211743) (lf 123709890978005) (lf 14093884494345342271550)))) (node (node (node (node (lf 4630814725) (lf 141303889002688) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 102266124582956) (lf 15369347237) (lf 15369347237)) (lf 106115691372703) (lf 12913153249393756520478)) (node (node (lf 11879456905) (lf 3326247) (lf 11879456905) (lf 11879456905)) (node (lf 102816082649251) (lf 1867876) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 14563877015) (lf 3178833) (lf 14563877015) (lf 14563877015)) (lf 35737416572945) (lf 1513262256791060496) (lf 59930565189677)) (node (node (lf 18143888220177) (lf 3375481) (lf 18143888220177) (lf 18143888220177)) (lf 33539064487979) (lf 123709622493337) (lf 16577781943))) (node (node (node (lf 40134926082057) (lf 3178761) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 123157516910646) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260921) (lf 53332690051153)) (node (node (lf 14161240211) (lf 3178801) (lf 14161240211) (lf 14161240211)) (lf 59927477723173) (lf 57729259970569) (lf 9076870068535266394278)) (node (node (lf 102814874558611) (lf 3359067) (lf 102814874558611) (lf 102814874558611)) (lf 3691405331) (lf 14295916691) (lf 1648378493627318318)) (node (node (lf 123705863954585) (lf 3359103) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026797) (lf 8255168603) (lf 1040507))) (node (node (node (lf 42333143965709) (lf 3522835) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727649128487) (lf 123158187999296) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 9445746397715736690848)) (node (node (lf 954848893111255172) (lf 3277119) (lf 954848893111255172) (lf 954848893111255172)) (lf 8707655931444491223180) (lf 8560262142083443753096) (lf 13282128667113555558440)) (node (node (lf 14832378013) (lf 3539297) (lf 14832378013) (lf 14832378013)) (lf 34638441930791) (lf 14832836821) (lf 679987)) (node (node (lf 3422871587) (lf 126454038577176) (lf 3422871587) (lf 3422871587)) (lf 103916399599773) (lf 53332555816989) (lf 208915397443644))) (node (node (node (lf 1433745) (lf 3440925) (lf 1433745) (lf 1433745)) (node (lf 1044928033423917192) (lf 126458065109076) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 46734412128261) (lf 1876069)) (node (node (lf 118209782145171) (lf 3227975) (lf 118209782145171) (lf 118209782145171)) (lf 11879702695) (lf 7315496973) (lf 7449976939)) (node (node (lf 12819112095) (lf 3441003) (lf 12819112095) (lf 12819112095)) (lf 1107989974220161174) (lf 9076798002144061571222) (lf 8121147479)) (node (node (lf 55528357437477) (lf 136349911810076) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 123709890863261) (lf 141304358887615))))) (node (node (node (node (node (lf 141839281831940) (lf 9445881521099733975230) (lf 141839281831940) (lf 141839281831940)) (node (lf 11342749859) (lf 105564391079976) (lf 11342749859) (lf 11342749859)) (lf 69823216672815) (lf 1008927826794610844)) (node (node (lf 2214731789) (lf 3326241) (lf 2214731789) (lf 2214731789)) (node (lf 32438613270563) (lf 125358687682646) (lf 32438613270563) (lf 32438613270563)) (lf 117111747322053) (lf 13134568226422340206660)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (lf 16040452267) (lf 14832738501) (lf 7449960491)) (node (node (lf 12819095703) (lf 3244399) (lf 12819095703) (lf 12819095703)) (lf 35737953558553) (lf 119311441764553) (lf 7986798679))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 123156845821996) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 140202833862875)) (node (node (lf 7674638256168252833928) (lf 3506473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 56631493189671)) (node (node (lf 14563942553) (lf 3391829) (lf 14563942553) (lf 14563942553)) (lf 106114751783081) (lf 114912656949392) (lf 7315497005)) (node (node (lf 53330676293661) (lf 3506553) (lf 53330676293661) (lf 53330676293661)) (lf 94905178124557991190806554) (lf 123709622395033) (lf 206716307161144))) (node (node (node (lf 92919001325701) (lf 3244301) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 139650191573046) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 1585320401323032608)) (node (node (lf 1745043) (lf 3424567) (lf 1745043) (lf 1745043)) (lf 90673421238059478307651596) (lf 12101532530700077006856) (lf 1908841)) (node (node (lf 1286173) (lf 3211615) (lf 1286173) (lf 1286173)) (lf 1466531) (lf 1744981) (lf 131407344877742)) (node (node (lf 123705863938193) (lf 3539327) (lf 123705863938193) (lf 123705863938193)) (lf 4094124061) (lf 14832853203) (lf 8523833435))) (node (node (node (lf 9887797121270329483268) (lf 3375385) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57727649128457) (lf 116561655005256) (lf 57727649128457) (lf 57727649128457)) (lf 1153027620231151776) (lf 6778806307)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (lf 3288719403) (lf 1925325) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3457381) (lf 4228128799) (lf 4228128799)) (lf 30239992635415) (lf 47834326425623) (lf 2023603)) (node (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (lf 864795044787617948) (lf 53332555767837) (lf 69827243663423)))) (node (node (node (node (lf 10872832132) (lf 141304358969569) (lf 10872832132) (lf 10872832132)) (node (lf 15369281699) (lf 123156577386536) (lf 15369281699) (lf 15369281699)) (lf 96114251527134608588390430) (lf 53332690034719)) (node (node (lf 5435957257) (lf 3195173) (lf 5435957257) (lf 5435957257)) (node (lf 10994736874783114616866) (lf 139652339056726) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907571875973) (lf 13134568226422339960868)) (node (node (lf 1261025489527685128) (lf 3162443) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1450033) (lf 14832738445) (lf 15906726059)) (node (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (lf 66524279136281) (lf 136904298930391) (lf 16712130791))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 136350985551916) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 140202699612375)) (node (node (lf 3422773267) (lf 3309867) (lf 3422773267) (lf 3422773267)) (lf 59926403964965) (lf 1646665) (lf 108203214755541699262988326)) (node (node (lf 32437539397651) (lf 3539285) (lf 32437539397651) (lf 32437539397651)) (lf 106114751733905) (lf 6107603027) (lf 130307833233580)) (node (node (lf 53330676293649) (lf 3375485) (lf 53330676293649) (lf 53330676293649)) (lf 7010609527555859234970) (lf 8265118743802991411352) (lf 141303956185305))) (node (node (node (lf 110512261177481) (lf 3244303) (lf 110512261177481) (lf 110512261177481)) (node (lf 819750800968704162) (lf 117660227125306) (lf 819750800968704162) (lf 819750800968704162)) (lf 11806208975238779568160) (lf 123709890961569)) (node (node (lf 1253509) (lf 3359035) (lf 1253509) (lf 1253509)) (lf 103915728511147) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 10478164998020239958042) (lf 3342687) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 12282388627) (lf 186922681647172) (lf 974931)) (node (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (lf 4094009373) (lf 16846151899) (lf 17114816747))) (node (node (node (lf 112711552966797) (lf 3490073) (lf 112711552966797) (lf 112711552966797)) (node (lf 89464347826477860678582280) (lf 126457259802696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 13060772241828668530722)) (node (node (lf 10256777031044749778962) (lf 3547567) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4228243499) (lf 5436448837) (lf 128108474212521)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (lf 93696104730989123407855638) (lf 12618104419007622332438) (lf 1859795)) (node (node (lf 15235113123) (lf 109961632350236) (lf 15235113123) (lf 15235113123)) (lf 35738356244511) (lf 6241820701) (lf 14093884496544902529086)))) (node (node (node (node (lf 4630585349) (lf 141304291852512) (lf 4630585349) (lf 4630585349)) (node (lf 15369314469) (lf 136350717116456) (lf 15369314469) (lf 15369314469)) (lf 106115691405471) (lf 69825364451415)) (node (node (lf 82209907429036952849055752) (lf 3227943) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 954875284611965060) (lf 1062977070778040484)) (node (node (lf 1261038684137005064) (lf 3293515) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 35737416605737) (lf 53331750395921) (lf 9224444023324234498218)) (node (node (lf 35736342749209) (lf 3506547) (lf 35736342749209) (lf 35736342749209)) (lf 66524279021593) (lf 136903762043033) (lf 17114783959))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144907794660253730) (lf 109963377180726) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9371810785588483047582) (lf 1144037465621479582)) (node (node (lf 1728659) (lf 3457325) (lf 1728659) (lf 1728659)) (lf 33538393350157) (lf 44535120453641) (lf 131407143526599)) (node (node (lf 10404368998033204142098) (lf 3473751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1466419) (lf 12470404365078758055954) (lf 69826438324327)) (node (node (lf 106113677910173) (lf 3473789) (lf 106113677910173) (lf 106113677910173)) (lf 9224218816401005428890) (lf 8255152219) (lf 136905708339416))) (node (node (node (lf 900812294115631236) (lf 3490065) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1384489) (lf 109964048269376) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 8302034753247350751392)) (node (node (lf 14295474309) (lf 3195197) (lf 14295474309) (lf 14295474309)) (lf 130303739076749) (lf 7969930299079227113608) (lf 66527500738601)) (node (node (lf 10537361549) (lf 3473761) (lf 10537361549) (lf 10537361549)) (lf 1548453) (lf 14564368595) (lf 1007667)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 1810525) (lf 16846119099))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 117661971955796) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692805) (lf 15772475619)) (node (node (lf 100615985504407) (lf 3293509) (lf 100615985504407) (lf 100615985504407)) (lf 7449600047) (lf 7315497029) (lf 1117020816129196200)) (node (node (lf 86441664369572614550798358) (lf 3309929) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015642841255) (lf 119311441649815) (lf 2023543)) (node (node (lf 55528088969251) (lf 125354795368476) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956087) (lf 123709890977949) (lf 141304358985967)))) (node (node (node (node (lf 9592613182895642705925) (lf 3162371) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 15369281669) (lf 105564659515436) (lf 15369281669) (lf 15369281669)) (lf 140200686117047) (lf 12913288357932669026334)) (node (node (lf 14026940553) (lf 3375401) (lf 14026940553) (lf 14026940553)) (node (lf 129204361715875) (lf 136354743648356) (lf 129204361715875) (lf 129204361715875)) (lf 56630687899719) (lf 1892455)) (node (node (lf 88520954929289) (lf 3211601) (lf 88520954929289) (lf 88520954929289)) (lf 11215841098488869093392) (lf 123709085556937) (lf 7315742765)) (node (node (lf 35736342732825) (lf 3408249) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550665770) (lf 136903762026697) (lf 16577650871))) (node (node (node (lf 9740205143287027277828) (lf 3211529) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 53332690051105)) (node (node (lf 10537345171) (lf 3211569) (lf 10537345171) (lf 10537345171)) (lf 59926403915789) (lf 12101532530700077023300) (lf 8781695141208057757862)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 3959840803) (lf 14698602707) (lf 1648386740300103726)) (node (node (lf 123708011454623) (lf 3383707) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026781) (lf 6376087579) (lf 1007723))) (node (node (node (lf 24740957888517) (lf 3211543) (lf 24740957888517) (lf 24740957888517)) (node (lf 57728185999399) (lf 125357211287616) (lf 57728185999399) (lf 57728185999399)) (lf 106115557105825) (lf 9445746396616225063072)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (lf 8707709976289488486540) (lf 745549) (lf 136904835916005)) (node (node (lf 8117414157133615939724) (lf 3195235) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638441930775) (lf 14564368581) (lf 13651140118577370775602)) (node (node (lf 3422904355) (lf 1245208) (lf 3422904355) (lf 3422904355)) (lf 12953559213) (lf 6241869909) (lf 208915397312572))) (node (node (node (lf 1433759) (lf 3522845) (lf 1433759) (lf 1433759)) (node (lf 1044931881915957384) (lf 1736788) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 55531042021381) (lf 55531981545509)) (node (node (lf 118209782210711) (lf 3260743) (lf 118209782210711) (lf 118209782210711)) (lf 12819243183) (lf 100344827939109294114897932) (lf 7315742819)) (node (node (lf 14966595743) (lf 3457387) (lf 14966595743) (lf 14966595743)) (lf 1107986125593821334) (lf 9076770979996205891734) (lf 8121147447)) (node (node (lf 55528088969221) (lf 139648446742556) (lf 55528088969221) (lf 55528088969221)) (lf 34638576148511) (lf 121510330736797) (lf 141304358756543))))) (node (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 109962437656616) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 1826911)) (node (node (lf 5435957261) (lf 3359011) (lf 5435957261) (lf 5435957261)) (node (lf 58827831877675) (lf 126458199326806) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 13134568226422340206628)) (node (node (lf 18143619768329) (lf 3457353) (lf 18143619768329) (lf 18143619768329)) (lf 12819226791) (lf 15906480325) (lf 7181459499)) (node (node (lf 14966579351) (lf 3285391) (lf 14966579351) (lf 14966579351)) (lf 66524816023607) (lf 136903762043093) (lf 7986798647))) (node (node (node (lf 1351813) (lf 3260675) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 125355869110316) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 140202833862871)) (node (node (lf 1204243) (lf 3522857) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 2031736) (lf 26941055131661) (lf 26941055131661)) (lf 14362935495) (lf 61029808136231)) (node (node (lf 972865490711134344) (lf 3424597) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751766697) (lf 123159329734800) (lf 13429720636300764741676)) (node (node (lf 35736342700049) (lf 3539321) (lf 35736342700049) (lf 35736342700049)) (lf 105016045559979) (lf 136904298930329) (lf 1693419988264484920))) (node (node (node (lf 110512261111941) (lf 3326221) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059360931) (lf 105565599039546) (lf 100617059360931) (lf 100617059360931)) (lf 35738222010401) (lf 141302345490653)) (node (node (lf 10537345157) (lf 3473719) (lf 10537345157) (lf 10537345157)) (lf 90673421238057828838834188) (lf 119310502125765) (lf 66527500755045)) (node (node (lf 33537319477275) (lf 3244383) (lf 33537319477275) (lf 33537319477275)) (lf 1466515) (lf 51132995625029) (lf 139654017663150)) (node (node (lf 123708011454621) (lf 85772107743256) (lf 123708011454621) (lf 123708011454621)) (lf 35738221912093) (lf 16846135515) (lf 8523833403))) (node (node (node (lf 95118293082253) (lf 3408153) (lf 95118293082253) (lf 95118293082253)) (node (lf 89462576903014139050622984) (lf 117661166649416) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595480224) (lf 7181492323)) (node (node (lf 47832447000599) (lf 3440961) (lf 47832447000599) (lf 47832447000599)) (lf 3288719399) (lf 1925339) (lf 128108608430249)) (node (node (lf 6375612447) (lf 3539301) (lf 6375612447) (lf 6375612447)) (lf 34638307581975) (lf 52232641372183) (lf 2056419)) (node (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 6510321741) (lf 69826975096895)))) (node (node (node (node (lf 1089541) (lf 141304358969537) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 125355600674856) (lf 11611218085) (lf 11611218085)) (lf 96114251522628260181950494) (lf 69825498701911)) (node (node (lf 3288604689) (lf 3309861) (lf 3288604689) (lf 3288604689)) (node (lf 10994736881380318609451) (lf 125359358771296) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 1261038684137005078) (lf 3195211) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 26941189365801) (lf 8707854109071898083468) (lf 16040943843)) (node (node (lf 18144022470681) (lf 3359091) (lf 18144022470681) (lf 18144022470681)) (lf 35737953443865) (lf 123709622509721) (lf 16712130775))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540137507) (lf 139649520484396) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 140202699612319)) (node (node (lf 10109185075051814371347) (lf 3326251) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 33538393350181) (lf 44535120453701) (lf 108203214782563847118569510)) (node (node (lf 50029725442067) (lf 3359063) (lf 50029725442067) (lf 50029725442067)) (lf 797232803100295312) (lf 5704933395) (lf 130307833036972)) (node (node (lf 87045020344130017658339344) (lf 3391869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9224227824150620029098) (lf 9150593986187708924056) (lf 1153058410315186392))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583082487970) (lf 123157785346106) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 11806208975238779502624) (lf 123709890896033)) (node (node (lf 14295441541) (lf 3391803) (lf 14295441541) (lf 14295441541)) (lf 130304007577771) (lf 128106595131529) (lf 66527500754985)) (node (node (lf 85837127663781805736280076) (lf 3375457) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12550824099) (lf 1531274456545771588) (lf 974899)) (node (node (lf 123708011454609) (lf 102264782405656) (lf 123708011454609) (lf 123708011454609)) (lf 11658630518499585654812) (lf 14967070875) (lf 17114816731))) (node (node (node (lf 774704907479523460) (lf 3522841) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 89464347826477860678565896) (lf 1638472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734412161093) (lf 15504023779)) (node (node (lf 10256777044239291965458) (lf 3178821) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 7449468971) (lf 6241787981) (lf 136904835670185)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (lf 93696104703966975552176150) (lf 12618104422856248573974) (lf 1859763)) (node (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956091) (lf 6241755165) (lf 14093884496544902398014)))) (node (node (node (node (lf 2483134469) (lf 141304291852480) (lf 2483134469) (lf 2483134469)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (lf 140200686117051) (lf 52232909938719)) (node (node (lf 10805715085) (lf 3260711) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 139653010145376) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878649892996) (lf 1044961022799544484)) (node (node (lf 10805780631) (lf 3342667) (lf 10805780631) (lf 10805780631)) (lf 26941055115281) (lf 53331750363153) (lf 1941613)) (node (node (lf 53328528793625) (lf 3539315) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 123709622493385) (lf 17114783927))) (node (node (node (lf 40133852274697) (lf 3522821) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912193109426215) (lf 116560447045686) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 9371806279240076607646) (lf 1144036915530088606)) (node (node (lf 10403111059) (lf 3522861) (lf 10403111059) (lf 10403111059)) (lf 59927477755949) (lf 57729796874309) (lf 131407143297191)) (node (node (lf 10404369013426501148690) (lf 3490135) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959873587) (lf 14430150867) (lf 69826438324271)) (node (node (lf 123705863954589) (lf 3506557) (lf 123705863954589) (lf 123705863954589)) (lf 9224227823600260169882) (lf 6241869851) (lf 140754200363224))) (node (node (node (lf 24740152582149) (lf 3358995) (lf 24740152582149) (lf 24740152582149)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 9445746397716005191840)) (node (node (lf 1745053) (lf 3162431) (lf 1745053) (lf 1745053)) (lf 6936768500368374268044) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 12617924772) (lf 14832804051) (lf 811091)) (node (node (lf 2617548835) (lf 117657945423896) (lf 2617548835) (lf 2617548835)) (lf 12685107373) (lf 53332555817045) (lf 7315628093))) (node (node (node (lf 148437157003280) (lf 3326235) (lf 148437157003280) (lf 148437157003280)) (node (lf 792726454291169416) (lf 123159530176596) (lf 792726454291169416) (lf 792726454291169416)) (lf 55530236715013) (lf 15504007331)) (node (node (lf 118208171548823) (lf 3342661) (lf 118208171548823) (lf 118208171548823)) (lf 91277957943850287122169894) (lf 5167947789) (lf 1117020815994978472)) (node (node (lf 10805829787) (lf 3359083) (lf 10805829787) (lf 10805829787)) (lf 855784546461073558) (lf 9076798002144061571270) (lf 8523817079)) (node (node (lf 55528357404707) (lf 126454307012636) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956079) (lf 123709890928845) (lf 141304358985919)))) (node (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 109962706092076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 12913288357932668993566)) (node (node (lf 11879587985) (lf 3408169) (lf 11879587985) (lf 11879587985)) (node (lf 129205167022243) (lf 139653278580836) (lf 129205167022243) (lf 129205167022243)) (lf 179226167279687) (lf 61029942616135)) (node (node (lf 119307817394327) (lf 3342673) (lf 119307817394327) (lf 119307817394327)) (lf 11215908654132681342992) (lf 114912724066449) (lf 7315693645)) (node (node (lf 53328528777241) (lf 3424633) (lf 53328528777241) (lf 53328528777241)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 9740205152083120300036) (lf 3326217) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 127004935774371) (lf 126456051843126) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 1585320401457348688)) (node (node (lf 1253523) (lf 3309873) (lf 1253523) (lf 1253523)) (lf 90671650296583557193433100) (lf 12101424440460528091144) (lf 9076843046387410583718)) (node (node (lf 120409073868947) (lf 3490139) (lf 120409073868947) (lf 120409073868947)) (lf 3959840787) (lf 14430134419) (lf 1648386740300070958)) (node (node (lf 88521223381137) (lf 3408255) (lf 88521223381137) (lf 88521223381137)) (lf 4362575931) (lf 6107586587) (lf 1007707))) (node (node (node (lf 42333143932933) (lf 3227927) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112241161) (lf 1572928) (lf 57727112241161) (lf 57727112241161)) (lf 141300197728433) (lf 1859683)) (node (node (lf 30238247673875) (lf 3326271) (lf 30238247673875) (lf 30238247673875)) (lf 8707709974640019669132) (lf 876635) (lf 128108608659657)) (node (node (lf 1302559) (lf 3375461) (lf 1302559) (lf 1302559)) (lf 31339772698647) (lf 14832804037) (lf 2056439)) (node (node (lf 87650737709102135901454371) (lf 136349643374616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953559197) (lf 51133398294557) (lf 1711434935858593852))) (node (node (node (lf 11678236816) (lf 3440927) (lf 11678236816) (lf 11678236816)) (node (lf 1044931881915941000) (lf 136353669906516) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 11953868503918762827780) (lf 59930430971973)) (node (node (lf 819742003801809042) (lf 3293511) (lf 819742003801809042) (lf 819742003801809042)) (lf 16040468655) (lf 14027432133) (lf 7315742763)) (node (node (lf 10671579287) (lf 3539307) (lf 10671579287) (lf 10671579287)) (lf 1107989974220062870) (lf 9076798002144061472918) (lf 8523800679)) (node (node (lf 55528357404677) (lf 94569274638376) (lf 55528357404677) (lf 55528357404677)) (lf 69823216705591) (lf 1008927827197329564) (lf 140204578824415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a6c556c6c71541 0x2ac62458560955f 0x2ace2ed86090c81 0x1e2455ac0e70ad9) (w 0x2ae605f800c956f 0x3255dc1e30019 0x2afe1028abd8426 0x6de0e281b700fd)) (q (w 0x2b063e687cf09d1 0x26bc561c9b11339 0x1f6c563c7a3158b 0x2b2e3e087da9593) (w 0x2442566c4e70c05 0x1427088231332 0x10c2568c479159f 0x2492569c07900f6))) (q (q (w 0x20e44754ad59362 0x2b6629e858095af 0x208a56dc98d12c9 0x20960028823904a) (w 0x534032812d108a 0x26ac425484582a2 0x2b7600280771042 0x267c56fc9a111cd)) (q (w 0x1e9c571c44d15c3 0x1c005821e95cb 0x2b9e058837c800f 0x2302574c00d049e) (w 0x2bb64718aeb937a 0x257c4b4c9bd12d1 0x7ec11686870d56 0x266a577c7870cc2)))) (q (q (q (w 0x16843d94af195d6 0x2bd64d889ae95e7 0x2be63ee8af791ca 0x2bdc2264afb889a) (w 0x2bee0d58afa95fb 0x2bfe2f985f709d1 0x269a41ac8351255 0x73c03f4b019072)) (q (w 0x17a43204b03837a 0x6e40e4807e960b 0x1dc41688528373 0xdba583c90110a7) (w 0x2c263c386ab0eb2 0xfc42489a91075 0x263c3ae483b80ee 0x2c360e5807e9617))) (q (q (w 0x1f72587c5070929 0x2c3c34a4b118bda 0x343398b138d2e 0x263c4de89ac962b) (w 0x219a4c7c75d0fba 0x14dc2bb4b179362 0x17ec2fa84e89633 0x2c764de88e29637)) (q (w 0x1dca58fc22d0d55 0x26844994b218a72 0x1d1a592c9c11647 0x1afc36086750616) (w 0x2c9e1a0824506f2 0x2704462c9a11189 0x2cae29b857a9653 0x1faa596c34d0019))))) (q (q (q (q (w 0x8740064b2f8c0e 0x183c3204b31841a 0x5fc05b80fe9667 0xd1c1a2800c966b) (w 0x2ce64b4899a966f 0x2cee33786e10d75 0xdea59ec9a1133d 0x9c0064b3f8682)) (q (w 0x2d0e0628abe9683 0x26ea5a2c38f08a1 0x6943204b47937a 0x2d2e4f68b498bca) (w 0x25b2465c8391195 0x2c744dd496d9342 0x2c76062800c9377 0x25425a6c5370af9))) (q (q (w 0x19045a7c9af1362 0x2d4e2d087b496a3 0x114a4abc95912ad 0x1b743d84b5595ee) (w 0x1e2c3d84b578f1a 0x1db42a9869696b3 0xdf40c281008aa7 0x26ac4874b5b86f2)) (q (w 0x1dc270884b16bb 0x23044de886496bf 0x1fba5b0c10f1183 0x7845a04b6387fe) (w 0x1e3c2c387b296cb 0x2da60c1814096cf 0x1a5a5b5caeb1139 0x2d1c4a74b6d8ede)))) (q (q (q (w 0x2dc637587b696df 0x2dce3c686dd0f5d 0x225a5bac7910f65 0x85413d4897930e) (w 0x164c5454b778dda 0x261c4554b798b52 0x26844b148ab90ea 0x16a42cf8a7e92c7)) (q (w 0x2df610a8a6a96f7 0xd5a5bfc5a90f6d 0x2b544ce4b818686 0x22a64d588a89707) (w 0x295a5c2c6e90f69 0xc9c52f4b8781a2 0x8240f74b899456 0x2e365c187a69717))) (q (q (w 0x21c2459c9b11165 0x2e3e42e88719356 0x1e8a5c8c5e50aa1 0x15ea475c8eb1602) (w 0x82455c4b018f2a 0x2e56295854c9727 0x1914418c83112a5 0x135c27f8498972f)) (q (w 0xd141ab44ff89b2 0x2e6e2d28a929733 0x105c1d84b9d824e 0x2e861028356973f) (w 0x25825c6cb8d1721 0xc9403f4ba39362 0x2e9e5618960974b 0x26d445ac98d1169)))))) (q (q (q (q (q (w 0x21f641c887c9753 0x1fa5d5c41906ed 0x2ebe17e8bad82f6 0xdda5d8c959136d) (w 0xdfa5d9c23d0696 0x9045d584190eca 0x25944c689289757 0x105620a807e976b)) (q (w 0x2ede20e87971005 0xdf25dcc23b04ed 0x1a5a5ddc23d0696 0x26344da4bbd8916) (w 0xb245d487da977f 0x1e343c784aa9753 0x2f0e3a987dc9783 0x114a5e2c7c10fb9))) (q (q (w 0x1c843ed48eb91d6 0x2b842294bc78f76 0x12943cc857c9793 0x2f363e883b69797) (w 0x2f3e417899d0f41 0x29025e8c8031551 0x20cc4d14bd3870e 0x2f5e4b287a317ab)) (q (w 0x9ea47ec98711f9 0x10bc1bd4bd9848a 0x26c443c4bdb8f2e 0x2f76337869290f3) (w 0x1fa5efc20704f5 0xd3c0064be18606 0xa5c16c4be386a2 0x2f9e3c887b497cb)))) (q (q (q (w 0xdea5f4c24100fd 0x78413f4beb8822 0x108403f4bed84fa 0x30c55f4bef883e) (w 0xd5a5f9c35717e3 0x2fde59b8bf5957e 0xdea5bfc6ef16fd 0xc8403f4bf9884e)) (q (w 0x5ee0bd8be08643 0x2f860bb83b1076a 0x10525fdc60f0fdd 0x20b448b44138826) (w 0xed220ac86309c2 0x1da42bd482d852e 0x2cb61a58b2c97fb 0x2ffe31387951009))) (q (q (w 0x1fa600c22103dd 0xe92601c4290856 0x1b143d04c058e0e 0x30265e487a4980f) (w 0xdea605c77d070e 0x108c1d74c0d8f2e 0x30461eb83b0981f 0x1a52609c90f09c1)) (q (w 0x1e741bd4c158ce6 0x303e14a8c0e982f 0x306609c84250761 0x1f72607cc0f00fe) (w 0x14a42bd4c1b8eaa 0x1e0c1ff836c983b 0x249e4d08926983f 0x2bdc2274c219366))))) (q (q (q (q (w 0x309636c87a89847 0x309e3a787550fdd 0x1fc2614c7c70739 0x12f23f8c7f30e92) (w 0x15aa3f9c4c1011a 0x173c31a4c2b8a56 0x1c043424c2d8306 0x26844d94c2f8df6)) (q (w 0x30ce3dd87da9863 0x30d625586e7094d 0x1a1a61bc9ab1041 0x12942be4c398cc2) (w 0x24342704c3b81f2 0x1074401481f903e 0x30f63888772921b 0x112a61fcaeb1359))) (q (q (w 0x3d403f4c4187ea 0x188c29e85769887 0x31163bb87a48c47 0x311e10b84930d2d) (w 0x19bc24586df0d2d 0x312e24785609893 0x5f4626c09f00fd 0x314610b827a989f)) (q (w 0x2b143ed4c538dd6 0x213c4c388da98ab 0x316603b840f18af 0x11a262dc3d11701) (w 0x50262ec1c9065a 0x24ba62fc0b30b92 0x2d543ed492f937a 0x1b441354c618356)))) (q (q (q (w 0x5fc0a04c63845a 0x31961d783ad0faa 0x319e365822d04d1 0x1a1c634c7510fb5) (w 0x1f6c57b844a98d7 0x9e2636c7c107d2 0x10dc2344c6f8dc2 0xdaa638c07b0656)) (q (w 0x1afa639c787045a 0x19bc3cc84a50dbe 0x31de07c837c98eb 0x1252586c1bb1619) (w 0x1a5434b85070046 0x311c10b8c7984f6 0x1f7c3a8868698f7 0x31fe56f886898fb))) (q (q (w 0x3741f3810f0892 0x1a5a640c37d06f2 0x25644364c83891a 0x43c643c9a5190b) (w 0x442645c7a91913 0xec3d48c8d990e 0x8a41fd836a991f 0x324e03682e09923)) (q (w 0x244a64ac2210d59 0x2504414c4e11052 0xeee1dd844a9227 0x1a624a0c1f904dd) (w 0x8f41bc4c97891e 0x47608e82769933 0x1de464dc6cd0f4d 0x327e3708694993b))))))) (q (q (q (q (q (q (w 0x452650c7791549 0x1ba43d74ca38076 0x329e2368550994b 0x1eca654c19f1945) (w 0xf9c1bc4cab8b2a 0x32be07c837a995b 0x2e52658c4730aa1 0x1d5c2a64cb388e6)) (q (w 0x17946584cb58d12 0x32e60d5810e996f 0x1bbc65dc5a90f69 0x32fe07c857c997b) (w 0x227a660c6610d09 0x2c5c4924cc39746 0x228c4c6886a962f 0x24944b08cb4998b))) (q (q (w 0x331e3be87a692c3 0x1382664c19d0899 0x1df452249119222 0x33361de8cc89997) (w 0x1532667c0fb06f9 0x1d34668c689176a 0x20bc4ce87a70e96 0x2b7c482482f92c2)) (q (w 0x2b7e56f88a092c3 0x2f246124cd388a2 0x8541ab4cd58722 0x22864d088a099af) (w 0x152a66ccadf04dd 0x14ac3d38cdb9706 0xc1c1bd4cdd8ef6 0x2c0588ae906fa)))) (q (q (q (w 0x30e2574c76b0ebe 0x1ea266fc7a1174e 0x9141bc4bc99792 0x338e57887a699c3) (w 0x1dc48d89a91091 0x228a673c51919cb 0x2f5445148339066 0x2f5637187ae9147)) (q (w 0x1132425c84b00ed 0x20e44374ce991ca 0x21a64d088689073 0xd5a436cbb110d9) (w 0x2efc4b2486f87ba 0x2efe0cf864492cb 0x33ae195832300fd 0x1a5a676c49d0d59))) (q (q (w 0x1e241b64cef8dd6 0x8f45ad4cf181ce 0x33d62c687b299e7 0x1f7c67bcc210a95) (w 0x33062398cc099f3 0x31b267dc22106f9 0x37c56e4c6d877e 0x1d4c2a54cfd81c6)) (q (w 0x34065768cf099ff 0x2b3a681c5e30a95 0x135a682c6670cd2 0x16a43778d07809e) (w 0x342e1ec83569a13 0x2ed43424d0d8eca 0x343e29584730a9a 0x8e01184cf00a5))))) (q (q (q (q (w 0xdda267cb97133d 0xefc56543778682 0x340c61087dc972f 0x26bc56187a49843) (w 0xdec1838bac9587 0x145c2614bad86fa 0x344e3b185609a23 0x1b2c6338cc30d0d)) (q (w 0x31fc2294c678cc2 0x20643d94d158226 0x33c4576844c9a2f 0x2cfe3c88b3e95db) (w 0x1f7248bc91709c1 0x346e3e08d198bd2 0x26400f812300a5 0x2a343c48a449a3b))) (q (q (w 0x2a943c38a449a3f 0x7c09180509a43 0x14f431a41238132 0x24ca691c57d0afe) (w 0x24ce32088319062 0x34963c986770ee5 0x4425c1cb830a91 0x3742b64d2781be)) (q (w 0x34ae07381109a53 0x23ca696c7fb06f1 0x207400248f39332 0x1dec3d0481d9352) (w 0x34c63dd87ee9a5f 0x15a2699c9b30fb1 0x9f269ac5310c12 0xa5c0f74d37809a)))) (q (q (q (w 0x80c14b82d69a73 0x34f638982a09a77 0x15ea69fc79d0ee5 0x1f726a0c0dd0c0e) (w 0x2b0c3ee4c319862 0x35163dd87771a87 0x17fa628c04718a1 0x2a6a2ffc60509c6)) (q (w 0x14ac2b646058e42 0x3526196807e9a8f 0x1f746a5c7530a91 0x26c44d989251a9b) (w 0x24964cf899d1342 0x24ae4958bb10fc1 0x201a566c4e51599 0x1f82403c8090ebe))) (q (q (w 0x24bc4cd48099586 0x353e291865a9763 0x3546216842f00fd 0x1c441bc82450e89) (w 0x1e5c40388050ed6 0x2e961968ba49aa7 0x355650386cf14d9 0x355436c86cd1421)) (q (w 0x106c20c807e9aab 0x141428084d28833 0x32863bb8ca08a0b 0x17162e285c30aed) (w 0x7060e081cd0bfd 0x2fa26abc24106f1 0x2fa61bd837901ea 0x9e24d7cbcf135d)))))) (q (q (q (q (q (w 0x14ac2a54bcf8442 0x14ac5c187a49ab3 0x162c5fe88049707 0x29425fec7950c4e) (w 0x105c2334d5b8f82 0x183c5264d5d87a6 0x28e2527ca4f14a6 0x332a6afc77b0efa)) (q (w 0x1dac1d64ccb8eee 0x159c35643ad8766 0x35861b3856c8767 0x1da427c987109d) (w 0x358e2058c5798ae 0x35963cc84a50afd 0x1f72446c9ab1119 0x1d5c2a54d678f76))) (q (q (w 0x15e43b1857e9ad3 0x15fe56287dc8af3 0x10de03d8079086d 0x220642489a91101) (w 0x15a20d7c077035e 0x1da6b5c63f095e 0x18545af48819102 0x5041d84d6d8c32)) (q (w 0x35c63b283ae9adf 0x200a6b9c6d30f4d 0x1f4c385870d1ae2 0x35d656287d89ae3) (w 0x1f726bbc0f90af1 0x189c4054d7999ee 0x142c28682dc9af7 0x171c2e188048a1b)))) (q (q (q (w 0x35fe433810e9afb 0xdea6c0c76b1009 0x15da6c1c79d01fa 0x1eec6184d858c0e) (w 0x2d1c4cd499f933e 0x243c4d589829863 0x21ca487c4e10e76 0x208e09a80051046)) (q (w 0xeba14cc29903dd 0xa5c1d748738fa6 0x362609a83a29b0f 0x1e9a585c9bd1615) (w 0x3ec1bd4d8b8db2 0x363e56187d89b1b 0x7ba6c8c7bb0eee 0x27c5d74d938ce6))) (q (q (w 0x23364de88cc813f 0x1a32469c8ed11a5 0x363a5d7c9a315b6 0x1b5454d4d8f8bc6) (w 0x365e116826a9b2b 0x9da6ccc4730981 0x20840024d9b8082 0x13845ae89449043)) (q (w 0x10226cec61b16bb 0x1f44405440998ae 0x30dc42e4c578f2e 0x213c03b4c37800a) (w 0x341e2528d06909f 0x367e29580e70ad5 0x36863cc84a50d71 0x20446d1c6270cad))))) (q (q (q (q (w 0x107440884689b4b 0x36a667f87dc9b4f 0x35726d5c6610d55 0x55c62f4d5d9022) (w 0x317e1828d3c82af 0x2dda62bc42718ad 0xcdc60f4b77809e 0x30e63638c38983f)) (q (w 0x323a577c6cb15dd 0xd246074c8f872a 0x31c603c8c70981f 0x12415c82b0009) (w 0x20dc00e4005904e 0x209e4268076803b 0x1da41bc84900ed 0x215404a407790a2))) (q (q (w 0x212642c80ae812b 0x2ba426c857015d 0x21fc0ba40af90b6 0x214644481de82eb) (w 0xbda0efc88703bd 0x245427042f79172 0x13f648c84fc89c3 0x170229ac9210a69)) (q (w 0x24fc2e04855927a 0x170649d85c090af 0x1c22336c95d0cd9 0x25f4384485992f2) (w 0x21fe4bf870890b7 0x1c22443c9770e11 0x26443ae470992f6 0x22e64c9875c9113)))) (q (q (q (w 0x1d7248ac9970eb9 0x26f4426475d932a 0x77e4de81de909b 0x170217bc9bd05ed) (w 0x26f444345c1937a 0x241e4c68906910f 0x13f248cc98d12dd 0x263442d44fd931a)) (q (w 0x24264ac890890b7 0x252490c959126d 0x256442b409592b2 0x233e4d888ce90af) (w 0x2142424c9b11091 0x26c442a48519362 0x21664d8885890ab 0x2412444c9b11111))) (q (q (w 0x268445c49059342 0x22de47688b69173 0x72453c8ed114d 0x23b4057401d91da) (w 0x23b64d48942815f 0x235a448c9a91121 0x26a441b48d79352 0x210e4d58842906f)) (q (w 0x23c246ac9ab11a9 0x26ac41048f19356 0x24de4d58c129043 0x23ea336c9ab0cd9) (w 0x266442f48fb9332 0x22564cc889490bf 0x1229ac9990a69 0x252c47f4005930e)))))))) (q (q (q (q (q (q (q (w 0x23d64a588f491ff 0x138203bc94b00ed 0x238441f44e19296 0x211e4708846907f) (w 0x21da431c8e110c5 0x2384442487791c2 0x226e470889a910b 0x237a457c8e1115d)) (q (w 0x238441548df91c2 0x23863c48d9e9057 0x303a49dc6d9191d 0x1e6c593493d87b6) (w 0x4fe09f800c927f 0x1af635e87610d81 0x3409f83510769 0xd3c1da413f8faa))) (q (q (w 0x17243ea813f1287 0x17bc3de8910827f 0x252e3f087db0bc2 0x104c03f81390759) (w 0x25763328b0a92b3 0xf4c191832b12b1 0x25663e88b9e8647 0x109c4b7c7d1075d)) (q (w 0x92400649778692 0x2f324bdcca112f3 0x12a24bec349084e 0x25fe2bc857b0f32) (w 0x13a24c3c53b0ac1 0x19524c6c29710e6 0x25324c8c65d0ffa 0x16c430d808f10a6)))) (q (q (q (w 0x113422587dd02ce 0x2d1c56b8af51a62 0x1eec4cd89a7133a 0x17a40d2814c9327) (w 0x1e4c3a086b8932b 0x26663c1836a932f 0x2524d0c1fb04dd 0xcba04ac0590a2e)) (q (w 0x19bc58949a980f2 0x1e3c54349ab8dba 0x1c145af49b18f1a 0xe0c1c289c8937b) (w 0x2c1e58384a2964f 0x2f3611281f304d5 0x33f2607c4750aa1 0x144426d4c13844a))) (q (q (w 0x323e2a8864508da 0x304a69ec28315b9 0x181c60e4c138452 0x367e25284d4983b) (w 0x15da1ddc3150775 0x30c0a14dad8eda 0x1e345ea414382ba 0x36c624d85789b5f)) (q (w 0x326ccc6d71b31 0x241c4354db38186 0x36de10483569b6b 0x262439d4db9868a) (w 0xe94177870500ee 0x1eba6ddc7c70fda 0x22ac1464dbd8b22 0x34c6d948ab826a))))) (q (q (q (q (w 0x3706297854a9b7f 0x370e18b80590591 0x371629780df1099 0x4526e3c02f04d5) (w 0x2d7a6e4c0350352 0xe926e5c60b0c26 0x21d41468dcd826a 0x373e03b884f115a)) (q (w 0x32d26e8c1e70ee5 0x32926e9c6d708e6 0x19843564dd58b22 0x1e1c11686cb1baf) (w 0x209c47d84a09bb3 0x2fee3c08bfa9bb7 0x377628b85131b95 0x15a26efc2ff0e89))) (q (q (w 0x1a526f0c7eb164a 0x1d1c126870b03c2 0x19bc63a86b90612 0xc243a34de3894a) (w 0xd5a6f2c6b90d7e 0x2406d4de78682 0x1b7434a4de98016 0xc1c1274deb8cde)) (q (w 0x37be2f2854a9bdb 0x37c607e86350aed 0x21926f9c1e1049d 0x37de2b58df5925e) (w 0x27ca640c2211901 0x4026fcc1ab033a 0xdf40c28dfb8162 0x1c2c3a24dfd86f2)))) (q (q (q (w 0xdf406e81109bff 0x38061a0826d0442 0x2fea701c1fb0d0d 0x3802702c7c707de) (w 0x32c2703c8a71072 0x1a22704c86715aa 0x38246544e0b92ce 0x207c48d4e098bca)) (q (w 0x95c2294e0d8a32 0xfdc1fc88269c1f 0x37c66f8857c9c23 0x1ec2709c0e11049) (w 0x106c6754e158f22 0x333270bc46b08ca 0x1e41994e1987de 0x11e45af4e1b80fa))) (q (q (w 0x121c36f86929c3b 0x3886236850e9c3f 0x152a711c4030fdd 0x1ed2712c52d0bae) (w 0x38a63748e278b22 0x3292715c6e30f69 0x1b8c7134e2d8b46 0x38c61f38b3e9c5f)) (q (w 0x1fb2715c5a31c55 0xec7004e3387ce 0x38d639986ba9c03 0x153267ac78f19e9) (w 0x14bc33ecb0b0cfa 0x38de0fa81fd1042 0x38e63e386131c45 0x1fba71dc8810365)))))) (q (q (q (q (q (w 0x120271ec16502ce 0x14bc2a5854d09e6 0x20dc42588ef1042 0x1f1c0b88e229c7f) (w 0x14bc61b80ee9c47 0x182c2e04c378a56 0x152a720c52d0bae 0x43a721c52d0b62)) (q (w 0x43a722c19502e2 0x388e3e38e3d1c46 0x112a723c9450c35 0x1132724c31307d6) (w 0x9a2725c19507da 0x1b7c6f14e4d861a 0x390c30d4e4f8f32 0x1f1c1ff8cf10fde))) (q (q (w 0x177c72185c09ca3 0x152a2e0c52d0262 0x31cc6dd414b8296 0x394411c45df87fe) (w 0x15326ddc893128a 0x24dc729c54b09e6 0xbc00d826e9cab 0x396627a85509caf)) (q (w 0x23bc19e895d0901 0x257648b881f1056 0x30164668c051615 0x154272dc8f30901) (w 0x190272ec4ef09da 0x19a43564e5f8c1a 0x175e2eb86409cc3 0xeea731c03b04d5)))) (q (q (q (w 0x34c0064e6587de 0x9a4009826c9ccf 0xef40d2844c9cd3 0xd40d381149cd7) (w 0x39be0fa86869cdb 0x39c620384051095 0x15ac739c0dd06f5 0x39de3bd8c2a9ceb)) (q (w 0x4526d2c58b1b49 0x1a620cdc0350336 0x6ac2264e7988da 0x39f619f88249cf7) (w 0xde273fc52f0a99 0x1e5c740c341083a 0x3a1605483a29d07 0x38da743c3fd06d9))) (q (q (w 0x2b544cd81f51cfa 0x67c6454e37933a 0x2d1c3bb8e229d13 0x388e4d388391336) (w 0x3a2e13781d704d9 0x3112746c1950899 0x245a747ce6515c2 0x1d4c3e487cb1ca6)) (q (w 0xbc0fe826e9d23 0x3a5633986989d27 0x209a74bc6730019 0x10742324e99834e) (w 0x3a7644582009d37 0x304e1b58c1306d9 0x3a7e0f9822504d1 0x20944a0c02f1281))))) (q (q (q (q (w 0x67c7284ea19d3e 0x21c44a48115026a 0x33f4425884f005e 0x390c60f80df0bbe) (w 0x8a411287c70fde 0x177e19b83ff06d6 0x1dca751cb9501dd 0x92c3a34ea58a7a)) (q (w 0x12943cc8de30d72 0x195a6f1c66f18ea 0x1b7c34a4ea78b16 0x329c34c4ea98cde) (w 0x39ba653c7170fae 0xcdc7284e6f8cca 0x28ec6d28a349d57 0x36963be8d5f1996))) (q (q (w 0x3ab600680c313c9 0x3abe10e821b041a 0x28ea758c34106ae 0x3ace3be8ccb1022) (w 0x2d7a75acdbf13e5 0xbc60983fd07f6 0x5a41cf4eb7806a 0x3adc077816f1d73)) (q (w 0x2e543ad874d0a5e 0x218c47784810a9a 0xbc1ca8917103e 0xf7c1ee89e49d6f) (w 0x303620e8c0c9d77 0x33aa2f8c9130be1 0x44a489c4611b06 0x3275ec19701c6)))) (q (q (q (w 0x3afe06180d31732 0x2a6c4fc8a2b0436 0x27cc1f18a249d83 0x3b161f18a2a9d87) (w 0xf8c4fe4ec793f2 0x3b1c7604ec9945e 0x114a760c71d0e32 0x2d7c765c31b034e)) (q (w 0x17747608ecd9c96 0x1f6c3ee85ed09f2 0xe543e083bf1c92 0x267457a89a715ae) (w 0x198c71b86869d83 0x3a8a71bc99d1746 0x38dc71f84810006 0x454478885f005e))) (q (q (w 0x212c4138ca31916 0x2b544d388391c76 0x23c61ca87a9133a 0x100439bc7370fd9) (w 0x2bac2ef88f09c6f 0x2b544d38839119a 0x2d1c3bb8e37133a 0xe543d48e231336)) (q (w 0x224c39a82388bbf 0xcfc1cd882110b2 0x1a142a38b0b066e 0xe6e5d186631d26) (w 0x14ac5ca80e112b9 0x4543f7802f0c36 0x6cc2008ca31916 0x20e44cd8b4716be))))))) (q (q (q (q (q (q (w 0x1ddc4ce8ad5134e 0x22141ca87a91c46 0x221649b8945122e 0x14bc58586611b75) (w 0x2bac7498825067e 0x65c31048f1968e 0x251428c86450c7e 0x37246588937123a)) (q (w 0x269c41c8e2519ba 0x26944ab899d15aa 0x1522751c3950f52 0x23c08a4ecf8a5a) (w 0x3a1619f8e849da3 0x1c9c15681f91056 0x3a2c136826f11e2 0xd408a8111011e))) (q (q (w 0x2334711888500ea 0x269c41c88a71336 0xe543d4899d15aa 0x244449b89170eee) (w 0x297a769c4e11302 0x3b561ca87a91d82 0x373638288711b99 0x37c11687ed1b76)) (q (w 0x3ac4520833707fe 0x3a2c136839b1536 0xd408a8111011e 0x1ddc71185df1c6e) (w 0x2bac54988111552 0x229c4cd8b47119a 0x267456a89a71072 0xee421c83950f52)))) (q (q (q (w 0x3ac47558a409b77 0x3a2c13688f11536 0x1d401a8115011e 0x1ddc7118885128a) (w 0x204455489371222 0x266c5a38aeb1526 0x2b544d38839114e 0x10e41ca87a9133a)) (q (w 0x17742f58dbb11e3 0xee41e183c50bc6 0x2bd43e087db0fb2 0x36ee1ca87a9133a) (w 0x1a643378b1f1541 0x2a6c758821b1482 0x15443a6846d1456 0x19cc6534eab8a96))) (q (q (w 0x1bf438c8eaa9daf 0x2b544cd89690df6 0x1c5c1ca87a9133a 0x1f5c1e283c30772) (w 0xa241d24eab9b76 0x20ac5af81350802 0x1c9c751847d1c72 0x245c27088771302)) (q (w 0x14bc27a88f11b92 0x15443ad874d0a5a 0x266c5a388cd0a96 0x267456a89a71072) (w 0x2602478c3950f52 0xc7a393c72709c2 0x23c24c0c077117e 0xf0c1e287d71d56))))) (q (q (q (q (w 0x23c63e08dbb0772 0x3acc71cc3ff0fd9 0x20447588aa91482 0x1c6475d8a931536) (w 0x3a8e3e0871d0df6 0x2a4c4088ed31551 0xf7c4fc4eab8872 0x17747518eaa9d67)) (q (w 0x1f742f685e309f2 0x2bd476a8dbb11e2 0x1ea44cd899d168e 0x31ca478c3950f82) (w 0x39f41ce4dbb866e 0x23c64788a7c9cfb 0x208445f831f1d15 0x1fa751c84b00ee))) (q (q (w 0x7f465a4eab81fa 0x32d65d18ad508fa 0x2772437c21b10dd 0x58c61b48f191e2) (w 0x11cc49d8ca30a9a 0x23c45284ed9872a 0x3b5e76b8dbe91e3 0x3b6e18983f70895)) (q (w 0x2d7c0ca83f90899 0x3b7e1b3826c9dbb 0x297a753c6271d4d 0x14bc6c44ee1877e) (w 0x19944124d898eb6 0x328c75b46659222 0x3ade1ca8115021e 0x2094111828903bd)))) (q (q (q (w 0x1d6c3ab852f0d06 0x2b542a58551196a 0x1a0c047826e8447 0xa2601a8551022a) (w 0xe943bb877d0819 0xcf4335828b1616 0x21c441088dd026a 0x2376466884b00ee)) (q (w 0x3a72771c3fd1825 0x1d5c3564e9d903a 0x3a6e74d8aa89dcb 0x222419b8ee79482) (w 0x9b2774ce9b1b4a 0xd408a808f0736 0x3ba43bb85df1c6e 0x198c342854708e6))) (q (q (w 0x229c4cd8b471cde 0xee421c899d1746 0xe543d489a71072 0x1ab439f88588737) (w 0x894335828b093e 0x3b9c6d28e3f172a 0x23dc4c5802f0902 0x214c08a8ca31202)) (q (w 0xe5421c8ad51c76 0x1df4520428b9d36 0x216619b8ee28cd7 0xe5449d81631945) (w 0xcdc0718e869dc7 0x3bae1ca8ee71d0f 0x3bb619b83fb1825 0x3b9c777c3371921)))))) (q (q (q (q (q (w 0x3a6c3358eeb0516 0x25a4575899d0bbe 0x269c41c84391336 0x19aa145c3950f52) (w 0x30122efc7771d36 0x14bc06f80a9081a 0x222c46b881d067e 0x2fbc5fe440d8402)) (q (w 0x19ae5478a6b150a 0x29bc5448c751541 0x8b4554866b11af 0x395c5ca84c51dce) (w 0x3a2c06e8439081a 0xe54136822104de 0x23d4240440d8bbe 0x80461b888f0a9a))) (q (q (w 0x8e439a86a88cd7 0x218447e8897093e 0x15345ca875701de 0xe5433580011cae) (w 0xcfc3338b0a8cd7 0x222c448881d0472 0x13142a38e570402 0x9bc74589690cd6)) (q (w 0x1fb211cc39504da 0xd9c06f89451b9a 0x103411c83371ca2 0x244047826d0bbe) (w 0x20401a8111022a 0xe6c145807500e6 0x266c5a388cd15d6 0x2b544d38839114e)))) (q (q (q (w 0x1ea44d28909133a 0x3b9a145c3b9072a 0x3ba21cdce371dda 0x1d343bb877d1db2) (w 0x2d7a335cad50e96 0xe547758ee71dda 0x10e44cd8aeb110a 0x269c41c8cb50cd6)) (q (w 0x20761ca87a9133a 0xcfc297867d04dd 0x244408a8825011e 0x32d4335881d006a) (w 0x2e8c453899b1cde 0x267456a89a71072 0x2d7a335c3950f52 0x3bac77383371922))) (q (q (w 0xe543d4899b15d6 0x19f621c88850bbe 0x1d6c07783670749 0x395c09a854d172a) (w 0x9b414682010002 0x21d40478e8b04de 0x45442e88ad111e 0x24dc27088290222)) (q (w 0x19f403a8073006a 0x229c4cd88cd0cd6 0x267456a89a71072 0x243a1d2c3950f52) (w 0xa2c1d2466b85d6 0xf142f185dd0bd6 0x1f6c3ec83b90786 0x1ea44ce8af50f82))))) (q (q (q (q (w 0x3b8c240428b872a 0x3adc44188ef0366 0x4421d2c937103e 0xe9401781b302c6) (w 0x24dc44183951d6e 0x5860b0839e874b 0x15340d9875b02ca 0x24dc75b83a51106)) (q (w 0x19f610d8698874b 0x257242ec20104d5 0x20bc6e985471b4a 0x20be1ca800303ea) (w 0x3b9c41280351a4d 0x244474d882f103a 0x10e45d1899b1da6 0x32d456a89a71072))) (q (q (w 0x3aec1ca87a9133a 0x1f043eb85e30bba 0xa2c390871f0e32 0x20be7118eea903b) (w 0x2bac488822316be 0x20e41448ebb1336 0x14b43a689a7114e 0x1ea44ce8ad50a96)) (q (w 0x1c64390881d072a 0x2c42111c28b0e3e 0x9a2144c7c1078a 0x88a40ec2f305d6) (w 0x1ea44ce8af50512 0x14bc4444223872a 0xe544174885867e 0x20be75d899b15d6)))) (q (q (q (w 0x237442588711b11 0x233457583950736 0xe6e75d8439168e 0x3b9c09a83370745) (w 0x38ec4418e3710e2 0xe6c01781150366 0xe5421c8b47119a 0x38e411c41b39d76)) (q (w 0x454048808f081a 0x1d404080350222 0x1bf437f88850366 0x266c5a387270df6) (w 0x20e44d28909114e 0x20bc4ce8ad5134e 0xe543d48ebb0bbe 0x7e474288248367))) (q (q (w 0x3a2c1378111055a 0x3adc1d2808f006a 0x266c4668aeb1222 0x2b544d38839114e) (w 0x1c741ca87a9133a 0x178c2ee85eb0366 0xa2c21c87c10fae 0x1ea44ce8af50512)) (q (w 0x3b5a0d9c223072a 0x28f450c89e70436 0xec47b84808473 0x21647768ea310a6) (w 0x3a6c71984648737 0x38c1738980874b 0x395c00d811104d6 0x1fb21cdc39b005e))))))))) (q (q (q (q (q (q (q (q (w 0x23c136840d06ce 0x372408881150122 0x1d40398081006a 0x1bec1d282390736) (w 0x14b429784f50e4e 0x15441dc83c30e9a 0x1f040d987dd0a96 0x229c4cd8b4715d6)) (q (w 0x242456a89a71072 0xa241458439134a 0xe543d4899d15ea 0x29f44788ed50446) (w 0x88e01781108367 0x113211cc5e913dd 0x27720b0c3ed02c2 0xcac5f741b38366))) (q (q (w 0x2942145c46508d6 0x198c70141b38366 0xe9610d8ea88737 0x1a5c206c66f1541) (w 0x86c2a6846d0faf 0x15242768518905f 0x21660d585e30c8a 0x1e943a6882f1535)) (q (w 0x1b144d98927167a 0x20be1ca86d50d9e 0x2a6c53783a51541 0x20bc3ed8717074b) (w 0x1b643678ee10f82 0x148c755482f8daa 0x162c25286550af2 0x2a24520824b0c4e)))) (q (q (q (w 0x1e943bd877d11ae 0x2a6c5378aa11d82 0x1e7c40d881714be 0xc546304883872a) (w 0x392c67288589117 0x1cfc44348599d96 0x2d7c3a58989050e 0x392472587a500ee)) (q (w 0x26cc56b8b3d1d96 0x1f043ed89ad1372 0x36ca39fc3951d1e 0x224610e8887841a) (w 0x27e439f87171d52 0x2a842f685dd0bd6 0x1e943a6854a8e7f 0x225e4d98927167a))) (q (q (w 0x2a6c537873f0fba 0x3b843e08a5f1456 0x1b64367882f072a 0x350a39fc1b30daa) (w 0x1cfc4ee482f8bc6 0x26cc49385488e7f 0x363c3ec874d11bb 0x2b545ca48f18bc6)) (q (w 0x1ddc54487a5133a 0x2a4c4088aa91bc6 0x1c5c394846d11e2 0x29bc10d83a50d2e) (w 0x23d654d8aa10cde 0x2cf43d2874d1a05 0x178c3ee89b3124e 0x3aa4246888691ef))))) (q (q (q (q (w 0x1f6c443c7170d26 0x17b44ce89f915ea 0x2aa43bb8d450f4a 0xf0c47b8a931022) (w 0xe543e088f51456 0x2a6c550866f14de 0x1e64252862291eb 0x2e5454484e90b16)) (q (w 0x1e94549899d15aa 0x2904236877d11e2 0x1a5c38b87290e56 0x1f0410d83a51c2e) (w 0x2a6c550866f14de 0x1f6c44389f88c47 0x1f044ce8af50512 0x28ac1e18a9b0cde))) (q (q (w 0x221c2ef87a4910f 0x29bc55088f50c46 0x1b6436a86c5072a 0x6cc39f89dd0d9e) (w 0x392442c45df94fa 0x26cc49389b915ae 0x1f043ee89b712ae 0x27e41ef8a5f0bc6)) (q (w 0x1d344d989271bde 0x1f042f1882f0fba 0x1542311c3950772 0x11b439fc9b3124e) (w 0x3b1c34b85ed0512 0x245a42cc2a50436 0x214c392871d0bba 0x2bd472487db0fba)))) (q (q (q (w 0x26740ca81a715ae 0x1dec3d28c09134e 0x3a3c5548ea71512 0x19bc42c8a2b062a) (w 0x29bc55088831526 0xee43e08a5f1536 0x3512311c623072a 0x188c2ef48598bda)) (q (w 0x1b1436a86d90d9e 0x225c14441b38366 0xf7c311c9f90bda 0x6ce2ef83950366) (w 0x27722efc1311c81 0x1f720d9ca7d0366 0xd1c3b9488395ea 0x6cc52845418a82))) (q (q (w 0xff41fd88268367 0x221e2f18afa87f7 0x225e10c82091b65 0x24144d948f19bce) (w 0x23de4078b5891eb 0x532482c52b1a05 0x2c2a4aec12b031e 0x241c4944afb8e02)) (q (w 0x1e2c4068e2c96b3 0x3ec29f8bca97fb 0x30de73389e6980b 0x1a4406d8ae90ee5) (w 0x1e4436e8de7043a 0x1e3c71446918682 0x86c5b6886e95d3 0x318649088c896db)))))) (q (q (q (q (q (w 0x324637485a317cd 0x368a145c3dd0515 0x328a672c80d0b1a 0x245a6c4c38f033a) (w 0xe7c37f813510ee 0xe7c0548da5873a 0x374e3ab85489b9b 0x2c5c0884de38d0a)) (q (w 0x1eba714c54d1c47 0x932716c78f0b1a 0x1afc35c8e338612 0x249c4824e378f1a) (w 0x1c847014e519366 0x17b439f82889caf 0x32c64938cb09d0b 0x178c3ee8e8f9366))) (q (q (w 0x38942378b5e9d37 0xf8c6f34ea38aa2 0x183c3f54ea78436 0x26d43ed4ea98f02) (w 0x395c3908eb795b6 0x23c61f188f09d83 0x3afa769c7330d51 0x286c4f48897912e)) (q (w 0x3b561dc83c90796 0x15da76bc22d04d9 0xf7c4f44ed98ed2 0x3b8e014800c9dc3) (w 0x2c62773cb550fc1 0xcec4104ee98c4e 0x38456e4eeb8672 0x185c4134eed81ca)))) (q (q (q (w 0xa7c0f746179222 0x1e7407c8b4c9de3 0x14cc41286169de7 0x2b3a30bc56d0ade) (w 0xdf277ac5310a66 0x1c6c1cd4ef78682 0xdec1258c428737 0x1fb2621c41906f2)) (q (w 0xbc08a4ef98eaa 0x3bf601484969df7 0x1abc77fc919118d 0x3fa780c22d18e6) (w 0x35043204f0382f2 0x3c166428957021e 0x127c783c8fb1221 0x32b61108cac9e13))) (q (q (w 0x5ac03288431095 0x2faa032c14d02a2 0xf5c1ab48438692 0xa825f5c20f0686) (w 0x31844704f0b83d2 0x4ec1d84c6199e2 0xd3c6c3413b86a2 0x3c2e1808f0a9b0f)) (q (w 0x3c3641088f9093d 0x1d34295852f0d5a 0x1e3c2c38b189e1f 0x17b467b82889e23) (w 0x3c4e37787b499ef 0x3b276ac3bf1da9 0xdac002816f10c2 0x664226400586de))))) (q (q (q (q (w 0x26ca78bc3f31e2b 0x1f0451848b99172 0x336666c84529e33 0x3c6e06e860712fd) (w 0x1ab278ec66f0d7d 0x20645b94f1f92d2 0x3c8e56f826c9e43 0x2552769ced31001)) (q (w 0x33140894955920e 0x37b459f4f2584de 0x3ca649089709e4f 0x33ca795c19f021d) (w 0x37d40874cf3868a 0x1eca797c56b1e5b 0x3640064f318b32 0x2ae279ac0c51e67))) (q (q (w 0x2c5c0874f37819a 0x152258bc19d0a96 0x20d44644bb5976a 0x3cee56a89309e73) (w 0x3cf6295854b0ad2 0x23061b788c10221 0x3aa26dec78f1b79 0x24844e085690ea6)) (q (w 0x3cfe354897112da 0x1a2426082590d59 0x24d45d189071232 0x1d646784f419262) (w 0x2bac5d183e70d0e 0x63444e889f08ca 0x39c1c48f2504de 0x2d160d58b449e4b)))) (q (q (q (w 0x2f527a1cad50a95 0x1ec25eac78d0b3a 0x3d027a2c78d0dca 0x12527a0c6c90cc2) (w 0x1d4c5fd4f478056 0x24bc5a38f498ad6 0x1aa27a5ce7b11c6 0x1d5c3454f4d92d2)) (q (w 0x33c43ad856a9e9f 0x1f143f54f5181ce 0x3d563ab86a89ea7 0x2d7a7abc0dd0af1) (w 0x14dc2b04f598f8a 0x3d7629585689eb7 0x33ea7acc7c31eb1 0x21040314cfb866a))) (q (q (w 0x3d1c3494f5f906e 0x16442544f479bd6 0x6246c14f618956 0x15e42be8d230ee2) (w 0x24844e08f489a47 0x3fa464c8c9118a 0x15f42bb81870162 0x3d8e67584629e93)) (q (w 0x112a7b2cf290add 0x36041bd4f678792 0x3da61ee8de69b03 0x2bf27b5c3870f45) (w 0x15ba7b6cc3307ea 0x184462c4f6f964a 0x3dbc6984f718c1e 0x3dce4b287e09edf))))))) (q (q (q (q (q (q (w 0x1d447bacd750f41 0x1ff41bd4f778e96 0x3e465f85790ee2 0x255c6b585489ef3) (w 0x3df62ea8f049ef7 0x25427bfc5911e25 0x2d642624f439e86 0x3e0678289b696b3)) (q (w 0x1b027c1c4b90aa1 0x67c58246c18dca 0x7c013827a9f0b 0x3e2663f81129f0f) (w 0x2d1c6984f8b889a 0x2d465a887dc9f1b 0x30827c7c4391031 0x3e462958c218bc6))) (q (q (w 0x1bbc7c9c59d0f69 0x3e5e1fc8b5e9f2b 0x32541be4f9987ee 0x15cc1bd4c9592d2) (w 0x3e7637587b09f37 0x10647b14f9f8f22 0x36027d0c1c3036a 0x1d120bec17902fa)) (q (w 0xde431988070d66 0x1e443b587cd0f9e 0x36063038ed28d67 0x24c2769c9191251) (w 0x6b42294fa395ea 0x1b743da4fa58636 0x6b45af4fa78f1a 0x112c2298f1707e2)))) (q (q (q (w 0x3eae2d8890e9f53 0x1ed27d6c7bf0fb9 0xf8c75f4faf8dd6 0x34d47d187dc9f63) (w 0x1e3c7bf4fa38f7e 0x1e2c40787b29eff 0x3ed63718cba9f67 0xdba7dbc4ed16bd)) (q (w 0x33f44258fb99dd6 0x9b40fe81f50636 0xe2446588a704d6 0x44a7ddc3f307e2) (w 0xe2441c88a71dbe 0x3ef65d186849dbf 0x351a7dfc0dd12fd 0x3f063c380e7093a))) (q (q (w 0x3f0e3f68b2906e1 0x3f1638c81f5159d 0x14dc2c3878f1e91 0x1fbc5b786409f8f) (w 0x3f2e3ad856c9f93 0x2fec08988391389 0x3bac4254fcd8356 0x3f462f186409f9f)) (q (w 0x6144024fd38356 0x15e43b4853f01fe 0x1ab27eac6270aee 0x232c48c836f0eb2) (w 0x3f5e3c38939126a 0x1d5c1b78eff0d59 0x12747eb856d0eb6 0x3afa7ebc78701ce))))) (q (q (q (q (w 0x3afe1ef88919122 0x38ba7ecc81319e9 0x61c07f4e2f8f1a 0x3f7612c81109fb7) (w 0x2b76114822515b9 0x65c3088df70225 0x26ee4dd8e7a9bef 0x1ed437284a91f8d)) (q (w 0x1e3c7efc5871f2a 0x3f8e39a8b5e9fc3 0x2b542f18bc31a05 0x3d143a24bc395ea) (w 0x313c40288070f9a 0x1e2c4078bef08ca 0x1882627c32d064a 0x3f9e4148fe59292))) (q (q (w 0x3fa637286ef0951 0x114a7f5c80d19e9 0x1c9418e4fed8356 0x1f843de87bf16be) (w 0x3fbe41b88bb0fba 0x3fc63de871d0fb5 0x17642f38917063a 0x214c41b88bb1fde)) (q (w 0x1ed245dc3f107e6 0x94c13b4fef8b0e 0xd1468e841f1fe7 0x83c1ee835708c6) (w 0x203c7a283270516 0x1aba7fac8f70dde 0x266c64e4ff79672 0x8b43ac86aa993b)))) (q (q (q (w 0x3b942b44ff998e6 0x1de436787a29ff7 0x23404486429ffb 0x70c0da807e8113) (w 0x3ffe44a8826836b 0x19040498173104d 0x1a1a800c2e90c8a 0x1e6c6214ba7974e)) (q (w 0x228e45187a69887 0x17847d6500384d2 0x1fc07a837e9f5b 0xdfe19683250832) (w 0x9da332c6630cc9 0x182c32050058442 0x2e9c3d350078bb6 0x1a12804c74f0eb2))) (q (q (w 0x1f6a805c54d0eae 0x1f62806c7bd0e32 0x3f741b7500f99fe 0x40461068b989fbb) (w 0x3a963e787951d49 0x404e181830703dd 0x403c3a98ca7105d 0x2bd456a85e31a06)) (q (w 0x378280ac7a5133a 0x183c79f87510eae 0x1ed26f0c49d0f02 0x405e3c68f3f8dca) (w 0x3042015c02b0019 0xd045734c118686 0x2afc5ec4ae7848a 0x1ed45ad81212033)))))) (q (q (q (q (q (w 0x9141a0837d0dca 0x1b043fd893ea037 0xde4573901b0aea 0x3d14122834106fa) (w 0x32573c6e50f6a 0xdf280dc217040e 0x1b0435d85750ede 0x1d1a2bac2450dca)) (q (w 0x1dbc33a83790ff6 0x333e1a68ccea03b 0x2e480e8c3d0e8d 0xde418587fb06fa) (w 0x1eec68c40b9869a 0x407e2f48b50987b 0x40767a282452039 0x408613c809b04f5))) (q (q (w 0x1f72811c5ed1ab1 0x7c09350258bc6 0x15602a8126a04f 0x40a61a5824906f9) (w 0xefc6398c3f0fb9 0x5fc080502b866e 0x6ac1c78ca2a05b 0x2aac3078a8aa05f)) (q (w 0x9fa818c7970f3a 0x13c13f5033809a 0xe1452050358dde 0xcdc1ff8372a06f) (w 0x394672887d8a073 0x11a281dcaf5178d 0x1e2c55441d383a6 0x40fe436810ca07b)))) (q (q (q (w 0x2fea820ccf714a1 0x39c1ff90391652 0x2b546ac50438f02 0x178c5fd89bf208b) (w 0xee47c850478f76 0x412e4078aa8a093 0x2d1c615835d17f5 0x41363c0860f125e)) (q (w 0x19025f6cbed04a5 0x184c3f74f439e86 0x1e0c738884b209f 0x414e4098a5ea0a3) (w 0x297a82acf3b1855 0x6d42305057a096 0x41144a843d587aa 0x246c28c50458c82))) (q (q (w 0x416e7bf8a88a0b3 0x379a822c5e32089 0xf245e35049a092 0x417e0d59044a0bb) (w 0x2902830c44316a1 0x26f2831c5a317ce 0x418c40c49bd85de 0x10e437789dd070a)) (q (w 0x249c68150638fc6 0x1c841e487e11366 0x40b462f897ca0cb 0x2cfc1bc80b1047a) (w 0x181c2138c5717d6 0x41243e0905f14a2 0x28aa82fc3410f16 0x8541078a9b20ca))))) (q (q (q (q (w 0x29f429585e320be 0x20345208f951526 0x277455483850f16 0x417e82d8f7f20c6) (w 0x29f2728c5e31ca1 0x28ac3908e51018a 0x854107800d1536 0x2a4c3dd82050426)) (q (w 0x2f3a728d05320ae 0x29041ab904308be 0x16747ca8be70eca 0x117e62d8a510dde) (w 0x411c82483ff1481 0x316c528845f14fa 0x416c4ee88191ca2 0x2a4c82b87bb0fc6))) (q (q (w 0x340a22fd05f20a6 0x14ac822810920aa 0x4243078aa88213 0x1bbc3d8878b0eea) (w 0x1bbc81e87b0979f 0x2a4c5e78a7c9ca3 0x168c2ce8f7f1512 0x277422f86ef0f6e)) (q (w 0x3406189f488bf 0x41162f68d78979f 0x24ae2f6892b0a95 0x2e82084c60f0211) (w 0x34c5fb4ba1868a 0x1e040844bf78186 0xee45c08ed48213 0x6942f28f42a08f)))) (q (q (q (w 0xfdc39c87ec9e87 0x2dc81650498efe 0x3b96772856ca05b 0x1dca82ac34b1931) (w 0x9042b887450e1e 0xd2462b837906f6 0x40722b8c7d1084e 0x91435e86bf0e86)) (q (w 0x8413e505b8f16 0x3ca42b6402184f2 0x1e143a887530d5a 0x294476a8bc4a0bf) (w 0x254c7e986070ae2 0x1e2c34e8cb11366 0x34b42ba50638bc6 0x16b48318aa1048a))) (q (q (w 0x1f8c82b878b0a8a 0xd04537880d1526 0x1e2c0628b5a8aeb 0x35c4fc4d2d8682) (w 0x294476a8d1b20c7 0x37482f87daa0cb 0x28ac59f83c90e42 0x2bd48328beb084e)) (q (w 0x34b411086ad12d6 0x19843648785093a 0x129c544905b1542 0x1ed42ba8a7d0b0e) (w 0x2a4c3f190570f16 0x322baca6f101a 0x34b606280d919e6 0x40846a8505b8b0e)))))))) (q (q (q (q (q (q (q (w 0xf9282fc23d20aa 0x9fc34d857105a6 0x34c00f802915ce 0xd5c3c587b5101e) (w 0x3d822b8c341042a 0x3ec29f858115ce 0x181c82f8571001a 0x29f45e189511fa6)) (q (w 0xd5c1dc905b0b5a 0xd042ba8a9b042a 0x415c54983851482 0x1ed440687e308be) (w 0x10b41bc45718f16 0x408419845758482 0x2d3c3f0505f84f2 0x67c2f48b4f8c8a))) (q (q (w 0x1f8c81b9056a0cb 0x33cc3fe8b18a0cf 0x31406c800d20aa 0x41ae5f58a2aa0d3) (w 0x1f843e0860514a2 0x178c65889b30fba 0x1e2c823906914fa 0x203454990570f5a)) (q (w 0x32c63f186eb1536 0xdf4834c0b10019 0x32c413882050426 0x1b943c58a6f0952) (w 0x15c422f90670682 0x2b5457a8d4c8427 0x17a40d28b4e84e3 0x84e10989dc8ae3)))) (q (q (q (w 0x2d3e2f18f731981 0x26cc49389631bc5 0x15cc59f4cb18fbe 0x24343a284e70c66) (w 0x5f46a98f450f66 0x24363c5841d08d2 0x24343b58f9b0d65 0x1ecc3d8846902fa)) (q (w 0x5f620e8d530f16 0x9cc03f818706ed 0x354c0be86b3865a 0x5f620e878b0f62) (w 0x1ec03e832503a5 0x369a0bec41d02fa 0x354c324862b1a92 0xd3408041d3883a))) (q (q (w 0x74c03e8bab0aea 0x74e3c587b319ea 0xd3440285730201 0x1f45d585750ed6) (w 0x1acc234490d883a 0x1ec40e9817d036a 0x1e2c3d9890d1aa6 0x61c6fd417d883a)) (q (w 0xd042ba8b3f1aa6 0x17b467c41d38f16 0x313c23146b38a56 0x1d726a4cbef121b) (w 0x25aa6a6c56d1242 0xa140fb86ad10a2 0xcdc3308787045e 0xf4420b890c9b4f))))) (q (q (q (q (w 0x1ec04c8ff2921b 0x2e846278d4908d6 0x34c5e74c4f9e8a 0x37ec64a4d4993ea) (w 0x74c5ca842f1246 0x127452084730682 0xe1453e86610f0a 0x1b142cc8aa11512)) (q (w 0x3d1467a8a5f14de 0x2a6c22f87b10f66 0x1e2c1098f9d13ba 0x32563908fbc83a7) (w 0x3f0451584731262 0x29047fa8a7d0cc2 0x1b142cc8aa11512 0x33d40be8a6f1536))) (q (q (w 0x74c3d88fb31e8a 0x1e2c1098f9d08be 0xd6c35641d393ba 0x26b44668969073a) (w 0xf7c4fc85e90fbe 0x7c477a8c4f050e 0x1a14343847108ee 0x39c6a68da71d6e)) (q (w 0x19843d886c5093a 0x1f047a28aa10f0e 0x2a6c3908a41066e 0x28ac1e1878b1f3a) (w 0xd6e4868a511fea 0x178c627c4731961 0xd6c544858714fa 0x28ac3e087210786)))) (q (q (q (w 0x1b144868ff514a2 0x5f45498a6f1536 0x3e7422f87b11f66 0x74c4ee878b0426) (w 0x17a47478a7c82fb 0x2944763905b1a36 0x83c5f58de7208e 0x416c53e435b9456)) (q (w 0xd6c1e48721169e 0x1ecc7a286c51542 0x29bc1c287b11482 0x5f454d8a5f1526) (w 0x84c7ce845f03a6 0x32da0bec9dd0f16 0x1eec3f541d395aa 0xd6e01484948427))) (q (q (w 0x24361be818506f1 0x2b3a658c4730d11 0x1ab267ac47108ee 0x1984676435f86be) (w 0x20c42b74ced8d92 0x378e28b86429b4f 0x3a3e28b81ad0c89 0x3ade29f80fb0b01)) (q (w 0x33ca7b9c46d0d2d 0x1b246eb4cf38016 0x3e6e3c78fee9baf 0x297a7ded03b137d) (w 0x1aea7f7ca41070a 0x94a7f9c677047e 0x9fc34b82fb0cde 0x2400f8f870052)))))) (q (q (q (q (q (w 0xb4c385872e803f 0x1a542ae8b0e9feb 0x8543b0801f0d2e 0x2c3e3758b711f3a) (w 0x106196804104fd 0xde25accb590a91 0x108e1a482410846 0x14e810805304f5)) (q (w 0x40ee20c8d8300fd 0x3794272870b1e8d 0x3c727a3c66f0d72 0x1bb43494f1d8dc2) (w 0x31463768c508d27 0x3c26307860b1e11 0x132e2c084cb0af5 0xde282dc79d2059))) (q (q (w 0x366a833c4110692 0xcb48194d9b865a 0x9143cd8f1ca067 0x41b63b086949e3b) (w 0x24bc4b48f550ad9 0x6242e586349eab 0x19843648686a0df 0x194c0e28acca0e3)) (q (w 0x1d1425485230cb6 0x41ce4738450838b 0x3f5a79ccf3919e1 0x40c09350758da2) (w 0x41e603c804920ef 0x41d283dc7170fc1 0x1d4c3ed5075845a 0x41fe104800ca0fb)))) (q (q (q (w 0x1f7a840cc7f021d 0xfa4815508392ca 0x39c795502b8f82 0x42161ec8bf69e57) (w 0x421e3b086e91779 0x130c6dacdb50225 0x13fa844c5170352 0x2c2c4af508b819a)) (q (w 0x9fc17d825292bf 0x20aa629c04518a6 0x1d84589508d88ea 0x1b242398cd0a11f) (w 0x1532668c52b0cc2 0x127423986ad1da6 0x49a769c6610a56 0x17b458b50918162))) (q (q (w 0x33c44658914962f 0xd40178fcea127 0x44c66282669f9f 0x42561ef8bf6998b) (w 0x209a84bc1e9049d 0x19d44cb5099835a 0x37563c78dd4932f 0x3ada84dd0531525)) (q (w 0x1e746674eb78f3a 0x40c63c89030999f 0x332a5f0c07917c1 0x1e34715497b92f6) (w 0x387e3378e1e9c57 0x3bc23e2c7c51c81 0x1e343604e41869e 0x32fe3ce8cbe8d83))))) (q (q (q (q (w 0x40e22bac7970ae9 0x1b246604ef18f06 0x40e61c490749983 0x37124cac3cb1329) (w 0x1f2c2ef4dc58676 0x39b61c78e6c8bbf 0x1e92765c38f1d95 0x1df47b550758ef6)) (q (w 0x2c3e7cf8b0e9ed7 0x30ea68dc3c51a35 0x314463d4c3b8b26 0x26361a7898c98a3) (w 0x37c204ac1a30129 0x203c1454c7b8f3a 0x15c61e585709be3 0x3d52821c7c72085))) (q (q (w 0x1f2c2e04f558f0a 0x1f2e3c38f008b83 0x3d42780c7871ff1 0xf847d04f518f12) (w 0x2d3e3648b4e9f43 0x40aa05cc79b0171 0x183c7a54ff98706 0x304e1c48c129e97)) (q (w 0x1a42750c3891d41 0x1d5c78746918dd6 0x3f761c48fdc9e1f 0x1cc245dc43d1175) (w 0x339a396c72d09ca 0x190431f809109da 0x2fec17a8c2b02de 0x15244db89571ad6)))) (q (q (q (w 0x1e0430789b3124e 0x2d1c754892f0a56 0x178c3dd87dd135a 0x35ae33c8e408e63) (w 0x30ea573c79b15cd 0x1dec5c14c3b8f3a 0x390682b8e509707 0x3d2a728c0372111)) (q (w 0x1e347a34f4b8f02 0x71603d81c49e8f 0x33f271ac2211c69 0xce40fe831b0626) (w 0x31cc1b88c6304da 0x1e1c01d88cb114e 0x14dc7a4502b845a 0xec7dd902aa113))) (q (q (w 0x9b27ddc22d0f0e 0x1b5c4d04cd399a6 0x19dc1018d389343 0x309c6394d39869e) (w 0x25b446589c12057 0x8b436586ad12e6 0x6c24b6c6610f06 0x2f5c70141b19102)) (q (w 0xc0c21948818cc2 0x4276486837903de 0x427e2f6852b1af1 0x17a40d2860f1f91) (w 0x428e1c887a8a143 0x2d7a852c03b0225 0x30cc3ee871f0bb2 0x238a853c7bb201a))))))) (q (q (q (q (q (q (w 0x28f27c6ce7b1f1a 0x3ba854ca9f07ea 0x2902855c84f10c2 0x19fc13750ad87ea) (w 0x21ce38688728cff 0x42be3ea813d0761 0x403a4a1c7d31285 0x313a807cad515ea)) (q (w 0x1d9c4024c4f8e42 0x42ce1ca8a00a163 0x262285ac03b1469 0xd408950b780ee) (w 0xbd43f550b98352 0x1ac17050bb8fde 0x1c840fd8ba880d7 0x42f62f185509753))) (q (q (w 0x2f1a805c4732015 0x14a42a550bf958a 0x25be20b896ea183 0x4f43ea8be31059) (w 0xffc4cc482d87b6 0x430e01c8d109333 0x4316522880d1475 0x28ba863c7490fb5)) (q (w 0x129a864ca2d101a 0x29ba865c5950b52 0x10d2866ca9b0dae 0x404c16b90cf8646) (w 0x434614b83db069e 0x284c54d86cb1541 0x433e17e90cea1a7 0x3dba86ac72b09d1)))) (q (q (q (w 0x2724307849d01ce 0x281c5058a011422 0xb5438a4f6f941a 0x24f421a90130616) (w 0x19e44a187d30302 0x19c27484131806 0x20b41ed834f00da 0x4352033c2970012)) (q (w 0x1eec5fd42d58e52 0x82c3958c96886b 0x82c16a82de8e2b 0x135437184aa927b) (w 0xca41904c0389b6 0x34e2194cd3b0643 0x19c4c64c97847e 0x2441683db00da))) (q (q (w 0x34e63c88c7680cf 0x1d1a6cfc5911b3d 0x1d2c1b550d585fe 0x14ac55a50d78eb2) (w 0x4366285815c956b 0x29fa4c8c5a31321 0x436e5048a790daa 0xc8c86ec20905ad)) (q (w 0x437e12483788647 0x82416f50e18f36 0x7bc17d8332a1c7 0x1d3c1b4433385ae) (w 0x403c472436986e2 0x41c1364371968a 0x2b5c453845106d2 0x3dac4cd89a715d6))))) (q (q (q (q (w 0x6ac01d8cd29ed7 0x33946cf8a9314de 0x3dac55387730a86 0x7c41ab4cd38f26) (w 0x2902872c3db069e 0x4332873c38311e2 0x27742a18cd31b3e 0x8840ab80c91a4a)) (q (w 0xc3404d80a3013e 0x404c52090d104a2 0x23c416b81ef0666 0x12641a7800b0412) (w 0xf9c3e9867901ae 0x439c49e8439131a 0x250c09c83291426 0xa5c004882d09d2))) (q (q (w 0x1e8a199c3db00ce 0x2e8c4d186870e96 0x884134889f1066 0x82416b81ef061a) (w 0x439c1998aa71b2a 0xd3c54d8a1321ca 0x4e41948679127a 0xf6c03382971286)) (q (w 0x2441684e90e2e 0xa5c1918a5e85af 0x438c16b83db00ce 0xb5e1ed829700ce) (w 0xdc2199c2fb04a1 0x40e453743718bc6 0x33944c88a891287 0x3dac55383711526)))) (q (q (q (w 0x2774873822d219e 0x297c5508a411c36 0x142c28190d314fa 0xc341f382550e2e) (w 0x19c49e90e3013e 0xf6c004882d052e 0xdc606482d701ae 0xf6c14b806721b9)) (q (w 0x361c3b38b8a905b 0x954416833306e2 0xcce14b83db069e 0xeb409c83291425) (w 0xccc1ed829700ce 0x20b669d8a1286e3 0x436249ec3331425 0x80c19482df0272))) (q (q (w 0xdc4416809f127a 0xf6c14b80670666 0xa5c033832305ae 0x8246f3406787b6) (w 0x43a033c3db00ce 0x3654553420382de 0xd3c6db42d79426 0x2bdc5e342df87b6)) (q (w 0x3b9a191c3c91ece 0x129a194c3c90bc6 0x1fa199c5a30b1a 0x129a1b8c90d0846) (w 0x3ff21edcf9b1f26 0xdba211c39118aa 0x4042416c33b01be 0x2bdc619493d87a2)))))) (q (q (q (q (q (w 0x1e3c655498d9882 0xc4418c884a9323 0x2f5c61c4b8b926e 0xc645af4bd78d8e) (w 0x315618c88ba9883 0x3f52655cb3d0f49 0x2ebc3d34cd38f2a 0x15943564baf88e6)) (q (w 0x266619b89989a77 0xda2035c21100d5 0xc547f64211845a 0x36b66d686c29b3f) (w 0x39aa6dbc09316bd 0x1e746574e6b87d2 0x17a41e68d44995f 0x3f561fa8f8c9ed7))) (q (q (w 0x404e223843b1f91 0x15ba867c3c91d81 0x16c43ee50d181ba 0x9360f4824ca1b3) (w 0x4376295860f1e85 0xdda871c53b0019 0xdba82dc37920b6 0x17bc3f050e595ba)) (q (w 0x43a60eb836ea1cf 0x15a2875c5950af1 0x1b9435c50ed893a 0x43c61c68cf0a1df) (w 0x43ce1c383e90895 0x2d4a464c60f1191 0xdf287ac6e50f1a 0x13bc32150f78692)))) (q (q (q (w 0x123400644ef8c82 0x43ee04c8050a1f3 0x2a409a8b8f01dd 0x43f62c28ab0971f) (w 0x2f9a87fc5cd0ee5 0x1b8c50351018dca 0x28c13e51038dca 0x3144029427d813a)) (q (w 0x1582882c66f2036 0x1b8488251078052 0x17c638f85f0a20b 0x136a637d01b18dd) (w 0x10e02184890a3e 0x3462244c53721f9 0x16c4310451f8e92 0x3f6c2bb50fd8c8a))) (q (q (w 0x44264a686209fb7 0x2a22885c7851471 0x2a1a886ca410f12 0x442a887ca3f0f12) (w 0x1e14544510b8f0e 0x1c9a889caa12223 0x442c88751158dfe 0x445e3e684e8a21f)) (q (w 0x2b6288cc7871481 0x1e145464ad98c5a 0x8841f38376a237 0x2a9288fc0dd223b) (w 0x5bc089511ba236 0x7160e2807ea243 0x1dca891c6d914dd 0x1ea2892c7d10692))))) (q (q (q (q (w 0x3740895127933a 0x88472651299072 0x44ae1248b5a9c9b 0x1dca5fcc34917f1) (w 0x123c274512d8ce6 0x1b6436a8a6aa25f 0x44c629f877294d7 0x44ce21383490701)) (q (w 0x44d654d86d314dd 0x19bc6238b2d0ee5 0x8459651378dc2 0x1e145514021848a) (w 0x1dec54351399516 0x2e3a89cd1390ef2 0x5cc62c416982d2 0x32866508aaa971f))) (q (q (w 0x44ee3a086750d85 0x30d63618c350d75 0x2a1a89ecd8d0019 0x446e88d877f0f02) (w 0x19aa89fc8dd1acd 0xc2c80e51418df6 0x1afc35e876f06f2 0x27c0138276a03b)) (q (w 0x314204fc045204e 0x9147c34c518dc2 0x1e0c3c08a38a287 0x1e0c51f4d1f9a3e) (w 0x348669091458efe 0x201a025c04b00fd 0x451e1f387330c0e 0x2fa25efc23d17bd)))) (q (q (q (w 0x35446c151499aa2 0x1d0c61a4d8380fe 0x28043c48a0aa297 0x1fe63fc8576a29b) (w 0x2a4a812c7492049 0x121c34b514f901a 0x2a5c3c08a82a2a3 0x45563c08a88a2a7)) (q (w 0x437c00651579552 0x18c403f50df965a 0x129424384d6a2b3 0x9141bf515b8dbe) (w 0x2f6e07a8bda86ff 0x9148a18b2d06f9 0x1ca63948698a287 0x3403f804309d1))) (q (q (w 0x14f412582490c62 0x1b7c63a8d65132e 0x3e42528c3b180a 0x1d0c216880a8087) (w 0x30160148696932f 0x10a2bfc57f0f51 0x314459640438b26 0x201261dc76f048a)) (q (w 0xe3c5054c51a2b2 0x1e044f84c7594b2 0x2c895515993fa 0x45765a08356a257) (w 0xd0433b82052139 0x1f9c5a8515f848a 0x6ac3a485e3110e 0x373675c8dcca2c3)))))))))) (q (q (q (q (q (q (w 0x3ae610482190019 0x3dea7a3c6dd1e8d 0x26fc4e18ad51242 0x243c3f54f7b8a56) (w 0x1cc450450bba176 0x1eec84f51639416 0x432c372901ca2cb 0x435280ec2450f36)) (q (w 0x19d635f86bd0cea 0x3bda86ac9650d19 0x2fc066811b12f2 0x1eec85049798f36) (w 0x459e066800ca143 0xdec8b4c3e70869 0x24bc5a38c2b01ba 0x20ba8b5c641129e))) (q (q (w 0x664320516d8f76 0x40a63cd9028a2df 0x35128b8cae10f51 0x3c528b9c5e90796) (w 0x684413517587f2 0xc6c70851778322 0x378e0d18de2a2f3 0x1ccc1bc876f1869)) (q (w 0x1e6c5fd87eb07ce 0x1fb28bdc60f048a 0x1f04417517d8f76 0xe448b6517f877e) (w 0xefc1c8882ea303 0x10d45278a0b14ea 0x3792527c7bb1a62 0x45b44f751838e16)))) (q (q (q (w 0x284a8c2c44d034a 0xc5422951878722 0xf2c8c251898722 0x35148b68238a317) (w 0x27c43078e768473 0x8e611c83cb13de 0x407a8c6c3910f49 0x183c8c7c1a50796)) (q (w 0x1b543d051918f76 0xe040f483aea327 0x144c39c8f58a32b 0x18fc3f787f10332) (w 0x3a3c4cd8b470c82 0x19023f8c9a512ae 0x6c27accd31087e 0x465e225844d0636))) (q (q (w 0x29d284bc301212d 0x27ba8ccca8b0b42 0x18fa8cdc9fb0b42 0x6b44ab8b5f0a26) (w 0x2d447d189b70332 0x46763dd860f1ace 0xd2487b8ded06f5 0x1cc42f18f58a33f)) (q (w 0x93c0f083569eb3 0x3e477b837b060e 0x3244f851a18682 0x25e48d091a38796) (w 0x1e748d151a58772 0x468e1c8916d234a 0x184c8d2c7351d45 0x412469887ed1d1e))))) (q (q (q (q (w 0x26dc5a3892712ae 0xf9c6b389ad1366 0x29c48d0837b0772 0x1eec2f1879d01f2) (w 0x468c5518a8b16f2 0x10d28d1c34112f2 0x3f428d3c99b168e 0x255c8d3916d087e)) (q (w 0x183c1c8918d134a 0x46a606489faa34f 0x469c8d5c7310796 0x162453f51a3a346) (w 0x78477b51a79516 0x33408d800d235b 0x46be1a08357017e 0x3514698863d0899))) (q (q (w 0x46841bd83b907ce 0xd044bc879d01f2 0x18f40688a748c7b 0x266c4d38b4715ae) (w 0x469c8d18391231a 0x3244f7463da346 0x46c606883cb234f 0x2d7c18d81ad1791)) (q (w 0x351439a85e70bb2 0xe4453d86cf0426 0x46c476d917501a2 0x266c4d38b4715ae) (w 0x46363078391231a 0x29fa8d9c1a5203d 0x468c31e918d01a2 0x1e448d7463d92f2)))) (q (q (q (w 0x45f465686aaa31b 0x19146ee86670e6a 0x3244f881a5160a 0x25a45a389572092) (w 0xee46b389ad136e 0x46343dd85e30da2 0x16541a08a8714ce 0x467a656c5a90f22)) (q (w 0xd5c528811b235a 0x1e441a083b9077e 0x32b66568731231b 0x1eec06491b313dd) (w 0x46648d7860f0772 0x16543c885a1195a 0x18f64bc863d0f3e 0xee44cfc99f0f41))) (q (q (w 0x1e742c991a11aaa 0x3244f14cad92f2 0x32b48b183cb2333 0x32b631e85450bc6) (w 0x468e4e08b3d0f41 0x32b48d6c0d11411 0x46348b14cad8c7a 0x32b450a85950b42)) (q (w 0x18f654989790c7a 0x19842398bb50d11 0x32b66f68ef6976b 0x297a6f6c14b0c81) (w 0xc54764463d8c7a 0xf9c572844b034a 0x3e48d0837b0772 0x269c56b83410f3a)))))) (q (q (w 0x298c54b83910f52 0x18f45528a170d9e 0xc6c7b84ec992f2 0x2c14572845305d2) (w 0x27f40d283cb1a36 0xd647648a8d0192 0x267457a89a715ae 0xe443d489a512ae)) (w 0x2aac3678a63152e 0x25e431e8aa5142e 0x1d93 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421969742839327414026728328683785285681156),(3,1026915284316102803),(14,15975186632399147565061),(15,8560320674582800662661),(16,8560329682332482404521),(17,1049447025274388617),(21,108312969625746),(32,8560158537849054044293),(33,77077544427637189358575769),(37,905319193217540233),(41,70125076996477583451422852),(42,534850549461091679044652630148),(50,386576056485756749484993450808506935541764),(51,1035930730243580061),(53,71333560125763489614766213),(59,222654191878160),(68,1585320401456734217),(74,1062181872851422762905601449992),(79,65289041676625739242455173),(87,15975249690491451785235),(92,9482702941203526369427),(132,4685909891720541577241),(142,53198971810228306418278551),(145,11275608201),(157,9224227824150619857043),(159,8154447272264659714180),(161,544759510679549847462653173900),(165,12544168821174892240925),(171,14832353435),(176,6491148536387841599699946125541407),(180,3320801272524366372887),(186,126940679326662691903455254),(189,105014837387408),(190,1148554805519777849),(205,10330428905398416384017),(215,19344510362924130330935312),(216,29015916919841163728584720),(217,544757697216952384430357291049),(218,106114550341789),(219,123706736386205),(220,106114550341785),(224,995412078834753689),(226,42540143930533009022108661474844328094),(233,15385039474368149266461),(239,124825206662251983023669283),(257,10330460438842346561561),(264,93695551328666912121233430),(265,1720444884563640414),(273,10330428905398147923973),(284,465541839096988176171767224636507926495254),(294,819750801170038951),(312,1878051627853185084),(318,1044950023857815697),(324,208912914014237),(325,1153061705292816544),(332,71032730632416633300484259),(362,130307497607341),(363,136354744041577),(367,102815948365981),(379,124825649438156246720266278),(400,97318390276254),(401,38387121307835430024380461),(404,267424368073007051431647485984),(409,136904298930375),(429,116561924391109),(431,7261394823392441142168785078640663),(436,11437260579666835849238),(440,74355837812839861303165072),(443,104465886920854),(447,74357461171357093333377177),(461,13134563722822712401961),(466,1062944626661163080),(470,855787295844155546),(473,7261394823392441142182530987114519),(477,96716463925155532466659369),(490,7121298999197237100701),(493,1121531562716471495),(509,1783460091014864912),(516,19345137664825822487494672),(518,15369789542),(521,106115691405456),(522,153388986351692),(524,106115691372688),(529,36876702096757416507441193),(538,1720444883154165822),(539,1144019321196298385),(559,1121506819476488249),(580,1031445275377049801),(613,74357535088955371766227094),(615,1697910392007295008),(624,222658218901580),(631,1585320401457225760),(638,128452353245149422426816524),(639,574473094970082794893887996036),(642,8560284664479895593158),(646,8154384221869138354346),(655,1711433285852692509),(666,14647120165776485146642),(672,1126035161941237907),(681,8560320693827207323812),(696,486442091439202333),(698,1148518522240229545),(700,999917878962077846),(703,4501550546720821575736),(736,15238541878790879404061),(738,9076793500193768792262),(747,12986944728738533384224),(751,124826276785104381853261853),(760,269902968825107387188026966044),(767,123160135106716),(770,15301713965),(779,465525886210932488053107839259588822171652),(785,702628068028014648),(798,554662728909938432193057513590),(818,3726688208735562776580),(821,4095654622005155168305),(822,14499618279578013556770),(826,76775866388575338125205670),(830,1062975421309026477),(831,6003863144137381506567843132768264),(840,5050896940586398461055029786935448),(841,8707894651363880632489),(857,4501491990579347161117),(862,1071984270166769830),(864,9187550532425552830630),(900,126941712560545388294848554),(906,8449626716386507464867),(915,4021867644610805334060),(916,8671001163216125796516),(918,15906668716),(920,572010484829167676),(923,115457101795695841316945967),(927,209463139803204),(942,15790962431127678763058),(994,15237582615369187237914),(997,2231322579062277784232364159156265),(1003,1044961020786016358),(1016,62642445459568806963032309841126760510),(1017,12101532526851584983057),(1020,636378258290560457245764239558),(1027,1153061708313116862),(1028,4464643549973543616568),(1038,89464606297072073175277604),(1039,213862125879372),(1040,216056316706820),(1041,27202085455049552476389380),(1042,218255339962372),(1043,217706389553168),(1044,220459195646028),(1045,224852409729028),(1046,93696104703966974746763283),(1047,36876702141790115588440120),(1048,2892119),(1049,3481897),(1050,3514709),(1051,213858098855952),(1052,3547417),(1053,21762362033678585266511876),(1055,3350793),(1057,1107991623756079254),(1058,386576056485749321542452451610909135208452),(1059,3350797),(1060,15384953880132746133523),(1061,215507366297616),(1062,15237379927543069720595),(1063,220455168622608),(1064,126034132481866612198375459),(1065,224853215133712),(1066,126035018123768025208995866),(1067,129661795582611912733114394),(1068,4686017977010409111581),(1069,128452869835063674763231274),(1070,402942841365855493884212297054180364845060),(1071,3252503),(1073,3350807),(1076,3449113),(1078,3121433),(1079,125907034849453),(1080,3219739),(1081,8744815141316982169778),(1083,3350811),(1084,3416349),(1086,3547421),(1087,130568490019389275818967082),(1088,2454463748535957987331103617556521),(1089,229256362426428),(1090,126035018231857714397929491),(1091,302086689172997702428163244057),(1092,15385134061506068627506),(1093,2474721396012838906492049584103449),(1094,3219749),(1096,15369470109),(1098,3252519),(1099,12617883805),(1101,3350823),(1104,3449129),(1105,1337635617702215736),(1107,3547433),(1108,3219755),(1109,17614096474918247351157474233877225490),(1111,3350827),(1113,3416365),(1114,3481901),(1115,3547437),(1116,14056968488198980911154),(1117,940863748706375150279445512208),(1120,292170776262191398666457235464),(1122,3449143),(1124,93998668479510228742160406),(1125,3547447),(1126,3383611),(1127,3416379),(1129,3547451),(1130,3219773),(1131,1031415580978757704),(1134,1715922041267961924),(1135,3350847),(1136,12617996332616766644249),(1141,299617156655956192382715035680),(1142,3187039),(1144,12282339485),(1145,3252549),(1146,3121481),(1147,140204444549313),(1149,3252551),(1150,3285319),(1151,3318087),(1154,186923486994517),(1155,3481929),(1156,3514697),(1158,1107986125593821343),(1159,4095654622005155168302),(1160,217710416576588),(1161,532372554574119449421138993312),(1162,15938536383717355175986),(1163,224307486343244),(1164,3481959),(1168,3514711),(1170,1697907642758365244),(1171,3449173),(1173,486435494503612445),(1175,3383639),(1177,1544788004811014176),(1179,216061149134924),(1181,544975689837912086),(1182,125907034923171),(1183,9371990951564884238505),(1184,732891937394506636878170759173),(1185,7379161548077886939161),(1189,1783634366896242717),(1194,2892105),(1195,3514721),(1196,9408708775686597656730),(1198,85837127663796649277497369),(1199,13171524772660922433586),(1200,2695489),(1201,3449189),(1202,3121509),(1204,3383655),(1206,2576121065840700180619236724891689),(1207,9408708775686597656746),(1211,1148521271623344298),(1212,127008157130905),(1213,9371698170855431282807),(1214,1148520721598988442),(1215,8191327264458147430550),(1216,2361403943108284235792),(1219,990910679573102739),(1222,38387379562251362446532656),(1223,36876591371250931803324466),(1224,140754200223897),(1225,62642445459566690936888993735720239150),(1226,1279075624849481754),(1227,77078245480481981489143983),(1228,11437553315291949621286),(1231,4686017995155304054844),(1232,732891031327367254858969456648),(1236,797232803100295327),(1237,75264155698213596261810308),(1239,209465086230632),(1240,136905774383190),(1245,115758226189219107797663769),(1246,4095582550114311585808),(1319,34896184090844082471631460628444441682583384236094),(1333,1026930674324283433),(1366,126451958227045),(1367,126459139006569),(1368,8449599696438547857609),(1369,12986944727088997072925),(1370,103367511400512091415044121),(1371,12617964804669589348377),(1372,10872889476),(1373,94019318333572),(1374,92919806836882),(1375,11342749842),(1376,17114816716),(1377,209465086230584),(1378,3121529),(1379,1715937986401337400),(1380,36876702141796164177461304),(1381,208914457526331),(1382,129207449059484),(1383,3911115109376611991556),(1384,262473817026242664836754456580),(1385,864796144299327633),(1386,3416405),(1387,3547457),(1388,9408947483511157735574),(1389,3481957),(1390,16624242828372074685399044),(1391,2629929),(1392,3088705),(1393,13909137799641668452384),(1394,299617156655956193482495164448),(1395,136904701305001),(1396,136904567349449),(1397,3383607),(1398,1764730586463366491866564160389145),(1399,33249445000048514215288873),(1400,3088695),(1401,1153058410315030681),(1402,3416445),(1403,3121473),(1404,176479804293180),(1405,124826092412250233525387314),(1406,14056711752231344865312),(1407,128657961754837),(1408,9408839395470833500310),(1409,123708011561121),(1410,1585320401456857117),(1411,3763523139640452431888),(1412,7261870194180952373614738944606230),(1413,15237560108916392214578),(1414,123706736386201),(1415,1153058409174073513),(1416,1711434934314827805),(1417,70126147164364328548991108),(1418,70126147101307334279970948),(1419,25692699225603722379993110),(1420,9076798002144061595846),(1421,128657961754781),(1422,14295515268),(1423,886400735498763035597200613417),(1424,9224480046622621474994),(1425,3449175),(1426,3137879),(1427,756688304644497463),(1428,3137847),(1429,9076798002144061595798),(1430,12282388612),(1431,14094316844858177667182),(1432,15369281682),(1433,12987079838376689066016),(1434,100065961246871),(1435,1466500),(1436,3088743),(1437,9076870067985375895718),(1438,3449209),(1439,136901949841558),(1440,11074289810),(1441,14295572645),(1442,96717644530288697490612249),(1443,3383679),(1444,12986944728738130567197),(1445,871570239703709496831705153601),(1446,9076770979996407218326),(1447,32644797613791066267918396),(1448,4501442454832206544928),(1449,1121531562716471449),(1450,14056711751131564736544),(1451,140754200355045),(1452,257519336601526065335468851208),(1453,74356833937019841417511058),(1454,192971404951628),(1455,3911115109377417396240),(1456,1400650272585490454),(1457,115457101795695840444506167),(1458,11208532114),(1459,140754200223957),(1460,1004422574141300882),(1461,2548009),(1462,1044961020786253997),(1463,3137889),(1464,1153058409174204585),(1465,1153058409308528856),(1466,140754200232119),(1467,1031434826929193113),(1468,977391630326628438),(1469,977391630326628436),(1470,900812845280428104),(1471,1153058407294771353),(1472,12617998500),(1473,4464526444837890195512),(1474,1121531562515169481),(1475,105563384610880),(1476,97318120980524),(1477,32039854976030249945767966),(1478,299617156656100321315491610653),(1479,38084668482993489803853840),(1480,1531277205324726301),(1481,95118830018692),(1482,186922815889476),(1483,208914457567291),(1484,12617810083),(1485,119310501748832),(1486,7416311777694325997664),(1487,77078245241767559389659290),(1488,12617851043),(1489,3416421),(1490,106114751733918),(1491,13909331477518141374500),(1492,36875964010791448099495948),(1493,869295345141883030),(1494,9076622340864248823952),(1495,2454463748535957978315109410734116),(1496,3088727),(1497,855784545857069206),(1498,257522661737870854670061740068),(1499,9445881521099196866743),(1500,6494042136800291741832),(1501,1107986124989816982),(1502,8560320698775009566884),(1503,12986944727638283100185),(1504,16712130759),(1505,229254684647484),(1506,208913383784507),(1507,1711437684167639085),(1508,36573843258876829008003104),(1509,8523368657784919367830),(1510,732891937394538162075562434568),(1511,1026909784341512220),(1512,9445859000902036734078),(1513,100063678832697),(1514,1153058409308397769),(1515,36574359961389319372341284),(1516,8560329682331811217544),(1517,1148518522240098457),(1518,1062977070912282820),(1519,8560320675132556468360),(1520,9224218816401005355167),(1521,12550824068),(1522,71333560175304735051776163),(1523,136904768684215),(1524,74355948493304303560368272),(1525,12550774953),(1526,574473698178451860764287623304),(1527,140200686117008),(1528,11342749853),(1529,103366039773341),(1530,103366039773330),(1531,12617851037),(1532,1148553157460549782),(1533,14093884496543493054526),(1534,1148554809546907849),(1535,9445881521098324631742),(1536,8338730055519884828711),(1537,75263602228335191608819848),(1538,1044961022799282309),(1539,206723823378550),(1540,36574359767710892875448352),(1541,4464404832802530787360),(1542,1148524020133937302),(1543,1531274456545697797),(1544,1126004372998037658),(1545,6287839149721668752245907385352196),(1546,1062977070777532579),(1547,968378385771675798),(1548,75564800543959785789448349),(1549,208913383784499),(1550,9076770979992178516051),(1551,11437553315291949621270),(1552,549492486558072892),(1553,14056711752231344799776),(1554,1693419985244192809),(1555,1720444882952634419),(1556,94905362591999278646181930),(1557,12618104422856248696854),(1558,139653010940059),(1559,13134581738870691110980),(1560,3137913),(1561,208915732987964),(1562,74357719596934553090203814),(1563,819744202421616668),(1564,13134626775416653520932),(1565,1040457420286353577),(1566,1711437683899203613),(1567,3121463),(1568,262470491963639807555798409246),(1569,8523265057399155925136),(1570,206716709838904),(1571,8560320698775009304709),(1572,1040457422299799716),(1573,8449599696438547857613),(1574,97318457319582),(1575,302088805383599448223119802413),(1576,633902378359595173931600167056),(1577,41376927457355189521493255825501921413),(1578,940863748706375150279445553192),(1579,1148548761762881719),(1580,38083487868852574695440400),(1581,12953542820),(1582,9445602264932320223377),(1583,131403183644834),(1584,232759024658453856363122933785),(1585,732891635790277066021579030536),(1586,470474041341850409802881228946),(1587,267426182051991750787713015844),(1588,208914457845820),(1589,114861087431616193936982052),(1590,3984789486336393797680),(1591,8523427183136846692498),(1592,633902074024941211750692552849),(1593,93695551328666912121307177),(1594,7896071247040891789337),(1595,9076766458802244731033),(1596,574473397570472579473670979748),(1597,628941247846624910751009652919),(1598,940942028239799860733904650276),(1599,2629913),(1600,40877472992069932591505281853958651929),(1601,8560320698774203957381),(1602,3514649),(1603,3088665),(1604,1697887847991943190),(1605,4464580470987431288854),(1606,1697887847522156552),(1607,58492928408271007614590950759450976288),(1608,1121522216397775031),(1609,71334187369106840803901597),(1610,15385052987366927007789),(1611,1040434329870999715),(1612,9076653868811560493219),(1613,13872496543862593495096),(1614,1855549573842935864),(1615,8707903660214080315556),(1616,1144050660230021239),(1617,10330505474839224254489),(1618,9445854497301805596873),(1619,102767144293932921879437373),(1620,84628386370167903757770777),(1621,231455318786104),(1622,74357424268861746055495830),(1623,968378385771675801),(1624,107598235323386772274618404),(1625,1531279404482338889),(1626,15385052987366054371333),(1627,12544240887016878317597),(1628,10330613566179090046998),(1629,1121531562716373145),(1630,1121531560635736217),(1631,7969961829224420925593),(1632,13134568225872584286281),(1633,2924841),(1634,1135933792441156705994167803887624),(1635,1693419987324567607),(1636,96716463925156082222342169),(1637,139650191532151),(1638,96716463925155532466528281),(1639,118209782268051),(1640,3800484190580992712740),(1641,633902377437122862257838407832),(1642,36572699560744258478874656),(1643,125906699305129),(1644,2109531549120834369277268628602888),(1645,207264116547666),(1646,4464580490782332067896),(1647,36574359961389869262741540),(1648,9076838520244908998825),(1649,1400686012485402680),(1650,9408960997608910413984),(1651,2988714853098133372944),(1652,15347983837391013478432),(1653,106114751766686),(1654,108203214751036999385817126),(1655,9187509997279993208996),(1656,93694961032856553415655449),(1657,9076761955202013356184),(1658,32040260867454665727688722),(1659,46734747590685),(1660,4501491993328126410812),(1661,1107986123713830951),(1662,16624427273292065200537604),(1663,186925231865941),(1664,97019507036796783646097433),(1665,186923486978130),(1666,3800475185030400983044),(1667,574474001664461016664517189785),(1668,9187383881097264046233),(1669,102816283918493),(1670,135802236731549),(1671,32644834507279763577151561),(1672,99135754568056224639754248),(1673,1112510068736827588),(1674,160950341060645181805954252808),(1675,9372067521006631846080),(1676,1711434935120134173),(1677,208913719320605),(1678,13423091849),(1679,139652339515511),(1680,139653413257335),(1681,628947897159993720095179726998),(1682,9408965504506401276067),(1683,10330428913094729293832),(1684,12618253054838091432006),(1685,10330568525234946908168),(1686,9076761971695627346072),(1687,206716307046487),(1688,1720444884563509310),(1689,230905629999196),(1690,12618104424505784590406),(1691,8560194570494699421841),(1692,9187446923244502040729),(1693,7261394823392441142178132672167959),(1694,146090526637718666236546646020),(1695,9224389968582155886770),(1696,9076770979996205047831),(1697,4501550554417402970168),(1698,572023679304040504),(1699,12618104419007823659030),(1700,125355198021660),(1701,1531291499445788740),(1702,302093036513265115335368261654),(1703,77379554490087314501664913),(1704,140200551833744),(1705,77380661294717442215755945),(1706,1035937876733272169),(1707,9076653868811560542377),(1708,186923151450197),(1709,1523835),(1710,77077322904563323418026144),(1711,117659958976631),(1712,846786653392981542073696444455),(1713,38083524784860919274651664),(1714,8523395679932774949014),(1715,208915732856892),(1716,186923621253205),(1717,1058448727910678691),(1718,38387305910397901178519568),(1719,5071142200200959281524266887250066),(1720,77380661362296176107815099),(1721,13872496543862459277368),(1722,207266130002012),(1723,8191327264457341984921),(1724,549489737779003452),(1725,77078245480485829981429950),(1726,9445881518899032973502),(1727,1873528233459392534),(1728,487326889899282490291595814244302061297734),(1729,9408807852129016725648),(1730,9076770979996205891679),(1731,9224227824150619988131),(1732,10330505479787026554905),(1733,13872496543860580089897),(1734,9076766462650871070867),(1735,36876702141796163707904056),(1736,572023680378044472),(1737,8449410519962276364451),(1738,125352446599209),(1739,732891939128536614101445804040),(1740,99135643833548586854195208),(1741,7121204412059384684677),(1742,32040076422541273759055902),(1743,792310943992116007042155880473),(1744,8781695141208057897161),(1745,77380661308244735987212448),(1746,3501383072076922298810711849723603158101622802),(1747,13023932792477858709526),(1748,1711554781552222268),(1749,108203214782563847118823462),(1750,609138438938069845619039060134),(1751,1153058409308422345),(1752,999917878961684551),(1753,10872922244),(1754,12138209819673881657352),(1755,32039854998554295396581406),(1756,12617883811),(1757,93695551328668561455898665),(1758,1153058409375523017),(1759,1327261),(1760,186923151433747),(1761,742796666782169733297973993489),(1762,15237393441090730926099),(1763,732891937394475107832152924165),(1764,10330613561230281089041),(1765,38387305919409498479771664),(1766,427414925790639929054041973843213276119063),(1767,234973840362461255965449623938842395960839134672732176),(1768,9224480037823776596131),(1769,1531278305306255428),(1770,1153058409174196425),(1771,108203214751036998446268454),(1772,13208332683067693391913),(1773,3763460089245669244944),(1774,38387305919409498815537198),(1775,131407344877745),(1776,38387453524891685003911241),(1777,12986944728737324965905),(1778,76775866397583089350754502),(1779,12617965732),(1780,116559172567192),(1781,1121526065091354788),(1782,7140250009032021575734879205171229),(1783,1531277205324840989),(1784,1148554807130562720),(1785,1035923583082487973),(1786,2810137),(1787,2393564519895680568664002239053832),(1788,1008892082800304153),(1789,117658348617879),(1790,9076761955202617360536),(1791,131407546204334),(1792,49187115527852721287065591889776680985),(1793,107598382910851810972770345),(1794,14093884482798926438459),(1795,8782892480192695123028996668989448),(1796,250093207523047756379608817689),(1797,15938455309578213556260),(1798,3911115112128210075664),(1799,792301272401073626626413338656),(1800,1783495275789672464),(1801,14647106626386340798468),(1802,140754200363191),(1803,9445602263833748283552),(1804,96718751334931471333040153),(1805,105564995911839),(1806,262473817026242664837559861264),(1807,1062976521022054601),(1808,8707854109071897624645),(1809,1535758260936818696),(1810,186923487027285),(1811,1121531562716487881),(1812,25692699239114520993644552),(1813,136904701649097),(1814,1153058409375604951),(1815,136904701567177),(1816,136901479809087),(1817,1076460377775333538),(1818,9076843046387409870887),(1819,616564265785070709825361739938),(1820,115457101795695841518247991),(1821,29016581061176261829951504),(1822,14093884496544901898271),(1823,6896266878941755225338805970141188),(1824,1121506819476275264),(1825,186923352809557),(1826,10330604558979835355161),(1827,14462679751585358856222),(1828,96716463916148333211934761),(1829,96716463916148333211803673),(1830,89467041551042968243478564),(1831,76775312972733532064891048),(1832,257520847316024669460018413585),(1833,186922681647181),(1834,14500672124089170305106),(1835,13134550210374361522217),(1836,1531283802864394317),(1837,14647165196274395291652),(1838,186922681638989),(1839,12986944727639021322271),(1840,108203214755541697383677987),(1841,732891938021731961982089986073),(1842,96718751334931471333171241),(1843,10872922258),(1844,89464347826477860678582277),(1845,96717644530287048760156189),(1846,1261043632543309841),(1847,13134568226422339739683),(1848,1765480877145907216),(1849,1107989974220161047),(1850,6937193208378928433816684970303570),(1851,12618117933655130808342),(1852,1062975421308764229),(1853,96717644530288698296041497),(1854,8052894075868909541879441277599748),(1855,186922681532435),(1856,1148553157863202982),(1857,140200686051494),(1858,46733808066589),(1859,93696104717478324525588505),(1860,36573843402989816248475670),(1861,89464347826477860678557704),(1862,96716463925156082222358553),(1863,12986944727637813633041),(1864,1837655573198970939),(1865,732891939054749633958316810245),(1866,1062975419295498403),(1867,125909316288644),(1868,14610114065644726239257),(1869,4501460470879513813052),(1870,3689546993468761587716),(1871,732891937394538163725098360867),(1872,8052849504587070771455789512204306),(1873,6896281737849742154170767683862544),(1874,1148542164492017842),(1875,125906363719837),(1876,14093884496544365551703),(1877,968374536876777616),(1878,774708205208305692),(1879,125905154703388),(1880,1031427681042137116),(1881,12953559068),(1882,123156174733340),(1883,999917328065290387),(1884,11611185298),(1885,106115556016156),(1886,84628386293606159665537032),(1887,15369511069),(1888,36876074875930963876356137),(1889,1008910226822627356),(1890,12684861484),(1891,12683935772),(1892,5152346125294862486437920565829750),(1893,11806208974137992618001),(1894,435579043755350434230315632682985970802713),(1895,1531274456948449348),(1896,10330428909796194394120),(1897,292185285143143915815728390182),(1898,12482781245),(1899,732891939128536614101915607048),(1900,9261373532570816012486),(1901,96718751334932021089001513),(1902,435582533303392588938739198491939355959312),(1903,8782540868951955669640180626825224),(1904,869298644414054428),(1905,13221773458),(1906,7261949424761318277198634274832406),(1907,32644391623271515160969248),(1908,77078097811945552831226054),(1909,216057726263300),(1910,26295833830209098598187012),(1911,93696104717478324525719593),(1912,11437553315291882373142),(1913,7969961830873688367257),(1914,3911101602428839280644),(1915,135252212498582),(1916,14093884494345342009395),(1917,10330428905398617710597),(1918,125358017413317),(1919,2941239),(1920,7261870194180952373618037546737705),(1921,819743653069250706),(1922,71284841281583696477548920409071812633),(1923,179777265418316),(1924,38387305919409498479984711),(1925,128654404575399),(1926,3173164278886158188548),(1927,7261360160768445546277880891457540),(1928,1121518367436087494),(1929,1121531561642631337),(1930,96717644530288698296041503),(1931,96717644530287598515970079),(1932,102266796204086),(1933,7969961829224554422295),(1934,1040457421293019305),(1935,124825944775242850415198246),(1936,76775977064535082988667072),(1937,97020134199069293020495880),(1938,23386178475116391508501625372891050633044603117576),(1939,75264118597535674513244310),(1940,2941271),(1941,84628386433218299480481817),(1942,1544765460661346326),(1943,292182262238213483445178540054),(1944,1153058410315129045),(1945,14295515282),(1946,1745058),(1947,1327257),(1948,103064136134869929519628313),(1949,2810197),(1950,4353854990343801053254),(1951,1121531562649387177),(1952,849262534061933683024857694249),(1953,3579091735399373479965),(1954,140754200354985),(1955,76775977064535082183229638),(1956,74356907868128918665347224),(1957,2576106206327918440218564139098134),(1958,124825944802264998271008838),(1959,13134568224771864559652),(1960,846844682090599974905636642841),(1961,14093884494345342271579),(1962,124825649627337670324174870),(1963,999917878962077719),(1964,7748752016770343650928097466425409),(1965,990910679707459780),(1966,12618104422856248696902),(1967,22971287808256118655918084),(1968,136904634474695),(1969,9445602264933595455646),(1970,13245293721362373328918),(1971,11806208975238511067181),(1972,106115154419876),(1973,4686017983607210352669),(1974,38387379562251362446532640),(1975,313097000292076250240241151360950155591720),(1976,240189082819596848264777154576),(1977,1044961022799282245),(1978,4501550554418477072476),(1979,544994935519862876),(1980,636378258290456873903437832345),(1981,948297736983371661381382873161),(1982,71284841293963399286833977059124183065),(1983,136903627710633),(1984,63309473306874201240126078047389745177),(1985,12544200348022893781001),(1986,1585320401456832537),(1987,127554691580037),(1988,11843061914494528831496),(1989,160950945671164970507236982792),(1990,2576158202832952899894856655503385),(1991,141304291655745),(1992,549492486692315196),(1993,1121531562716471497),(1994,1121531561441304745),(1995,314468809833462620075262853136),(1996,38387305887873854989656080),(1997,136904768676053),(1998,1153058410315161769),(1999,1153058409173934249),(2000,9445602261084298027165),(2001,35666890761363059643039804),(2002,96717644530287598515855377),(2003,136904701681880),(2004,53171270007002193249720189475449397296),(2005,33551602663468981058895918),(2006,208913316675613),(2007,1121531562515169449),(2008,11611177117),(2009,140204444418241),(2010,1121531562649264281),(2011,32039854998550446904426512),(2012,973114566983012863045458378756),(2013,71946574897503527557893653195078836249),(2014,1724948483049750573),(2015,8191327264458147430423),(2016,103366957998189880329822233),(2017,2576168112700718018210119968669718),(2018,269901457261914398696541405188),(2019,9187446939738518765720),(2020,314473646569853338256736239648),(2021,12618104419006816870422),(2022,21103969127243849142436033708729483272),(2023,16624611794784794387357705),(2024,1585320401457291296),(2025,12986944728738130567193),(2026,2576158202832952899893756875431961),(2027,257522661221276436268543426585),(2028,136904298913985),(2029,4990007617582793537179848369430674),(2030,6288240259219358690059783952867350),(2031,75264709037485961313067160),(2032,9187446939737444917400),(2033,314470321470415540719135735824),(2034,14757962764753532796958),(2035,38085074455495893823619102),(2036,136904835653801),(2037,140204444491991),(2038,96717644530287598515912729),(2039,105565330546713),(2040,208914390417453),(2041,9076870068535265927331),(2042,1076490616761196721),(2043,113945612425733335698423846),(2044,3800443646087973494825),(2045,7261949424761318277202483706642470),(2046,1693419987257458729),(2047,162181052350480),(2048,119696643086575925438324768),(2049,299617156655915653387992219684),(2050,792726454156722215),(2051,12987079838376621506589),(2052,36573991008492344140259364),(2053,107606942218118060183298121),(2054,208914390753340),(2055,229255422902357),(2056,15369470115),(2057,2576168112700238546999183476760633),(2058,567044848352589449061510848568),(2059,136904701575337),(2060,8560329682331811070088),(2061,125905424130194),(2062,9187518999530573209753),(2063,4501442454830058831901),(2064,1044928033423917201),(2065,186922815889437),(2066,1711433285852897340),(2067,972865490711134341),(2068,127005875265686),(2069,7748648029806490263134401504665641),(2070,117658147291287),(2071,10330613570577740668953),(2072,1112489721328312415),(2073,8560194579840548241553),(2074,9187383869000824160409),(2075,100059920670745),(2076,3800421132487614603289),(2077,7932969247040450445456),(2078,16712130686),(2079,1715889051892105224),(2080,102260286308381),(2081,38386973832960382815485977),(2082,549485889286799389),(2083,11006386237),(2084,14093884496543895527471),(2085,141303955857534),(2086,1022576860345939322526419591223),(2087,115457101795695840645857311),(2088,970660447901533819813868453904),(2089,141303956119616),(2090,1107989974220087459),(2091,141303955308608),(2092,1747441190741540880),(2093,7010587004609114628248),(2094,1711437684167680045),(2095,70124781871093701105991844),(2096,302086689505160694594342977593),(2097,1744924),(2098,3984933613069609967641),(2099,1107991623756079270),(2100,10872873092),(2101,12550742060),(2102,1112518865903722660),(2103,1144037465621422271),(2104,13134568225872584187940),(2105,15495557789980421390368),(2106,206716306907192),(2107,534854781217969167059611959432),(2108,534854781218009700555769921681),(2109,208923114831932),(2110,208914457714748),(2111,95118829961348),(2112,1445686268859195414),(2113,1607852144429072444),(2114,12550742173),(2115,9187591063723694432420),(2116,74356907868130567932788888),(2117,574473094970082794893888135304),(2118,15089819498399544918034),(2119,74659729681894429093560452),(2120,972865490711109768),(2121,20273120502715742820949517564985622553),(2122,12953395357),(2123,126455314186407),(2124,14610258191279034998814),(2125,141303955062848),(2126,42207978898540510334966603661945634979),(2127,549486988999753757),(2128,38387748641262868724432925),(2129,1693419987324641321),(2130,84627500849882925092773910),(2131,940872816978340958441251782672),(2132,9371972910221762240575),(2133,25993897577256564964868112),(2134,100064081485887),(2135,8080529691580627828893),(2136,9445881518899435651262),(2137,6715371514091954159641),(2138,7379517314305567694857),(2139,201763470950416),(2140,84628386293598462681464849),(2141,7748194942241507995822901554790476),(2142,186923486978116),(2143,1697926885285527597),(2144,186931137445973),(2145,99135754568056224639950865),(2146,9482747950257939415094),(2147,208915196117052),(2148,9482639858369324580908),(2149,136903761911961),(2150,125357748199465),(2151,36876074875930964211900457),(2152,12618253054838561235014),(2153,126459139391593),(2154,14056905430107817541668),(2155,11437427216151650689062),(2156,1711434934986170428),(2157,9150611997834485768276),(2158,4685909891720541642781),(2159,9076838520244908736644),(2160,1040435979809603747),(2161,117112149655684),(2162,421969742230852648525610293257810217140228),(2163,1711427237196562461),(2164,767558489734897463723360018454),(2165,9187478466035421749398),(2166,103367511472574634396368969),(2167,75264709141078651300266153),(2168,93696215524046854884311065),(2169,96718529974003136775774256),(2170,1121523315103834265),(2171,1107988324952621206),(2172,1031434828808208530),(2173,756693258285949060),(2174,7140274776597630169522229465055262),(2175,9076816020391130185906),(2176,1121523315305275561),(2177,1121524415822626856),(2178,69823915592343439161884818),(2179,990910679573217413),(2180,15053110669932885622814),(2181,117659958960231),(2182,14362787959),(2183,126458199982199),(2184,14362271847),(2185,15436791927),(2186,4021840617514543185963),(2187,140204578652364),(2188,12214788199),(2189,139653413519479),(2190,100615380787239),(2191,100609542119447),(2192,84627131914996503032307720),(2193,109959283810345),(2194,9408947487359112798391),(2195,228706539601976),(2196,15975560442164677910536),(2197,74357461265932685575217304),(2198,9224480048271284650147),(2199,1053968221517553861),(2200,9224480046622352752787),(2201,9408947465916823945366),(2202,125357748330601),(2203,619044377104023640624369950889),(2204,136354878636151),(2205,9408947492308324499622),(2206,74356870862035935812665476),(2207,4685887372622691860540),(2208,4095668132804037279793),(2209,9076843046384524664982),(2210,126456052047991),(2211,1153061699789250623),(2212,77078097622773474673238160),(2213,631423777496863933121885970598),(2214,963870387090677800),(2215,141304358969440),(2216,8560320698774472695972),(2217,1144037465016688736),(2218,14362337399),(2219,17047404663),(2220,1144031963566235676),(2221,69823915664426324584898696),(2222,103366039715986),(2223,628947897418140034792131207331),(2224,314472739100671317048459460633),(2225,64685353525544476593324072),(2226,572004987136606237),(2227,10872889490),(2228,1720480069539602519),(2229,334868258751190409885419880722607593136160),(2230,38387859416308402056822840),(2231,12986944728738600329247),(2232,176479737282616),(2233,4686017983607814422557),(2234,96718751479049958212435999),(2235,1783461189653897245),(2236,14610393299268997095465),(2237,63475322565241827872986367029634932823),(2238,1720444884563640382),(2239,36574359911839825450721336),(2240,314473344338398429649828282409),(2241,628947897713490627246704836806),(2242,435596657365059905017750432954186451091512),(2243,92367097438265),(2244,96718529974003135836135456),(2245,435596657365059905017750432954186451058717),(2246,616563660805458397168308592701),(2247,549492487161913373),(2248,572010484829003805),(2249,1693419988264460329),(2250,5071211524843159262822411359510678),(2251,435577381713260799161777844651863451074584),(2252,92369244717084),(2253,8006589573652508475420),(2254,172883050658950173111721973847773000728622),(2255,74357424250847347546013846),(2257,210564597858408),(2258,462805122758511906822945728849484462669840),(2259,116558500888604),(2260,136349710483484),(2261,614064505584162355925561811009),(2262,92369245077544),(2264,84118277201981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4449182211e3d 0x46c6bc8d031dee 0x1b4424e918d0bc6 0x2a345398a810a56) (w 0x16543c885a90b42 0x298c50b8aa51d92 0x18f64bc863d152e 0x1fb482487351b95)) (q (w 0x2a963078a8894e7 0x39dc5d8cbb10f49 0x1fbc88e86ac9d93 0x25a42b487530eae) (w 0x1b345a54f1f925e 0x27044ab8b3d0f42 0x3f225a5cd311386 0x27dc0d285e50f76))) (q (q (w 0x17a43f84b4b9696 0x29944f786cd0f42 0x1fc61f38b4b14f6 0x1fc43038eb722cd) (w 0x2eec1bd84a90192 0x25e43ce85890b26 0x16aa3f8c3410c7a 0x2d2e3f8897981a2)) (q (w 0x3ade53a8b4913e1 0x255c4cd8b471eb1 0x46c461e511d934a 0x32475b911d13de) (w 0x26944ab899d15ea 0x178c80987309d6f 0x1eec8c750138f76 0x324544901313de)))) (q (q (q (w 0x2a942cf8eb70f4a 0x3cda3f8cb4b0fe2 0x25e43ce8aa59776 0x2dec8d58b7892f3) (w 0x1fc631e87f112f2 0x1fc24bcc6c7135d 0x3c7a3f8ca5f0236 0x224c1194b4b968e)) (q (w 0xc440d84b7b9042 0x6c6226844b011e 0x3d623f8c7f11525 0x2eec0064eb78c1e) (w 0x1e4405f80cd0236 0x1cf231ec7f10c7a 0x1f723f8c9371306 0x18f45544f1f935e))) (q (q (w 0x3d660f0800c8c7b 0x29322ebc60b0bad 0x24c321501387de 0x2d7c0d68453231b) (w 0x412410991750e6a 0x17645a38ad712ae 0x266c4d389a50bce 0x1eec30790751a8a)) (q (w 0x46861e39188a2eb 0x46be7028c310f51 0x29d41c891b122e9 0x404c52751759412) (w 0x26945a389571d6e 0xefc3984a4f9336 0x1e941c88a031416 0xe448d74a4f949e))))) (q (q (q (q (w 0x282453a8a4b0d9e 0x1d5c6814a4f949e 0x26744b48ad50d5a 0x1b3c1c887a91336) (w 0x3f2460e8d78a027 0x278c3dd85e30796 0xe448b94c1da026 0x6fc60e8a0913de)) (q (w 0x1fc0258127031a 0x88412383e7084a 0xdec8cf849b0952 0x1e7407c8d2321ee) (w 0x45b2809c3490d3a 0x46be4f891738796 0x46bc88ec60f2239 0x46be36783910f46))) (q (q (w 0x46bc50590dd13c5 0x18f480991750192 0x13dc787854ea027 0x544539826300be) (w 0x249c698844d089e 0x25a45a38ad710fa 0x30f44d689b91366 0x6340df89fb0796)) (q (w 0x1fc0258081024e 0xf9c21281d5095a 0x467c2548221048e 0x3e469190f706f6) (w 0x28541a4869d0f3a 0x27ea02fc5e30f76 0x98e29580c91e86 0x29fc02f91ab1515)))) (q (q (q (w 0x460202fc63d2026 0x30740d289e31daa 0x3bdc1bd822107ce 0x348c24d83410192) (w 0x307631e80f90f3a 0x3243d18ae12309 0x1b3c1c883ef077e 0x293c60e8a091496)) (q (w 0x27c202fc05f154e 0x1b2c72b4a4f987a 0x34402f4ae18cc2 0x2b546b486ac80bf) (w 0x1e844cd899d12d2 0x6fc4f58b870bca 0x109403f804b024e 0x467c1bd8221048e))) (q (q (w 0x1b3c34e834921ee 0x6fe07c879d140a 0x26742bd8ad52181 0x179421987a10312) (w 0xdec4f58a57060e 0xd0406480d11dee 0x348c24d84a9037e 0x1a7431e879d01f2)) (q (w 0x17c5308a050d9e 0x14ac66d87a0837f 0x3444f58a570bca 0x1b3c0df8a590192) (w 0x17e02f8a0514c2 0x45dc226917908a5 0x17c54941bf9db6 0x109683783b080bf)))))) (q (q (q (q (q (w 0x10ce0a283cb149d 0x293e07c90290019 0x2e1e4fb917314f5 0x37460ed0291e6d) (w 0x1e944cd892f0472 0x3340688b87149e 0x17c1c880bf0192 0x282486e8a0a8473)) (q (w 0x3340688a4f13c6 0x8e450880bf0192 0x17442a1405f80be 0x293e07c8c1c8473) (w 0x27ec0d285e522d5 0xd043cd8a7f0192 0x2e1e5278a8b0c1e 0x7ba02fc05f154d))) (q (q (w 0x17c52f4c1d8502 0x21661e5885880bf 0xe4453b80c913e6 0x283452d8a9501a2) (w 0x3e4691405f80be 0x33b424e8f6499b7 0x24bc8688b4a9a47 0x3b026b4c9ad1697)) (q (w 0x2a1c5428a230cc2 0x345a7b2c7bb1416 0x17e02f87910c7a 0x266a809c7911a2d) (w 0x2845d650299696 0x3459680f1024e 0x2f7c26c84d7091a 0x1e82246c04f0dda)))) (q (q (q (w 0x33c0065029a052 0x41be5ef90f8819f 0x434624586ed09ad 0x2f66370901b17b1) (w 0x2d1c2b5875322f5 0x40a286ec60f125e 0x27c2814c6cd093a 0x267457a80c90866)) (q (w 0x7ba219ca8b0f42 0x43e684e83a7874e 0x45ae11e90550ce6 0x8541ab80cd001a) (w 0x1b1c21951738682 0x2a9a219ca8b150e 0x45d6537860f2052 0x2a6c21991779542))) (q (q (w 0x12a466d80bf22e6 0x459a219c63d00be 0x351c06e91739776 0x12743d0899b125e) (w 0x29dc5348a830d9a 0x336c2198a951522 0x12a431e805f017e 0x1e748bb8a888867)) (q (w 0xee48b289f299b7 0x2a0c55f83570192 0x10cc3ce8cdb14ee 0x10ce02f80bf0682) (w 0x1e8266dc0f922e5 0x29f45538aaf223a 0x12ac2468a931512 0x18f402f80bf19b6))))) (q (q (q (q (w 0x41bc27f448d8866 0x29f227fc0bf09ae 0x3d0a66dc7a1223a 0x98c53f4f438a56) (w 0x1b145448cdb0c1e 0x2a4c25580cd09fe 0x17c219848d0f3a 0x32dc4f842638c7a)) (q (w 0x1e844ce8ad50192 0x10ce53a8a67150a 0x10cc86e899b0f41 0x2fc5ec80d1170e) (w 0x24fc3628ef701ba 0x1e6c1228a4f094e 0x1b9c80c44339526 0x2fc06882630866))) (q (q (w 0x4645dd426380be 0x268a219c045001a 0x10cc131448d920e 0x27da219c0bf00be) (w 0x183c8ba8a7b1e86 0x13c0648a931512 0x17c13184330f3a 0x3c48af800c8867)) (q (w 0x1e6c1228ef706e2 0x11402480d10866 0x297c1a0805f04c6 0x17e554863d2026) (w 0x98e1fa83ef1461 0xdc6521916d146d 0x10ce5758b472055 0x13fe44487e50d55)))) (q (q (q (w 0xc8a31ec47d0d11 0x23c8c64b87862a 0x240f089aa99b7 0x26ae3378e370d7e) (w 0x183c2f18f7b0869 0x84486b83b29e87 0x2bac11686cf0866 0x78471943b392d2)) (q (w 0x3d9a719c6bf0d72 0xe445214f7b862a 0xe2c53050198706 0x26aa80cd0191466) (w 0x3dea4d5c78d0dba 0x3d0a815c9b915ae 0x9424b506f87ea 0x437610d8356804b))) (q (q (w 0x2b5c8c5511d8686 0xdc28afc7a5134e 0x27e48af83f50796 0x2bf46b34371a032) (w 0xfd41e581a522bf 0x29fc52189fb0bca 0x32402f901906e2 0x27c483789ec86e3)) (q (w 0x457a837c9e72336 0x6942f2915f8796 0x45cc8508a74a2e7 0x45d68c88a38a2e7) (w 0x45d41fa838322e5 0x1e7c2ca85a920de 0x45ce064805f06e2 0xfd450a838722bd))))))) (q (q (q (q (q (q (w 0x69450485e51402 0x282c7a18a06a2eb 0xfd48ba85950b52 0x45cc5008a0913c6) (w 0x29628b9c0c900be 0x1b5452a859319ba 0x291c88e8a5d03a6 0x45b41448a1d0772)) (q (w 0x1e944ce8af51ed6 0x179402f901914c2 0x2e4a0e9c9eb14ae 0xd5c50e8a5d8432) (w 0xd0c39883b9079a 0x29547a183ff148e 0x74c2ca85a914b2 0x28cc5028a5713d6))) (q (q (w 0x74e064805f22e6 0x298618a83c70895 0x27cc53b88591529 0x17c51d83830192) (w 0x2e4e0e98a5b141a 0x2a0c53b83cb22c9 0x296c4f98b930b2a 0x2c120e9c0c903a6)) (q (w 0x3440e94a5b92ae 0x30b43b8842483a7 0x36b2212cd651796 0x309c3f686070e66) (w 0xda41b682210eaa 0x12946b280dd0f32 0x18f25c9cb4715d6 0x32ac4e0463d83fa)))) (q (q (q (w 0x27e2616c4351797 0x2bdc61e4d658192 0x2f961048be49b5b 0xc7603b88bf0639) (w 0x3be41b54f438126 0x184c7a182e705d6 0x11345a48645078e 0x2d1c56b895708a2)) (q (w 0x266c4d389a515d6 0xfd42f283870f4a 0xdc45008a09142a 0xdc602f8d65034a) (w 0x2c1a77cc22d1331 0x8b46d54b079dde 0xdc61b88a5e9b57 0x3d5a6d8cdb10d59))) (q (q (w 0x1b3c3578b090936 0x1e3c68b4f57845a 0x220a8b9ca39223b 0x34c47e489bf088e) (w 0x10ec83044478f76 0x26aa223c7bb088e 0x2ca43f75061894e 0x15e2594c7c71332)) (q (w 0x29741ab457981ee 0x45ca8bbc34322eb 0x17c0e983cb0e62 0x6060c08140a2e7) (w 0xdc402f9173146d 0x36b422651739aca 0xfd41c18dad8796 0x45ce6b281a522e6))))) (q (q (q (q (w 0x45e6295852f01d9 0x46628b1d11d22c5 0xf2c8b1517ba2e6 0xdc40e9917322f6) (w 0x1b543d141d394be 0x36b60d28dac86e3 0x2d1c1b68f1b1a61 0x3440e9516395d6)) (q (w 0x262c28a885283a7 0x113228ac73b121e 0x8428b9c1a50796 0x350657584331a82) (w 0x6061d781810769 0x1f728bdc78d1a2d 0x3c6c3f75181935a 0x2d7c29888549e37))) (q (q (w 0x1b4424e8ffaa30b 0x306e60d8c729ff7 0x45d20e9c1d31525 0x11328bac34307ae) (w 0x1afa8c5c1a5078e 0x3fa42be518d847e 0x1e3c29f80f30f6a 0x2184179884ea337)) (q (w 0x152c3a991790fda 0x46ae5d08f36a2f3 0x6b422880930c89 0x19141758f42a35f) (w 0x45ba8d8c4511e87 0x45e41b6516f8c26 0x14a42bb517986d6 0x28c5f6827ca367)))) (q (q (q (w 0x45b2051c52700f6 0xe1c42c427d8792 0x46ac0e94bed954e 0x249c7a78548a36b) (w 0x1d6c6814f4f92c6 0x2b5c57591af22f2 0xfd44d68b471372 0x255c8b789b3124e)) (q (w 0x45e62f18d67136e 0x26ca8d7cba122cd 0xa1c75151b79e9e 0x294419b8c290506) (w 0x28b44fd8e8f07b2 0x23348bc838714e2 0x255c8b789b3124e 0x359c4d683f5136e))) (q (q (w 0x2fb65f683b90bc6 0x45e41c383e313f5 0x3d0c22751b98772 0x2fb415291b9034a) (w 0x2b5c52083f50fda 0x1eec4d68b471372 0x359c4db895722de 0x41412a85e30772)) (q (w 0x28e41c3916c97db 0x1cc45f6859316f2 0x6946474b798772 0x1e8436280c913ce) (w 0x26cc59e89271486 0x178c6b389b712ae 0xe1c5534c8f809e 0x323c1dc810522f2)))))) (q (q (q (q (q (w 0x297c1dc8b7917da 0x2de68da81d300be 0x28e45f6c5952239 0x3a8a647c05f0e62) (w 0xcdc61482ef0e0a 0xee483783d914a2 0x3a8e1fa87ed0f3e 0x43ba7a1c6771571)) (q (w 0x2a1c0668f431362 0x19141758ddd0e6a 0x2b5c39881a5089e 0x1ccc4db89571372) (w 0x359c4d68b470fda 0x26c63dd83b90bc6 0x45ec54390492349 0x1fb474789b11d46))) (q (q (w 0x23345a3892712ae 0x26b44d989b70c26 0x45e46b38a67088e 0x129c3dd85e30e62) (w 0x41464783f517da 0x2de48da83b900be 0x20645bf49b183a6 0x74c5bc89b1191f)) (q (w 0x1cc45f68a589363 0x46d41dc8b791362 0xe1c6d691a69363 0x20645874b7987ea) (w 0x288482e8a791d47 0x46ac85089ef07c6 0x29d421a89bf15ea 0x74c5bc8a7f17da)))) (q (q (q (w 0x295c02f8a3707ea 0x2de453f8c8f1362 0x17c4d88a3714ae 0x3bf47ad405f83a6) (w 0x136424280a283a7 0x28e02786ef1a12 0x26c60628ba11579 0x314a02fc0d100bd)) (q (w 0x25ac1af4a7f8dd6 0x1b2433088891a9a 0x2453f435f893a 0x17e02f8a9294ff) (w 0x302a55ec7211ed9 0x19dc8c64b798632 0x17c5544bed8dca 0x3fc46208fa880bf))) (q (q (w 0x3ea2629c3871e2e 0x1fb25c5cf171716 0x1bbc5f34c8fa362 0x14b429781349a9b) (w 0x3d0e479847e9dfb 0x12027d4c91910d5 0x3bc3078b9509de 0x457a001ce3f0006)) (q (w 0x2240894b958bda 0x31067f88c409c7f 0x146401f883f123d 0x4540468e5d0972) (w 0x1aaa837c5510c8a 0x1bec48750ef85e2 0x2c47938ccea23b 0x13dc18a80649e4f))))) (q (q (q (q (w 0x113476d8ecb0032 0x239c0a8855108a6 0x219c434887915aa 0xc544d05179871e) (w 0x20dc3e18736a31b 0x146448e891b126e 0x13b42788f4ea34b 0x469625c91a49e9f)) (q (w 0x12fc26286cd0945 0x12fe1a183ae8947 0x304a7afc0111ebd 0x39748d251a79dd6) (w 0x2b5443481150aa2 0x238c47288e7168e 0x33fa8d2c6450bae 0x3f244a891b195aa))) (q (q (w 0x36fa8dac61322de 0x278c4ff91b985be 0xc6c4349072a377 0x2aea839c1ab1b92) (w 0x46928decde7004e 0x23a44ab81ab236a 0x46d605991bca34b 0x11428decba11d69)) (q (w 0x37d40885081a102 0x45bc6474df59a8e 0x46fe8dc89ca991f 0x45b44e389cf0792) (w 0x47064ef8dad22fe 0x255c6e584f10c89 0x1e946c789a50df6 0xc4c18d81ab154e)))) (q (q (q (w 0x178c3f787ed168a 0x1e9455351c38f76 0x27048e3cb3d238b 0x471c47351c3a386) (w 0x255c64751c3a386 0x269c4d28b4715ae 0x178c3d28c8f9336 0x6ac8e18a150f76)) (q (w 0x1eec1e48886a387 0x17c8e091c3238f 0xf248df89c6a383 0x277c4e7916d10b2) (w 0x429428c51c387de 0x214c42f891f01de 0xfdc1fc83f51c22 0x370432284f11b92))) (q (q (w 0x20e456a8957120a 0x363c4d3899d134a 0x178c3dd81ab0f4a 0x1c7c7a78d329b93) (w 0x11cc8db87d89a67 0x2d7c28c87191e9f 0x1eec2eb86451a66 0x175e429891f0bc6)) (q (w 0x1c7c38c87c516bd 0x2bd46e087d90266 0x175c4a7895115aa 0x178c3dd884b10e2) (w 0x1f168dc8a508267 0xfbc6e489fb145a 0x217c2eb8002923f 0x3bec6c48cb911e6)))))))) (q (q (q (q (q (q (q (w 0x254449381bf1f4a 0x2f0c4d988e510ce 0xfd448f83cb187a 0xe0d583f707f2) (w 0x285450188592375 0x9ba001c3ef0006 0x359a2ebc03b0db2 0xc542f183c916aa)) (q (w 0x9f450a491f8356 0x47048e18003123e 0x323c8e2400380be 0x27740d587bb0bc6) (w 0x9f44ef491f84aa 0x247e48f91c704fb 0x273c42c91b9138d 0x32e25aac9df1396))) (q (q (w 0x323e708885f01de 0x2b546e083f907ea 0x34cc04681149a67 0x255c75b81ab0c8a) (w 0x26744d28b471072 0x178c3d2899b134e 0x28b45f58a509a67 0x2d561f78b551a66)) (q (w 0x2d541e4916d154d 0xe02f8003123e 0x2a9a48fc05f13b9 0xc48f8b558726) (w 0xf248df8ed48007 0xb82699c3cb138e 0xbac7e1415982b2 0xb7c5e74dc985ce)))) (q (q (q (w 0x3ab25e7c9f5144e 0x4ca756cbeb1742 0x41cc8d28b450626 0x3abc5e78ead2376) (w 0x29441a18357004e 0x3f241dc83bf0c26 0x1eec0d58887238e 0x10e448f8dad0bc6)) (q (w 0x2bdc7f641338fc6 0x10525a2c3c90fba 0x2f3c07784f50e32 0x38946ac8cb90aa2) (w 0xf2c1ab80271d5e 0x359c3ec83b90792 0x20e456a8af51b82 0x178c3dd895b12a2))) (q (q (w 0x41a41bd44158686 0xf9c856895b8f22 0xf5c1ab8209004e 0x2f3e1f78a510686) (w 0x256e1f3895b2151 0x345e3c785911a2d 0x3314433843d1105 0x345c50f803b0226)) (q (w 0xdec1bc80dd0442 0x2f3c5118a190f1e 0x178c3dd87e30872 0x29441a183f507ce) (w 0x3f4c30781ab07de 0x220e07d800c887b 0x9c104878f2279 0x2fac1ab8a0b1402))))) (q (q (q (q (w 0x28ac5e7c34307ae 0x29441fa83e7087a 0x10f67e9860f07de 0x20e44938dc1191d) (w 0xf243ee89b91366 0xfe41fa87bb087a 0x10f67e9860f0bc6 0x403c419867f0aa1)) (q (w 0x454433886b15aa 0x9c10d820912b6 0x19fe1a183d706ae 0x256e5118d17143d) (w 0xf243ee8af71d95 0x19fe21c867f12b6 0x19fc5e78b4512b5 0x10f4049808d1d1e))) (q (q (w 0x10547e986450c1e 0xf9c2f187bb0356 0xfbc52883f907ea 0x1f8c21c80030266) (w 0x4ce3f18439123e 0x10f65058d17140d 0x10f621e845f14dd 0x43233fc3d913f1)) (q (w 0x255c322843d1f06 0x26cc4db8839124e 0xdec3ee80dd1372 0x1eec3f183e70876) (w 0xd0408481ab0bc6 0x10e41c78fef0f22 0x46ec0138eac923f 0xf241e58ed506ae)))) (q (q (q (w 0x42ac086495b8772 0xbac049843d1f06 0x1fb42278dc10c8a 0x2b5c41c892712ae) (w 0x26e44d989b7168e 0x247c4ad87dd135a 0x3fbc22383410c26 0xe141c781ab0212)) (q (w 0x10e4001805f0213 0x4cc2f187bb0fc6 0x4ce1eb90dc8007 0x2772448c3d91121) (w 0x1f8c21c805f0006 0x213c1fb844e8007 0x4dc0a888750562 0x271c29781a5132a))) (q (q (w 0xf5c1ec8d031396 0x7c41cb834306ae 0x249c4dc887d15ae 0x26dc4ab916f1366) (w 0xac62f18d331ace 0x29cc1778705121d 0x15443ad846f1852 0x26cc49388cd1a06)) (q (w 0x182c4db89571d1e 0x2d1c3dd83ef0fda 0x21d62f18d67135a 0x111c30582b114a2) (w 0x345c4ab89d31d1e 0x1cc46b389d7136e 0x10e43f1805f1a66 0x17c08485e30006)))))) (q (q (q (q (q (w 0x178c3dd84390fc6 0xfbc43a8d308213 0x3a3c71282b114a2 0x2d1c493895713a6) (w 0x26b44d989b71a2e 0x34cc3988d6713ae 0xc3f1843900be 0x24c85542b18bc6)) (q (w 0x219c2978fed1972 0x183c5e18d7911ca 0xd5c7e986450772 0xfe45288343082a) (w 0x1eec1f783f507ee 0x221a20ac1ab0bc6 0xac420ac415208e 0x1eec00181f10212))) (q (q (w 0x39740438ce68213 0x6940a886cd2092 0x1c5c4e389db0ae2 0x1a5c34d8dbf0cde) (w 0x1b1434089d922d6 0x2cf42a887a108da 0x26cc5a3887d124e 0xd5c6b389ad1372)) (q (w 0x7c43f184391a66 0x1e741a085e30f76 0x2724307861313ae 0xe1c1c889cd088e) (w 0x10e43f1805f13be 0x2d5408485e30006 0x46e44e742b18212 0x272c42c917f138e)))) (q (q (q (w 0x1f8c02f827d13be 0x17e15881090872 0x2942084c7bb0829 0x46e44fd427d87de) (w 0x42402f4415945a 0xe00181f10562 0x277a02fcdbf13f5 0x2942084c38f0722)) (q (w 0x2c47ac42b1866e 0x2cfc1bc8447804e 0x2a4a340cde70f22 0x83460a40038006) (w 0x1c142de8dce90eb 0x34c43f68ecb0152 0x3bbc7438c29073e 0x23345a38ad7183e))) (q (q (w 0xe3c4d689b915d6 0x247e19b83bf0f76 0x2bac4668dcd183d 0x8944cc49db91c6) (w 0xe3c4d6891f15d6 0x266471a87ec923f 0x212a4efcaeb168e 0x8248344a1f834e)) (q (w 0x9c4e689cb167e 0x1e447ac83789397 0x2fc1a18357004e 0x341048a1894e7) (w 0x9c4e580bf14e6 0x272e528834306ae 0x27fa52eca5d1459 0xe445a2cabf1d72))))) (q (q (q (q (w 0x29766f380bf14ba 0x98c50c8beb1401 0x272c4ee8a5d2032 0xfd41f783e70872) (w 0x3e484f8a229397 0x30561eb8a2a94bb 0x272e4e583ef14a2 0x4de2df852f026d)) (q (w 0x2a222dfc79b19c1 0x3e421d87bb213e 0x27e44ee83e7167e 0x245c333898e991f) (w 0x2094297812f015a 0x2a9a056ce1110a6 0x4154006412f8722 0xdec07c8a0b131f))) (q (q (w 0x2a1c0ea80ac9973 0x32e43ce879b001a 0x17403080591ab2 0x33405f8151029a) (w 0xd041fc83f707ce 0x26cc49389b910fa 0x110c3dd85ed0fba 0x2b64ee89cb0876)) (q (w 0xf64647812f13f2 0x27e2097c3ef14a2 0xf644f14c8f8bda 0x3246324cb99406) (w 0xa04551879b06f6 0x22dc4b182c115c2 0x2f1c39089b91366 0x7c45398b31153a)))) (q (q (q (w 0xfbc1c88a511bce 0x2fc1a0843b0882 0x2b46b2443b87ce 0x277409789cb0876) (w 0x3ca435740ada15a 0x35ba097c49d1a8e 0x10ee78584e70fa6 0x1e82220d08f1f5d)) (q (w 0x1b3424e87e91fee 0x1b2476949cba052 0x33162ee87dc94e7 0x1b948808333127d) (w 0x2e40108b5a927f 0x163419986c10cea 0x91437287912202 0x2e61e5909e8043))) (q (q (w 0x1eec064867593f2 0x3e41108db08d83 0x181c3608a891a72 0x26b44b48b471a62) (w 0x27e41e585ed0fba 0x1b141a087bb0192 0xc2d38be70cc2 0x338629590ec8d83)) (q (w 0x2a24064909f13f1 0x2d1c69886071aee 0x46046b7c7bb0b4e 0x3244fc83cb0bda) (w 0x1eec54d8c910952 0x277436080030d3a 0x17ac49b46c1815a 0x2c461e58b109b63))))))) (q (q (q (q (q (q (w 0x373650783911539 0x35b26e7c3912331 0x461c5534e358e3e 0xf242274ead8d82) (w 0x3ae658889f89d6f 0x1b343d0899d15ea 0x1b043dd80c9154e 0x2abc3d04ed393ba)) (q (w 0x3ca634e89b3167a 0x3ca47c1cb111ac9 0x2f7c0064f298f76 0x2fc537804f0dda) (w 0x3b4c5538f29019a 0x1b0636089dd1d5a 0x2a963ce80f91549 0x19d606486751511))) (q (q (w 0x2f7e2f688dd1621 0x3ab654d89f908e6 0x3cda33ac7bb0ce9 0x1bcc33a8d390492) (w 0xd0400185a717ce 0x2e44fd4675895a 0x7ec86a4ed38192 0x46a2794d05d0e42)) (q (w 0x2a2a7e1c52b17be 0x2a742398fc3149e 0x19d63dd86751546 0x169c54ecfa71541) (w 0x19d633a8aa70006 0x169c7e1d0171541 0x2a2c3dd8ed29f93 0x3eba769caa51f92)))) (q (q (q (w 0x19d27e4c7910b4e 0x373a33ac0031da6 0x267457a87bb1622 0xe4450786d30f42) (w 0x2f7c06489f69b9f 0x2a6454384730a56 0x19dc8b34a998f76 0x1b148d187ec9da7)) (q (w 0x3b4c61a86bf0e66 0x1e6c122837d01e2 0x19d41a087bb1532 0x373c2568aa5094e) (w 0x2e44f14a998cea 0x373e3dd8a0b0192 0x2cc400682492139 0x1e6c1a080cd017e))) (q (q (w 0x293c6e74ff78cde 0x45944fb4dcf9422 0xee40648f1d150e 0x373c5528cd7094e) (w 0x12b433a83911532 0x38ac5334a998682 0x19dc87c4dcf9516 0xd5c79b90df0492)) (q (w 0x2fc066879b0682 0x185430c89bca033 0x16469887ed0582 0x2ea45a388b700c2) (w 0x26b44dc8721062a 0x8241e58b11145a 0x38ac6e68f3713f6 0x10e480c81f114de))))) (q (q (q (q (w 0xc6e787bb0fc6 0x169c3da40618192 0x1e6c0308a152206 0x1b0454c8aa10006) (w 0x35da030c0ad13ba 0x1ed402584cd0c52 0xc1c2c78aa314da 0x1e7407c837b1dee)) (q (w 0x2c340938a4f0682 0x3e477b837b060e 0xc030858f0f3a 0x27743608a990682) (w 0x29b2030d187015a 0x3e9a266caa31922 0x2cc480c49bd8b4e 0x4042266c4cd017e))) (q (q (w 0x2cc48708249074e 0x33405f8ff7001a 0x13341c88a110cde 0xc3f1843900c2) (w 0x27743608a990682 0x169c6a64061815a 0x40821d3caa314da 0x24fc5388abf0dce)) (q (w 0x3b4c61a830b00fe 0xde41be890d01e2 0xd041d3879b048a 0x16946a743a7954a) (w 0x139c31b881714de 0xc2c586807f0e8e 0x24340788ed3186a 0x1e6c122837906fa)))) (q (q (q (w 0x2a941d3879f1542 0xd043608a9900c2 0x2b400187e30872 0x1bcc3da406193ba) (w 0x13362f58d6c874f 0x19846eb8cfb1615 0xe0c50944e792d2 0x11022d2c0611482)) (q (w 0x3302220c2150dd6 0x417439089b312c6 0x1fbc2948d848c6f 0x26b419b8b471616) (w 0x3b1c5f58b1114a2 0x1eec33086371456 0x466c8d78a411536 0xc2d3878f1f5e))) (q (q (w 0x1b0625684a91542 0x14ac3dd80c91d59 0x1bac00f844094db 0x12b4536801f842a) (w 0x2a242a280030b4e 0x148c19844418d82 0xbec66b84d905a6 0x1d945e0804f16ee)) (q (w 0x3ebc00f903520da 0x7e2d382150dd6 0x3c4c0278bc12115 0x7c53782d38dde) (w 0x169c2a284390882 0x169403080ad0006 0x2f4c55340ad93ba 0x2b603080ad0883)))))) (q (q (q (q (q (w 0x169c3c68f3f0b49 0x110400180ad13ba 0xe3c509406180c2 0x110657a8b10815b) (w 0x29442d2ce8513f1 0x11cc5158beb11e2 0x24fc5508a9b0c6e 0x18405684391fde)) (q (w 0x14a360c7e30006 0x36fc4fc4a6d9f0e 0x2a243dd80b914e3 0x3ebc6f3916b0b1a) (w 0x1f8c3c886c1042a 0x2b421c8fef0682 0x117c53780610006 0x2a9c0308105015a))) (q (q (w 0x382a030c0610726 0x1740ff8031003a 0x1b062d389dc803b 0x2a2254cc791074e) (w 0x3dec1f38b3f01f2 0x2c4405c89b915ae 0x2e64fc87bb00c2 0x2cfc528813314b9)) (q (w 0x1eec1a083e707de 0xc58889ad1ade 0x32405c89f90f76 0x27741dc84ad0952) (w 0x2976808800c8173 0x277406680bf0172 0xc2568a991426 0x3c3c19f8b0a8173)))) (q (q (q (w 0x6fc31e8a51104a 0x25a456b896307ae 0x26b44dc89b31456 0x198458881d51d82) (w 0x18454d89f9001a 0x3d646f34a998f76 0x411a54cc2211532 0x2a645504aa39eb2)) (q (w 0x1cd470e4a999546 0x41243f6854f0c2a 0x6845a38927184e 0x26b44d98b0b0322) (w 0x17b4588852b22be 0x2a6c4fc8a890cc2 0xf9c55087bb00c2 0x2fc54c8d3906f2))) (q (q (w 0x1e444ee80c9019a 0x284c86980b90682 0x18546488a6e8c2b 0x2c4205cc0030172) (w 0x19c6a4461595ee 0x3ac254cc9f5144e 0x2a6409989e507b2 0x168c5c24a998692)) (q (w 0x36c058919e9547 0xf5c6f380270412 0x433a552c79111e2 0x434c54d8b0d8cc2) (w 0x40440618b409753 0x27e45a0c3d91bce 0xec70389b91622 0x2ea46488a6f0da2))))) (q (q (q (q (w 0x15145528a2b062a 0x2e52552c1050f22 0x1b447004b95833a 0x324443488a114de) (w 0xc541dd8ba911ce 0x2e544fc88f11456 0x1e445528a5107de 0x2e403080030f76)) (q (w 0xdc68a40b99542 0x21b408743bb834e 0x2e605c8a1290db 0x3b6c2268167232d) (w 0x28ac8158b1082cf 0x2a96064917513f2 0x17b44718ed502cd 0x2ca44cc8ff915d6))) (q (q (w 0x18e44ee8aa514a2 0xfd43dd80610006 0x19c8ae4167845a 0x3692033c0c30686) (w 0x3b543dd8c3302c2 0x1774467888511c6 0x247c4618aeb0bd6 0x29444cc8ff9066e)) (q (w 0x19845158ec700ce 0x8b43dd8a9b1752 0x2a840b38b9513f2 0x30ca033c06107ea) (w 0x3b543dd839d222a 0x233c57a88e31ef6 0x230c57585eb0bba 0x29444cc8ff9066e)))) (q (q (q (w 0x27e4033867b1122 0xfd41168167172a 0x2e40308aa11482 0xec13640679426) (w 0x59e8bb89e48173 0x3e9c55183331e8d 0x76411a43338f1a 0x1a32552c39d110b)) (q (w 0x2bac4b1899904ae 0x1f6c63689ad1366 0x16f448742578f76 0x3bbc1cf87ed1a62) (w 0x1eec57588cd168e 0x26b47c1490f866e 0x95c38f8719121e 0x29441f786751482))) (q (q (w 0x3ca451591751daa 0x2a6c3628a6f08e6 0x1844de87b51c56 0x1eec3c6869d0f3e) (w 0x284c4ee80030b4e 0x17b48bc8d8884af 0x23c44fc8675833a 0x43342398f291456)) (q (w 0xccc7158a9b14de 0x1a2a4dec7e30a8a 0x11f40fe873b0e02 0x212c8d387ed1316) (w 0x2bac5a3896310a6 0x26cc0ca81a70626 0x1f6c7b6898d135a 0x26361fa87bb00c2))))))))) (q (q (q (q (q (q (q (q (w 0x238c2ee8edb1d99 0x294448f890f0fba 0x1c7c38c8a2b2372 0x1eec54d898d0c0a) (w 0x1841fa8b9513f2 0x15144de8a410666 0x243e34e80030fc6 0x294448fd1b913f1)) (q (w 0xf241df83cb1456 0x284c12b890f131b 0x65474c406780ce 0x6744368b1084af) (w 0x232c06e8210921f 0x3a2c776811097a7 0x2b5c41c88a71d96 0x309e45383151282))) (q (q (w 0x412404786fb0999 0x30cc6b38d310fda 0x2bd44e0844b089a 0x24e44988b2315ae) (w 0xfd43dd80611f82 0xda419c8234899b 0x209c575889519e2 0x41746e48319135a)) (q (w 0x39c1fa87bb0646 0x41842c68b728647 0x31b663f8e18986b 0xd043628c8104d1) (w 0x28aa640c7911c2a 0x29bc54d8aa10c6e 0x1b065f586c1202e 0x1b042d182d313b9)))) (q (q (q (w 0xc7422546c18a8a 0x2b5c0d081912092 0x26b44dc915f168e 0x3244fc82890bda) (w 0x405c5378aa10c6e 0x277476a85a705a6 0x29443e383ef1536 0x18400185450d82)) (q (w 0x1fb2360c06704aa 0xfd41b48d470d4e 0x35345448a4101ce 0x18dc53785a31efe) (w 0x1eec03380610006 0x2a240ca83228c6f 0x405c520858d1eda 0x2d1c31b8aa1127e))) (q (q (w 0x18144d68aeb125e 0xd0c515895b178e 0x18400187e317d6 0x33ee54d806704aa) (w 0x2bac4978b470c6d 0x2fda31bcbc7135a 0x2a2269cc9f91d8e 0x392c520858d0646)) (q (w 0x2a8456b893f202e 0x34e45e386371372 0x294476a83ef172a 0x1f8c3608a9b19f6) (w 0x19c12a80610006 0x18de0ca8a1e8647 0x3d12360c5a31a99 0x34a427340218042))))) (q (q (q (q (w 0x32cc491849d125e 0x36ba273c7910a56 0x3f244ee4a1f8b46 0x33ee03383230006) (w 0x33ec00fc01f13b9 0xc8c00185450872 0x16343da4cfb80ce 0x256c8224d298f1e)) (q (w 0x22441a487bb13f2 0xc8c12a83ef14a2 0x29c26a4c52b00ce 0x33cc5448d49172a) (w 0x41403380610f22 0x8545364d4999f6 0x411c2664d4f8dd6 0x352454482151482))) (q (q (w 0x133667d832300ce 0x133267dc2d50d29 0xc8c37580031a52 0x36fc4f644cd80ce) (w 0x411c533852b208a 0x2df42c687bb19e6 0x1e443608be71f92 0x7a5bec6eb0cf6)) (q (w 0x7e5be85450872 0x256c8228d0d13cd 0xd0c3dd82151546 0x9541fa8263146a) (w 0x30fc60f4d0d96fa 0x1c5c5288c33187f 0x2a8c4fc906d1122 0x29bc5ca904701ce)))) (q (q (q (w 0x18400182151482 0x343403383230dd6 0x2df400f8a890a56 0xc0338323099a) (w 0xc8c37580031a52 0xccc550401f80ce 0xc8c00185450fc6 0x21646b2401f803e)) (q (w 0x7c0308aa713ba 0x33483f89e480cf 0x34cc06480bf06ae 0xd041e583c90772) (w 0xcce3ce8c768647 0x403438f85dd1db9 0x1eec2118d451d96 0x17ac38f87d8899b))) (q (q (w 0x13341df87c496fb 0x2d1c56b8af52092 0x266c4d3899d13f2 0x2ea451587a310b2) (w 0x1eec5098aa71536 0x1a74869801f00c2 0x2bd47c144cd80ce 0x2a9c4ee8ffd133a)) (q (w 0x7c03087bb1426 0x3e647bd872698ef 0x3b2c6b384f90bba 0x269c56b87bb0846) (w 0x34367fe899d15ea 0xf241df87c51455 0x9f68dc827c8f8b 0x1c7437d8a2b0fda)))))) (q (q (q (q (q (w 0x2d1c3e284231a1a 0x3ff442c899b13f2 0x1843dd8a13154e 0x133463b867b003e) (w 0x31de8dc8a2a899b 0xfbc7cc8a510e3a 0x343488e87ec9a1b 0x3b6c61985eb0bba)) (q (w 0x2bd43e28ecb1a8a 0x269c4ce8b4715ae 0x21643d289f91336 0x1eec5098aa700ce) (w 0x19e266801f00c2 0x3cda266c9a70f49 0x3244f44d0d992e 0x390c5af4d33877e))) (q (q (w 0x224454d4d499c8a 0x9f451583c9178e 0x1e944fc899d15ea 0x1841f78a5110b2) (w 0x2b0a13ec01f154e 0x216600f8aa700c2 0xbac620808f0639 0x1fb4225844d0c32)) (q (w 0x269c5a38ad71a62 0x1eec03087a51336 0x35be6b385dd0bd6 0x21663dd88591f05) (w 0x35bc22582eb1325 0x2b5c03080030c72 0x1fb44ce8af5134e 0x1f143dd899b168e)))) (q (q (q (w 0x27745ca87a513f2 0x954030827d10b2 0xe00f8aa700ce 0x114a030ceeb06d9) (w 0xc0412640678342 0x9628480248343 0x44ea126cbc107b5 0x1e5c5fc427d8f26)) (q (w 0xf6e3cb91328603 0x1c52284c78d17d9 0x1e5c89247158ce6 0x264e3cb899690b3) (w 0x2f9228fc3cb0a3d 0x1e14676499787ae 0x2fb61a48c1897cb 0x466a5fcc78519c1))) (q (q (w 0x1e145394c198b2a 0x2f5e3bc8bd694e7 0x44aa670c5931a0d 0x1e6c1bf4ced8696) (w 0x341e3658daa86ff 0x1a026b7c77722d9 0x9540d946818682 0x36163ce8f788367)) (q (w 0x44da6c4c6e12285 0x1e146914dab8f36 0x37261a591949a47 0x2ca2041c0831ebd) (w 0x1e140974b2987fe 0xb4e2d482d2825f 0x37da699c3cb1a65 0x1e048504dcd81ca))))) (q (q (q (q (w 0x220636588809b9f 0x3e8a6fbc7851ff5 0xd2c84e4e0b8bb2 0xece3c083b29c3b) (w 0x424a00ec4770039 0xe2c7ab4e438f12 0x2e4e3c18b929c8b 0x3eea1afc78506bd)) (q (w 0x45147b74e858dae 0x314e1e48c529d33 0x4672766c3c91881 0xd0c0994ed38f02) (w 0x33863738ce08267 0x4522676c79b19d9 0x1e1c6834edd8f2e 0x36263cd8d889a0f))) (q (q (w 0x2ca253fc21714fd 0x1de44404b298f06 0x2ebe3698bae9103 0xeca5dac6c91769) (w 0x1e1c72243b38716 0x3a161c48e849c8b 0x215a766c3111d99 0x11ec2a848578a5a)) (q (w 0x1f1c55289989def 0x20647a24aa5866e 0x4074880493f927e 0x3cfe6028b129e53) (w 0x2a9a05dc0bb0471 0x1c7c3424239803e 0x1cec44d898a9e8f 0x1fb41798705154a)))) (q (q (q (w 0x23345a389991852 0x2a82552c33715d6 0x29044ee8a89149e 0x8e43c187810efe) (w 0xe3bb80028473 0x8e4527c0d114f9 0x1b2c586423993ba 0x1a244b287dc961b)) (q (w 0x36927abc6cb0cc2 0x293c4ee4da589f2 0x3c5c76d90a69ebf 0x26fc56b8af51f4a) (w 0x25847d24f17938a 0x382c39a8f992186 0x3b4a4b0c49d1bc2 0x37844b087350bce))) (q (q (w 0x25861fb86d1093a 0x1f4c3ea912f0ac1 0x1a3c3b94ed38ed2 0xc6c033468f8ac2) (w 0x30606080ce80cf 0x9424b850705b5 0x33e00f8a7c804b 0x29bc4de87c51d59)) (q (w 0x29f45098aa11482 0x1d243a6877f0f06 0x23c475647c5819e 0x452756ca411456) (w 0x379c1eb8a5118da 0x8e2636c239033a 0x16347e147c58f8a 0x1f14067877f22aa))))))) (q (q (q (q (q (q (w 0x43348678eac8f8b 0x1d243a5874d0f06 0x7c54d8a1314de 0x1c844454ead94fa) (w 0x3f32445c38f0792 0x2af27b7c3f501ce 0x83c7d84abd8792 0x44fc239843c9ef3)) (q (w 0x256c54985e322c2 0x4143f184390682 0x10f63c0874d04aa 0x256c4f380d3166d) (w 0x28ec239916117be 0x10e421e8a351fde 0x1e0c3a6874904aa 0x24fc51b443d9536))) (q (q (w 0x1dfc3c1843d14f6 0x8e43f18439019e 0x384a21ecead0f8a 0x2f940df8113044e) (w 0x26e44b48ad71072 0x3d5c6b38477135a 0x67401d838f0f76 0x35b47cc8d30837f)) (q (w 0x25a45a386a90e6a 0x89c77647c58efe 0x227477d811304d6 0x17842f787c510ca) (w 0x3364189831b037e 0x1b2c330838f033a 0x3e620dfc49d0076 0x1f168068fad0e3e)))) (q (q (q (w 0x219c5d18af520e2 0x33640898f8b0636 0xec365838f033a 0x9542cc83a6927f) (w 0x36b25efc7910d3a 0x24fc54180dd1c62 0x27c249fc38f037e 0x183c7c64d6d81ae)) (q (w 0x27ca4b0c9611c27 0xc6c7cc4e3181ae 0x3e345a887350bce 0x183c6f08e0b19b2) (w 0x35b424e8e310356 0x1b2c3bf838f127e 0x74a49fc03b0f76 0x3c4463d84e30b86))) (q (q (w 0x27b20e9c5870a6e 0x299c307918f01ae 0x2f7c0e9893f14d2 0x1a7425487bb0fc6) (w 0x2b5c7078be48b87 0x24fe4d689b912d2 0x209463dc0e10ad9 0x1c7c4888ef51e82)) (q (w 0x1f6c8068fad0d06 0x7f41c7819d127e 0x3d9249fc49d03ea 0x8e41c7825518da) (w 0x1dfc34e87bb127e 0x1b2c11c803b03e2 0x35b44b08e309c1f 0x1dfc1c78bdf1c1e))))) (q (q (q (q (w 0x170e11c843d0b86 0x219c57a87c50fb5 0x3e2c68a81130636 0x1f160ce838f0f76) (w 0x9542e18587074d 0x29bc21e87910d3a 0x318c56f844c8b87 0x6fc51c496187ea)) (q (w 0x67401d838f12c2 0xdac19d8824837f 0x238c7d68aeb1222 0x11344dc871f0e32) (w 0xfd4742822d1eda 0x6743bf838f1472 0x24fc0df81f503fa 0x6fe0df877f0f76))) (q (q (w 0x40e449fc0d713cd 0x6fe11c81bf1ada 0x34c24b0c78f2111 0x2f7e7658edb1c6a) (w 0x238c4e087db201a 0x230c57588c515ea 0x299c1fa80e70422 0x170c7e381bf146a)) (q (w 0x41434e877f0952 0x8e41c787bb087a 0x113456f826a837f 0x2cfc1be83e70442) (w 0x1f121bec7910682 0xec1c7837d01ba 0x322e1c19d0dae 0x28a406c80c519da)))) (q (q (q (w 0x4140f881fb18da 0xec2e18239071e 0x6fc21e90630472 0x7bc14b8e1c8b87) (w 0x3410486770492 0x1e441d38a2b01b2 0x161c80947c58682 0xc5407d87c495bf)) (q (w 0x161c12a8cd906fa 0x3143e2437d8872 0x95421c837d03f6 0xe3c3f1819d0b0e) (w 0x10f21bec6d70076 0x10f42e1837d20c6 0x39c7c5437d8472 0x170e5208a8907ea))) (q (q (w 0x418c01d838f033a 0x318e298856a8f8b 0x19ac48b8e931055 0x1fb419c833b1f5a) (w 0x2d1c8b18af51142 0x1c6447188e511ce 0x1e0c7b6844d0e3e 0x1eec0ce8a4107ea)) (q (w 0x161c29b9063071e 0x10f436b837d0f8a 0x6fe53781bf0472 0x16643c88d2d074d) (w 0x2a4c8c88a8886fb 0x183c6b4905c8cd7 0x2a4c5448d39093a 0x19ac364877f1426)))))) (q (q (q (q (q (w 0x8e4082869d06fa 0x33660108a128f8b 0xdf608287e306fa 0x35a654391911521) (w 0x2b9c50691911415 0x35c4fb4d699ad2 0x2b9c06b89e29c1f 0x1f141be8d691c1e)) (q (w 0xdf60df843d0472 0x265c01281ed1c39 0x113c5e3830d1456 0x27144df8ad715ea) (w 0x8f428383e71a62 0x441c79a849720aa 0xe9c3238abf1eb6 0x74c29b843916ce))) (q (q (w 0x161c5a680fb0fc6 0x12a478886070f22 0xe9e0ce9062804b 0x9634e877f004a) (w 0x4143f18cd91541 0x1f8c21c802515be 0x941be8a6e804b 0x960df843d0472)) (q (w 0x8c4471892f0c2d 0x113438f8719045e 0x12741fa8f6d1fae 0x2904018803701ce) (w 0x1f8c68f85c31512 0xe9c21c8fef0d92 0xfd46d6437d94de 0x2af47618bf6874f)))) (q (q (q (w 0x24fa24bca3b13e6 0x384c24b45c387ea 0x3fbc3f18d1f1ada 0x417224bc5c30872) (w 0x3b0c0738a51187e 0x2fdc5418a3b07b2 0x19ac24b8df90356 0x125e21c82391fde)) (q (w 0x170e1fa80e71e95 0x3f0a1bec37d0471 0x3f5230bca130b32 0x282c500860f070a) (w 0x191e3f18d1f141a 0x8e41be8617092e 0xdf601281bf087a 0x1e3c5098fe90f69))) (q (q (w 0xdf40828fc70b0e 0x10f411c81bf004a 0x2d6c06c8f58804b 0x1e441dc8de7018a) (w 0x190c4aa84c2837f 0x34d42ec893286fb 0x27cc01d8f6e887b 0x35c1c789e713da)) (q (w 0x19ae8838b1c8c2f 0x3d42012c98d0049 0x33c23e2c8c9164a 0x9454d48c99f96) (w 0x1f1c78d8c1e804b 0x1132499cb4715d6 0x4554067495591c6 0x29f433a8a6e95bf))))) (q (q (q (q (w 0x2c9644889f88ceb 0x284c59283cb0ce9 0x34a488d80ce8ceb 0x19d437580218042) (w 0xfd452081050fc6 0x2e565ca8b248ceb 0x1e0c5204c3f94fa 0x34a653e8cd9803e)) (q (w 0x19d633a80ad187d 0x34a437587e30041 0x19d608286750043 0x284c3bf89bd1541) (w 0x34a453e89bd803e 0x29441df81050042 0x8601282390cea 0x19d6549918f1649))) (q (q (w 0x19d261fc5e316a1 0x19d63dd801f0fce 0x28841e483151a29 0x6ac1c7813301ba) (w 0x282451b803b167e 0xfd433a8a6514ee 0x256c610467587ce 0x27ca3f3c38f141a)) (q (w 0x1f9c5ca495b9682 0x7c3a687bb0692 0x21a408a47e799b2 0x4cc5108f7b11ce) (w 0x282401d81ab071e 0x19d43f38a6514ee 0xe3c6108a0c8ceb 0x29964438a928fcf)))) (q (q (q (w 0x7c3a687bb0fce 0x29441f783bf14fa 0x8401282390cea 0x1f9e8b08a3a8ceb) (w 0x1f8c21c8ea30ce9 0x114a010c021004a 0x28ac0ce83151e46 0x29ba33ac133164a)) (q (w 0x8e433a8b418076 0x2e563038f108ceb 0xec0ce8f8914c1 0xf9c5378b251456) (w 0x88487b837901ba 0x4cc3628a130cea 0x1e44056834917ce 0x3ac233ac2390b32))) (q (q (w 0x19d41dc83c90796 0x255233ac021004a 0x2c966a08a61833a 0x2a2429b878f20c6) (w 0x1b4411683f51fae 0x16645378aa11482 0x1dca610ca13206e 0x1a5c2ac855f1da6)) (q (w 0xda2694c3430436 0x129c11085371f7e 0x181c39986b90d76 0x2bac5a38d310fda) (w 0x1e0c18a844b11c6 0x1eec5208a2b07ea 0x1b743378d29206e 0x308450985990f1a)))))))) (q (q (q (q (q (q (w 0x2bac49788c89843 0x34a606b89e49193 0x30846b4c3cb20c5 0x8401282390cea) (w 0x30867888a888ceb 0x29bc43488a11c01 0xc5473288e71c03 0x31b2707c38f0f22)) (q (w 0x8e41c78a6f0076 0x28ac753821b13f2 0x1b1452882391c1e 0x1664509802517ce) (w 0x2a22636c6750042 0x8b481c8b29172a 0x12a481b8a4114de 0x1e0c4ef4b299542))) (q (q (w 0x238c70c906293bf 0x1b743378a4113be 0xfbc3dd8b290f1a 0x29446368a13206e) (w 0x8401282390cea 0x6745b083688ceb 0x2a244fc83f501ce 0x8847cd80d71482)) (q (w 0x2f9c7f781051a9e 0x277e21c85990dd6 0x19d2464c0e71191 0x84012823913be) (w 0x25862cc89608ceb 0xe3c6fc8b411a29 0x3746d38f8493bf 0x2834508860f093a)))) (q (q (q (w 0xe3c63a837b140e 0x28463f1911b0872 0x2894594c31513bd 0x283459f813301ba) (w 0xec8948b3e9683 0x30f45058a671372 0x2cfa5b0c3cb2322 0x2d024efc9df01ba)) (q (w 0x1e441e58a1116c2 0x28466fc83e70692 0x6fc54c831513bd 0x19ec0828a1113c6) (w 0x35c1f383490b0e 0x31d46e78a0c93bf 0x29a2508c439071e 0x41246ee4a999946))) (q (q (w 0x19145438a670df6 0xf2c2f484350fc2 0x446c5a387ed1a62 0x28325b0c7bb0fc6) (w 0x21a44ab8b611532 0x239447388e915ea 0xf2c508844d11c6 0x6fc1c78e129533)) (q (w 0x256c5b0c9e313e2 0xd240828df91532 0x277c2c387e32236 0x2dbc7c249df81ae) (w 0x2a663dd860f1d52 0x288c594c0dd1651 0x2a645058133167e 0x2a660a283cb1682))))) (q (q (q (q (w 0x4cc59f8b2913c9 0x161c08289e3037e 0xf9c54c80d70692 0x147c8a941bf8b0e) (w 0x23945a38af50fda 0xf2c508844d11c6 0x28463dd87e3033a 0x4143f1915916c1)) (q (w 0x6fc508895b01ae 0x1b7433786b90e66 0x1e442c384a713be 0x199c35441bf8692) (w 0x145c7f1495b8df6 0x10f41be8de10a26 0xdf6307849d0da2 0x1dcc21ec7d5225d))) (q (q (w 0x154c34b89df8e16 0x19bc35c8e331bd6 0xdf451f878d0dba 0x28ec1a1803b0356) (w 0xfdc5008a351472 0x347c25383f507f2 0x2a4254cc5870fc6 0x29a45418a3b2072)) (q (w 0x2ca62c38a8894d3 0x183c7c683cb0c2d 0x40dc3dd8a691652 0x2a642c387e31a3e) (w 0xd3c4ef4617837e 0x38dc34a86970aa6 0x1b7433786b91c66 0x185c74c49df8f1a)))) (q (q (q (w 0x6fc4ef81051532 0x299a0dfc587094e 0x239c3078869205e 0x446c5498e7b1f1a) (w 0xe3c1df83ef0fc6 0x38146518a668c2f 0x238c4738b4710d2 0xfbc71881ab1cf6)) (q (w 0x1ae43998a11071e 0x129c30b86dd0cde 0x284c3c883bf07de 0x28e46dd8a868c2f) (w 0x3e34471860f15d6 0xefc1f78a691cf6 0x37aa4efc7e31a3e 0x19bc35c8e332306))) (q (q (w 0x191c4ef878d0dba 0x29441df8617206e 0x1f8c2c384a7037e 0x19d401080250472) (w 0x1f8c21c9012837f 0xec0d5837c8c2f 0x28d451c8a3b147e 0xfd41fc83f71402)) (q (w 0x29021bec7e31a3e 0x270c46589211ea2 0x2a243078bfb138a 0x3a6453490370f76) (w 0x10e4790810506fa 0x12a21bec6170fc6 0x185c1be8fc722f6 0x6fc08287e30872)))))) (q (q (q (q (w 0x19d401080250472 0x183c3e28bfa8043 0x10e43f18ea2837f 0x8601286750042) (w 0x9641b891b0a35 0x1c7c26088f50fb5 0x84553437d88e2 0x113438f89da8043)) (q (w 0xefc1f787bb1eda 0x16f42f843f7866e 0x30cc6b38e191a62 0x238c4e0839f201a) (w 0x2bac46288cf15ea 0xefc1f787bb1186 0x17742968d788be3 0x1c9438e89168c2f))) (q (q (w 0x342a3e2c7e10ceb 0x450247ac349042a 0x30cc6b384f90b62 0x279c81c89f69243) (w 0xcdc67849c393e2 0x26ee4dd8e0493b7 0x34b24efcfa70951 0xfbc4dd4a118f22)) (q (w 0x41422f80ac9377 0x279251fc0210472 0x26f2534c3d907ae 0x8e40108cd90d82) (w 0x2a661dc89bd94fa 0x38ac5098ba91541 0x1eec55e8a410d82 0x28ac0108a3f1536)))) (q (q (w 0x27e41eb8239033a 0x35c1f24b2987b2 0x2d065948439054a 0x2d864f183e313fd) (w 0x1a240fa828d1cf9 0x41243308efb08fe 0x842568aa121a6 0x67454d87c707de)) (w 0x2e8c4718b47119a 0x3864473886911ca 0x5b7ca130472 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69827109232705),(2,421969742839327414026728328683785285681156),(3,1026915284316102803),(14,257522057164194992526507319301),(15,1121466134123159617),(16,109959686586433),(17,1049447025274388617),(18,3542139695506580029456),(21,108312969625746),(32,8560158537849054044293),(33,77077544427637189358575769),(37,905319193217540233),(41,70125076996477583451422852),(42,534850549461091679044652630148),(47,136350314463260),(48,973114566983039885194119266308),(50,386576056485756749484993450808506935541764),(51,96716463916146682937712657),(53,71333560125763489614766213),(59,222654191878160),(65,2804112281281264459785),(68,1585320401456734217),(74,1062181872851422762905601449992),(79,65289041676625739242455173),(81,41376886877676773881656363538500100249),(86,92363339276313),(87,15975249690491451785235),(92,732891938021731965830582026265),(93,117661972979867),(96,14295515289),(103,1121512863971590209),(132,1116976274834137129),(142,53198971810228306418278551),(145,11275608201),(151,272378244514514779922241994774),(153,15369461933),(155,10404346509174138716187),(157,9224227824150619857043),(159,8154447272264659714180),(161,544759510679549847462653173900),(165,12544168821174892240925),(171,14832353435),(172,71333560125763489279254685),(176,6491148536387841599699946125541407),(179,6936818030617284673564),(180,3320801272524366372887),(186,126940679326662691903455254),(189,105014837387408),(190,1148554805519777849),(192,619035913036677177452637946002),(205,10330428905398416384017),(208,100067035119783),(215,19344510362924130330935312),(216,53171067103669531147677959001735397400),(217,66498742336049359281397801),(218,106114550341789),(219,123706736386205),(220,106114550341785),(223,21103969179240353918627781072663027734),(224,995412078834753689),(226,42540143930533009022108661474844328094),(233,5152348602384125234829417724297399),(239,124825206662251983023669283),(257,10330460438842346561561),(264,93695551328666912121233430),(265,1720444884563640414),(273,10330428905398147923973),(284,69827041959960),(294,136904768659655),(299,1783461189653897241),(305,837769594772398143),(312,1878051627853185084),(318,1148547113099509926),(324,208912914014237),(325,1153061705292816544),(332,71032730632416633300484259),(344,12482699315),(361,9187505485984119988377),(362,130307497607341),(363,136354744041577),(367,102815948365981),(379,124825649438156246720266278),(384,140200283398294),(398,1807988108998335512592),(400,97318390276254),(401,100609676517400),(404,267424368073007051431647485984),(409,968374537145335961),(429,116561924391109),(431,2474709017822183628131711444246578),(436,11437260579666835849238),(440,13872496543862459138089),(443,104465886920854),(446,302088805383531887631438151688),(447,8523265057399088947353),(461,13134563722822712401961),(466,1062944626661163080),(467,4685909879623967498269),(470,855787295844155546),(473,1022576860309072855975221190697),(477,180758892994095774673597022225),(490,7121298999197237100701),(493,1148520721598955670),(507,2576116110754927074458737240703004),(509,1783460091014864912),(516,19345137664825822487494672),(518,15369789542),(521,106115691405456),(522,1116995519978504220),(524,106115691372688),(529,36876702096757416507441193),(530,42208060040567997848007791489848926358),(537,1022576859644949523180732997673),(538,1720444883154165822),(539,1144019321196298385),(541,31572978455940616733660362287638347922),(542,9261319493223376789691),(544,1878068120527577117),(547,11208532119),(559,1121506819476488249),(580,1031445275377049801),(582,3088713),(587,37222724845050294994713305178081599548),(593,812187197690007472002594013192),(607,1126004373065261226),(613,74357535088955371766227094),(614,237502632738872),(615,1697910392007295008),(624,222658218901580),(627,5050773114240235778517356727935049),(631,1585320401457225760),(638,128452353245149422426816524),(639,567650473553094936991126564805704426078246),(642,8560284664479895593158),(644,1121523314097201315),(646,8154384221869138354346),(650,274854729019146898384798203934),(655,1711433285852733469),(666,14647120165776485146642),(672,1126035161941237907),(681,8560320693827207323812),(696,486442091439202333),(698,1148518522240229545),(700,8191327264457341788313),(703,4501550546720821575736),(722,85767611777083),(735,1040435979809603753),(736,15238541878790879404061),(737,314466089639638480372212621337),(738,9076793500193768792262),(747,732897075956465328004574511129),(751,124826276785104381853261853),(760,423332368337654960224072132945405408591897),(767,123160135106716),(770,15301713965),(778,1445722556300009501),(779,67076316897340),(785,702628068028014648),(795,1765446791144415257),(798,107598235323386772274356229),(803,4543789644567111788189125802524697),(818,3726688208735562776580),(821,990910679573217442),(822,14499618279578013556770),(826,224307687669805),(830,1062975421309026477),(831,12685107228),(832,136901949882551),(839,5071211537840624605330651165114546),(840,5050896940586398461055029786935448),(841,8707894651363880632489),(857,4501491990579347161117),(862,1071984270166769830),(864,1121520015763759273),(900,126941712560545388294848554),(906,1031441426414936227),(915,4021867644610805334060),(916,8671001163216125796516),(918,15906668716),(920,572010484829167676),(923,115457101795695841316945967),(927,209463139803204),(942,15790962431127678763058),(994,15054254582588970074157),(997,2231322579062277784232364159156265),(1003,1044961020786016358),(1011,37222075594998247703183140625418993689),(1016,4649079464413601824814),(1017,12101532526851584983057),(1020,636378258290560457245764239558),(1027,1153061708313116862),(1028,4464643549973543616568),(1038,89464606297072073175277604),(1039,213862125879372),(1040,216056316706820),(1041,27202085455049552476389380),(1042,218255339962372),(1043,217706389553168),(1044,220459195646028),(1045,224852409729028),(1046,93696104703966974746763283),(1047,36876702141790115588440120),(1048,2892119),(1049,3481897),(1050,3514709),(1051,213858098855952),(1052,3547417),(1053,21762362033678585266511876),(1055,3350793),(1057,1107991623756079254),(1058,386576056485749321542452451610909135208452),(1059,3350797),(1060,15384953880132746133523),(1061,215507366297616),(1062,15237379927543069720595),(1063,220455168622608),(1064,126034132481866612198375459),(1065,224853215133712),(1066,126035018123768025208995866),(1067,129661795582611912733138970),(1068,1148542163887808695),(1069,128452869835063674763231274),(1070,402942841365855493884212297054180364845060),(1071,3252503),(1073,3350807),(1076,3449113),(1078,1715902246501425174),(1079,125907034849453),(1080,3219739),(1081,8744815141316982169778),(1082,129757943210147),(1083,3350811),(1084,3416349),(1086,3547421),(1087,130568490019389275818967082),(1088,36573991003988744512839721),(1089,968374536071471236),(1090,10847144907794861588519),(1091,302086689172997702428163244057),(1092,15385134061506068627506),(1093,36875964177433980161040409),(1094,3219749),(1096,15369461917),(1098,3252519),(1099,12617883805),(1101,3350823),(1104,3449129),(1105,1337635617702215736),(1107,3547433),(1108,3219755),(1109,17614096474918247351157474233877225490),(1111,3350827),(1113,3416365),(1114,3481901),(1115,3547437),(1116,14056968488198980911154),(1117,940863748706375150279445512208),(1120,292170776262191398666457235464),(1122,3449143),(1124,1022574138971451493515327365145),(1125,3547447),(1126,3383611),(1127,3416379),(1129,3547451),(1130,3219773),(1131,1031415580978757704),(1134,1715922041267961924),(1135,3350847),(1136,12617996332616766644249),(1141,299617156655956192382715035680),(1142,3187039),(1144,12282339485),(1145,3252549),(1146,1031427131287347357),(1147,140204444549313),(1149,3252551),(1150,3285319),(1151,3318087),(1154,186923486994517),(1155,3481929),(1156,3514697),(1158,1107986125593821343),(1159,36875373737503484503334934),(1160,217710416576588),(1161,532372554574119449421138993312),(1162,15938536383717355175986),(1163,224307486343244),(1164,3481959),(1167,12550774812),(1168,114852638836340133930172465),(1170,1697907642758365244),(1171,3449173),(1173,486435494503612445),(1175,3383639),(1177,562182363670514594422649240317051124777015),(1179,216061149134924),(1181,544975689837912086),(1182,125907034923171),(1183,117110202613788),(1184,732891937394506636878170759173),(1185,7379161548077886939161),(1189,1783634366896242717),(1194,15200409884801337065504),(1195,3514721),(1196,9408708775686597656730),(1197,108203214778061896826019910),(1198,85837127663796649277497369),(1199,13171524772660922433586),(1200,75263934274234866585747608),(1201,3449189),(1202,3121509),(1204,3383655),(1206,2576121065840700180619236724891689),(1207,9408708775686597656746),(1211,1148521271623344298),(1212,1715937986401329253),(1213,9371698170855431282807),(1214,1148520721598988442),(1215,8191327264458147430550),(1216,2361403943108284235792),(1219,990910679573102739),(1222,532541),(1223,9076653868810956324996),(1224,140754200223897),(1225,9408965504507206623407),(1226,1279075624849481754),(1227,1062952328209211555),(1228,11437553315291949621286),(1231,4686017995155304054844),(1232,732891031327367254858969456648),(1236,797232803100295327),(1237,616563963479765780579032154280),(1239,209465086230632),(1240,117110606209189),(1245,314466089639638480372413956121),(1246,75263934260676783468191804),(1249,569517102317941753621516615705),(1253,3711995430812594113034694626369574),(1261,93694961032858202750246937),(1263,1121522215793787079),(1288,9187442436137884655768),(1295,1153058409308496073),(1311,1121466134257213497),(1319,1253460),(1325,1932097572764385309),(1326,125906699042948),(1328,124521757776292553240584217),(1330,554634012973587869939926499353),(1332,103916398542876),(1333,1026930674324283433),(1334,8560190063046580011160),(1336,1327132),(1337,3800484190580992712742),(1343,75264118804708954087825541),(1356,75263934260710868798865473),(1358,136904567357542),(1361,1121531562515243209),(1362,562167574122569583505648407567404819210280),(1366,126451958227045),(1367,126459139006569),(1368,8449599696438547857609),(1369,12986944727088997072925),(1370,103367511400512091415044121),(1371,12617964804669589348377),(1372,10872889476),(1373,94019318333572),(1374,38387121307832131422363680),(1375,11342749842),(1376,17114816716),(1377,209465086230584),(1378,3121529),(1379,1715937986401337400),(1380,36876702141796164177461304),(1381,208914457526331),(1382,129207449059484),(1383,3911115109376611991556),(1384,262473817026242664836754456580),(1385,864796144299327633),(1386,3416405),(1387,3547457),(1388,9408947483511157735574),(1389,3481957),(1390,16624242828372074685399044),(1391,1121513969187545153),(1392,1603338098971090985),(1393,13909137799641668452384),(1394,299617156655956193482495164448),(1395,136904701305001),(1396,136904567349449),(1397,3383607),(1398,1764730586463366491866564160389145),(1399,33249445000048514215288873),(1400,3088695),(1401,1153058410315030681),(1402,3416445),(1403,3121473),(1404,176479804293180),(1405,124826092412250233525387314),(1406,14056711752231344865312),(1407,128657961754837),(1408,9408839395470833500310),(1409,123708011561121),(1410,1585320401456857117),(1411,421969743163920248923547579211618030174224),(1412,7261870194180952373614738944606230),(1413,15237560108916392214578),(1414,4501469480276449402921),(1415,1153058409174073513),(1416,1711434934314868765),(1417,70126147164364328548991108),(1418,70126147101307334279970948),(1419,25692699225603722379993110),(1420,9076798002144061595846),(1421,128657961754781),(1422,14295515268),(1423,886400735498763035597200613417),(1424,9224480046622621474994),(1425,3449175),(1426,184098786894821818676825520045583173258997719460192281),(1427,756688304644497463),(1428,616563056637723527074454372417),(1429,9076798002144061595798),(1430,12282388612),(1431,14094316844858177667182),(1432,15369281682),(1433,12987079838376689066016),(1434,100065961246871),(1435,1466500),(1436,3088743),(1437,9076870067985375895718),(1438,3449209),(1439,136901949841558),(1440,5050884559977116586516667532058669),(1441,14295572645),(1442,90719507546152),(1443,3383679),(1444,12986944728738130567197),(1445,8377088290750267007067692016001094),(1446,9076770979996407218326),(1447,32644797613791066267918396),(1448,4501442454832206544928),(1449,1121531562716471449),(1450,136343804387353),(1451,140754200355045),(1452,257519336601526065335468851208),(1453,74356833937019841417511058),(1454,192971404951628),(1455,3911115109377417396240),(1456,851272691502874652),(1457,115457101795695840444506167),(1458,11208532114),(1459,140754200223957),(1460,1004422574141300882),(1461,2548009),(1462,1044961020786253997),(1463,163332599388734633933643927471225436843282218027098222725163221021),(1464,1153058409174204585),(1465,1153058409308528856),(1466,140754200232119),(1467,1031434826929193113),(1468,36572404390318332008726545),(1469,16322195845417702990692356),(1470,1711434935388774477),(1471,1153058407294771353),(1472,12617998500),(1473,4464526444837890195512),(1474,1121531562515169481),(1475,38387121307835430024355881),(1476,97318120980524),(1477,53171270007002193249720189475449397293),(1478,299617156656100321315491610653),(1479,38084668482993489803853840),(1480,1531277205324726301),(1481,68626081068725392844500248376023384119),(1483,208914457567291),(1484,12617810083),(1485,119310501748832),(1486,7416311777694325997664),(1487,77078245241767559389659290),(1488,12617851043),(1489,3416421),(1490,106114751733918),(1491,13909331477518141374500),(1493,869295345141883030),(1494,9076622340864248823952),(1495,299617156803692288304013049892),(1496,188574365302840),(1497,855784545857069206),(1498,31133566511757491043901476),(1499,9445881521099196866743),(1500,6494042136800291741832),(1501,1107986124989816982),(1502,8560320698775009566884),(1503,12986944727638283100185),(1504,16712130759),(1505,229254684647484),(1506,208913383784507),(1507,1711437684167639085),(1508,36573843258876829008003104),(1509,210564597858360),(1510,732891937394538162075562434568),(1511,75262642876026919600963624),(1512,9445859000902036734078),(1513,130871791353898718684700713),(1514,1153058409308397769),(1515,4464598511229094789156),(1516,8523427186985137225864),(1517,1148518522240098457),(1518,1062977070912282820),(1519,285875567684731885909076448538558962863386846736752665),(1520,9224218816401005355167),(1521,12550824068),(1522,13208332683068834390054),(1523,136904768684215),(1524,74355948493304303560368272),(1525,12550774953),(1526,9224218816401340883101),(1527,140200686117008),(1528,11342749853),(1529,103366039773341),(1530,103366039773330),(1531,12617851037),(1532,12618036868861838139465),(1533,14093884496543493054526),(1534,1148554809546907849),(1535,9445881521098324631742),(1536,8338730055519884828711),(1537,75263602228335191608819848),(1538,1044961022799282309),(1539,206723823378550),(1540,36574359767710892875448352),(1541,4464404832802530787360),(1542,1148524020133937302),(1543,1531274456545697797),(1544,1126004372998037658),(1545,6287839149721668752245907385352196),(1546,12685107244),(1547,968378385771675798),(1548,1121514516057890963),(1549,7708083203345226032112822756237353),(1550,8338730053320861573163),(1551,11437553315291949621270),(1552,1121518367301746774),(1553,14056711752231344799776),(1554,1693419985244192809),(1555,589386341235741208483668532628771647463432),(1556,94905362591999278646181930),(1557,12618104422856248696854),(1558,38387859416308402191056952),(1559,13134581738870691110980),(1560,3137913),(1561,208915732987964),(1562,5192913422498307452864467721175208),(1563,819744202421616668),(1564,13134626775416653520932),(1565,1040457420286353577),(1566,1711437683899203613),(1567,4501442454831736782880),(1568,7707538501566695049199892656660510),(1569,8523265057399155925136),(1570,206716709838904),(1571,8560320698775009304709),(1572,1040457422299799716),(1573,8449599696438547857613),(1574,97318457319582),(1575,302088805383599448223119802413),(1576,633902378359595173931600167056),(1577,63144820470467481776410422344021295149),(1578,940863748706375150279445553192),(1579,1148548761762881719),(1580,38083487868852574695440400),(1581,12953542820),(1582,9445602264932320223377),(1583,131403183644834),(1584,232759024658453856363122933785),(1585,12618104422856517148694),(1586,470474041341850409802881228946),(1587,267426182051991750787713015844),(1588,208914457845820),(1589,114861087431616193936982052),(1591,8523427183136846692498),(1592,633902074024941211750692552849),(1593,93695551328666912121307177),(1595,12550643756),(1596,574473397570472579473670979748),(1597,103367511400510442147356691),(1598,940942028239799860733904650276),(1599,2629913),(1600,3300858779902192476647188660413731486239555609),(1601,8560320698774203957381),(1602,3514649),(1603,3088665),(1604,1697887847991943190),(1605,4464580470987431288854),(1606,1697887847522156552),(1607,10469744725),(1608,1121522216397775031),(1609,71334187369106840803901597),(1610,15385052987366927007789),(1611,1040434329870999715),(1612,9076653868811560493219),(1613,13872496543862593495096),(1614,1855549573842935864),(1615,8707903660214080315556),(1616,1144050660230021239),(1617,10330505474839224254489),(1618,9445854497301805596873),(1619,102767144293932921879437373),(1620,84628386370167903757770777),(1621,231455318786104),(1622,74357424268861746055495830),(1623,968378385771675801),(1624,107598235323386772274618404),(1625,1531279404482338889),(1626,15385052987366054371333),(1627,12544240887016878317597),(1628,851272692442398748),(1629,1121531562716373145),(1630,1121531560635736217),(1631,7969961829224420925593),(1632,13134568225872584286281),(1633,2924841),(1634,1711434934717685820),(1635,1693419987324567607),(1636,96716463925156082222342169),(1637,139650191532151),(1638,96716463925155532466528281),(1639,118209782268051),(1640,3800484190580992712740),(1641,633902377437122862257838407832),(1642,36572699560744258478874656),(1643,125906699305129),(1645,1585320401456996369),(1646,4464580490782332067896),(1647,36574359961389869262741540),(1648,8523364146487770816665),(1649,1400686012485402680),(1650,9408960997608910413984),(1651,2988714853098133372944),(1652,15347983837391013478432),(1653,106114751766686),(1654,1040449173949014168),(1655,9187509997279993208996),(1656,93694961032856553415655449),(1657,9076761955202013356184),(1658,32040260867454665727688722),(1659,46734747590685),(1660,4501491993328126410812),(1661,8560320698775344881828),(1662,16624427273292065200537604),(1663,186925231865941),(1664,97019507036796783646097433),(1665,186923486978130),(1666,3800475185030400983044),(1667,13208364209366676987945),(1668,9187383881097264046233),(1670,1040434329870999705),(1671,32644834507279763577151561),(1672,99135754568056224639754248),(1673,1112510068736827588),(1674,160950341060645181805954252808),(1675,9372067508911399837888),(1676,1711434935120134173),(1677,208913719320605),(1678,13423091849),(1679,139652339515511),(1680,139653413257335),(1681,31133566520765789206003734),(1682,9408965504506401276067),(1683,10330428913094729293832),(1684,117109531443228),(1685,10330568525234946908168),(1686,9076761971695627346072),(1687,206716307046487),(1688,1720444884563509310),(1689,102264849571901),(1690,12618104424505784590406),(1691,8560194570494699421841),(1692,11341758492),(1693,7261394823392441142178132672167959),(1694,146090526637718666236546646020),(1695,9224389968582155886770),(1696,562187348295793579883531635302801743470633),(1697,4501550554417402970168),(1698,572023679304040504),(1699,12618104419007823659030),(1700,462830544142499434652760251219793055784976),(1701,1531291499445788740),(1702,1121515067961434281),(1703,9187509982984530083992),(1704,140200551833744),(1705,77380661294717442215755945),(1706,1035937876733272169),(1707,9076653868811560542377),(1708,186923151450197),(1709,1523835),(1710,77077322904563323418026144),(1711,117659958976631),(1712,846786653392981542073696444455),(1713,38083524784860919274651664),(1714,1253404),(1715,208915732856892),(1716,14294720573),(1717,1058448727910678691),(1718,117662039064604),(1719,4686017983609156632632),(1720,77380661362296176107815099),(1721,13872496543862459277368),(1722,207266130002012),(1723,8191327264457341984921),(1724,549489737779003452),(1725,77078245480485829981429950),(1726,9445881518899032973502),(1727,1873528233459392534),(1728,487326889899282490291595814244302061297734),(1729,9408807852129016725648),(1730,77682892722613246647263385),(1731,9224227824150619988131),(1732,1040457420286271638),(1733,13872496543860580089897),(1734,9076766462650871070867),(1735,36876702141796163707904056),(1736,572023680378044472),(1737,8449410519962276364451),(1738,125352446599209),(1739,732891939128536614101445804040),(1740,99135643833548586854195208),(1741,7121204412059384684677),(1742,32040076422541273759055902),(1743,792310943992116007042155880473),(1744,8781695141208057897161),(1745,77380661308244735987212448),(1746,3501383072076983180701843904725522697030959122),(1748,1711554781552222268),(1749,75566387153117803982545065),(1750,4685909879624370159645),(1751,1153058409308422345),(1752,1769972933914738773),(1753,10872922244),(1754,12138209819673881657352),(1755,32039854998554295396581406),(1756,12617883811),(1757,93695551328668561455898665),(1758,1153058409375523017),(1759,1327261),(1760,186923151433747),(1761,742796666782169733297973993489),(1762,15237393441090730926099),(1763,732891937394475107832152924165),(1764,619044375591205964700001263766),(1765,38387305919409498479771664),(1766,292183168932578194416992460808),(1768,9224480037823776596131),(1769,1531278305306255428),(1770,1153058409174196425),(1771,108203214751036998446268454),(1772,13208332683067693391913),(1773,3763460089245669244944),(1774,38387305919409498815537198),(1775,131407344877745),(1776,38387453524891685003911241),(1777,12986944728737324965905),(1778,76775866397583089350754502),(1779,12617965732),(1780,116559172567192),(1781,1121526065091354788),(1782,7140250009032021575734879205171229),(1783,1531277205324840989),(1784,1148554807130562720),(1785,1035923583082487973),(1786,292180146544188138353286365192),(1787,886468435086361993005005873190),(1788,1008892082800304153),(1789,117658348617879),(1790,9076761955202617360536),(1791,131407546204334),(1792,8539503570089724613044630385401881),(1793,107598382910851810972770345),(1795,8782892480192695123028996668989448),(1796,250093207523047756379608817689),(1797,4353868500592927227964),(1798,3911115112128210075664),(1800,1783495275789672464),(1801,2576158202832694645477824721780761),(1802,140754200363191),(1803,9445602263833748283552),(1804,96718751334931471333040153),(1805,105564995911839),(1807,1062976521022054601),(1808,8707854109071897624645),(1809,1535758260936818696),(1810,186923487027285),(1811,1121531562716487881),(1812,25692699239114520993644552),(1813,136904701649097),(1814,1153058409375604951),(1815,136904701567177),(1816,123159597285404),(1817,609136625549358428175966994597),(1819,616564265785070709825361739938),(1820,115457101795695841518247991),(1821,29016581061176261829951504),(1822,14093884496544901898271),(1823,7140101456227307167943163841265681),(1824,1121506819476275264),(1825,2474696634190365848155684715511833),(1826,59489240908062784699889769356160589865),(1827,14462679751585358856222),(1828,96716463916148333211934761),(1829,96716463916148333211803673),(1830,89467041551042968243478564),(1831,76775312972733532064891048),(1832,257520847316024669460018413585),(1833,186922681647181),(1834,14500672124089170305106),(1835,13134550210374361522217),(1836,1531283802864394317),(1837,14647165196274395291652),(1838,186922681638989),(1839,12986944727639021322271),(1840,108203214755541697383677987),(1841,732891938021731961982089986073),(1843,10872922258),(1844,89464347826477860678582277),(1845,96717644530287048760156189),(1846,1261043632543309841),(1847,13134568226422339739683),(1848,1765480877145907216),(1849,1107989974220161047),(1850,6937193208378928433816684970303570),(1851,12618117933655130808342),(1852,1062975421308764229),(1853,96717644530288698296041497),(1855,186922681532435),(1856,1148553157863202982),(1857,140200686051494),(1859,93696104717478324525588505),(1860,36573843402989816248475670),(1861,89464347826477860678557704),(1862,96716463925156082222358553),(1863,12986944727637813633041),(1864,1837655573198970939),(1865,732891939054749633958316810245),(1866,1062975419295498403),(1867,125909316288644),(1869,4501460470879513813052),(1870,3689546993468761587716),(1871,732891937394538163725098360867),(1872,8052849504587070771455789512204306),(1874,1148542164492017842),(1876,14093884496544365551703),(1877,968374536876777616),(1879,125905154703388),(1880,1031427681042137116),(1881,12953559068),(1882,123156174733340),(1883,11806208975237974171680),(1884,1711453628495732801),(1885,106115556016156),(1886,84628386293606159665537032),(1887,15369511069),(1888,36876074875930963876356137),(1890,12684861484),(1891,12683935772),(1892,36574359898330127422390294),(1893,11806208974137992618001),(1894,114851273619632348413141022),(1895,1531274456948449348),(1896,10330428909796194394120),(1897,9261296970277639069883),(1898,12482781245),(1899,732891939128536614101915607048),(1900,9261373532570816012486),(1901,96718751334932021089001513),(1902,9408663734191557648528),(1903,8782540868951955669640180626825224),(1904,869298644414054428),(1905,13221773458),(1906,7261949424761318277198634274832406),(1907,32644391623271515160969248),(1908,77078097811945552831226054),(1909,216057726263300),(1911,93696104717478324525719593),(1912,11437553315291882373142),(1913,7969961830873688367257),(1914,3911101602428839280644),(1915,1531274456545730565),(1916,93696436957031684236566569),(1917,10330428905398617710597),(1918,10404346509172259651611),(1919,2941239),(1920,7261870194180952373618037546737705),(1921,819743653069250706),(1922,71284841281583696477548920409071812633),(1923,179777265418316),(1924,38387305919409498479984711),(1925,128654404575399),(1926,3173164278886158188548),(1927,7261360160768445546277880891457540),(1928,1121518367436087494),(1929,1121531561642631337),(1930,96717644530288698296041503),(1931,7768477345497524165348272820903977),(1932,102266796204086),(1934,1040457421293019305),(1935,4501550554418208538684),(1938,23386178475116391508501625372891050633044603117576),(1939,75264118741659108993417363),(1940,1121523313090568345),(1941,84628386433218299480481817),(1942,1544765460661346326),(1943,292182262238213483445178540054),(1944,1153058410315129045),(1945,14295515282),(1946,1745058),(1947,1327257),(1948,103064136134869929519628313),(1949,2810197),(1950,4353854990343801053254),(1951,8560320698774942449828),(1953,14647093138680357363716),(1954,140754200354985),(1955,13134550210374361784388),(1956,74356907868128918665347224),(1958,124825944802264998271008838),(1959,36876222449880256695836708),(1961,14093884494345342271579),(1962,124825649627337670324174870),(1964,91820295078020),(1965,990910679707459780),(1966,12618104422856248696902),(1967,688152),(1968,136904634474695),(1969,9445602264933595455646),(1971,11806208975238511067181),(1972,106115154419876),(1973,4686017983607210352669),(1974,38387379562251362446532640),(1976,240189082819596848264777154576),(1977,1044961022799282245),(1978,4501550554418477072476),(1979,544994935519862876),(1980,11611218077),(1981,11806208975238511042601),(1982,71284841293963399286833977059124183065),(1983,136903627710633),(1984,63309473306874201240126078047389745177),(1986,1585320401456832537),(1989,160950945671164970507236982792),(1990,2576158202832952899894856655503385),(1991,141304291655745),(1992,549492486692315196),(1993,1121531562716471497),(1994,1121531561441304745),(1995,314468809833462620075262853136),(1996,38387305887873854989656080),(1997,136904768676053),(1998,1153058410315161769),(1999,1153058409173934249),(2000,9445602261084298027165),(2002,96717644530287598515855377),(2004,2941209),(2005,33551602663468981058895918),(2006,208913316675613),(2007,1121531562515169449),(2008,11611177117),(2009,140204444418241),(2010,1121531562649264281),(2011,32039854998550446904426512),(2012,973114566983012863045458378756),(2014,1724948483049750573),(2017,136903694557286),(2018,269901457261914398696541405188),(2019,9187446939738518765720),(2023,16624611794784794387357705),(2024,1585320401457291296),(2025,12986944728738130567193),(2027,257522661221276436268543426585),(2028,136904298913985),(2029,4990007617582793537179848369430674),(2030,6288240259219358690059783952867350),(2031,75264709037485961313067160),(2032,9187446939737444917400),(2034,14757962764753532796958),(2035,38085074455495893823619102),(2036,136904835653801),(2037,140204444491991),(2038,96717644530287598515912729),(2039,105565330546713),(2040,208914390417453),(2041,9076870068535265927331),(2042,1076490616761196721),(2046,1693419987257458729),(2047,162181052350480),(2048,119696643086575925438324768),(2049,299617156655915653387992219684),(2050,792726454156722215),(2051,12987079838376621506589),(2052,36573991008492344140259364),(2053,107606942218118060183298121),(2054,208914390753340),(2055,229255422902357),(2056,15369470115),(2057,9372067508911466873015),(2058,567044848352589449061510848568),(2061,125905424130194),(2063,4501442454830058831901),(2064,1044928033423917201),(2065,186922815889437),(2066,1711433285852897340),(2067,972865490711134341),(2070,117658147291287),(2071,10330613570577740668953),(2072,1112489721328312415),(2073,8560194579840548241553),(2075,100059920670745),(2076,3800421132487614603289),(2077,7932969247040450445456),(2078,16712130686),(2079,1715889051892105224),(2080,102260286308381),(2081,38386973832960382815485977),(2082,549485889286799389),(2083,11006386237),(2085,141303955857534),(2086,1022576860345939322526419591223),(2087,115457101795695840645857311),(2088,970660447901533819813868453904),(2089,141303956119616),(2090,1107989974220087459),(2091,141303955308608),(2092,1747441190741540880),(2093,7010587004609114628248),(2094,1711437684167680045),(2095,70124781871093701105991844),(2096,616563963479774794375490879656),(2097,1744924),(2098,3984933613069609967641),(2099,1107991623756079270),(2100,10872873092),(2101,12550742060),(2103,479174070493817092679548991395125501566980),(2104,13134568225872584187940),(2106,206716306907192),(2107,534854781217969167059611959432),(2108,534854781218009700555769921681),(2109,208923114831932),(2110,208914457714748),(2112,19647332217230833632878614),(2113,1607852144429072444),(2114,12550742173),(2115,9187591063723694432420),(2118,15089819498399544918034),(2119,74659729681894429093560452),(2120,972865490711109768),(2122,12953395357),(2123,126455314186407),(2124,14610258191279034998814),(2125,141303955062848),(2127,549486988999753757),(2129,1693419987324641321),(2132,9371972910221762240575),(2133,25993897577256564964868112),(2134,100064081485887),(2135,8080529691580627828893),(2136,9445881518899435651262),(2137,6715371514091954159641),(2138,7379517314305567694857),(2139,201763470950416),(2140,84628386293598462681464849),(2141,7748194942241507995822901554790476),(2142,186923486978116),(2143,1697926885285527597),(2144,186931137445973),(2145,99135754568056224639950865),(2146,9482747950257939415094),(2147,208915196117052),(2148,9482639858369324580908),(2149,136903761911961),(2150,125357748199465),(2152,69218973125754597615673480),(2155,11437427216151650689062),(2156,1711434934986170428),(2157,9150611997834485768276),(2158,125906699305133),(2161,117112149655684),(2162,421969742230852648525610293257810217140228),(2163,1711427237196562461),(2164,767558489734897463723360018454),(2165,9187478466035421749398),(2166,103367511472574634396368969),(2167,886400735498763035597200678959),(2168,93696215524046854884311065),(2169,96718529974003136775774256),(2170,1121523315103834265),(2173,756693258285949060),(2174,7140274776597630169522229465055262),(2175,9076816020391130185906),(2178,69823915592343439161884818),(2179,990910679573217413),(2180,15053110669932885622814),(2181,117659958960231),(2182,14362787959),(2183,126458199982199),(2184,14362271847),(2185,15436791927),(2187,140204578652364),(2188,12214788199),(2191,100609542119447),(2192,84627131914996503032307720),(2193,109959283810345),(2195,228706539601976),(2198,9224480048271284650147),(2199,1053968221517553861),(2200,9224480046622352752787),(2202,125357748330601),(2204,136354878636151),(2211,1153061699789250623),(2213,631423777496863933121885970598),(2214,963870387090677800),(2215,141304358969440),(2216,8560320698774472695972),(2217,1144037465016688736),(2219,17047404663),(2221,69823915664426324584898696),(2224,314472739100671317048459460633),(2227,10872889490),(2228,1720480069539602519),(2232,176479737282616),(2233,11806353092076257083421),(2238,1720444884563640382),(2242,567611260901229255546937271588107264933904),(2244,96718529974003135836135456),(2245,96717644530288698027515933),(2246,732891031327407791653662302216),(2247,549492487161913373),(2248,572010484829003805),(2249,1693419988264460329),(2252,92369244717084),(2256,96718529973994889230417949),(2261,12617851033),(2262,92369245077544),(2264,229256429535317),(2265,9076798002144061472851),(2266,103366375334043),(2268,12550774941),(2269,842265492248133660),(2270,1008909681966186524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dfc52089db1511 0x23bc7158b6f0d82 0x245c40f8911115e 0x40343ed8fad0e3e) (w 0x238c4728aeb15ea 0x2d047638a9b1c32 0x2ca452883ef0f8e 0x842a283b9147e)) (q (w 0x85484348af8472 0x421c55149db9e26 0x2a6401088af06aa 0x10e48099036915f) (w 0x7c8b091529533 0x1e0c3f34aa38fc6 0xf8c4f7401f803e 0x222c1fa8a211b5a))) (q (q (w 0x29e453b8a09146e 0x1f9e1dc87bb003e 0x288645787e31f1d 0x2ca6010859115bd) (w 0x2ca45ba8a990fcd 0x22bc11c87e31442 0xcdc2f88c1e8fcf 0x28941eb8b2994a2)) (q (w 0x28ec07383f5170e 0x2d0611c8a83151e 0x222c50c83a713c9 0x384c5424b6f8f76) (w 0x2dba5cac7e32152 0xfda5b7c3d907ae 0x3e346d68a390c16 0x2dbc52882631376)))) (q (q (q (w 0x191c5a081ab172a 0x345a1fbc3b90472 0x1f8c01088af0872 0x2d0469083f69683) (w 0x167454c854516ea 0x2f543f18239115e 0xfde51087e70042 0x27ba3f3c0ad0471)) (q (w 0x26ec52883d92322 0x8e45518a7514ee 0x37524ddc8af0772 0x10e44dd8a219032) (w 0x841fb88af0fc6 0x22bc5494a758fce 0x16743748be69547 0x29042e18a889683))) (q (q (w 0xee411c8aa31682 0x8453a87e707ee 0x22bc3f184391442 0x26ea1fbc02107ee) (w 0x4141fb845f1efe 0x2af23f3c0210472 0x2fac1ec8a251bf2 0x2a3c51d80e71652)) (q (w 0x41422f88af1506 0x1f8c68f80210472 0x26ec24b8b949377 0x41422f88af0772) (w 0x1f8c68f85450472 0x1bbc3f3859d17ce 0x16744ed802107ee 0x125e01083f70fce))))) (q (q (q (q (w 0x167424b878f1e25 0xfde01083f70fce 0xc1c24bcdfb167d 0x1e441a08dfd00fa) (w 0x38ac6fe8df3060f 0x1f9e3c88de70682 0x46e45758a6113f1 0xfd40738a2b06d2)) (q (w 0x290454d8b0d045a 0x22be3dd8a891542 0x2a6c19b85f119e1 0x29441318a891482) (w 0x347c31c8239115e 0x1422f8ca130fc6 0x135c269809d01b2 0x22be37480518916))) (q (q (w 0x1514255898d0be2 0x1f9c81b8adf0b3a 0x8e4082802107ee 0x1db433b866a8be3) (w 0x8471585f08fcf 0x28e48c8893e8be3 0x3c246ec49bb9476 0x238c39a871f12d2)) (q (w 0x3e3473d917d1eda 0x2a0c5438f170356 0xfd401084ad0472 0x40345ef8c3293b7) (w 0x231457a88e31382 0x2a4410888c315d6 0xfd44ed80e70b86 0x1f8c68f82391376)))) (q (q (q (w 0x170c5ca8a8e8b87 0x1f8c68f82390c8e 0x39c0df8e308b87 0xf2c6b6893f07ea) (w 0x1f8c68f82390f76 0x6fc45785c2837f 0x8e454c81050956 0x2b7c2ce85f12026)) (q (w 0x6fe21c87e30042 0x17c40df881917a9 0x843f1843915be 0x13bc82c8642837f) (w 0x294484b8c648b87 0xf9c1f78b3f06f2 0x28aa2f8c34107ee 0x206600686478412))) (q (q (w 0x17c45098a9b170e 0x324406280d9147e 0x35c3c783f71bce 0x17c601081bf137a) (w 0x2c924aacd4112a9 0x2a84520906307ea 0x1e3c2f88a130a6e 0x6fc4de8a3f0b22)) (q (w 0x25822f8c2390042 0x17c437184a517ce 0x164411c8105137a 0x17c64c68021037e) (w 0x1ce46398fcf0229 0x21a45c987ed14f6 0x181c3098aeb168e 0x11347c688e311ce)))))) (q (q (q (q (q (w 0x28dc0d583f50f06 0x1eec00f8a0914ee 0x17c454c84392026 0x8e401081bf0b22) (w 0x3484067401f8fc6 0x16442f884392026 0x33e3f18021037e 0xeba4b0c4a51e91)) (q (w 0x109407f81a1030a 0x1db43b4853f0d7e 0x33c37184a512c2 0x7c1df8a510686) (w 0x1e3c1fb8239020a 0x6fc2c885f12026 0x7e21c87e30042 0x238c51d8d411521))) (q (q (w 0x37e4856844d1b5a 0xfd44aa40cf8472 0x37e406789e713ee 0x35c00f40cf8472) (w 0x28041d389e2884b 0x1e3c21280cf141a 0x3f1c25285371532 0x16442f89013003e)) (q (w 0x8e408284390fc6 0x15ea067c021037e 0x3764303897317a6 0x279c4fb90ad12da) (w 0x16443c780d713ea 0x3f1c252849b0a6e 0x46ec0108239020a 0xefc1e483cb14a2)))) (q (q (q (w 0x2a6400f8a21019e 0x8e43f184392026 0x17c401081bf0b22 0x33e24284e8803f) (w 0x2c79341bf8ac2 0xe9e2ce88ae8473 0x2d6a212c6731e69 0x12163c883410186)) (q (w 0x314789876517e9 0x842ce801f07ee 0x8400f8f7f15be 0x3d344cd401f954e) (w 0xfde1a08cae8043 0x17c652683d913e1 0x42ea001c003003d 0x3b3a457c9371c8e))) (q (q (w 0x1b4c3d049558bba 0x25b60018a7c92c3 0xee41a18cd72331 0x3f1434249739a66) (w 0x25564aa86650d12 0x30a24ddc23b03dd 0x2d7a142c33d050a 0x3b3422949bd8bd6)) (q (w 0x276c0d38b5e93b7 0x27d63df8cc493b7 0x9c43de84f51051 0x2bd44fa87dd0fc2) (w 0x28863de8b5e93ef 0x20e408a808b0639 0x1df460587a5134e 0x39b463f8eca947f))))) (q (q (q (q (w 0x29d663b89f894c3 0x29de31084dd0a31 0x2d7a53dc7d11551 0x215a30bc6171ca6) (w 0x2ffa42bc7bf0bba 0x453c5544a87901a 0x17ac38f87e0951f 0x2a464fa900d16be)) (q (w 0x2a665e189511fa1 0x403c27a8efb00c9 0x2674492883910fa 0x28fc3d2831b134e) (w 0x17b43be83f31816 0x22c4274a3f8726 0x236c4fb8867022a 0x2c5a551c5ed081e))) (q (q (w 0x2392487c90f0ea6 0x2a8c46d845313ee 0x17b40018a3f081e 0x236e1c9890f02de) (w 0x302447287490881 0xe4c46d82e908a6 0x4427d80648883 0x21f408a81510116)) (q (w 0x1f8467f892d1072 0x19227dc5ed1622 0x1544045801109ee 0x21f4493811502a2) (w 0x13ec4dc89b31072 0x33fc58840118bda 0x114c4728ad515ea 0x462f6801100cb)))) (q (q (q (w 0x289451190c917fd 0x1ee46088a2f09ef 0x2bd40a68b110252 0x29d227dc5ed10f2) (w 0x356427d48798022 0x17b40018ad51786 0x21e4174845289f7 0xe5c22084fb11ca)) (q (w 0x27fa27dc3e714ea 0x21e65178a2d02fa 0x249c6ac8bcf154d 0x3044094814d10f6) (w 0x21ee2f68b110f72 0x2f3c60887d11555 0x249c0a68d590252 0x21ec4dc89b310fa))) (q (q (w 0x13ec1c2838f10f2 0x41453a85ed0882 0x11061cb83e70006 0x3b3227dc3191379) (w 0x13ec49287e109ea 0x267457a89f51fe2 0x13ee3be83f30f4a 0x18144fc88f51481)) (q (w 0x2a7a43dca1310f3 0x1dec76448db91ea 0x77c84686da91eb 0x153411b87210566) (w 0x1d343bc90c71092 0x26943d2874f0e96 0x21944338c8515aa 0x22644ba810f1916))))))) (q (q (q (q (q (q (w 0xebc27089170502 0x3fc44fa83430cfe 0x1c8446d42378bd6 0x1f6c50b8a4513fa) (w 0x8da36dc7b90fa2 0xf9c62c816b02de 0x43a11bc6db072e 0x31644d3816f1072)) (q (w 0x8dc3ee87490f4a 0x80c62c4237872e 0x13ec11b89b91072 0xe5c0018319062a) (w 0x80c20742378882 0x27d41cb867511be 0x1d2457a88690fb6 0x302c60488e511ce))) (q (q (w 0x1104001823708a6 0x5425d8e5a846f 0x27d408a854d1222 0x1f6c39287211fe2) (w 0x1d3456a8af510d2 0x2f2447288e70e92 0x8dc17484531812 0x203440142378882)) (q (w 0x12ee75a805f207a 0x285c5558d4f153d 0x7dc2568c5f0976 0x4c67e883b03aa) (w 0x43c08a8083058e 0x4e14082a5020a 0x2ffa041cbf71419 0x3c2c00944fba29e)))) (q (q (q (w 0x245c33a80138df2 0xd0c1f3867f075e 0x17ac2ee85e3054a 0x22dc41dca7b10a6) (w 0x17ac62089b91072 0xc6411b80030bba 0xfcc220831505d2 0xa9400989169093)) (q (w 0x4e42988b71072 0x75425dcc5f0975 0xebc42582a51042 0x19fc1d881291b8a) (w 0x26b41a183e714f6 0x249c4dc80131dee 0x29ec33f83af1366 0x4e554834307ce))) (q (q (w 0x4a46dd14f1005 0x4a430f88570cea 0x19fc42983b1129a 0x26dc1a183e714f6) (w 0x214c4fa87c48027 0x1c943f047c58026 0x288e4fa8c4112eb 0x214c4a68e250c41)) (q (w 0x26cc49380131fa2 0x249c6ac89b712ae 0xfcc4248a231366 0xba418c82370006) (w 0x379a009c441062a 0x7541638c3703e2 0x245c4238acf00c6 0x6400d82c69093))))) (q (q (q (q (w 0x1d4c426854d1092 0xb1e7f887db0eaa 0x1a0654a86811475 0x22cc56a887b058d) (w 0x4a4087886510ce 0xec405983af0502 0x31640b7886d0686 0xf9c2ee85eb14f6)) (q (w 0xb1e33f82e9072e 0x317c02f879111b5 0x38842a74849986e 0x1f743f087530e2e) (w 0x42c4338ad515ea 0x13a429080a5005a 0x1fc09e815502a6 0x2414d829f01b6))) (q (q (w 0x5bc0ab80b31092 0xec41d78c5902be 0x41453d8aa90d02 0xd0c1cb83e70a8a) (w 0x2e3c7e840a58cfe 0x2a62085c9b712ae 0x2940858a2302e6 0xa941cb8003058e)) (q (w 0xba418c830d046e 0x4e0098441062a 0x2802052d1b51489 0x21240f483db1742) (w 0xebc81680a50166 0x19fc1a18a7b0762 0x29ec25d83ae8217 0x27ea0a9c3430cfe)))) (q (q (q (w 0x5dc4f989f119ca 0x20ec040807f0272 0xa6c1d888690baa 0xebc1528aa902a6) (w 0xd0c1f3867f14f6 0x153c00d82be82ab 0x1c943a98acf00ae 0x55477387dd0f8a)) (q (w 0xa046e2815303aa 0x2aa41d883af0252 0xa941a183e714f6 0x2b5445988e711c6) (w 0x239457a8ff113ea 0x19fc220801308a6 0xfcc1f88003046e 0x3f444fb8fe48037))) (q (q (w 0xc1f9801b0bc6 0x2bd44fa88e912ae 0x6e009845311ca 0x1a0408584fb154d) (w 0xd0c1d883af014a 0x5cc7f240578cfe 0x5562f18fd113ee 0x41400d86db00ae)) (q (w 0x110415283e70006 0x27d44748957046e 0x4c22988e515ea 0x24dc2f589f68037) (w 0x238430e89451292 0xc082810b07e6 0x158c57a89f507ce 0x8dc152801b1786)))))) (q (q (q (q (q (w 0x2bd47f888e3125e 0x1104009845311ca 0x42e5308b5e8037 0x27d42f583f307e2) (w 0x239457a801b1fe2 0x55e220801308a6 0x55c77387250215 0x3fc44fa83f107e6)) (q (w 0x114c4728af50036 0x39fa085c4410026 0x7cc65188250902 0x18c16282bf0e42) (w 0x55e47988471df6 0x57e52184fb1471 0x453c6f381f11901 0x1a04052815f154e))) (q (q (w 0x19fc1d883af0216 0xd0c1f3800314f6 0x114c47388a1046e 0xc0aa801b0026) (w 0x2bd44fa88e912ae 0x42e009845311ca 0x34544a48035109d 0xfcc47080e70c3a)) (q (w 0x238c497800307e2 0x55c488415588a6 0x1cc2074157922e 0x245c0ab88df00ea) (w 0xe5c1f383af0502 0x1c9477340738686 0x29ec03940758bd6 0xc0aa89f907b2)))) (q (q (q (w 0x239c4348ad51166 0x239457a8ff113ea 0x1104009807508a6 0x3a2a039c10b0036) (w 0x23cc240803b096e 0x1c8433a882b1222 0xca43228dc104e2 0x6c77d80730bc6)) (q (w 0x239c450886915aa 0x3fc44fa88e912ae 0x1d422988e515ea 0x27ea009c4410026) (w 0x17c44fe89f3150e 0x35ea00dc39707b2 0x1ce54a8a8b0f2a 0x238403acb5d0c39))) (q (q (w 0x24aa085c00307e6 0xae44258871026e 0x21f40a6815102d6 0x55617485ed1372) (w 0x554511816f121d 0xc6400985ed072e 0x17b4032844105d2 0x415473340138026)) (q (w 0x27f40aac0c300cb 0x1d7c3e88a17148a 0x27f40be89fa82af 0x8de1cb83d91972) (w 0x7a400680271bcd 0xec41d7905b0166 0x55e1a18157046e 0x3c2a039c8db00e5))))) (q (q (q (q (w 0x453c55342378e26 0x2dc0a085cf100a 0x1cc11b83b702fe 0x2aa43cb830106f2) (w 0x51415283e70686 0x37403a8c2a8283 0x5340b58aa7167e 0x1efc392892f10fa)) (q (w 0x248c49687490f7a 0x14ac6ac90451256 0x29ec2f683e70282 0xe3c1c9903702ae) (w 0xf9c2208013070a 0x2d7203ac1050006 0x249c42d86211cba 0x26d43a987570a5a))) (q (q (w 0x17b43f0892b1366 0x4dc43b86748283 0x249c4ca8d031c4a 0x4de4dc89b310fa) (w 0x1c7409b89f51fcd 0x4de00181410e4a 0x54425a805d007d 0x19d443e8d47107e)) (q (w 0x1824495892d0e92 0x4dc2958d591f22 0x43404689311532 0x2f0c4a8864510ce) (w 0x316417a82ed0bda 0xdec06e810d011a 0x25440b990310c8a 0x1d45e18a9910ce)))) (q (q (q (w 0xe4c81b81570bda 0x11040098385071e 0xe5c1f38003020a 0x5c16040138686) (w 0x371445b8825058a 0x1f8201fc9ad1372 0xfc4fa8ff11b62 0x27d442b89b680bb)) (q (w 0x75402e80758cea 0xebc0a981290502 0x19fc53d8aa90762 0x252430f82a50686) (w 0x27f209bc853109e 0x5063e88a17210a 0x65412b81370c6d 0xc0ce81ab034e))) (q (q (w 0xfc77590e8826f 0xb0412b8637002e 0x26e457588b7058a 0x26f43f0403f935a) (w 0x65401f89f51fe2 0x3524470403f834e 0x26cc4978839124e 0x110c0d389ad1372)) (q (w 0x27d45af415387e2 0xfc392871d02a6 0xec41d781290502 0x69c0ca83430cfe) (w 0x39c001819d0282 0x110c1f881370f12 0xfe1f38013088a 0x187426e84df02a5)))))))) (q (q (q (q (q (q (q (w 0x24bc470884f1292 0x69c0ca8003135a 0x18a09bc3f10356 0x5e16282c1002e) (w 0x4140a0803f00ad 0x6ac0ce83e70006 0x31a201fc2a50026 0x22c445a81df136a)) (q (w 0xce40f982250582 0x4a4140807500ba 0xd0c00d83b1075e 0x212c4a4861f14f6) (w 0x15e427882710a6 0xdbc00b82250521 0x1f6c3f087550bd6 0x232c45b86751fe2))) (q (q (w 0x210430e88e11272 0x20dc4298949115a 0x1e24073884f00ee 0x7b43b9405d93ea) (w 0x200c1d7854318be 0x18e3e890af0276 0xfc402b813700b9 0x6741cb83e70006)) (q (w 0x11140d581a7032a 0xfe01f80130886 0x1e5c82d823700e5 0xebc34080a502be) (w 0xd0c1f3801b0762 0x2d946f3401b854a 0x27f41bc83d90186 0xd0c3af87d1148a)))) (q (q (q (w 0x6e1f3801b00af 0x2cfc862806313cd 0x40b40528aa7207a 0xd0c2a283b1075e) (w 0x158c1f38057054a 0xeda02ec1050036 0xde48168803046e 0x27ec3cb8b3f101a)) (q (w 0xf644fe8df913ce 0x15c00d856300ba 0xc08282a5007e 0x6ac0ce834307ce) (w 0x2a1c75a401b8026 0x4ec733403f9b0e 0x105401f89f100af 0xfe53484f71b0e))) (q (q (w 0x27f402bcd8700ad 0x29a401f805d945e 0x5740598e66807f 0x13a416f85fb00da) (w 0x1f5454b8a2f13fa 0x1b653487d10fa6 0x28b4864903d00c5 0x29a41a189e5144a)) (q (w 0x151401f8563123e 0x6ac00d806d07ce 0xc009818d033a 0x6c0368a6900ba) (w 0x4c0c6819d0356 0x25d200dc00307ce 0x3fc45af803f8bd6 0x267457a805d93ea))))) (q (q (q (q (w 0x6541f8877d0f4a 0x6c0098443034e 0x1b14589913480c7 0x11b401d84c480e7) (w 0x143c28d8a6f1426 0x211c00b871710f2 0x3fc449b8917123a 0x22dc57a890913ea)) (q (w 0x1ea44d3899d134a 0x148432a858b00e6 0x1fc27585fb00d2 0x240f181ed09d2) (w 0x202c182871318be 0xa0415285450c4e 0xec409c90af075e 0x2a4c00bc7950686))) (q (q (w 0x3724733407387ce 0x28e481680758f2e 0xec4082813b00e6 0x6344fc834307ce) (w 0x11140d581a7033a 0x18c00d80130886 0x67433f80031552 0x1d452040638026)) (q (w 0x4ec0828563205a 0x6744fc83430762 0x42c33f80031552 0x2bd44fa8ff1007e) (w 0x1e944cd899d125e 0x6741f380630ef6 0x6c00984430356 0x15a00dc00314f6)))) (q (q (q (w 0x28ac4fc806d14d2 0xc0c6819d0356 0x4e00d801307ce 0x1e9200dc3c91455) (w 0x6c00940638efa 0xf2c4fc406da372 0x2da2009c01300da 0x2ec47ae406d8b9e)) (q (w 0x3ec60b40738ef6 0x1f04143861680eb 0x42e1c78d9e814b 0x201431584971481) (w 0x40f40828a87101a 0xfa452041378006 0x30c81e80648283 0x379a032c0031426))) (q (q (w 0x10e403283e5088e 0x2a9c81e8379167e 0x243a0a9c3410006 0x41450989f902fa) (w 0x2d146f383e302af 0xa9459f80dd01f6 0x27cc7c889f082bb 0x1f041df817d121e)) (q (w 0x3e44506415f820a 0x574032815f1416 0x4dc3e083bf02a6 0x2a9c59f80dd14a2) (w 0x178c57c810a80cb 0x1f041df8a931456 0x23c448789f882a7 0x1940a9c38f02a6)))))) (q (q (q (q (q (w 0x4dc0a08b3f01ba 0x29441f483e7154e 0xc55440658026 0x4c528406580ca) (w 0x276a0a0c141026f 0x3eda0aec3931fe2 0x1f7449280930f7a 0x2b5c1c98fed13ea)) (q (w 0x19144ce8af5134e 0x6ac2f189a512ae 0x239457a902482bf 0x6ac1c98fed1812) (w 0x28ac76390dc82d7 0x16fc16b8a13062a 0x33dc1a0879f1542 0x1e943d4874d0ef2))) (q (q (w 0x1ac44141df8726 0x28ac1a09055182e 0xc1410d82d880d7 0x6cc54881b71536) (w 0x3b1c0358a130636 0x15144fc8ecd1456 0x2bd408289f5061a 0x17542f58717133a)) (q (w 0x2bd414487dd0fb6 0x189c40581df133a 0x1ae3e083bf0f2e 0x5620efc77b1511) (w 0x6cc5488a9b0436 0x3b1c0aa8a130636 0x15144fc8ecd1456 0x1c5c0acc9f5061a)))) (q (q (q (w 0x1f6c2ea85eb046f 0x267457a82890fba 0x41403581df0f4a 0x1f041df87970726) (w 0x284c0db81b280d7 0xd0455085bf1326 0x1f744fc85d504af 0x77c57a8cf70c4e)) (q (w 0x3024472874d0ef2 0x1514082806b08a6 0x1ae3e083bf0726 0x2a8412b87411635) (w 0x284a0efc7971016 0x1f742ea81b302aa 0x1de43d2899d15ea 0x1e5c2a289f903be))) (q (q (w 0xe4c082862704af 0x6740c687c1077e 0x39cc47a429180d6 0x41454482570c0e) (w 0xa440c687970682 0xefc1c9806b033a 0x24c673406b8f82 0x152432284ed096e)) (q (w 0x26cc4db892712ae 0x40940d585e302d6 0x1e943d48a930e9a 0x6ac61f416b8726) (w 0x206c40286071526 0x1f041f583ed00d6 0x5043cb8137077e 0x1e7c00983e70872))))) (q (q (q (q (w 0x1960018aa900ca 0x3e7453784e71535 0x3fac5508a892226 0x1d7c553880d0d82) (w 0x4de3b585bf0f72 0x19212bcfeb154d 0x4de1f38141026e 0x9545538e6702ad)) (q (w 0xdec06e905501f6 0x2a520abc76b0ebe 0x1f72148ca8b1f22 0x2a4c0d585e310da) (w 0x55c148817d077e 0x4141bd80dd026e 0x29441df87b90ebe 0x1dac1f381410026))) (q (q (w 0x26e402e413780ca 0x28ac18a8c270776 0x29bc4fc803b11e2 0x284c1c7890f1512) (w 0x38545ba86c50b46 0x2a9c59f880d01ba 0xfac12b8a51077e 0x5040098a5107da)) (q (w 0x17a0abc13707ce 0x4004008882503aa 0x3fb40858efb1b82 0x2b5c41c892712ae) (w 0x1f744dc89b3136e 0x28540d585e3071e 0xefc03287b9152a 0x4dc0098a5107d6)))) (q (q (q (w 0x54c509401182ae 0xf9c0088b3f01ba 0x4dc0a0801314a2 0x1634669401182ae) (w 0x44c13287a8826f 0x2b5c41c8b3d08a6 0x54e1c989b91366 0x340abc0d313f1)) (q (w 0x305c06e80fb121e 0x302207dc39320aa 0x1de42118153046e 0x1d0c1c08aa101ba) (w 0x6cc0c683930612 0x2a8211bc545020a 0x1b1436791231b42 0x1f6c38b81591792))) (q (q (w 0x194458080dd02a6 0x6340db8237100e 0x4140a285fb0366 0x13ac31383930a8a) (w 0x188c4c680fb1426 0x6ca07dc39314a2 0x5546048a13031a 0x2bd43ed871702b2)) (q (w 0x2a243bd87a5133a 0x2b0427585fb01f6 0xfac1f68623028a 0x4140a08a51131a) (w 0x1d9c00983e70a8a 0x1ee43af87690ed6 0x196008839300ca 0xfac1f6815f02d5))))))) (q (q (q (q (q (q (w 0x1945288a93077e 0xc55480110026 0x32cc79d8bf88023 0x1960b282028027) (w 0x18ca07dc80d1e89 0x36820a0c1830b9e 0x448c55086710e82 0x1e7c36286cf05ae)) (q (w 0x14b42a541539426 0x1c4c182874482ab 0x2ee05d897c82b3 0x3b320afc34117e5) (w 0x80e01f816b93ea 0x239a02ec31100b9 0x221c22687491956 0x38c31042378356))) (q (q (w 0x255c1b689491fa6 0x23944748aeb13ee 0x1d543a487bf11c6 0x6ac2f18887089a) (w 0x65402e8c7684af 0x2b5c225844d034e 0x267457a8011134e 0x29044fc8aa700c6)) (q (w 0x44001825680bb 0x17602e8a5084af 0x76437f82a91155 0x27d43ed80df05ce) (w 0xdac1cf839d0896 0x2b5c57a8e8706da 0x269c4ce8aeb119a 0x2a9c3be80631336)))) (q (q (q (w 0x290419b87c10022 0x16dc2a5405d80ba 0x3a441cf81351dfa 0x69c31b885310e2) (w 0x113422580df05ce 0x2b541b6836b1d0e 0x267457588cd15ae 0x44031899b134e)) (q (w 0xa4652083370efa 0x2014403879302b1 0xae63e883af053f 0x221c22687551a01) (w 0x2512162c0110356 0x5b4383861d1caa 0x2b541cf839d0b7a 0xb1e72188c3119e))) (q (q (w 0x50a1c0c6731cf1 0x3092034c5fb00d2 0xc241bc4143967a 0xeee1a08797076f) (w 0xeec3a285bf1425 0x1f3431388070682 0x17ec56043bb97fe 0x103e3a18aa087d7)) (q (w 0x239c59e8ffd036e 0xfac0d9818d089a 0x2ffc40387d10776 0x189c0088545020a) (w 0x57e0af8a128777 0xd5a034c4e300d1 0x1f042bf4415841e 0x17d42748a5102a6))))) (q (q (q (q (w 0x6dc0d980690baa 0x109c216842f1aa2 0xeec0af806984aa 0x54e2a281051512) (w 0x6dc03f8081002d 0x25dc63b8305062a 0x57c31c835917da 0x5e3cb86271016)) (q (w 0x2b5c7258e4900d5 0x29440ef8ffd134e 0x57c2a28105002e 0x456c55040178c4e) (w 0x3ff401691231b2a 0x37459e8f8b0f52 0x1944226857b11ce 0xfac56081b3031a))) (q (q (w 0x151408287690fa2 0x5a016c0110c4e 0x2a240af802d00d2 0x1e5c2a2810502a6) (w 0xb61a08414802f 0x283200bc01713f1 0x4411b4069a37a 0x1ac00b8a9280d7)) (q (w 0x80c01689e4802f 0x267457a815f13c6 0x2b5c22681950896 0x443bd87a5134e) (w 0x1f8427a8a2080d7 0x6cc2ea8b830fba 0x267457a89f50a8a 0x29d40a9c77b0f4a)))) (q (q (q (w 0x4140358f7b0626 0x69c0ca818d0896 0x1e944d38ad7089a 0x2a9c00b80110ef6) (w 0x2bf43ed401780ba 0xf641488a5080bb 0xe72035caa713f2 0xc443a7874d014a)) (q (w 0x2cf42258e4b0f4a 0x26cc4668ad7124e 0x1f0400889ad1372 0x125427282a2814b) (w 0x19cc376869903de 0x34c6df823d10ea 0x1f6c38b8605042a 0x15d46c18081014a))) (q (q (w 0x1f041a085451426 0x2a9c7638a8914a2 0x286a052c3e307b2 0x6540b5415f8406) (w 0x3e0078db282d7 0xe8419f833d1045 0x3c18e82e5073a 0x17ac0b58b6119e6)) (q (w 0x69c0af87c10fba 0x113422589f5032a 0x26744668ad715ea 0x1dec3d2899b134e) (w 0x4408280a50ac6 0xf8c1ec8aa70f2e 0xe7c0b49080801f 0x17540d9818d14a2)))))) (q (q (q (q (q (w 0x1e943a787490fba 0x233457a8b3d13ea 0x3dec47188e511ce 0xd642a28105062a) (w 0x2961ec8ec70022 0x6340ca831302a5 0x2b5c765844d0896 0x2943bd87a5134e)) (q (w 0x4408283d9001e 0x5c03589f9154e 0x200435881c4801f 0x189c09b842b0852) (w 0x2a1c4068e2d0b1a 0x95c52040178fa2 0x2965fb8a0a80d7 0x41403580170105))) (q (q (w 0x294001903d0a8a 0x221c7f5808280d7 0x440358a510f82 0x3fac007406b814a) (w 0x1ae035800e8107 0x221c54980831511 0x1ac1ec8a510f82 0x20343d9406b8022)) (q (w 0x2fdc50940839526 0xdb41638c6082a7 0x57e29580e7066e 0xc7a2910f1482) (w 0x443e088870ac6 0x45340af4169901a 0x221c54981691402 0x54c1ec8a510f82)))) (q (q (q (w 0x44001806b0ac6 0x6ac674406b801e 0x2947f580691786 0x3fac54440698022) (w 0x29443e088871526 0x1a6008806907b2 0x30c24280d31eb1 0x444c27340a59bce)) (q (w 0x158c54d8a6f1542 0x29443e080fb1f3a 0x168c509880d07b2 0x414052880d16ea) (w 0xc81e80690ac6 0x29443e088871526 0x1a42b180a507b2 0x3c008810500d6))) (q (q (w 0x1ae3e0815e80d3 0x27e2052c42706f1 0x30d4254406980d2 0x130207dc80d17fa) (w 0x3bfc6ec41539b6a 0x30c07f415f98e6 0x201c3b48b01030a 0x57c55086b11002)) (q (w 0x3ec5208a9b066e 0x189c09b8a510936 0x41400b858d1c5a 0xc81e80110a8a) (w 0x3c406806904aa 0x95c54940179512 0x5e4fc80171482 0x29bc5708bfd1535))))) (q (q (q (q (w 0x8444618ba318ee 0x3ee0738aa12072 0x38a2035c78900d5 0xec07fca9b08e6) (w 0x30d453780e70a56 0x3ec50f82550a8a 0x44001806b14a2 0x3c520880d0c72)) (q (w 0x2a4a035c01700d2 0x5c0358a41058a 0xc1c127401793f2 0x379c242820900d7) (w 0x175432c40fb87c6 0x130c30385111ab2 0x24e40c6849d17f2 0x381c224890b125a))) (q (q (w 0x2a84515803b062a 0x3ac209bc01114de 0x239c70083151d8e 0x41437980fb026e) (w 0x1b145ba85a304aa 0xc81e8a891c2a 0x381c4b3868c81f7 0xc54302847303f6)) (q (w 0x29bc5158a9b0076 0x2d5c001903d11e2 0x38542d186c501f6 0x3ee7f5880d16ea) (w 0x4de52887c114c9 0x4ec6f381e31ccd 0x1f4421383d9075e 0x4407d81370682)))) (q (q (q (w 0x3c034801713f2 0x5e4a4861c801f 0x1492034c7891191 0x2b8c3d240fb8a06) (w 0x57e14182f6826f 0x284a0b4cb55001d 0xe3c082816902fa 0x1854226400f801e)) (q (w 0x4de008813682d3 0x5ae2c084cb0951 0x4409b874902d1 0x2d540078aa7033a) (w 0x5a48d888e4826f 0x440ce85ed089a 0x5f4056400f801e 0x3e09b800f020a))) (q (q (w 0x2aa2008cb390f4d 0x6c007c003001e 0x3c1e589f92372 0x3e00783bf14a2) (w 0x15ea00dc717201d 0x43c2056c53d0c5a 0x27a209bc7a715e2 0x43c20b4c3cb077e)) (q (w 0x3cc454941b7866e 0x40f48a78a7d038b 0x203479841df8fc6 0x77a101c7e3207a) (w 0x160c77441df801e 0x95e141839c846f 0x29f2141c0d71411 0xb16007829181ae))))))))) (q (q (q (q (q (q (q (q (w 0x2a82163c00f14f9 0x33f408942f78b7e 0x15c434281f70972 0xc643649071003a) (w 0x20e40ce8ee70622 0x1f844d989631372 0x198439085e9078e 0xcf616289f8860f)) (q (w 0x2a6c53783071541 0x1bbc37586e51482 0xd0c2128772860f 0x2e8479a43a18fa2) (w 0x154c1d083e50777 0x1f8c81e82150f6a 0xb14007843914fa 0x161c7958a888743))) (q (q (w 0x1f844dc88390f6a 0x3c1d0860514fa 0x17a41e587e3207a 0x77c19e83071482) (w 0x375a0efca2b154e 0x77c509430786ce 0x74605081d083bf 0xcf65538b67058d)) (q (w 0x77c3cb81051a59 0xcf6509833d058e 0x1ff41d0d0551e69 0x3e5425483eb9e22) (w 0xcf46968ae70f2e 0x77c0828797058e 0x45ca0efca13154e 0xcf61f48d1b15ee)))) (q (q (q (w 0x54a20ad12f0d31 0x3cd20a9c4770062 0x361c79a4425992e 0x10b62c18da28857) (w 0x77a1a6c34d1b19 0x4147ef442f97d6 0x2a22220c7e3207a 0x238c575844399e2)) (q (w 0x29041f48337089a 0x80c7bc8df91daa 0x77c2178a510882 0xfaa0efcaa7058e) (w 0x40f45b38f9b1fd2 0x4140ef8d2d0fc6 0x2a9c16387e3207a 0x3145a241df9426))) (q (q (w 0x2bd445d8e7a8407 0xc644d3899d15ae 0xf240d58c0b0f4a 0x1ad43a243eb8efa) (w 0x20043b984290e1e 0x1e543e8834317fe 0x5e40e844298c4e 0x14dc580842d0ca6)) (q (w 0x1fa0e8c5830c4e 0x200456981850616 0x74457f87cd17fe 0x1e5411b80d70852) (w 0x160c31385371602 0x15aa0e8c439020a 0x27c4073884f002e 0x14c486c856a802f))))) (q (q (q (q (w 0x27c45af80e70f7e 0x1c9483e8016846f 0x5e7f8823709ba 0x8de1f883111ecd) (w 0x1d4c3df861d0ad5 0x14c42d8856a8853 0x10a43ee87db0cea 0x39c42788531292)) (q (w 0xf241e58d288853 0xfcc2148a88885b 0x8dc229844d0632 0x26744978ad715ea) (w 0x29043d2899b134e 0x35c00b442f9abe 0x24bc56b8af5046e 0x1e944cd89a7133a))) (q (q (w 0x6540ce86390fc6 0x1f8c2178a41034e 0x28ac00bcd5f0c72 0x77c16381d1085a) (w 0x302c62a8a92832b 0x1df43d2899d15ea 0x35c6fc41d18792 0x2a4a0e8c1df03a2)) (q (w 0x2b5c0e883c91cf6 0x77c3be87a5134e 0x6560ca82c71456 0x2a0a0d3c1a716f1) (w 0xfcc74641d18852 0x69c1f581d08853 0x2bd44cd892f046e 0x269c56b8429133a)))) (q (q (q (w 0x29020d3c77d0f4a 0x32243d24195832a 0x6744fc41d18efa 0x2c0406e80d703a2) (w 0x7462c185370c4e 0x206a1f5d0b70e79 0x6543cf843903a2 0x69a0cac2c703be)) (q (w 0xb1c3f183c9002e 0x2904515819503be 0x5960b29120802f 0x1ab20cac34106f1) (w 0x69e3bd849d0d9a 0xde20e8c43f035d 0xc720f2c1e103ca 0x112c172c2e50552))) (q (q (w 0x233456b839d02c2 0x1e8c564899b134e 0xb943ed44298f82 0x2bd41ce81610896) (w 0x269c4ce88cd15ae 0x174a172c7c11336 0xe444e4442d8f9e 0xe544e8442f8726)) (q (w 0x402217c42f140a 0x2cc4624443f82f2 0x111e5608dd08883 0x12168068ff1144d) (w 0x1a2a24ac3151425 0x42c3a888e51746 0x125e0fd87211116 0x1c844d08cc30d19)))))) (q (q (q (q (q (w 0x12ee36b831503f6 0x452a265c3e91b75 0x1c8463542438486 0x5e12a801689bb) (w 0x1d2101c2031bcd 0x147c3d240758682 0x23944738af5167a 0x27fc132811489cf)) (q (w 0x26e41a088390b7e 0x1df428f8a291432 0x6ac3d287a90ef2 0xe4c1e584e71fda) (w 0x1ef40b98db684cb 0x1f747c2864509e2 0x2bd44ab8fad0fc2 0x99427bc99d134a))) (q (q (w 0xba42f483e70356 0xe4c1e584e71fda 0x1c940b9815c84cb 0x255c7d687e11f0a) (w 0x17a44ce89a515ea 0x139c7f6826505d2 0x53a0aec3930796 0x18842de83a3054e)) (q (w 0x21f44278c591292 0x26b44dc8173119a 0x1d243be851f231e 0x5743d290750e9e) (w 0x35140d582650632 0x139c7f682e90bd2 0x29da0a7c3930796 0x20dc61289491236)))) (q (q (q (w 0x1914049831d109e 0x463c4db817312ae 0x1e9483a87490a3e 0xba42f48d450356) (w 0xe4c1e584e71fda 0xba427b814f054a 0xf2c2f484e71fda 0x3c7a0a7c1ab0726)) (q (w 0x1b5c72b415d8bd2 0xa9e2c38f5a84cb 0x10041ce82ef0fd9 0xe9c5e08ca485df) (w 0x1e3c7d7431d8b3a 0x3c4f044018b2a 0x37f227bc01f1502 0x1ae1a0879100d6))) (q (q (w 0x13ee0d283c708a5 0x147e3f085e71221 0x271a290c7211e9d 0x5b43f7453d81ae) (w 0x30720b6c403073e 0x232c1b5839d0442 0x1c9a2a1c33711a6 0x1f6c3ee84f912b6)) (q (w 0x2963cb80a48a9f 0x3cd22b8c60f0add 0xd1433545bd841a 0x16fe3cc85370ee6) (w 0x34c43f689210895 0x26745a38ad715ea 0x7c3bb899b134e 0xa8c0f745d38f76))))) (q (q (q (q (w 0xfbc1df85d28547 0xebc0ac88028be3 0x111c00641598fa2 0xed40c084e30ba2) (w 0x32400f903d0fa2 0xd0c1ab8027017e 0x2fc1ab80271576 0x2bd46d443b58686)) (q (w 0x1c643ec444795aa 0xf343f045d18f7a 0x17ee3c68fb48beb 0x12462488ff504fd) (w 0x415a304c8b90fbd 0x3e1230ad09b0e62 0x1f4c21e4617929e 0x18764b28ae0887b))) (q (q (w 0x340a1ecc3d913d5 0x188e498861f95aa 0x18de307852b11c2 0x1a47aa91470add) (w 0x2f92034c0e7125e 0x232c1b746519f52 0x1b4405c467f922a 0xcdc74390e48173)) (q (w 0x376c01a81108d03 0x33c4116822902e6 0x269c41c8aeb06de 0x266c497856d11c2) (w 0x5d2345c0e70a56 0x1844095856f1646 0x1ac63e08b0a82eb 0x19fe330822d0cfd)))) (q (q (q (w 0x38e235ac0f90601 0xffc49946c18f8e 0x1db433c81be8db7 0x45c0588f028dff) (w 0xdac0b780ec822f 0x3534051470786de 0x420a051d0f50b42 0x1c4e132870f8e42)) (q (w 0x1523a1cfbd0869 0x4b469e4055a04e 0x1f1c1cf8c290256 0x1c3e3878ae08257) (w 0x144c41080330985 0x1f168618b5f1096 0x15f23eac41d07ed 0x102079c53f01e6))) (q (q (w 0x7e4567481b842e 0x19bc64f482383e6 0x13c373827a8cdf 0x20ee7bb868684f7) (w 0xdbc17a80e90f89 0x1d64334866721ae 0x69c69a86af0c22 0x1dec116849d1bee)) (q (w 0x24c13747c58db2 0x9be0d480350c8a 0x20fe15b82bb0bad 0x31f2420cac50fc1) (w 0x1a2423cba315ea 0xe343bc86cd093a 0x2e8c57a84dc80d3 0x1b540fd91a111ca))))))) (q (q (q (q (q (q (w 0x7ec26e48498796 0x3a5226ecaf51746 0x145c31f484d85aa 0x216e0be81de90af) (w 0x21b681e880f1009 0x23c12d8fff1109 0xdac1ce816105ce 0x232c46990f3089a)) (q (w 0xcdc1c3877d15ae 0xe1c03142e787d2 0x16dc0a48da490ef 0x113456487dd0152) (w 0x2bd41b6839f02c2 0x2bac4668ad705ce 0x1df44cd89a7133a 0xefc1f48337070e))) (q (q (w 0x24843f641618f82 0xdea173c7bb1a62 0xd0400580f1195a 0x1b5426e91268b6f) (w 0x53c273917290f3 0x1c84564414f8726 0x37042e88ace90f7 0x119420d8ba49107)) (q (w 0x9c834488588d6 0xbe4150488783ca 0x17945df48ab8596 0x22d63ca88029163) (w 0x22e605f8db922cd 0x1cda45dc47d20dd 0x20dc40f8621080a 0x13b424088ef11da)))) (q (q (q (w 0x12e404680e3002a 0x389467f86411162 0x255c08a810f1722 0x26945a3883915aa) (w 0x1e944cd89a7133a 0x12062f2838d0efa 0x26e03c809b20ed 0x12e60628db91e65)) (q (w 0x18863c785910f65 0x1cde1ab876f1e7d 0x22c62f683c51a89 0x1b5455289ad178d) (w 0x1df43e083ff10f6 0x232e3b090b09193 0x63e071818f021d 0x4f61a1813d173d))) (q (q (w 0x18ca46dc34312dd 0x1f1c5b141838306 0x1efc2ec87d891bf 0x23be223899c91db) (w 0x242e3ca8bef18a1 0x104a487c595197d 0x245623584650656 0x47e0dc811f1755)) (q (w 0xeba48fc5e31789 0xec2490c4110692 0x24ae005834f00da 0x24ce5818ceb08d5) (w 0x284c54489431481 0xf9c666494393ba 0x256e2f68f1e929b 0x38fa4b2c1a90c89))))) (q (q (q (q (w 0x19c439449678352 0xec6cb47298436 0x400c045826a92ef 0x1d563aa8d8e8117) (w 0x32724bec5dd02a9 0x26361c6806980d2 0x264e1a183d112b1 0x22d24dec8cd0739)) (q (w 0x2a8245ac4170fa2 0x1a7437a49db96ae 0x12a634e84a88deb 0x12aa378c69d0de1) (w 0x1a7455744ab8d3a 0x279e34e8aac93cb 0x2a8235cc6b91541 0x1aec55046bf8d7e))) (q (q (w 0x1af635e8aa08d77 0x94a361c6c31541 0x1a743a242538d3a 0x93e34e824e8e8b) (w 0x2a82128c69d04a1 0x1b8c55046df8dbe 0x1e6e3cd8aa08dc7 0x2a82373c6e71541)) (q (w 0x1b8455046e58dca 0x1e363c68aa08dc3 0x2a823ccc7991541 0x1b7455047938f26) (w 0x1bce34e86f28dbb 0x2a82122c2451541 0x1d0455046778cee 0x12962528aa08e83)))) (q (q (q (w 0x2a82124c2491541 0x1adc550423f847e 0x92e1258aa08d6f 0x2a824f4cb731541) (w 0x349455049eb9892 0x27de34e8d5493e7 0x2a824fdce4f1541 0x387c55049ff9bd6)) (q (w 0x28566218aa0941b 0x2a8250bce371541 0x2f545504a199e8a 0x287e7178aa09437) (w 0x3d82510cde51541 0x2b9c5504a238d3a 0x289e8828aa0944b 0x425a514cc6f1541))) (q (q (w 0x36245504a2d8d3a 0x28ee6708aa0945f 0x2a8251fcdab1541 0x2f74550427d84fa) (w 0x291634e8ca09487 0x2a82530cc3b1541 0x1a7489c4a659676 0x10e0218aa094d3)) (q (w 0x2a8253acced1541 0x26ac550437f86fe 0x29de8308aa09357 0x2a82541ce331541) (w 0x1a7453f4a8797b2 0x14262848aa094ff 0x2a82545cf1d1541 0x36bc5504a919e52)))))) (q (q (q (q (q (w 0x2a5e7f98aa0952b 0x2a8254ccd0d1541 0x1a744e147e78fce 0x8e634e82389387) (w 0x5aa212c4251541 0x1a746ff416b8d3a 0x11062208aa09547 0x56213dc27b1541)) (q (w 0x1a7403541598d3a 0x16fe2df8aa080d7 0x2a82337c66f1541 0x90c55045fb8bf6) (w 0x16de34e85b68487 0x1e3234ec69d1bbd 0x2a863db87b30de6 0x1e8a552ccff0fbd))) (q (q (w 0x3f6c2be4aab8eee 0x2882557c587155b 0x38f43204abb8f5a 0x20645cc46138c26) (w 0xf8406980c31b7e 0x8fc35e4abd9456 0x2b4e24f8e60958b 0x2b7e20686dd0d2d)) (q (w 0x2b8e2ca8d850f65 0x2b9e3be83411481 0x2bde1c581fb175d 0x379a095c3c10255) (w 0x6544398f0b05a2 0x1e5c1a483d111b6 0x2be65818d5c8693 0x297a1a4c34914bd)))) (q (q (q (w 0x202257eca5107a2 0x224439648098bc6 0x15e20b87d100ae 0x335c404838b1425) (w 0x1c5c515872d079a 0x6e44ee4aff8efa 0x2672586c38d08c2 0xa5458687a5201e)) (q (w 0x15c4fc8aff059e 0x105c38b8a930bc6 0x236c1a18a7d0efa 0xb3c14a8af880af) (w 0x2044581846495f3 0x2bfc17c846295ff 0x236c52080571022 0x297c20b8349082e))) (q (q (w 0x142c6be84e880af 0x13a43178f6295ff 0x1f443f1886d0e5e 0x2b7a317c4171ae2) (w 0x2c0e3968c5f03c6 0x56458182d106ad 0x18bc283834312de 0x2a9c81e90571006)) (q (w 0x105c3e887e300ae 0x2be40c1405794be 0x13a428382a71606 0x25644b781590b9e) (w 0x2bfc3e8880310da 0x105c6b887e3207a 0x317c16784628307 0x161c2cc8141075a))))) (q (q (q (q (w 0xd3c1a8800d220e 0x200c57f81830ee2 0x1f443f1903d10da 0x27e20c1c4171ae2) (w 0x6340da89a514b6 0x6d616784670f4a 0xe340da89f318bd 0x16240ac830513ba)) (q (w 0x5043ca8537116a 0x29043be87d11526 0x2a9c4c986070756 0x105c1a480570306) (w 0x35c495414194be 0x192423382f90542 0x35c43e8814115f2 0x50652f841700ae))) (q (q (w 0x5044c380d700d9 0x173c274850b0a0e 0x105c02b89931ae2 0x105c3e8829f14be) (w 0x354036414194be 0xd3c1a88805001a 0x5044b783ad0eca 0x15c52f84170fa2)) (q (w 0x1f8436289ae80db 0x1cb41e685070d2e 0x78c0f68a2b0e5e 0x17a43868717052e) (w 0x364059800c81ab 0x35c3be89f901aa 0x2a9c46d89931526 0x15c036881120ae)))) (q (q (q (w 0x105c1a48a4115fa 0x15e52f8a510fc6 0x1dca004c0091e69 0x1cb2036c5370f32) (w 0x3145988819054a 0x260048be306ae 0x2c14b82df0301 0x50632c8a9281ab)) (q (w 0x9b2004c00914a1 0x26ea0acc26b055e 0x24ca0c0c34f0536 0x60e52f8a932136) (w 0x126c2528ab51511 0x316c0f28f34836b 0x5e462641ed8822 0x7b20bcc46505f6))) (q (q (w 0x183c61041ed8f22 0x410c528429f8c0e 0x8546a78c5b0442 0x290454489dd1286) (w 0x10e4825909b01a2 0x5f481c81de8543 0x2aa406889dd1286 0x29041508a5f003e)) (q (w 0xa865448a6f0f3e 0xabe49789691dc9 0x374110811310ca 0xd043c88b3f06f2) (w 0x239c434902e859f 0xf2c16783e71cf6 0x453c06b8df913f2 0x7c1c78aa9101a)))))))) (q (q (q (q (q (q (w 0x2a2424e91110f3e 0xb3e50986d10076 0x183c5a5861713f1 0xb3c82b909b01ae) (w 0x27745088a130da2 0x127488882a101a2 0x3cf2150ca6f1512 0x127430791110bc6)) (q (w 0xe6420442cf9512 0x2d7c81c853110aa 0x27043f7861303a2 0x1ce488889311646) (w 0x19043688de10e6a 0x183c31f851310ae 0x58c5af41d19512 0x144c0e885711a6a))) (q (q (w 0x444431f864110ae 0x1cd439c849d0c1e 0x74654486d11bc2 0x212c0d480cb13b9) (w 0x3947af416382c6 0x58c321851716be 0x2942072c93714fa 0x2d7c520840303da)) (q (w 0x270486187ef20a2 0x15c449a8b23120e 0x17642f3893701ca 0x1eec52f911103a2) (w 0x1cd439c849d0c1e 0x27e454486d11bc2 0xa42072c2cf14fa 0x2fc462d41638c2a)))) (q (q (q (w 0x284c69c83c314a2 0x426c52f816301ca 0x253c537856320ae 0x3444ee40e5828a) (w 0x7464a78f8502c7 0x2cfc54d83071481 0x2d1c3f783e70542 0x29bc24e81d112d2)) (q (w 0x158c3bf87bb01ba 0x39c52041d18c1e 0x28c6a681ed93ba 0x158c25581d10b3a) (w 0x3e6c7f48b4c8147 0x7b20e8c78f0b0e 0x27e407280cb1696 0x426c24e860f0146))) (q (q (w 0x1b14537905720a6 0x10e43da8f950f66 0x7447e191111512 0x39c0b140a381ba) (w 0x2a2405187911482 0x28e53e80dd03a2 0x2d42065c41d167d 0x17a40658aa9053e)) (q (w 0x294454987c1078a 0x32e4fc87911086 0x32a072c0371a21 0x290406b89f9033e) (w 0x27742538a9301ce 0x16842ce85991512 0x151406e80a303a2 0x74c0688fe08147))))) (q (q (q (q (w 0x32e2c38fd91f66 0x1ff41d080d11fbd 0x2d9c52f801f1552 0x3c443c7879f0196) (w 0x1e3c7e18faf0952 0x16a454a40cb8b0e 0x74e07a837683a3 0x20120f6c45b174a)) (q (w 0x106423442a197de 0xfb40c8844c859f 0x4ae142812a85a3 0x91451f853b1451) (w 0x1d840f58378850b 0xc1e3cb85b685f3 0x112a079c4a501e5 0x269c56b84510296))) (q (q (w 0x216a0a5c99d15aa 0x314220434984aa 0x14ec598855286a3 0x19dc59080d48733) (w 0x17b462743a18f1a 0x78c1658c5e8757 0x236c165c4631006 0x29441e88b81082e)) (q (w 0xb2a201c7b90f82 0x2e0420b88db0fa2 0x201c3e6869c8597 0x11061c48ef88813) (w 0x129c33784910d71 0x29fc375804519de 0x432c4d540458802 0x40f47ce444b953a)))) (q (q (q (w 0x124617a873c88a3 0x1e442ca89df15c5 0x154e2d48b848a63 0x1626330895f20e1) (w 0x2ae22d0d0bf12c1 0x10ec49045b7a04e 0x173e024827e8877 0x320a30bc5ef12e9)) (q (w 0xe5443c462f8dda 0x1d445d387a08cb3 0x92474047498e92 0x1eec564480d8f26) (w 0x9b401a882690ab 0x17b455248579d42 0x216e57a8ad5079a 0x21ea45ac79b20cd))) (q (q (w 0x24863dd87790d8e 0x80a495c0f10601 0x118a101c2a507ba 0x2eaa499c32707ba) (w 0x4760dc8241023a 0x24d6407841d08d1 0x150a4acc3bf21e5 0x194827495f87fe)) (q (w 0x144c2f3864480cb 0x147e806851e92df 0x25d63578eff06dd 0x1e9a2d1c5a31525) (w 0x1b6401d84c3091a 0x1e6425286be891b 0x165e2cb8a928987 0x2a4a0e3c1c71525)))))) (q (q (q (q (q (w 0x163454945998b32 0x20464088a928b1b 0x2a4a409c8131525 0x166c54945a78b4e) (w 0x17e62fc8a928b37 0x2a4a28ec51d1525 0x189c54945f78bee 0x18963128a928c4f)) (q (w 0x2a4a315c62b1525 0x18a4549464b8c96 0x148e2918a928c53 0x2a4a327c64f1525) (w 0x163c549458b8b16 0x160e2c18a928b1f 0x2a4a324c6491525 0x193454941cd839a))) (q (q (w 0x17ce2f98a928c9b 0x2a4a0dec1bd1525 0x73c54941bb8376 0x72e0e58a92839f) (w 0x2a4a32ec65d1525 0x195c54946538ca6 0x195632a8a928caf 0x17fa32dc65b1525)) (q (w 0x18e431945ff8c72 0x18d631c86348c67 0x16b2293c6390a4d 0x18e430045ad8c72) (w 0x16be31c85ae8c03 0x20522d5c6390b55 0x1dfc52246398c72 0x237e3c188de902b)))) (q (q (q (w 0x21b2360c7830d81 0x164c079486d8fc6 0xd26082834881e7 0x15c2085c3c90215) (w 0x1e1464d45718f02 0xb461de82d08f03 0x125a165c80f0595 0x1b444bb44978792)) (q (w 0x5b63e3816c92ef 0x21ea177c7c705dd 0x203c55d487b8f76 0x5d60c98174930f) (w 0x272a0c9c7870cfd 0xe24340467f8efe 0x1a2e1c4868a8d03 0x4aa240c19f0901))) (q (q (w 0xefc214412b8782 0x1e3c2c687b28783 0x195c05086528853 0x26ae1ca8ca28143) (w 0x1ed2246c3950919 0x9e24d7c78d0dc6 0x335c17b824508aa 0x26ee1a086e1042a)) (q (w 0x1e8a4e5c62b100d 0x13413b49df8722 0x41544868419174a 0x28461a08205047a) (w 0x28a629181cf0cb5 0x1d454d881b0019 0x8f41a085751b06 0x1b1c5448797032a))))) (q (q (w 0x13d449b4a458d8a 0x23e44be900f0aa2 0x10437884ad093e 0x1d4356800d157e) (w 0x2a2433085d11b06 0x2b5457a85e31536 0x1e844cd899d12d2 0xd042ba87790f3e)) (w 0x1e5c0ca8221047a 0x41948a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8523522113),(2,421969742839327414026728328683785285681156),(3,1026915284316102803),(4,130306423619642),(7,5704785945),(8,1616858794599186488),(9,3800484194429417726025),(11,77075736389987489167114265),(13,229264079945813),(14,257522057164194992526507319301),(15,8523808833),(16,113945612425733335698653254),(17,1049447025274388617),(18,3542139695506580029456),(21,108312969625746),(22,103366375350441),(31,1711414592812843053),(32,347125901172212628869312486266287573090389),(33,77077470577602801947582566),(34,338962115859356504359867089776692574756997),(37,905319193217540233),(40,574473397201542202150809305240),(41,70125076996477583451422852),(42,65289373713512167852130448),(43,140203637866554),(46,36876222287734175758221344),(47,136350314463260),(48,973114566983039885194119266308),(49,206716306653239),(50,7748573753404834224698341030354969),(51,96716463916146682937712657),(52,5192928244528669636945715099263001),(53,75263528301725315471966311),(54,9224389968582357172326),(57,4464535452037144952888),(58,118210252169363),(59,222654191878160),(65,1148554810687684704),(68,1585320401456734217),(69,6003892859837550361137925880840209),(74,1062181872851422762905601449992),(77,534854781218045729352788885649),(79,65289041676625739242455173),(80,9445732885817342435424),(81,1121513418157006871),(82,1148520721599053990),(86,9408947483511224983702),(87,15975249690491451785235),(92,732891635790277062173288349721),(93,77076917161775289605742762),(96,14295515289),(101,1121514519011066025),(103,1053962173867958469),(106,75565907353110007013286051),(114,99135754568056224639819793),(121,9076766468696171503718),(125,130306155282576),(127,564526350613395037873131143176),(132,1116976274834137129),(133,11806353092075116109849),(139,12215132311),(142,58337423097463289532391577),(143,8006756223334684565657),(145,11275608201),(149,6368991071057130144741433542836228),(151,272378244514514779922241994774),(153,15369461933),(155,2454463747326404793745644517212185),(157,9224227824150619857043),(158,77078245358863898547544221),(159,8154447272264659714180),(160,9445732885816805687392),(161,1896081968475865129),(165,933432482320402334296666669085),(167,544988885588090905),(169,2109620684733188375262518529146885),(170,186923151482965),(171,1089564),(172,732891937579010106412285345800),(174,36876702141793964684443677),(175,1022571720197425513278413840422),(176,13909390023211369324599),(177,1744920),(178,10330460438842279403528),(179,6936818030617284673564),(180,102265050898493),(181,74357535088955371765809255),(182,945881095376874730880709836831),(186,2393564519895237873843224539537430),(188,77378373754336014241161367),(189,105014837387408),(190,1148554805519777849),(192,8338770590665645785251),(193,75262569030503834439123008),(199,10330428913095132028953),(201,2474709017821999043587487962570774),(202,135252682399910),(205,10330428905398416384017),(208,100067035119783),(211,108203325431499792375685158),(215,19344510362924130330935312),(216,53171067103669531147677959001735397400),(217,66498742336049359281397801),(218,846811742735971365320258936857),(219,93696215524046855152787481),(220,106114550341785),(221,88521357598816),(222,106113677910112),(223,70730277996751719241498825),(224,995412078834753689),(226,1153058410315030624),(227,106113677893728),(229,88520954880096),(230,106113677860960),(231,106113677795424),(232,1153058407294640230),(233,855784545655709849),(239,9408379945285042110489),(242,1107989974220054691),(246,77680605177708426292412569),(257,959372835784335400),(264,93695551328666912121233430),(265,1720444884563640414),(273,10330428905398147923973),(283,11806208971939909066797),(284,9187446923243830796391),(287,92919941062758),(289,77078097816448050262253670),(290,100616656707686),(292,100616522457190),(293,100617059360870),(294,136904768659655),(295,783718705347706983),(296,819750800968704103),(297,819750800901554279),(299,777463219196383572383054028845),(305,837769594772398143),(306,13134536697924534247465),(311,58492035665299827319150884659315023889),(312,1878051627853185084),(317,7416352317238737576038),(318,1148547110884655206),(321,92369513513000),(322,75566313294067420150177894),(324,208912914014237),(325,1153061705292816544),(328,1286228),(332,71032730632416633300484259),(335,9187437924288161390687),(336,77380661420849020725108880),(337,4746643452373866307779312733159587),(339,1121517267924459716),(343,1022574139598789424553990078486),(344,12482699315),(348,77380661294717442551406770),(354,10536624153),(355,14227611673),(357,9408961009151970345147),(359,9445602261084499345552),(360,11806208973589243486237),(361,9187505485984119988377),(362,130307497607341),(363,136354744041577),(367,102815948365981),(370,7646629371522350928322615671324688),(371,945901042652898395352038080561),(375,945881095376874730880709836847),(379,855784546461098086),(380,1022421581300121763),(384,140200283398294),(387,9408663728692925718631),(398,77380439965326400684359832),(400,97318390276254),(401,100609676517400),(404,267424368073007051431647485984),(409,968374537145335961),(414,3578961116714783662109),(420,9408960966815872720921),(422,1108003718585311379),(424,125908377215078),(429,116561924391109),(431,2474709017822183628131711444246578),(436,11437260579666835849238),(440,13872496543862459138089),(443,104465886920854),(446,302088805383531887631438151688),(447,7121267468501817434214),(448,1062975417148006469),(460,1044961022195704019),(461,13134563722822712401961),(464,5071218959434718437885429394202726),(466,1062944626661163080),(467,75264081839173659937538200),(469,302088805383567916427785904157),(470,855787295844155546),(473,1022576860309072855975221190697),(474,77078208325760861795713089),(475,9076874549041927962799),(477,14295728297),(480,20106967018091258978369950773179383824),(490,7121298999197237100701),(492,864795044853841948),(493,1148520721598955670),(501,4649079464410648657936),(507,118210252169369),(509,1783460091014864912),(512,1121522215726424217),(513,1153061708849750139),(516,77380661425339424065331303),(518,15369789542),(519,140203772993638),(521,106115691405456),(522,71335257464938191491080356),(524,106115691372688),(529,36876702096757416507441193),(530,959369536578330726),(532,140754200223840),(533,9224331408041628360877),(534,9408839397670125191322),(535,864783497633407033),(537,1022576859644949523180732997673),(538,1720444883154165822),(539,1144019321196298385),(541,2787855879376569313127886621578295571555516562),(542,1130529414847176891),(543,963858841145106578),(544,93696436957031684169343001),(545,93699646505851275641765913),(547,229254349103164),(549,616563358389612621665173446758),(552,1153058409173819518),(559,1121506819476488249),(576,299611716231608098855497998361),(578,1711493214269956156),(580,1031445275377049801),(582,36574359835272035051053081),(584,1648386740300103743),(586,92363339210797),(587,30528955919900198123675673),(593,812187197690007472002594013192),(594,118210990497894),(596,13423403111),(597,14362927207),(604,14295728301),(605,250085953340904741301685395464),(607,1126004373065261226),(609,8560307181928007909478),(613,93695551342179360338010153),(614,237502632738872),(615,1697910392007295008),(622,15385052987364376682537),(624,222658218901580),(627,11843354684207120449565),(631,1585320401457225760),(635,1144030863786180673),(637,96717644530285398955761693),(638,128452353245149422426816524),(639,567650473553094936991126564805704426078246),(642,8560284664479895593158),(644,1121505170209136742),(646,8154384221869138354346),(650,274854729019146898384798203934),(654,114912724066400),(655,119697676153788599158652988),(656,36875964154926979019546660),(657,114912455172192),(659,114912656490593),(664,77078208510423842835325081),(666,14647120165776485146642),(670,117108189134872),(672,1126035161941237907),(673,4828418980320226063508160340975796393559392311),(679,517288683147383996380288779797664245448748),(681,1121531562515046553),(696,12618144956902162350102),(698,1148518522240229545),(700,8191327264457341788313),(703,4501550546720821575736),(705,119311441764448),(708,2474746158139572755249259975426084),(709,119311441666144),(710,136903762042976),(711,119311441272928),(715,119311307448416),(716,136903762026592),(717,119311307055200),(720,38387859416310600274772013),(721,136903761928288),(722,85767611777083),(723,136903761535072),(725,9150562459341049888865),(726,8006850814871858249825),(727,9150562458240732561505),(731,972866590692548758),(734,15369674917),(735,75566202645146319843926118),(736,15238541878790879404061),(737,117278791447347767204380688),(738,9076793500193768792262),(743,8560081976655388811409),(744,208914390753372),(745,113945944431076422223102008),(747,732897075956465328004574511129),(751,124826276785104381853261853),(760,13909417044809133547576),(761,121510733455456),(762,1711427238203072541),(763,121510330736736),(764,121510330343520),(765,136902687793254),(767,121510263226465),(768,995415378107793505),(770,15301713965),(772,302093036882249541903823896626),(777,945892580172179116144766713887),(778,9482747898028385370172),(779,1711410193625358365),(782,1715928089655353385),(783,229254684647506),(784,140754200223945),(785,188572754419794),(786,140202699612256),(787,140202699579488),(788,122609976205408),(789,140202699120736),(791,8449626709787021705349),(793,1004422578033639521),(794,1144036915529629793),(795,4685909891720541560857),(796,141304291852385),(798,107598235323386772274356229),(803,11074297900),(804,122610110439520),(805,141302210764896),(806,121510598811744),(807,121510061940832),(808,10367534095717563441190),(809,9445732885817342951520),(810,8191345279406278180960),(811,9445732885817342558304),(812,4464566962388444979225),(813,9445732883617782431840),(814,9445723876418527690848),(818,3726688208735562776580),(821,990910679573217442),(822,14499618279578013556770),(823,1062975417483559014),(826,224307687669805),(827,15235047526),(830,1062975421309026477),(831,453124442237797929522362310694),(832,51509978307092269850572739081467461636),(837,7646760600723223946973118197997593),(839,5071211537840624605330651165114546),(840,5050896940586398461055029786935448),(841,8707894651363880632489),(846,131407344443495),(856,15237542083521692524594),(857,4501491990579347161117),(858,1148536115030319257),(859,131404995551334),(860,9076870068534930620518),(861,9076870068534930358374),(862,1071984267951915110),(863,9076843043636752203878),(864,1720444884026351671),(865,9076870065234516426854),(877,68625776815248363576983549843188678711),(878,136904835899494),(879,128108474212454),(880,128108473950310),(881,136904835670118),(882,136904835407974),(883,128106594902118),(888,1117020815994978407),(889,1049464070926041191),(890,1117020814115668071),(895,68614657812426118185689251),(899,51513223638715148482154902050486550546),(900,126941712560545388294848554),(903,36876037982439517922369577),(905,302087898578554266211039158313),(906,1031441426414936227),(915,4021867644610805334060),(916,129207985799341),(918,15906668716),(920,572010484829167676),(923,8560320691077555650724),(927,209463139803204),(928,140203773485158),(929,38387121451964362398335021),(930,131407344418919),(932,4538444037068069576740),(938,36574359961386019763716147),(942,15790962431127678763058),(960,13872496535615182544952),(966,16712130662),(969,17114783846),(972,16577650790),(973,16577388646),(994,3992298951319565059924217200131843317880512553),(997,2231322579062277784232364159156265),(1002,1148536115432972441),(1003,1044961020786016358),(1011,1022438076189417574),(1016,4649079464413601824814),(1017,12101532526851584983057),(1020,636378258290560457245764239558),(1027,1153061708313116862),(1028,36574359961386019763748920),(1030,1148524020133814374),(1032,141304358510688),(1033,141303955857504),(1034,139654620700775),(1036,90719508267052),(1037,8560320680630114459781),(1038,89464606297072073175277604),(1039,213862125879372),(1040,216056316706820),(1041,32039854976019254292553746),(1042,218255339962372),(1043,217706389553168),(1044,220459195646028),(1045,224852409729028),(1046,93696104703966974746763283),(1047,36876702141790115588440120),(1048,2892119),(1049,3481897),(1050,3514709),(1051,213858098855952),(1052,3547417),(1053,107598862544213775399747620),(1055,6003892857116323591398685189414937),(1056,207265190346812),(1057,1107991623756079254),(1058,386576056485749321542452451610909135208452),(1059,126034501659974905484509220),(1060,36573732578404139406721053),(1061,215507366297616),(1062,8449590678241492107427),(1063,220455168622608),(1064,126034132481866612198375459),(1065,224853215133712),(1066,38387859416314450645844024),(1067,3300651856152882957226847099102325376385490962),(1068,1148542163887808695),(1069,1878060423946018845),(1070,402942841365855493884212297054180364845060),(1071,3252503),(1073,3350807),(1076,3449113),(1078,9408965514402811355326),(1079,125907034849453),(1080,3219739),(1081,8744815141316982169778),(1082,129757943210147),(1083,206716306726967),(1084,4464566962389183209513),(1085,314473344338429963642977321005),(1086,3547421),(1087,130568490019389275818967082),(1088,36573991003988744512839721),(1089,7708157479143120371236536920064004),(1090,9445602263833748250784),(1091,1107989974220054679),(1092,15385134061506068627506),(1093,36875964177433980161040409),(1094,3219749),(1096,15369461917),(1098,3252519),(1099,12617883805),(1101,3350823),(1104,3449129),(1105,1337635617702215736),(1107,3547433),(1108,3219755),(1109,1053939631060721826),(1111,519972560624373215246591677533022528831518),(1112,4686017977010342002717),(1113,3416365),(1114,869297544701984870),(1115,3547437),(1116,12617883801),(1117,3925393985485430765250797027270466107382956057),(1120,292170776262191398666457235464),(1122,3449143),(1124,2576165631984604118592176779616301),(1125,1153061707574919358),(1126,3383611),(1127,3416379),(1129,3547451),(1130,3219773),(1131,1031415580978757704),(1133,1148524020469555370),(1134,1715922041267961924),(1135,1720444882952609847),(1136,12617996332616766644249),(1141,299617156655956192382715035680),(1142,208914457829467),(1143,207264116547644),(1144,12282339485),(1145,3252549),(1146,4464535452037144838166),(1147,140204444549313),(1149,3252551),(1150,3285319),(1151,3318087),(1154,186923486994517),(1155,3481929),(1156,3514697),(1157,77380661420831976348565648),(1158,1107986125593821343),(1159,9187446938089251332249),(1160,217710416576588),(1161,532372554574119449421138993312),(1162,9445602263834016719008),(1163,224307486343244),(1164,3481959),(1167,1711421190419480635),(1168,38387859348756604991766573),(1170,1697907642758365244),(1171,3449173),(1173,1148520721598849171),(1175,3383639),(1177,1153027620231028905),(1178,9408960980014241022112),(1179,216061149134924),(1181,544975689837912086),(1182,125907034923171),(1183,117110202613788),(1184,732891937394506636878170759173),(1185,7896107283539995852903),(1189,1783634366896242717),(1190,96721112518172906155647001),(1194,59157542089216054596756726302042636292),(1195,3514721),(1196,11806461178467112640560),(1197,36876702141793963879137309),(1198,85837127663796649277497369),(1199,4828418980320226063509671646076468848836935735),(1200,1693419988264460361),(1201,3449189),(1202,12986944727638283067409),(1203,871594416043372457023842205713),(1204,3383655),(1206,14228119617),(1207,1585320400316342304),(1209,8449297872240184197148),(1210,19608344260406571403088364355438559254),(1211,732891635790277066021579030553),(1212,1715937986401329253),(1213,9371698170855431282807),(1214,22817759317),(1215,8191327264458147430550),(1216,2361403943108284235792),(1219,5213195836635615418790359745437798),(1222,633902373599691117791224979481),(1223,9076653868810956324996),(1224,140754200223897),(1225,140200686084250),(1226,1279075624849481754),(1227,1062952328209211555),(1228,11437553315291949621286),(1231,4686017995155304054844),(1232,732891031327367254858969456648),(1236,797232803100295327),(1237,10330721656967186874393),(1239,136903694819430),(1240,117110606209189),(1245,1031430429822230630),(1246,124826092160020613624643626),(1249,529893348694783285178199670809),(1253,9445881514498905596000),(1261,140754200338534),(1263,13872496543862660538409),(1266,125352446599271),(1267,66527500755045),(1268,1153058409174204518),(1269,1031441426146426982),(1273,9408965492959381577830),(1274,208913316880444),(1275,900812292571865191),(1277,76775239122699144586920038),(1279,1121526064956604518),(1286,1062975419899781222),(1288,9076703413905355251875),(1290,7121267469050499432550),(1291,616564265600477159501667254374),(1292,140754199847014),(1293,1153058408100339814),(1295,136903627710566),(1296,76775866397583089014980710),(1297,136903761911911),(1298,136901479964774),(1299,69218382631766610765037670),(1300,77379443782593027605930080),(1302,94019519832167),(1303,1031424931324412006),(1309,7933005282983690838118),(1311,75566313294082264026914918),(1313,1062977070777794662),(1314,5172492351217068816093388160688214),(1319,1253460),(1326,125906699042948),(1328,1031424931995656294),(1330,9076870066881837711462),(1332,136353804116071),(1333,1026930674324283433),(1334,8560190063046580011160),(1336,1327132),(1337,3800484190580992712742),(1338,963870936511217766),(1339,616563358463453651052084396134),(1341,16845856894),(1343,75264081699544476282822759),(1345,609136625364764877852272533606),(1347,8449433037409314996326),(1349,1031433178601300070),(1351,141303955308640),(1352,1121496923871846502),(1354,1153058408301666406),(1355,9076870068531105128550),(1356,842268249416736870),(1358,136904567357542),(1360,9445854487405328400552),(1361,131407545745511),(1365,1693423287000694840),(1366,609131789255712101706524459154),(1367,5050929122796216405784619962794130),(1368,8449599696438547857609),(1369,12986944727088997072925),(1371,12617964804669589348377),(1372,10872889476),(1374,12953296940),(1375,11342749842),(1376,17114816716),(1377,209465086230584),(1378,8781695123062290407526),(1379,1715937986401337400),(1380,36876702141796164177461304),(1381,208914457526331),(1382,129207449059484),(1383,3911115109376611991556),(1384,262473817026242664836754456580),(1385,7261909810680061145029287881261091),(1386,3416405),(1387,3547457),(1388,9408947483511157735574),(1389,3481957),(1390,16624242828372074685399044),(1391,1121522214451314790),(1392,1603338098971090985),(1394,299617156655956193482495164448),(1395,12013478007),(1396,136904567349449),(1397,3383607),(1398,1764730586463366491866564160389145),(1399,33249445000048514215288873),(1400,3088695),(1401,1153058410315030681),(1402,3416445),(1403,2454463748535847225786474837680169),(1405,124826092412250233525387314),(1408,9408839395470833500310),(1410,1585320401456857117),(1411,421969743163920248923547579211618030174224),(1412,7261870194180952373614738944606230),(1413,15237560108916392214578),(1415,1153058409174073513),(1416,1711434934314868765),(1417,70126147164364328548991108),(1418,70126147101307334279970948),(1420,9076798002144061595846),(1422,14295515268),(1423,886400735498763035597200613417),(1424,9224480046622621474994),(1425,3449175),(1427,756688304644497463),(1429,9076798002144061595798),(1430,12282388612),(1431,14094316844858177667182),(1432,15369281682),(1433,12987079838376689066016),(1434,100065961246871),(1435,1466500),(1436,3088743),(1438,3449209),(1441,14295572645),(1442,90719507546152),(1443,3383679),(1444,12986944728738130567197),(1447,32644797613791066267918396),(1448,4501442454832206544928),(1449,1121531562716471449),(1452,257519336601526065335468851208),(1453,74356833937019841417511058),(1455,3911115109377417396240),(1459,140754200223957),(1461,2548009),(1462,1044961020786253997),(1464,1153058409174204585),(1466,140754200232119),(1467,1031434826929193113),(1469,16322195845417702990692356),(1470,1711434935388774477),(1471,1153058407294771353),(1473,4464526444837890195512),(1476,97318120980524),(1477,53171270007002193249720189475449397293),(1478,299617156656100321315491610653),(1480,1531277205324726301),(1483,208914457567291),(1485,119310501748832),(1486,7416311777694325997664),(1488,12617851043),(1489,3416421),(1490,106114751733918),(1494,9076622340864248823952),(1497,855784545857069206),(1498,31133566511757491043901476),(1499,9445881521099196866743),(1500,6494042136800291741832),(1501,1107986124989816982),(1502,8560320698775009566884),(1503,12986944727638283100185),(1504,16712130759),(1506,208913383784507),(1507,1711437684167639085),(1509,210564597858360),(1510,732891937394538162075562434568),(1512,9445859000902036734078),(1515,4464598511229094789156),(1517,1148518522240098457),(1520,9224218816401005355167),(1522,13208332683068834390054),(1523,136904768684215),(1524,74355948493304303560368272),(1525,12550774953),(1527,140200686117008),(1532,12618036868861838139465),(1533,14093884496543493054526),(1536,8338730055519884828711),(1537,75263602228335191608819848),(1538,1044961022799282309),(1539,206723823378550),(1540,36574359767710892875448352),(1541,4464404832802530787360),(1542,1148524020133937302),(1543,1531274456545697797),(1545,6287839149721668752245907385352196),(1546,12685107244),(1548,1121514516057890963),(1549,7708083203345226032112822756237353),(1551,11437553315291949621270),(1553,14056711752231344799776),(1554,1693419985244192809),(1556,94905362591999278646181930),(1558,38387859416308402191056952),(1559,13134581738870691110980),(1560,3137913),(1561,208915732987964),(1564,13134626775416653520932),(1566,1711437683899203613),(1570,206716709838904),(1571,8560320698775009304709),(1573,8449599696438547857613),(1575,302088805383599448223119802413),(1577,63144820470467481776410422344021295149),(1579,1148548761762881719),(1581,12953542820),(1582,9445602264932320223377),(1583,131403183644834),(1585,12618104422856517148694),(1587,267426182051991750787713015844),(1589,114861087431616193936982052),(1592,633902074024941211750692552849),(1593,93695551328666912121307177),(1596,574473397570472579473670979748),(1597,103367511400510442147356691),(1601,8560320698774203957381),(1602,3514649),(1603,3088665),(1605,4464580470987431288854),(1606,1697887847522156552),(1607,10469744725),(1609,71334187369106840803901597),(1610,15385052987366927007789),(1612,9076653868811560493219),(1613,13872496543862593495096),(1617,10330505474839224254489),(1619,102767144293932921879437373),(1620,84628386370167903757770777),(1623,968378385771675801),(1624,107598235323386772274618404),(1626,15385052987366054371333),(1627,12544240887016878317597),(1629,1121531562716373145),(1630,1121531560635736217),(1632,13134568225872584286281),(1635,1693419987324567607),(1636,96716463925156082222342169),(1637,139650191532151),(1638,96716463925155532466528281),(1639,118209782268051),(1640,3800484190580992712740),(1642,36572699560744258478874656),(1643,125906699305129),(1645,1585320401456996369),(1646,4464580490782332067896),(1647,36574359961389869262741540),(1649,1400686012485402680),(1651,2988714853098133372944),(1653,106114751766686),(1656,93694961032856553415655449),(1657,9076761955202013356184),(1658,32040260867454665727688722),(1659,46734747590685),(1660,4501491993328126410812),(1661,8560320698775344881828),(1662,16624427273292065200537604),(1663,186925231865941),(1665,186923486978130),(1666,3800475185030400983044),(1667,13208364209366676987945),(1668,9187383881097264046233),(1671,32644834507279763577151561),(1673,1112510068736827588),(1674,160950341060645181805954252808),(1676,1711434935120134173),(1677,208913719320605),(1678,13423091849),(1679,139652339515511),(1681,31133566520765789206003734),(1683,10330428913094729293832),(1685,10330568525234946908168),(1687,206716307046487),(1688,1720444884563509310),(1690,12618104424505784590406),(1691,8560194570494699421841),(1692,11341758492),(1693,7261394823392441142178132672167959),(1695,9224389968582155886770),(1697,4501550554417402970168),(1698,572023679304040504),(1699,12618104419007823659030),(1701,1531291499445788740),(1703,9187509982984530083992),(1704,140200551833744),(1705,77380661294717442215755945),(1707,9076653868811560542377),(1708,186923151450197),(1709,1523835),(1711,117659958976631),(1712,846786653392981542073696444455),(1713,38083524784860919274651664),(1714,1253404),(1715,208915732856892),(1716,14294720573),(1717,1058448727910678691),(1719,4686017983609156632632),(1721,13872496543862459277368),(1722,207266130002012),(1723,8191327264457341984921),(1724,549489737779003452),(1727,1873528233459392534),(1728,487326889899282490291595814244302061297734),(1731,9224227824150619988131),(1733,13872496543860580089897),(1735,36876702141796163707904056),(1736,572023680378044472),(1737,8449410519962276364451),(1738,125352446599209),(1740,99135643833548586854195208),(1741,7121204412059384684677),(1742,32040076422541273759055902),(1756,12617883811),(1758,1153058409375523017),(1759,1327261),(1760,186923151433747),(1761,742796666782169733297973993489),(1763,732891937394475107832152924165),(1765,38387305919409498479771664),(1766,292183168932578194416992460808),(1769,1531278305306255428),(1771,108203214751036998446268454),(1772,13208332683067693391913),(1773,3763460089245669244944),(1774,38387305919409498815537198),(1777,12986944728737324965905),(1779,12617965732),(1780,116559172567192),(1782,7140250009032021575734879205171229),(1783,1531277205324840989),(1784,1148554807130562720),(1786,292180146544188138353286365192),(1787,886468435086361993005005873190),(1789,117658348617879),(1790,9076761955202617360536),(1793,107598382910851810972770345),(1795,8782892480192695123028996668989448),(1796,250093207523047756379608817689),(1797,4353868500592927227964),(1798,3911115112128210075664),(1800,1783495275789672464),(1802,140754200363191),(1803,9445602263833748283552),(1805,105564995911839),(1809,1535758260936818696),(1811,1121531562716487881),(1821,29016581061176261829951504),(1824,1121506819476275264),(1826,59489240908062784699889769356160589865),(1828,96716463916148333211934761),(1829,96716463916148333211803673),(1830,89467041551042968243478564),(1832,257520847316024669460018413585),(1835,13134550210374361522217),(1836,1531283802864394317),(1839,12986944727639021322271),(1841,732891938021731961982089986073),(1843,10872922258),(1844,89464347826477860678582277),(1845,96717644530287048760156189),(1847,13134568226422339739683),(1848,1765480877145907216),(1850,6937193208378928433816684970303570),(1851,12618117933655130808342),(1853,96717644530288698296041497),(1857,140200686051494),(1859,93696104717478324525588505),(1860,36573843402989816248475670),(1861,89464347826477860678557704),(1863,12986944727637813633041),(1865,732891939054749633958316810245),(1866,1062975419295498403),(1867,125909316288644),(1869,4501460470879513813052),(1870,3689546993468761587716),(1871,732891937394538163725098360867),(1872,8052849504587070771455789512204306),(1874,1148542164492017842),(1876,14093884496544365551703),(1877,968374536876777616),(1879,125905154703388),(1881,12953559068),(1883,11806208975237974171680),(1884,1711453628495732801),(1885,106115556016156),(1886,84628386293606159665537032),(1887,15369511069),(1888,36876074875930963876356137),(1890,12684861484),(1891,12683935772),(1893,11806208974137992618001),(1894,114851273619632348413141022),(1896,10330428909796194394120),(1897,9261296970277639069883),(1898,12482781245),(1899,732891939128536614101915607048),(1900,9261373532570816012486),(1901,96718751334932021089001513),(1902,9408663734191557648528),(1903,8782540868951955669640180626825224),(1904,869298644414054428),(1905,13221773458),(1907,32644391623271515160969248),(1909,216057726263300),(1911,93696104717478324525719593),(1912,11437553315291882373142),(1913,7969961830873688367257),(1914,3911101602428839280644),(1916,93696436957031684236566569),(1917,10330428905398617710597),(1920,7261870194180952373618037546737705),(1922,71284841281583696477548920409071812633),(1923,179777265418316),(1926,3173164278886158188548),(1927,7261360160768445546277880891457540),(1928,1121518367436087494),(1930,96717644530288698296041503),(1932,102266796204086),(1935,4501550554418208538684),(1938,23386178475116391508501625372891050633044603117576),(1942,1544765460661346326),(1943,292182262238213483445178540054),(1945,14295515282),(1946,1745058),(1947,1327257),(1948,103064136134869929519628313),(1953,14647093138680357363716),(1955,13134550210374361784388),(1956,74356907868128918665347224),(1961,14093884494345342271579),(1965,990910679707459780),(1967,688152),(1971,11806208975238511067181),(1972,106115154419876),(1973,4686017983607210352669),(1976,240189082819596848264777154576),(1977,1044961022799282245),(1978,4501550554418477072476),(1979,544994935519862876),(1982,71284841293963399286833977059124183065),(1983,136903627710633),(1984,63309473306874201240126078047389745177),(1986,1585320401456832537),(1992,549492486692315196),(1993,1121531562716471497),(1994,1121531561441304745),(1995,314468809833462620075262853136),(1996,38387305887873854989656080),(1997,136904768676053),(1998,1153058410315161769),(1999,1153058409173934249),(2000,9445602261084298027165),(2002,96717644530287598515855377),(2005,33551602663468981058895918),(2006,208913316675613),(2007,1121531562515169449),(2008,11611177117),(2009,140204444418241),(2012,973114566983012863045458378756),(2017,136903694557286),(2019,9187446939738518765720),(2023,16624611794784794387357705),(2027,257522661221276436268543426585),(2030,6288240259219358690059783952867350),(2039,105565330546713),(2040,208914390417453),(2046,1693419987257458729),(2049,299617156655915653387992219684),(2050,792726454156722215),(2051,12987079838376621506589),(2052,36573991008492344140259364),(2053,107606942218118060183298121),(2054,208914390753340),(2055,229255422902357),(2056,15369470115),(2058,567044848352589449061510848568),(2061,125905424130194),(2063,4501442454830058831901),(2064,1044928033423917201),(2065,186922815889437),(2067,972865490711134341),(2071,10330613570577740668953),(2073,8560194579840548241553),(2075,100059920670745),(2076,3800421132487614603289),(2077,7932969247040450445456),(2078,16712130686),(2079,1715889051892105224),(2080,102260286308381),(2082,549485889286799389),(2083,11006386237),(2085,141303955857534),(2086,1022576860345939322526419591223),(2090,1107989974220087459),(2091,141303955308608),(2094,1711437684167680045),(2095,70124781871093701105991844),(2097,1744924),(2098,3984933613069609967641),(2099,1107991623756079270),(2101,12550742060),(2106,206716306907192),(2108,534854781218009700555769921681),(2109,208923114831932),(2119,74659729681894429093560452),(2120,972865490711109768),(2122,12953395357),(2124,14610258191279034998814),(2127,549486988999753757),(2129,1693419987324641321),(2133,25993897577256564964868112),(2137,6715371514091954159641),(2138,7379517314305567694857),(2140,84628386293598462681464849),(2141,7748194942241507995822901554790476),(2142,186923486978116),(2144,186931137445973),(2149,136903761911961),(2150,125357748199465),(2152,69218973125754597615673480),(2155,11437427216151650689062),(2157,9150611997834485768276),(2161,117112149655684),(2163,1711427237196562461),(2165,9187478466035421749398),(2166,103367511472574634396368969),(2167,886400735498763035597200678959),(2169,96718529974003136775774256),(2173,756693258285949060),(2174,7140274776597630169522229465055262),(2175,9076816020391130185906),(2180,15053110669932885622814),(2181,117659958960231),(2182,14362787959),(2184,14362271847),(2187,140204578652364),(2188,12214788199),(2191,100609542119447),(2193,109959283810345),(2198,9224480048271284650147),(2199,1053968221517553861),(2200,9224480046622352752787),(2202,125357748330601),(2215,141304358969440),(2216,8560320698774472695972),(2219,17047404663),(2227,10872889490),(2228,1720480069539602519),(2232,176479737282616),(2233,11806353092076257083421),(2242,567611260901229255546937271588107264933904),(2244,96718529974003135836135456),(2245,96717644530288698027515933),(2246,732891031327407791653662302216),(2247,549492487161913373),(2249,1693419988264460329),(2256,96718529973994889230417949),(2261,12617851033),(2262,92369245077544),(2265,9076798002144061472851),(2268,12550774941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478386 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d62f188ef0f41 0x1de40208cd70772 0x1065208a450682 0xc9431884091215) (w 0x27e2318c32d174a 0x14ac1ef83d12082 0x187c4ce490b8082 0x335c4f287a10c3f)) (q (w 0x290429587790682 0x290420e890b0082 0x8548198a6e8083 0x2fbc36286cd13ca) (w 0x27e43e0815c9217 0x157c2ae865d14a2 0x11641ef86971626 0x2745d086730772))) (q (q (w 0x408413f82530132 0x105c20e87791036 0x242c5f7832d083e 0x150c4d34099842a) (w 0x1c5c1c0409d8f4e 0x17b456a885b0aa2 0x206e00789dc8703 0x1a941b7490b8192)) (q (w 0x14ac0738b0b0ada 0x1a964978aeb0efa 0x385a2e5c5cb21fd 0xd943564a459f42) (w 0x1f44d44a5b8eb2 0x2a4e1c68cdc9353 0x129a532c24514c9 0x2a965458245199e)))) (q (q (q (w 0x2d7a349c4870d25 0x169c3d94ab58336 0x16fe3f385be9577 0x25223f3c8f31221) (w 0x1e6c3b948fd91fa 0x17ec2254ae38682 0x2bf64b18ae095f3 0x2ac247fc8ff1311)) (q (w 0x2aa24c4c5390be6 0x25ea57fc395188a 0xccc07c9027017e 0x2a342c78ccb0682) (w 0x3e45d6497b8ef6 0x25ec54681cb0682 0x29923bac7750ef6 0x189c402497b8f36))) (q (q (w 0x2b1c68d4a658f2a 0x113404783c0958f 0x2bac56b8c7312b2 0xfa44cd89a702c2) (w 0x58619b877d0f46 0xdaa1e0c50b0281 0xcdc1c4897716d6 0xd2c1274959845a)) (q (w 0x71c2334b0386ee 0x2fc0668a5c961b 0x33f258dc3d1162f 0x2f340fc830f062e) (w 0x8b401d89770172 0x2ca63908bd6964b 0x31e2464c9211191 0x103410a86e116ee))))) (q (q (q (q (w 0x2cee61887ea9243 0x2cfe0de81cf00fd 0x31125a0c3cb1991 0xefc0b04b4b871a) (w 0xf8e1f18a4482c3 0x29163be838b1591 0x2d363be838b0f45 0xb8416c809702f5)) (q (w 0x189c2bb409788d6 0x33ac5f7846282f7 0x3eb2170c1bd039e 0xfb478a4b55878a) (w 0x11940de8ba496af 0x4c45674b5d88c6 0x73c2354b61825a 0x2d8e2108bef174a))) (q (q (w 0x3741aa900506e5 0xf9c22b8455024e 0x45c5d2846888af 0x2e8445540f781ee) (w 0x5dc3e983ad18b6 0x118c2328ba517c2 0xec79241778686 0x2da62d187b696cb)) (q (w 0x3a42b64b6b8dde 0x40343a987bf19ea 0xf2439086850fb6 0x127436386610ef2) (w 0x7fc23b868896df 0x16861e685a096e7 0x2f6a565c3c31595 0x1ddc43d4b778682)))) (q (q (q (w 0x34c41148faa96f3 0x1eec3bb836b0fda 0x2e1620983ae9703 0x874035853f01b5) (w 0x1b746f390110d22 0x24d432488068a7f 0xbee20e82fb0612 0x192634e89cb1749)) (q (w 0x1b343c0849d0041 0x28bc0788a868043 0x5c417980248d23 0x1a762f68550804b) (w 0x17d23c0c6d32015 0x30bc1f545f58bca 0x1aa43f9817105e6 0x24245fc8d4717ca))) (q (q (w 0x269449789691746 0x1984239899b133a 0xe340314935893a 0x2a1e5618aca9397) (w 0x2b0e1f4833715d9 0x205640a86cd02b9 0x1e7420c8d572075 0x1bf437d80209597)) (q (w 0xc8480d905e8043 0x2984486853b05fe 0x28fc4bd86e1050a 0x2ef2142c79b048a) (w 0xd1c55642ff8dda 0x103435d490d8ee2 0x371a576c6dd147f 0x172430141fd83fa)))))) (q (q (q (q (q (w 0x1fc14a850d075a 0x6f40e78ceb0826 0x1a6214ac3d30bfe 0x1544236840d0036) (w 0x18f4568401b95aa 0x39bc3ec87510d0a 0x89442844138ba2 0x209433281f50672)) (q (w 0x11f46e9863c83eb 0xa3c176836a8b93 0x22b40fa81dd044a 0x1c7c2708911159e) (w 0x2bd42e88ba30826 0x33f447d8ad283bb 0x7d607380e3104e 0x22d2147c3472261))) (q (q (w 0x4946f8436b848a 0x13860b88d9c824b 0x118c1d687d31155 0xf7401643b18762) (w 0x180e18d8ed6805b 0xc7a31ec60f19b5 0x18fa332c26d02b2 0x21c32147d38122)) (q (w 0x1df46164085810a 0x21468d689c8810f 0x316c4e78d1b0a79 0x22ae06889d1157e) (w 0x3241dc8c3d13dd 0x214445589d52356 0xe3421a89bf15ea 0x214604383870716)))) (q (q (q (w 0xe3406280bf13a9 0x2412428c851010e 0x2144043904d1246 0x1a8c75440878f76) (w 0x34ec27f46a38ea2 0x1d5c351856889ff 0x15a65a3892f0c1e 0x15aa27fc4ff06dd)) (q (w 0x284a1b1c75b06c6 0x2f3441048518dc2 0x986130831f03f2 0x1902455c40d0d29) (w 0x85c31747d38fa6 0x18be4188b32842f 0x18fa418c3250371 0x24bc4ab856f0966))) (q (q (w 0x1bec28991848967 0x378c6c8863f028e 0x183c2f48b05187a 0x2d7a0a3caf50f76) (w 0x6bc28980e718c6 0x19043e9863f0df6 0xfd4307877d1b22 0x6be0438405080e)) (q (w 0xf62456cee1148d 0xa421ecc8ad07a2 0x24bc4ab81af0bc6 0xe2c612899b134a) (w 0xf641f381771426 0x21c1fa8a5f07fe 0x1f8c3cf863913f2 0x6be04383ff14a2))))) (q (q (q (q (w 0x284c4e0838b0285 0x297c52881770426 0x1f8c3cf86390efa 0xf641f3860f035e) (w 0x50e04383ff07ea 0x283a0bbc28313c5 0x316c5988b450b42 0x84a0d7ca051406)) (q (w 0x26945a38957028e 0x30940a3c99b133a 0x183c3be81af0716 0x101420383ff07ea) (w 0x3141dd8143010e 0xd7425941af94fa 0x3dac0ae89ad136e 0x28743dd85e9187a))) (q (q (w 0x183c3be83d107ae 0xee40a1808707ea 0xa0e04383ff14a2 0x51e30781470f49) (w 0x4134491894f1bd9 0x1eec307852b0e62 0xa0c0d743d98bd2 0x1df40a1814707b2)) (q (w 0x50e0438405080e 0x26b43ec84f119cd 0x13c46ba41478f76 0x246c34f85190f42) (w 0x15bc10988371bb6 0x18fc0a3892f168e 0x17a43dd860f0fa6 0x128447f873a828f)))) (q (q (q (w 0x1f643d086fb0d3e 0x2bd459e856f0426 0x25444a9892f168e 0x1eec2f48147129e) (w 0x1014203877d0c1e 0x51e043835d0286 0x15a434f86a709fd 0x2bac20284071bb6)) (q (w 0x183c497836312d2 0x14642788d90835f 0x20dc48d863f0286 0x10144d289570fa6) (w 0x183c3be81470f4a 0x51e2f48087080e 0x75c11a81f91041 0x1bec3ed83cf0586))) (q (q (w 0x235449b889b0e0a 0x1a9c25088f91202 0x75e2b5836f0a66 0x1a8c3808f070941) (w 0x17640eb85651112 0x1f4c042863d0bce 0x10141ff83f5035e 0x2bac3dd81470286)) (q (w 0x267457a89a7116e 0x24bc1b189a512ae 0x266c5a38213010e 0x2163be860f0f4a) (w 0x27ba0a1c53d13a9 0x15c20d7c29101a2 0x2d2c042899b125e 0x6bc0a1838d01ce))))))) (q (q (q (q (q (q (w 0x2140394147828e 0x39da039c60f028e 0x14ac039835d0c46 0x1ce043860f028e) (w 0x2222042c3f50ba5 0x44a0a3c7c30e02 0xec18783171c76 0x10141b441138bae)) (q (w 0x4447ee8fcf04b2 0x198454d41138226 0x1a843cc8a3e835f 0x75e11086c50e66) (w 0x1492109c2c713b9 0x8d60a086571736 0x1fa12cc52300fd 0x2c120ddc1cb0376))) (q (q (w 0x33c254428382e6 0x1241858eaa819f 0x28bc53082f7094e 0xa46545869112f6) (w 0x2a22161d1350d9a 0x1dec57382450666 0x124167435d8ef2 0x2852167c277023a)) (q (w 0x2fc55f43638682 0x9dc0248362879f 0xd8e122837f079e 0x111a014c0291659) (w 0x166c53e437f8bda 0xf663cf8c0d0c72 0x3208dc3410236 0x3745d980c7017a)))) (q (q (q (w 0x1de424e8d4713f2 0x2a2405ec92f06c6 0x2bd45548d670bda 0xb0c3d0899b133a) (w 0x32bc1dc83630ef2 0x15142d5881114de 0x1164657879f0236 0x1e7c31c40c78682)) (q (w 0x46c0208a7c8237 0xd64063859f1736 0x107431c404186c6 0x1043cf811f08c2) (w 0xcb476e8638818f 0x31e3cf8341018e 0x29bc54490230179 0x1e844cd899d15aa))) (q (q (w 0x2f61b1877913ca 0x1d8405e8c05211d 0x3d45f4827307b2 0x2e9419681ed08b6) (w 0x166c5cd858f0682 0x335c37840bd818e 0x118420c804904fe 0x1040638b9b017a)) (q (w 0x47c1a083630f3e 0xddc09082768083 0x169c55340bd83da 0x3042d540c78082) (w 0x32bc063837b0f22 0x2f605e823d0682 0x2e9413f87ad154d 0x10405e80f50242))))) (q (q (q (q (w 0x31e11e8f36817b 0x106422d804904ee 0x16a455340bd817a 0xdda020c041017a) (w 0x9dc02484190232 0x8f455c40bd83da 0x9040dc8041204e 0x8f48b34041817a)) (q (w 0x10605e804101e2 0x74a05ec8310239 0x22141678ba508aa 0x2e72020c041017a) (w 0x29cc54d40bd809e 0x10207aca6f14fa 0x1b246584041818e 0x20409540c78cc2))) (q (q (w 0x1061e780408233 0x20a08dc6cd14dd 0x2a22041c7970b4e 0xdd45d6411d87ee) (w 0x3e4813809f0396 0x2a242c7811d0f3a 0x1240e58126813f 0x6242548d76823f)) (q (w 0x47c5d6807f017a 0x2cb41998241048a 0x1e7407c858f013e 0x2ae204fc11d1512) (w 0x2a243ce80f91776 0x237448f40f9819a 0x47e399812e823b 0x1b0a090c01f1551)))) (q (q (q (w 0x9f4151412b894e 0x2e9469b412f8cee 0x16fa0dcc41b0832 0x40fc61e41cb8b06) (w 0x1c8435941d3833e 0x90659f846883db 0x2edc40387cf0c65 0x204412042a3883a)) (q (w 0xb0e376827e8483 0xa1c43f88d31851 0x13cc3ef42878e6a 0x23344b189ad0d0a) (w 0x39c29a42cf91a2 0x168c54a40ab8156 0x144c0198ace8667 0x12f426086690cce))) (q (q (w 0x241c69a86ad01d2 0x24a44978969055e 0x1e2429585491246 0xce368849d045a) (w 0x34d435680e91a09 0x1e244978969055e 0x1f341db874486c7 0x107443688070ed6)) (q (w 0xdde2cc8b7486eb 0x40e44f4859914ed 0xede12a8563095a 0x26ba1e7c30d07a9) (w 0x1c2c4ff43d58b3a 0x103435c8a211506 0x101662d8a5087b3 0xbfa22cc6e91f25)))))) (q (q (q (q (q (w 0x1d1462b445b8ce6 0x129c0808a8b030e 0xbfc0c083db0a6e 0x81c11e8d6b10b2) (w 0x8ca1edc00b0ce6 0x118635486ad05e6 0x902259c5831eb5 0xd2c89644ff974a)) (q (w 0x91437381b88697 0x5e60bc84628373 0x14f636c83951cc5 0x11aa2b2c5eb1cb1) (w 0x1b3c58f4569838e 0xc34136459b8efa 0x14bc7a389548b3f 0x1efc48845a18eae))) (q (q (w 0x62431945ab8f7a 0x1dca2dfc8011006 0x350a2e9c673069e 0x65c72f46238bd2) (w 0xb0e02782c2832f 0x21da0b0c38702c1 0x452319c8e7167a 0x2bea00ac47f002a)) (q (w 0x165c4c441158e06 0x1efc2ec8d428c7b 0x1a7e38b88408d23 0x195c32e862b04b1) (w 0x17a45df4259967e 0x29945148bee8d43 0x13a2351c58b0c4e 0x1d8c33546a78a3a)))) (q (q (q (w 0x6fe2ce81be8dcf 0x257a103c20708b5 0x160c36d47018f8e 0x260c30689368db7) (w 0xbcc6e5873d07d6 0x1c0e3308dd70d52 0x12bc34482bd02a1 0x198436987790e06)) (q (w 0x191432087230e36 0x269c43e81a5078e 0x266c4b4899d1746 0x1e844d289571d1e) (w 0xaf62ed87790da6 0x43ba178c2f10465 0x3e40bb45db85ea 0x14b456740f98286))) (q (q (w 0x26720bbc5490a5e 0x1b4c3bc87a1192a 0x5c4876452d8cc2 0x226429980770ada) (w 0x1aa4179846116f6 0x11820b8c779093a 0x30e428f81f7112a 0x2b843908c530792)) (q (w 0x2f943548d3505e6 0x269c56b892f093a 0x25a44ce8af51746 0x1b4c3bc87a11336) (w 0xbce29684710cc2 0xf2447684850fe1 0xa9433d872120ba 0x147e4299108890b))))) (q (q (q (q (w 0x6b60cc81ad1095 0xfcc32184af08c1 0x16c4321468982e6 0x1c8e74785170b63) (w 0x1cf64c28e110e79 0x12bc58581db1bad 0x190432185b50b66 0x25a4330860d0d12)) (q (w 0x1e844d289571336 0x1182306c7790da6 0x12bc5858dd703b6 0xfd432086430b66) (w 0x18341f587e90fca 0x266c4b4873d112a 0x255c39184df0cc2 0x1de436987a1134a))) (q (q (w 0x14b423884848c1b 0x1e84242c99d15ea 0x3d4a344c7790da6 0x16d431f460b8c16) (w 0x3bac11945b58b76 0x16cc31f41db83b6 0xe444d045b38b72 0x1ef449b45b9862a)) (q (w 0xaac7f845b58b6a 0xaae38d87091872 0x76c58585b3126e 0x267457a8ba3167a) (w 0x12c42dc86ab08ee 0x12bc2da89a7114e 0x14b423886890d52 0x255c330899b12d2)))) (q (q (q (w 0x1de436987a1134a 0x2cf433082aa83b7 0x1e844ce8af51746 0x16c432242ab8ef2) (w 0x16c40cc90988b63 0x225444d82ab122e 0x26944ab85b503b6 0x1a2435484af08e2)) (q (w 0x14b44cd89690cc2 0x6663bc86d30f42 0x31ac62981f70465 0x6b42d887210792) (w 0x12c42dc81991126 0x1a2435486ab095e 0x2e8c4d388a715ae 0x26944ab899d15ea))) (q (q (w 0x1de43d0899b12d2 0x14b423886610da6 0xe1c49f8a368333 0x3adc0d58f6701f2) (w 0x19844cd89690bb6 0x11cc17981990622 0x1e844d38ad70a5a 0x9a207cc7790da6)) (q (w 0x3e40fd83910456 0x269c45381990622 0x3e63bc86d30f42 0x124432184af0d51) (w 0x1645af8f9902e6 0x260c17881d9057e 0x1c6c15e89371126 0x26745d188b71872)))))))) (q (q (q (q (q (q (q (w 0x14b423889a512ae 0x113c2ed8c0b2342 0xf1c0d289a715ae 0x1e844cd896901f2) (w 0x66636987790cc2 0x7dc11988951295 0x267457a81990d06 0x176c60591a10a5a)) (q (w 0x6944d38ad7089e 0x266c4b480f9078e 0x1b4c3bc86610f42 0x5cc3f4851e8333) (w 0x12c43068643012a 0x375c5f286ab095e 0x255c22785db0332 0x19844cd8969134a))) (q (q (w 0x269c56b91a10a5a 0x6943bc86d30f42 0x24da04ac0f9078e 0xc442424199822a) (w 0x1de436987a1012a 0x12bc2f48644812b 0x25a433080950d52 0x14b44d289571336)) (q (w 0x1b4c3d080f9034a 0x1b4c5b940958ef2 0x27247798a0881f3 0x2d0c4ea41d99416) (w 0x1bc453641db813e 0x76c4ea8f35047a 0x12a433d81d9013e 0x76e3bc87a083b3)))) (q (q (q (w 0xaae4e680d1146d 0xaf64ea858313ad 0xaf404f858f1415 0xe1c1c982ab03b2) (w 0x1b4c43d409f8f3e 0x2c620eccaa90ef2 0x189c53e82ab8b06 0x12b425481d90f2a)) (q (w 0x462404f8a89012a 0x12b40ed89a715ae 0x330204ac0950da6 0x1e844ce8ba30e42) (w 0x2563bc86d3012a 0x27e2a2896d1269 0x5c20ecc39302c5 0x1c8463581f716de))) (q (q (w 0x24bc0ec88eb0632 0x198407c8be515ea 0x4624369809f14fa 0x269c4ce8ba315ae) (w 0x1de44b0899b12d2 0x1f9c2414095812a 0x3e629b86da813f 0x1fa0b8c8130ad1)) (q (w 0x11ac21b818505fa 0x9bc706418588ca 0x55635085e302aa 0x1eec2f181fb0a41) (w 0x3704476841283b3 0x178c56a8ba315ea 0xa8651482a083b7 0xaf62f481a51dcd))))) (q (q (q (q (w 0x23945758af51835 0xf4c51542bf91c6 0x26e441c902e85e3 0x3032179cb5f201a) (w 0x107403e81871606 0x104e288814087a7 0x2fe2241c62b09fd 0x127449789691b02)) (q (w 0x16842a444858f0a 0x2e8c65a85a08923 0x2d64262890315aa 0x13fe01d86d708e6) (w 0x2b545d18cb50921 0x3ee2248c6d708e6 0x1e0c2038e7115ba 0x147e38586b88a23))) (q (q (w 0x9165528245144d 0x99c236822502ed 0x1c9415b82bb1486 0x1f643ee87170e3a) (w 0x227449189ad181e 0x2f2c3f741778076 0x30a2133c7770c32 0x2d32290c33707fe)) (q (w 0x2b5c5c5452d9336 0x1c9438e89a70d22 0xf243be88090f4a 0x1d4c6b081a68ad3) (w 0x16ce24e877d0ea2 0x3eb433a90e7122d 0xf247f881b110a6 0x11a20d8cf670632)))) (q (q (q (w 0x2f1a2dac1cd1022 0x385a2dcc77712f2 0x204c1ee8b750c9a 0x196c26887b68b77) (w 0x27742d3812700aa 0xc9c2328ceb0312 0xa2c0c28c7108d6 0x225a02ac3dd122a)) (q (w 0x17fc02a412787ba 0x3ce48114055824e 0x27e45098a890712 0x29046df8a51066e) (w 0x11941f389150852 0x29f46dc846b064e 0x1561ee8e1700aa 0x154093cdbf0bfd))) (q (q (w 0xf7425c83dd1b72 0x6161ee84b880ab 0x2ed20c4c95914dd 0x282c5038a0f0a56) (w 0xc9c0c48a40864f 0x14ac19b85888313 0x275c4e689d913a6 0x300c16e87170312)) (q (w 0x864091849900e2 0x1f1c28681f1041e 0xf9c181835710de 0x118c3b2878d207a) (w 0x294468f8ceb0f66 0x73c59f864f0c9a 0x16ec21482e1037a 0x7040ad85ff052a)))))) (q (q (q (q (q (w 0x175402a818514fa 0x36e4093405587ba 0x1544098f3507ba 0x27c202ac3dd1b72) (w 0x6ac1c28ac3067a 0x49e85a8a008247 0x56e10482191639 0x352091c1231481)) (q (w 0x1f4479a8297027e 0x4fe1a183d701b2 0x58a0c2c05514bd 0x6263cf81850692) (w 0x6f61a587cf1099 0x27220c4c1891425 0x56c7d841c183be 0x27fc57a907a839f))) (q (q (w 0xfa473582bf11ca 0x6f479a4295877e 0xa54520855f0aae 0x40f409f8a510baa) (w 0x20820dec79f003e 0x4b4362822103fa 0x5345f381d506f2 0x156c79a83e71096)) (q (w 0x3e947258e7b1c92 0x2b5c43e88a70682 0x1f7419e89b91482 0xefc3e081bd1536) (w 0x58c0d5838f13f2 0x4fc5288189039e 0x7c81e815b0baa 0x48209fc79f030a)))) (q (q (q (w 0x424483c41218f3e 0x121c26c85270392 0x1bbc2d48d09009e 0x61633b800c82b7) (w 0x84a0c4ca1b2199 0x28aa0c4c18903a2 0x1b1447b413f827e 0x72611685fa837b)) (q (w 0x39c53e8d691a29 0x7244ee800f0356 0x6f452f8189229e 0x29bc12f825b04ba) (w 0x6261168a9b0dae 0x16443b687f90d79 0x2a246de84c3094a 0x1b5c53787930312))) (q (q (w 0x88411686c51536 0x18941504189954e 0x12a0dec8110f9e 0x297a025c65b0c56) (w 0x7263628aa711ee 0x206a0e7c20b1455 0x1b141268a7d2196 0x62420686bf0f6a)) (q (w 0x8b43c982210d8a 0x12c26d41898392 0x2e6c0dd84870a3a 0x6260c48aa68097) (w 0x7260738e231ab1 0x1eec0cf860f203d 0xffc1e1874283a3 0x82e3c68cba83fb))))) (q (q (q (q (w 0x2774105844b2199 0x1b14116835904aa 0x2d4c4ee420b954e 0x82c116878d0d8a) (w 0x7c52f420b954e 0x624150caa9052b 0x2a9c11683d485bb 0x9341ec90cc85c3)) (q (w 0xb843c686c504aa 0x8b4553818906b2 0x317c05983ac85c3 0x24f4099821d001a) (w 0x29441f383d118b6 0xc0e3c186c10fda 0x5dc6548eaf194d 0x20e456a8447201e))) (q (q (w 0xc0c4e289bf168e 0x412c46b85e30f76 0x1034576856303ae 0xd6412a90cd14ee) (w 0xb84105825d0442 0x1b1416e87b11026 0x5de1168aa70f1a 0x1ed40bb85911511)) (q (w 0x8b4553878d0d8a 0x37d40d48dda83af 0x183c2958dcd1e5e 0x97411481d701ce) (w 0x1ec4409820b04be 0x5dc2c88d1f095a 0x1e3436282dd0f6a 0x6241ac822d154e)))) (q (q (q (w 0x2a342f181c883af 0x9740bb859103ae 0x1ed4105818904be 0x1e3436287b11026) (w 0x29f455382dd045a 0x1b6446b417785c2 0x3654110822d02ee 0x1294542418982ee)) (q (w 0x260a0e4c6d514d6 0x22240a3873b0cda 0x1df41b383650fda 0x86c51541478f76) (w 0xc141dc8b8483af 0x1be437e87470fb6 0x1fb41b08b0b0cda 0x1ccc3b2875f0102))) (q (q (w 0x1af435f88f91bb6 0x294424d84a10c32 0x51c60f8d4711ea 0x2bac4978b4715ea) (w 0x1eec622899b133a 0x14ac3be82211552 0xac2a084e88417 0x21d44558a43141a)) (q (w 0x2cc434b402b881a 0x97e0de8541098e 0x408c16ec0c313f1 0x13a428386971662) (w 0x1e4c206802b04be 0x283428183c08057 0x2b5401587ff1582 0x2cfc40887411262))))))) (q (q (q (q (q (q (w 0x6f4274402b881e 0x6d44ee804b1736 0x1e4c52f88110056 0x1e92015c40f0e82) (w 0x1afc35d802b0c3e 0x8a452f820b0f26 0x1b5436c877d044a 0xd4453e852b081a)) (q (w 0x8b4362825d2246 0xae0bb81890442 0xd9c0a5890b13f1 0x24bc35f849b1a8e) (w 0x1e94554899b0f26 0x29f4295802b0006 0x884206912306a2 0x96c12e86c5045a))) (q (q (w 0x36540c481770efa 0x2cec3d0402b82ee 0x162c3138a288097 0x5de1e684dc8297) (w 0xf2c2f482bf22e5 0x6f63948a2a8313 0x2df2105c5971561 0x2bd456a84791a96)) (q (w 0x87436f8c8284b7 0x97e1eb842a84bb 0x21da15fc21522a1 0x1134879808f05ca) (w 0xfa41c383bf0c66 0x2d8c5ae42e1866e 0x2cbc72242e59022 0x400a181c969168e)))) (q (q (q (w 0x3c3215dc2bb056e 0x331a182c0b91cd2 0x228a193c9691336 0xd2e367838b0efa) (w 0x26aa1b0c08f1355 0x2c941b08981088a 0x229c41c86cf0716 0x3b421b2c2e901c6)) (q (w 0x24044108853005e 0x20e41b2849f11f2 0x229c18282e901c6 0x19a41c586cf045a) (w 0x2c242cd86af1e02 0x269c5758969105a 0x1b3c1c5877d1336 0x1df43d389dd045a))) (q (q (w 0x2c221b2c6cf0716 0x1df4073832719c6 0xd9411686cf0716 0xe2c031432793ba) (w 0x3e9427c8b5e80c7 0xd9621186910fba 0xc9c0688d0314f1 0x166c3ab899d15aa)) (q (w 0x18c4cd89691a0e 0xe1458b8326870b 0x5747598a5e875b 0x1d44367877d075a) (w 0x18c4cd89690b36 0x22c1748980875b 0x316c52f43c184d2 0x29445638d6487b3))))) (q (q (q (q (w 0x1b3c1c5877d07b2 0xe14515821b064e 0xee452e838487b3 0xc9a1c2c0a7075a) (w 0x4140028385019a 0xe2c575877d064e 0x166c3348759045a 0x7e4031899b12d2)) (q (w 0x22401e400587b2 0x3a42b38821107a 0x4140fc80050f8a 0x255c484892f064e) (w 0x2c243be86af134a 0x25a42cd866915d6 0xeb41ec81591336 0x1b3c116834b00c6))) (q (q (w 0xf0c6b140058716 0xeb41ec8b0902de 0x9a4174877d0116 0x3c04116834b000a) (w 0x2bac1c586cf12d2 0x13f201ec0631336 0x245c6ee84b10bce 0x1cc305804b093e)) (q (w 0xad44298901007a 0x9a404582e9056e 0xeb41ec8159000a 0x1abc5a389a30696) (w 0x8b4584816f0efa 0x2bac1c586cf1e02 0x25a42cd86670ea2 0x190a002c0631336)))) (q (q (q (w 0x23f424f403da1fa 0x180c0468039007a 0x425a885c8097 0x240401e8707093e) (w 0x214c4a48861111e 0x8b4025884f00ee 0x39a444682008003 0x422281ad04d2)) (q (w 0x61f883f5045a 0x41400083c906c9 0x269c56b834b064e 0x26944ab899d15ea) (w 0x5bc3be86af1a0e 0x1d443ac822d1612 0xfc42cd86670cd2 0x1b3c4b48f01000a))) (q (q (w 0x18c4cd8aeb0716 0x209404488268003 0x170a025ce6904da 0x12c18d8445106e) (w 0x43e280e90ace 0x5bc334800507e2 0x2c242cd86af1e02 0x24bc4b4890912ae)) (q (w 0x18c4cd89a515d6 0x1b3c1c5877d0696 0x1df46714001845a 0x14b2002c6cf0716) (w 0xe2c780804b92d2 0x28aa044c0050d9e 0x12c683408d909a 0x408c4fc404b8d9e)))))) (q (q (q (q (q (w 0x1e9c4ce8ad50192 0xe2c36780d114fa 0x3a654483270efa 0x1f421089a90481) (w 0x2aac181899a80fb 0x1df455480050f76 0x3a42c786cf0716 0x29420b7c3270002)) (q (w 0x14045608a65082e 0x297c0e6865b0cae 0x5bc31383270b1e 0x9a20d6c00101d2) (w 0xe743ef82ad0552 0x231c4678af51066 0xcdc1168c731186 0x16d2100c3c30f82))) (q (q (w 0x8041f38a650812 0xa2c32b8a2b0baa 0xa2e313858f039a 0x15dc06e849b12e9) (w 0x15e2154c7951602 0xc2c3e584310936 0x1da4532880107ce 0xe5c19b828b0552)) (q (w 0x1e542c7822d06b2 0x25a4722428b8c4e 0x6b44ef80051336 0x1b3c1c5877d0516) (w 0x5bc31383270b1e 0x39120b7c00101d2 0x1df431380118022 0x3a42c786cf0716)))) (q (q (q (w 0x6b600283270002 0x1b3c1c5877d0021 0xc9c00080e90b1e 0x2c6c52b4011800a) (w 0x292c5408a7907ea 0x2c4448589fc8517 0x1fac4ce8af5035a 0x181c4b4859b0ea2)) (q (w 0x2d344cd8b470efa 0x40442db42a98d9e 0xa2c1548a6307a2 0x1fac54f8a5301a2) (w 0x25a45a3859b0ea2 0xdbc06e8b4d1336 0x8b4367838b0efa 0x1419380e90b1e))) (q (q (w 0x181c0d6804b0112 0x5bc00080110c96 0x2d3459c859a8003 0x2aa2008c6cf0eb2) (w 0x6b400880011332 0x6116838b000a 0x267457a82891ac9 0x3fc44fa87f0800b)) (q (w 0x27c2008c3c3007e 0x2c3201fc9c701ce 0x18ac675803f07c2 0xfe40888070c4e) (w 0x28ac554873314be 0x2bd414483e70022 0x132c4ce8001000a 0x8b41b789991dde))))) (q (q (q (q (w 0xcdc1c58aeb18e6 0x15ea002c77d1336 0x14dc2c187950c4e 0x1fc2008ca5714b2) (w 0x1f6c3ee86fb0bde 0x12e3e083c516aa 0x3fc442b831707d5 0x4401f8a2b0786)) (q (w 0x12c4ee882d01ce 0x2bd44d388a70e66 0x266477784cb133a 0x37463983fd07ce) (w 0x8b419b8aeb06de 0x43678aa91336 0xe2c575822d1332 0x293c002877d1336))) (q (q (w 0x1b3c5634005800a 0x46002838b0efa 0x9b413588bf04c1 0x6a408380771096) (w 0xfe11686cf0716 0xfec5af85350229 0x3b7a044c3fd066e 0x222074c03519b6)) (q (w 0x20b477780010bb2 0x1df4116836f01ce 0x1407484ef0c82 0xe2c4cd8aeb18e6) (w 0x269c4d28957066e 0xfc32085e30d9e 0x26944ab89a7114e 0xff41b78eef0996)))) (q (q (q (w 0x2bac416833718e6 0xe2c3be822d1336 0x1a5c54d4089800a 0x41e453826b03e2) (w 0x41c01a802f03e9 0x12a42638dd9095a 0x2c042c0816b0936 0x1e5440587670ed2)) (q (w 0x1ccc04486071512 0xf9c77789a70002 0x1b3c4b480dd18e6 0x266c575836f01ce) (w 0x1df4116838b066e 0xec33283a28113 0x1f243828519026a 0x22fc48d887109be))) (q (q (w 0x1dc41b884b07d6 0xcdc32184ef01d2 0x1de11683fd114e 0x662044c08913b9) (w 0x25142f385e30156 0xf432285b1128e 0x24c76f403d81ce 0x1f6437d83eb006a)) (q (w 0xfc03b803d0c76 0x2244f0882d0f82 0x229c46680010022 0x255c4ce8af5134e) (w 0x266477784cb134a 0x2bac63983fd06de 0x266c00283370716 0x163be86cf045a))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c00280111ac9 0x16367838b0efa 0x19e411d829d03dd 0x26446ac8a888023) (w 0xdd4554403d901e 0x12dc25786ac807f 0xee442d906512d6 0x2b7c1108a2b0e2e)) (q (w 0x353c5b6869b0e6e 0x32dc54d86eb042a 0x1d5c2368f7f14de 0x37bc2a88a890e9a) (w 0x204c2f185452046 0x1de4ee800f14be 0x30f452883cd20d5 0x1dc49389b30512))) (q (q (w 0x3c52f88132096 0x32a03bcaa713ba 0x300479a40899efe 0x29bc55f8a9b17ca) (w 0x1d843b280c516e2 0x7142cc8b6b1432 0x148421a82811026 0x231446789191382)) (q (w 0x22454488c3118e 0xb3c77a409387fe 0xe74390801d050e 0x7bc1ee82811456) (w 0x1b2455f8f3506ae 0x3141af822f0cc2 0x71450c87610eca 0x353c54d81d11026)))) (q (q (q (w 0x3bc422f822114de 0x293c1e2809319e2 0x28c1ff87c71ebe 0xcdc53e80891512) (w 0x209a00ed09513f2 0x2ada049c3fb02ea 0x4b429980af1272 0x8bc0a98093104a)) (q (w 0x3f5c0cf8e510462 0x29bc36289dd093a 0x2bcc50c817d1536 0x11440e28f950f62) (w 0x7481e90571552 0xcdc84a910d13f2 0x2a24051843906b2 0xfa00eca7d0112))) (q (q (w 0x1e442b785710c0e 0x6548b48aa8807f 0x3cb401f40939d06 0x277405181c5033e) (w 0x289424e91110082 0x2a243c88f9514de 0x67c31740ab8112 0x412c40985e90ae2)) (q (w 0x28c512849d0156 0x2a243c88f9514de 0x2ae02089dd0112 0x2ae055909513f1) (w 0x2c8c11089c10125 0x2a6c01f829f1a46 0x28647cf81c5093a 0x3e5453784a70146))))) (q (q (q (q (w 0x455c5548a890f22 0x290402080ab02fa 0xf145a8403f8112 0x35c4fc819f0bd2) (w 0x1f1c01f8813053e 0x129c055817d1552 0x1e440208f9513ba 0x29f4044801d1482)) (q (w 0x316c1e889b0803b 0x29f400e8a51007f 0x2a2431b8a40803b 0x390437786211c2a) (w 0x42544fc80770872 0x2263cf801d020a 0x2e2449983dd012d 0x7c438b86051456))) (q (q (w 0x24a456d80c71982 0x10e40448a6f196e 0x42544fc80771432 0x19ec3cf801d020a) (w 0x1fcc01284bc8127 0x241c38f856d0d52 0x24a4687892f12d2 0x127423986c91246)) (q (w 0x14ac6ac80f50026 0x2dac544911114de 0x19842f680930852 0x1dc50c85450cf6) (w 0x74082909513f2 0x2245b540138f3e 0x1dc0098a9b161e 0x1e7c082909513f2)))) (q (q (q (w 0x296c3584013803a 0x24bc4b48a510ada 0x15240f8892318b6 0x198423986c9176a) (w 0x2a2454d852b093a 0x264488c8a6f161e 0x1045208a1916fe 0x42544fc85ed13ba)) (q (w 0x1012012c01d0026 0x26cc063828903e2 0x1544494892715b6 0x3cda03bc4730bda) (w 0x27747e190cb0a12 0xee430a40898026 0x100410a8a890e6e 0x29bc03b8a9b0dd6))) (q (q (w 0x10e484a89f90a8a 0x22400e801313ba 0x12ac0ad4025804a 0x2240128f7f05a6) (w 0x4c4ee80410a8a 0xac45854025803a 0x15240f8892318b6 0x33443dd84730cc2)) (q (w 0x29bc5548a9b0a56 0x3f0c5b88a892222 0x204c2148b6b1f66 0x29042f680250b4e) (w 0x277484a89f90082 0x1c0a009c01d0026 0x1ee43f985d116fa 0x121448389b317f2)))))) (q (q (q (q (q (w 0x24a4493892f12d2 0x19842f185491246 0x169c295849d08e6 0x2a248888a9b0d8a) (w 0x3e743d887b314de 0x1e2c50c8b7f1322 0x1e7c150834913ba 0x1c0a00ec01314be)) (q (w 0x12f466085d109e2 0x2b6c4d98bf90fe6 0x249c4978969120e 0x1b242a489231252) (w 0x127429585e308e6 0x2c444b987dc804b 0x2fc10a8b1480ef 0x1f04528830114fe))) (q (q (w 0x26cc2b680dd00ee 0x9544918927125e 0x151452f834913ba 0x1bac24e852b0bc6) (w 0x444453780251536 0x4c150914f1512 0x178c2a5801d0f3e 0x748a78a890a56)) (q (w 0x963cf80130542 0x294430391b30239 0x28ac69c8beb1692 0x2d3c138860512a2) (w 0x2a6c2398abf208e 0x9460c85950802 0x32f453785e30952 0x1e2c52f834913ba)))) (q (q (q (w 0x4c150801d229e 0x2a6451540258f3e 0x1f8408e860514a2 0x178c2a489271366) (w 0xf24064816680ef 0x1dc1dc8ed50796 0xd244ee8a9b08e6 0x4c52f879f0542)) (q (w 0x34022873680ef 0x1dc20680bf042a 0x16542848a890a56 0x1b947e18a912196) (w 0x151400e914f004a 0xd244ee8cbd14de 0x4c150878b14be 0xd244ee8a4f0f3e))) (q (q (w 0x4c52f879f0542 0x761c385688027 0x962c186270cad 0x11606482c513b9) (w 0x116022909514bd 0xf9203bc9e515c9 0x19e414c4089808a 0xf9c3bc80768127)) (q (w 0xd0417c8673030a 0x238c3a789bc80ef 0xe4c1de8ccd15ca 0x1e5c5544097833a) (w 0xf9c1f790550147 0xb3413c86c5012e 0x8f403b81ef0502 0xd0406c80c51e6a))))) (q (q (q (q (w 0x83c3e082e11482 0x27741c9819d0112 0x29441de825501a2 0x2a9c52f804513f2) (w 0x1b142e740778026 0x2ddc78f8edd0642 0xb84520835d0682 0xf942f687c1041e)) (q (w 0x27e452883bd04aa 0x27740098aa7008a 0x25b45548a5f001e 0x1de52f807714fa) (w 0x22600783bb14f9 0x297c03b91ab13ba 0x27940dc82f680ef 0xf144fc4097a26a))) (q (q (w 0x120c6a940ab808a 0x46a057c41d0aea 0x2b2c10a89bb2066 0x14ac78f8a890d8a) (w 0x1f042f68cf70e9a 0x1144fc8013154e 0x290452880770156 0x31e520834114fa)) (q (w 0x29bc23980450b49 0xd0454d82f70372 0x29f403b8a41018e 0x256c4fc40cb94a2) (w 0x3a60098aa7008a 0x3d65288aa90f8e 0x13d4057c811015d 0xd0404b80ab01ea)))) (q (q (q (w 0x29f403b8a41018e 0x1de40098aa714a2 0x31e0098aa70196 0x30e40fb81ff1e1d) (w 0x2c2c49389630f02 0x1f7c4d689b312d2 0x32e2f686610e42 0x18c440383090481)) (q (w 0x1d7207ac8110c4e 0x20d438b86950cbe 0x2a242958d5919f2 0x1bb48198bef01ea) (w 0x41e02289f90bda 0x16d4006827310e9 0x277438b80bf019a 0x2a24295898d19f2))) (q (q (w 0x27e42f6881101ea 0x3d60098aa7008a 0x199c466825707d5 0x69c07589230d5e) (w 0x163c5448d59093a 0x230c4b5837308ae 0x94c13a8de90702 0x2fbc20f80990102)) (q (w 0x41c53780f507ce 0x8840658a9b042a 0x4c553877d06b2 0xf143f180c7066e) (w 0x27e42f68a510f82 0xf745158a7d008a 0x2772065c07705ca 0x9dc0248cdd071a))))))) (q (q (q (q (q (q (w 0x3ae0098aa7042a 0x2a6c30286610c11 0x2a9c3be852b01d6 0x1144fc85ed0026) (w 0x2c405a816a81d7 0x366c13b804901b6 0xeac54d82150132 0x1e54313814b14de)) (q (w 0x2fbc22a80eb1512 0x1144fc8013154e 0xf74515881114fa 0x1645af404985ca) (w 0x3a1c0a885c10e3a 0x2bac43e8ad510b6 0x1e9c4cd89a7133a 0xb8c0c684eb071a))) (q (q (w 0x9042348ac113ba 0x1df43188a650b6a 0x20440098aa7018e 0x17b452883c500ee) (w 0x16653e804513f2 0x18ac2728acd0469 0x16d462e8ba50c92 0x2a2454989dd039a)) (q (w 0x28ac065804900b2 0x4c55382e507ba 0x1dc40880c7066e 0x17b452887c1078a) (w 0x12653e804513f2 0x1a4c28e850b0ca5 0x162c35187671582 0x248a02cc8110c4e)))) (q (q (q (w 0x2661c690230d4a 0x16d432b8acd0c91 0x7344088a2917de 0x32c31581028197) (w 0x13c05e8b9b2122 0x2a2404c89dd039a 0x27943668a6f00b2 0x4c55387c10092)) (q (w 0x29f403b804513f2 0x2944063833706b2 0x1663e086228093 0x343398f731721) (w 0x85405f8927019a 0x1b144f289b313ba 0x1640ae8d1b071a 0x27e402480ab0f82))) (q (q (w 0x1df453e8a51008a 0x1260098aa7018e 0x29bc1a282170019 0x279436689dd017e) (w 0x1f0402c815d071a 0x1df402289f9078a 0x2660098aa70ede 0x27e205ec30b0e89)) (q (w 0x14ac0558045208a 0x12455487c714fa 0x24427e40cb94a2 0xa3423d872502a2) (w 0x16c778822f104a 0x22a449b884f01da 0x251c4a2894910be 0x1c1409681310c36))))) (q (q (q (q (w 0xbbc36087ef1396 0x2cf4290839f02da 0x2bac4668b4710fa 0x26b44dc89b3136a) (w 0x27e41e285ed0512 0x2a9c3be8a7d008a 0xffc3e383370026 0x294406380491552)) (q (w 0x22ec5c6405b8196 0x279c41c8ad512ae 0x12044d3899d134a 0x9541c6819f1696) (w 0x1144fc85e50efa 0x3da065c013154e 0x4a4303818b0c72 0x34c422b8ba508ba))) (q (q (w 0x85466b827f073e 0x164c57588cd168e 0x26b436289e5009e 0x30f404c8f1f14de) (w 0x32c4ee83c5102a 0x16c2f280871512 0x12455487c707fe 0x29f403b804513f2)) (q (w 0x4c553877d06b2 0x12652880c7066e 0x262c32281a310a5 0x1b04382873b0a2a) (w 0x255c29082ef02da 0x26dc4668b470bbe 0x13e2f28337135a 0x1f5a02dc0ab14a1)))) (q (q (q (w 0x11b451d9135042a 0x2a9c8118b911512 0x1b1402289f90026 0x27e42f28f1f124e) (w 0x29f40098aa7008a 0x20bc4d9838d13ba 0x1144fc87c10512 0x4c553877d14fa)) (q (w 0x16c0248a51018e 0x9ec89a80e8810f 0x2afc006823f1242 0x29443e080bf019a) (w 0x2a9c063877d14fa 0x26602d80490026 0x11cc4ce8ad50d39 0x27e40098aa71ae6))) (q (q (w 0x162c0bd40cb808a 0x33e45448529094a 0xf74515860503da 0x22c4554879305ca) (w 0x32c53787c10bda 0x1243be8a511536 0x29f4043805b00ee 0x27741c6804513f2)) (q (w 0x4c55380c70132 0x17b439f87de810f 0x1a5c38b846d0f82 0x8543378851081a) (w 0x27e412a805b010e 0x12453e8a51008a 0x19cc2a184cc8093 0x2a6c10a8f3506a6)))))) (q (q (q (q (q (w 0x3444ee838d1192 0x1df44088aa907fe 0x1f040098aa700b6 0xeec1ee8a2b14a2) (w 0x3112043c0770092 0x2663be8701134e 0x15740a080fb0d31 0x17dc29240c78ab6)) (q (w 0x18ac06386570cb6 0x31e2348ba5065a 0x117459f8d1d1771 0x1b3411f80528197) (w 0x31c1f3809d0d8a 0xe3404c8aa90196 0x116c33989dd14de 0x36479a80d106a6))) (q (q (w 0x2a9c1dd805b0efa 0x1dc02487c10026 0x14e10a808714a2 0x8fc3c98243025d) (w 0x2a242538069030a 0x2bd43ef85d5004a 0x29bc0658d73133a 0x181404387c10efa)) (q (w 0xd4c79a80c501b2 0xe344648aa906aa 0x14c54d80d113ba 0x1241dd83dd1456) (w 0x2a9c528805b00ee 0x189427440258026 0x134401186530a1e 0x44037827704f2)))) (q (q (q (w 0x96403d83250476 0x27943d34011808a 0x2b044d989f3167a 0x17542fb85570fbe) (w 0x2aa401285970022 0xd544ee838d1192 0x36479a80d106a6 0x14c54d86050e5a)) (q (w 0xf743e08a2b010e 0x2a9c3be805b0776 0x12403b8a510026 0x2a6c2dc879a8023) (w 0xb422d8a111456 0x4c5538049040a 0x2ac5548f3500ee 0x29040248a51015e))) (q (q (w 0x29041a080770022 0x20428d40238022 0xc454484a31596 0xcfc230882b093a) (w 0x266c4b481d50eb2 0x226c4dd89a51212 0x24dc48e88f90cea 0x3c7c2f785e11fe2)) (q (w 0x11b402289f90f8e 0x80c51586051d2a 0x2bd4619871704aa 0x29b436287a1133a) (w 0x1044ee8777047a 0x2a9c5548a510156 0x3cd41dd83550026 0x1dc5378341015e))))) (q (q (q (q (w 0x1240088a410046 0xdc077810c804b 0x8cc33f812d0292 0xbbc61483a316be) (w 0x226c140802502da 0x19d44dd8d9310c6 0x2bd46198ff10c0a 0x17bc4668b471072)) (q (w 0x266c4d3899d0bc2 0x29b436287a11e3e 0xd5451581d5047a 0x1f1c10183bb1e6a) (w 0x2bc0558aa90eee 0x9540118a6f0682 0x124528804513f2 0x1044ee8013154e))) (q (q (w 0x4603b80111482 0x8e4ee838d00b1 0x8c1a280c10091 0x2a9c57383411482) (w 0x294402289f90026 0x46a011c05b0022 0x8544dd8f3508b6 0x8c0098aa7012e)) (q (w 0xbda012c04900ee 0x1ddc3bc8aa9083a 0x272c52080250f42 0x346c4d98b3d0046) (w 0x440098aa700ee 0x58c528804513f2 0x97c00b40118092 0x4143e8802387b6)))) (q (q (q (w 0xfd464c8a40804b 0x441a180251552 0x961f3800f14fa 0x3b34016c9971455) (w 0x21541fc85ef0e2e 0xf2c7d6830d1a8a 0xc40118aa88063 0xf9c57a80250ebe)) (q (w 0x326c6048ae5133a 0x4422d8a6f0d9a 0x4c55381050ef2 0x1144fc83cb042a) (w 0x29f479a800f14fa 0xf4466b4023801e 0xd0c011802594be 0x67401240238022))) (q (q (w 0x1144fc83430046 0x85462d40238022 0x2a9c011839314be 0x7b2011c0110026) (w 0x2a241e686050e92 0x31403a8a2b14fa 0x316c0f88abf041e 0xe3452f8a410822)) (q (w 0x4402289f90726 0x2a9c01189e51536 0x216c4ce40258026 0x28ac53e86050f4e) (w 0x27e455f820f018a 0x316c0098aa7008a 0x2a9c01189e50ef2 0xc600880250026)))))))) (q (q (q (q (w 0x252c3f084f31e85 0x25430281ff0d0a 0x2241eb8a2b1652 0x1e8c4ce8ba315ea) (w 0x297c007819d0796 0x4402289f90062 0x4c55389e50ef2 0x940118a9b0cc2)) (q (w 0x3344cb800c8047 0x18145158b89017e 0x1c5c21c83d119ae 0x42012c0110686) (w 0x24943d1403197d6 0x3a542f686c508da 0x3440068a7d10ea 0x181405f8215019a))) (q (q (w 0x297c1e580311456 0x1144fc8717004a 0x27740098aa70ef2 0x21d44f240258046) (w 0x21043d140318d8a 0x34453e85ed006f 0x8c4ee804513f2 0x4c5538779004a)) (q (w 0x4c55380310083 0x8c05f89dc8063 0x8c06689dc8093 0x148c313865480a7) (w 0x1cbc1988acd0136 0x2e6c15f82c3047a 0x2c4c82f81bb1552 0x29f4362880912da)))) (q (q (q (w 0x297c0c080d10082 0xc43968c5b0ce6 0x12455f8053001a 0x1144fc82a5079a) (w 0x4c55387790022 0x41ac01189dd004a 0x1e5c4c740258022 0x2774008892b084e)) (q (w 0xc52740318046 0x29040188aa90083 0x3341e88a5f070e 0x277400880252356) (w 0x8e0098aa70046 0x9600883d12355 0xdfc520899d10ed 0x2a9c006823f014a))) (q (q (w 0x1144fc83cb0026 0x10455480d114fa 0x334011802514be 0x9605f80110686) (w 0x17d2018c42705ed 0x29f44ce860515ea 0x2fac1dd89cb1456 0xdac1e88cd71482)) (q (w 0x944ee83430046 0x1144fc8013154e 0x53c52f40418022 0x4c55380410093) (w 0x944ee804513f2 0x5e21280168083 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,544996034964021289),(1,8523522113),(2,544992183720534057),(3,1026915284316102803),(4,130306423619642),(7,5704785945),(8,1523881),(9,2039977),(10,6572193983395387471616379527102489),(11,5172541867911908973094816780320793),(13,15385615971955233226837),(14,4464548961735173136429),(15,8523808833),(16,299617156840612807945740689464),(17,1384551),(18,1384601),(20,13221945523),(21,57728051781671),(22,1062952328209129516),(24,9408681751339450310758),(25,2089328377352247384891298857541673),(27,36574359961389868524208184),(30,102768103628223492077092949),(31,117110941900969),(32,1384545),(33,77077470577602801947582566),(34,1384605),(36,864757655418413081),(37,14020093010599163052061),(39,63307059457460962667988759724201271325),(40,574473397201542202150809305240),(42,136904030298285),(43,140203637866554),(44,36574359911826081152696349),(46,36876222287734175758221344),(47,136350314463260),(48,973114566983039885194119266308),(49,206716306645033),(50,7748573753404834224698341030354969),(51,96716463916146682937712657),(53,75263528301725315471966311),(54,9224389968582357172326),(57,572023679639806007),(59,12886425769),(62,9408708766889229410400),(65,1148554806459310176),(66,113945944431076422088851511),(69,6003892859837550361137925880840209),(70,8449590678240888119340),(73,8670771450496058425507),(79,32040223973972566092587012),(80,9445732885817342435424),(81,16577388670),(82,1148520721599053990),(86,9408947483511224983702),(92,732891635790277062173288349721),(93,77076917161775289605742762),(94,131407344558183),(103,8634058128326181560423),(106,75565907353110007013286051),(114,99135754568056224639819793),(121,9076766468696171503718),(124,68625756527883974760357388970535354423),(127,564526350613395037873131143176),(132,1116976274834137129),(133,11806353092075116109849),(137,127541469085792913433242207752476793696649213772706992424518623254),(139,12215132311),(140,6369035656543699708168642756845572),(143,591766774650142890846216044566),(144,17047691329),(145,529893348694756259183664259097),(146,9408960993209051619481),(147,7379517376978602893321),(149,74357719574409956944035942),(153,15369461933),(155,2454463747326404793745644517212185),(157,9224227824150619857043),(158,77078245358863898547544221),(159,9408960995409416429612),(161,83568521084952),(163,4650225346454238976199944815938266983225901079),(167,544988885588090905),(170,263428731296772515605390975858188872585457137701068825),(171,1089564),(172,732891937579010106412285345800),(175,1022571720197425513278413840422),(176,544992733879033911),(177,1744920),(178,10330460438842279403528),(180,102265050898493),(182,945881095376874730880709836831),(184,9187347846801344667744),(187,15385052987363370016797),(188,9445602264933595406487),(190,1148554805519777849),(193,75262569030503834439123008),(194,124804368728166),(196,255044966942269974935861796893),(199,10330428913095132028953),(201,2474709017821999043587487962570774),(202,135252682399910),(203,12986944727639021314073),(205,10330428905398416384017),(208,100067035119783),(215,15301664867),(216,63144820408560807372476740999353450520),(217,66498742336049359281397801),(218,846811742735971365320258936857),(219,93696215524046855152787481),(222,129207985799212),(223,75264266338148941280461001),(224,77075219791054494717378600),(226,1153058410315030624),(227,106113677893728),(228,68916114067168485477892137),(229,9224362946984592326752),(231,125905155678252),(233,38386973711346698188668936),(235,15369281580),(236,38387121451963263624781865),(237,126034501659974905820258345),(238,2556434542483914128207996927936897383910957086339347136516),(239,9408379945285042110489),(242,1107989974220054691),(250,3991994021096221436962720837807988903877148676),(254,38387121451964362196967469),(256,2109625642235448025571922387771433),(259,1031441426146468003),(261,8449599694789079015520),(264,93695551328666912121233430),(265,14228324417),(273,10330428905398147923973),(283,11806208971939909066797),(284,9187446923243830796391),(290,8449509606301105324134),(292,100616522457190),(293,100617059360870),(294,136904768659655),(295,783718705347706983),(296,819750800968704103),(301,1878056576125411405),(302,1031448572971753574),(305,837769594772398143),(306,13134536697924534247465),(307,38387896323301849256362015),(311,58492035665299827319150884659315023889),(318,1148547110884655206),(321,12986944711692143288349),(322,75566313294072368422264934),(324,208912914014237),(327,1126035161941205139),(328,8449509606301105332326),(330,12885942392),(336,17047224440),(337,633902377916729188879397273697),(339,1121517267924459716),(341,9076798001594171441248),(343,1022574139598789424553990078486),(348,77380661294717442551406770),(349,2454463748838189253058836811816998),(350,32644576090712252256485405),(355,14227611673),(357,9408961009151970345147),(360,11806208973589243486237),(362,130307497607341),(363,136354744041577),(366,1204252),(367,102815948365981),(370,1148524020469407840),(371,945901042652898395352038080561),(375,945881095376874730880709836847),(376,106115557187628),(377,1126319677039518389240451653287210030737858576),(379,855784546461098086),(380,1022421581300121763),(381,5192928283218502199704696095301728),(383,8449626716386238996644),(386,3300651863962726244109205286552327881144606738),(387,9408663728692925718631),(398,77380439965326400684359832),(401,100609676517400),(404,267424368073007051431647485984),(409,1153058407294222432),(414,3578961116714783662109),(422,1108003718585311379),(424,125908377215078),(429,116561924391109),(432,84629271813879593525518353),(433,68623504908040029466372902271553159172),(436,11437260579666835849238),(437,869297544702009446),(440,13872496543862459138089),(442,633902378322701689632673161319),(443,1153058408100192352),(446,302088805383531887631438151688),(447,229253879136285),(460,1044961022195704019),(461,13134563722822712401961),(464,5071218959434718437885429394202726),(466,1062944626661163080),(467,75264081839173659937538200),(472,5192774760820905035054205908566170),(473,1022576860309072855975221190697),(474,77078208325760861795713089),(475,42540346752140164858520735781470150681),(477,14295728297),(480,3300675005656344426065259153138321910170681374),(487,7121298999197102743601),(489,77077249117584829019578471),(490,136903493492838),(497,1153027619761266845),(507,118210252169369),(513,1153061708849750139),(518,15369789542),(519,140203772993638),(521,9445732885813583937617),(522,71335257464938191491080356),(524,106115691372688),(529,36876702096757416507441193),(532,140754200223840),(534,9408839397670125191322),(535,864783497633407033),(537,1022576859644949523180732997673),(539,1144019321196298385),(541,2787855879376569313127886621578295571555516562),(542,1130529414847176891),(543,963858841145106578),(544,93696436957031684169343001),(545,93699646505851275641765913),(547,229254349103164),(556,1121531562515144905),(580,1031445275377049801),(582,36574359835272035051053081),(584,15385039471619370197033),(586,92363339210797),(587,30528955919900198123675673),(594,118210990497894),(596,13423403111),(597,14362927207),(601,990910129817288800),(604,14295728301),(605,250085953340904741301685395464),(607,1126004373065261226),(613,93695551342179360338010153),(615,1697910392007295008),(624,32040076422541273759055895),(627,11843354684207120449565),(635,1144030863786180673),(637,96717644530285398955761693),(639,30528771529028902909714457),(642,8560284664479895593158),(648,51510160858682525777925392121121079300),(655,74357682721464103521009766),(659,114912656490593),(664,77078208510423842835325081),(670,89464975092333711976595481),(671,5050896940586398361973088199082136),(672,1126035161941237907),(679,517288683147383996380288779797664245448748),(681,1121531562515046553),(690,186924292284493),(703,4501550546720821575736),(705,119311441764448),(709,119311441666144),(710,136903762042976),(715,119311307448416),(716,136903762026592),(719,89467041267289802433413128),(720,7221379649562506664647003356864516),(721,136903761928288),(723,136903761535072),(725,26576117836),(726,8006850814871858249825),(727,9150562458240732561505),(729,7261949426273102741015427069501495),(734,15369674917),(735,633902378359595186577863262305),(738,9076793500193768792262),(740,881516070503235680685217095685),(741,1108009768114151602),(744,208914390753372),(745,9224480048271284723875),(747,732897075956465328004574511129),(749,108203214755541699262930991),(760,13909417044809133547576),(761,121510733455456),(762,14020011938111033810973),(763,121510330736736),(764,121510330343520),(765,136902687793254),(768,995415378107793505),(770,15301713965),(777,945892580172179116144766713887),(778,9482747898028385370172),(779,1711410193625358365),(782,1715928089655353385),(784,140754200223945),(785,36876702141790113910685725),(787,140202699579488),(788,122609976205408),(789,140202699120736),(794,1144036915529629793),(795,4685909891720541560857),(796,141304291852385),(798,1031444725486919776),(803,11074297900),(808,10367534095717563441190),(811,9445732885817342558304),(812,4464566962388444979225),(814,9445723876418527690848),(821,990910679573217442),(823,1062975417483559014),(826,224307687669805),(830,1062975421309026477),(832,51509978307092269850572739081467461636),(837,7646760600723223946973118197997593),(839,5071211537840624605330651165114546),(840,4464643543926162554936),(847,207273847390268),(848,1585320400517308441),(849,77380661420831976885592160),(851,1053962173599522912),(857,4501491990579347161117),(858,1148536115030319257),(859,131404995551334),(860,9076870068534930620518),(863,9076843043636752203878),(865,9076870065234516426854),(878,136904835899494),(879,128108474212454),(880,128108473950310),(881,136904835670118),(883,1112510068736827554),(889,1049464070926041191),(890,1117020814115668071),(895,68614657812426118185689251),(896,589406613808621345643270446562659537453111),(903,36876037982439517922369577),(905,302087898578554266211039158313),(906,1031441426414936227),(915,4021867644610805334060),(920,572010484829167676),(928,140203773485158),(930,131407344418919),(932,4538444037068069576740),(938,36574359961386019763716147),(954,76773541742979950631116896),(966,16712130662),(969,17114783846),(972,16577650790),(973,16577388646),(1002,1148536115432972441),(1011,178677753790540),(1027,1153061708313116862),(1030,1148524020133814374),(1032,141304358510688),(1033,141303955857504),(1036,90719508267052),(1038,89464606297072073175277604),(1039,213862125879372),(1040,216056316706820),(1041,32039854976019254292553746),(1042,218255339962372),(1043,217706389553168),(1044,220459195646028),(1046,93696104703966974746763283),(1049,3481897),(1052,3547417),(1053,107598862544213775399747620),(1055,6003892857116323591398685189414937),(1056,207265190346812),(1057,1107991623756079254),(1058,386576056485749321542452451610909135208452),(1059,126034501659974905484509220),(1060,36573732578404139406721053),(1061,215507366297616),(1065,224853215133712),(1066,38387859416314450645844024),(1067,3300651856152882957226847099102325376385490962),(1069,1878060423946018845),(1076,3449113),(1079,125907034849453),(1081,8744815141316982169778),(1082,129757943210147),(1084,4464566962389183209513),(1086,3547421),(1088,36573991003988744512839721),(1089,7708157479143120371236536920064004),(1091,1107989974220054679),(1093,36875964177433980161040409),(1096,15369461917),(1104,3449129),(1107,3547433),(1111,519972560624373215246591677533022528831518),(1112,4686017977010342002717),(1113,3416365),(1114,869297544701984870),(1115,3547437),(1116,12617883801),(1120,292170776262191398666457235464),(1125,1153061707574919358),(1126,3383611),(1131,1031415580978757704),(1133,1148524020469555370),(1135,1720444882952609847),(1136,12617996332616766644249),(1141,299617156655956192382715035680),(1142,208914457829467),(1143,207264116547644),(1144,12282339485),(1145,3252549),(1147,140204444549313),(1156,3514697),(1157,10536788033),(1158,74356907868122320521814168),(1159,9187446938089251332249),(1160,217710416576588),(1161,532372554574119449421138993312),(1171,3449173),(1173,1148520721598849171),(1175,3383639),(1179,216061149134924),(1181,544975689837912086),(1184,732891937394506636878170759173),(1185,7896107283539995852903),(1190,96721112518172906155647001),(1194,59157542089216054596756726302042636292),(1195,3514721),(1198,85837127663796649277497369),(1201,3449189),(1202,12986944727638283067409),(1203,871594416043372457023842205713),(1204,3383655),(1207,1585320400316342304),(1211,732891635790277066021579030553),(1214,22817759317),(1215,8191327264458147430550),(1216,2361403943108284235792),(1219,5213195836635615418790359745437798),(1225,140200686084250),(1226,1279075624849481754),(1231,4686017995155304054844),(1236,97318323159199),(1237,10330721656967186874393),(1249,529893348694783285178199670809),(1253,206716306645017),(1261,140754200338534),(1269,1031441426146426982),(1274,208913316880444),(1275,900812292571865191),(1277,76775239122699144586920038),(1279,1121526064956604518),(1286,1062975419899781222),(1291,616564265600477159501667254374),(1293,1153058408100339814),(1295,136903627710566),(1297,136903761911911),(1300,77379443782593027605930080),(1302,94019519832167),(1314,36876702096757965927669801),(1319,1253460),(1330,9445881521097653338208),(1332,136353804116071),(1336,1327132),(1338,963870936511217766),(1341,16845856894),(1345,609136625364764877852272533606),(1347,4464643549971328991277),(1351,141303955308640),(1354,1153058408301666406),(1355,9076870068531105128550),(1358,136904567357542),(1360,9445854487405328400552),(1361,131407545745511),(1366,609131789255712101706524459154),(1367,5050929122796216405784619962794130),(1369,12986944727088997072925),(1370,46525130010742221356881837334940852249),(1373,1153058410314539104),(1374,12953296940),(1376,17114816716),(1377,215421214094099937569714470937),(1378,8781695123062290407526),(1380,36876702141796164177461304),(1381,7932969247040450404496),(1383,3911115109376611991556),(1386,3416405),(1387,3547457),(1388,9408947483511157735574),(1390,16624242828372074685399044),(1391,1121522214451314790),(1392,1603338098971090985),(1393,1126024165750923366),(1394,299617156655956193482495164448),(1396,136904567349449),(1397,3383607),(1399,33249445000048514215288873),(1400,3088695),(1401,1153058410315030681),(1402,3416445),(1403,2454463748535847225786474837680169),(1404,75264081834659612936314982),(1406,1896072074750173225),(1407,1693493105988542489),(1411,421969743163920248923547579211618030174224),(1419,15369470105),(1422,14295515268),(1424,9224480046622621474994),(1426,49183545469678380126444314332902924311),(1427,756688304644497463),(1429,9076798002144061595798),(1432,15369281682),(1433,12987079838376689066016),(1434,100065961246871),(1435,1466500),(1438,3449209),(1439,106114550341728),(1440,11806208975238510911513),(1443,3383679),(1444,12986944728738130567197),(1446,1693419987324559401),(1448,4501442454832206544928),(1451,96717644530287598717304863),(1453,74356833937019841417511058),(1455,3911115109377417396240),(1456,32039338390617948640468996),(1458,23386178475116391508501625373555164948744164900889),(1459,140754200223957),(1460,1153058409375408224),(1466,140754200232119),(1468,38387859353260204619137069),(1470,1711434935388774477),(1472,34896808379664628538160885574826261155230943428649),(1473,4464526444837890195512),(1474,75564985015906321535680656),(1483,208914457567291),(1489,3416421),(1504,16712130759),(1506,208913383784507),(1510,732891937394538162075562434568),(1512,9445859000902036734078),(1523,136904768684215),(1525,12550774953),(1527,140200686117008),(1533,14093884496543493054526),(1539,206723823378550),(1540,36574359767710892875448352),(1541,4464404832802530787360),(1542,1148524020133937302),(1543,1531274456545697797),(1545,6287839149721668752245907385352196),(1546,12685107244),(1551,11437553315291949621270),(1553,14056711752231344799776),(1554,1693419985244192809),(1564,13134626775416653520932),(1566,1711437683899203613),(1570,206716709838904),(1571,8560320698775009304709),(1573,8449599696438547857613),(1575,302088805383599448223119802413),(1581,12953542820),(1587,267426182051991750787713015844),(1593,93695551328666912121307177),(1597,103367511400510442147356691),(1602,3514649),(1603,3088665),(1605,4464580470987431288854),(1606,1697887847522156552),(1607,10469744725),(1609,71334187369106840803901597),(1617,10330505474839224254489),(1620,84628386370167903757770777),(1626,15385052987366054371333),(1642,36572699560744258478874656),(1643,125906699305129),(1646,4464580490782332067896),(1647,36574359961389869262741540),(1653,106114751766686),(1657,9076761955202013356184),(1658,32040260867454665727688722),(1659,46734747590685),(1661,8560320698775344881828),(1662,16624427273292065200537604),(1663,186925231865941),(1665,186923486978130),(1666,3800475185030400983044),(1673,1112510068736827588),(1676,1711434935120134173),(1677,208913719320605),(1683,10330428913094729293832),(1685,10330568525234946908168),(1687,206716307046487),(1695,9224389968582155886770),(1698,572023679304040504),(1699,12618104419007823659030),(1704,140200551833744),(1709,1523835),(1711,117659958976631),(1713,38083524784860919274651664),(1714,1253404),(1715,208915732856892),(1717,1058448727910678691),(1719,4686017983609156632632),(1724,549489737779003452),(1727,1873528233459392534),(1731,9224227824150619988131),(1733,13872496543860580089897),(1735,36876702141796163707904056),(1736,572023680378044472),(1737,8449410519962276364451),(1738,125352446599209),(1740,99135643833548586854195208),(1756,12617883811),(1759,1327261),(1760,186923151433747),(1761,742796666782169733297973993489),(1772,13208332683067693391913),(1779,12617965732),(1780,116559172567192),(1787,886468435086361993005005873190),(1789,117658348617879),(1790,9076761955202617360536),(1793,107598382910851810972770345),(1795,8782892480192695123028996668989448),(1796,250093207523047756379608817689),(1797,4353868500592927227964),(1802,140754200363191),(1805,105564995911839),(1811,1121531562716487881),(1828,96716463916148333211934761),(1830,89467041551042968243478564),(1835,13134550210374361522217),(1843,10872922258),(1844,89464347826477860678582277),(1845,96717644530287048760156189),(1847,13134568226422339739683),(1848,1765480877145907216),(1850,6937193208378928433816684970303570),(1857,140200686051494),(1859,93696104717478324525588505),(1860,36573843402989816248475670),(1861,89464347826477860678557704),(1863,12986944727637813633041),(1865,732891939054749633958316810245),(1866,1062975419295498403),(1867,125909316288644),(1869,4501460470879513813052),(1870,3689546993468761587716),(1871,732891937394538163725098360867),(1872,8052849504587070771455789512204306),(1874,1148542164492017842),(1881,12953559068),(1884,1711453628495732801),(1885,106115556016156),(1886,84628386293606159665537032),(1887,15369511069),(1888,36876074875930963876356137),(1890,12684861484),(1891,12683935772),(1893,11806208974137992618001),(1894,114851273619632348413141022),(1896,10330428909796194394120),(1897,9261296970277639069883),(1900,9261373532570816012486),(1901,96718751334932021089001513),(1905,13221773458),(1907,32644391623271515160969248),(1909,216057726263300),(1911,93696104717478324525719593),(1914,3911101602428839280644),(1916,93696436957031684236566569),(1917,10330428905398617710597),(1922,71284841281583696477548920409071812633),(1928,1121518367436087494),(1932,102266796204086),(1938,23386178475116391508501625372891050633044603117576),(1945,14295515282),(1946,1745058),(1956,74356907868128918665347224),(1965,990910679707459780),(1972,106115154419876),(1973,4686017983607210352669),(1976,240189082819596848264777154576),(1978,4501550554418477072476),(1979,544994935519862876),(1982,71284841293963399286833977059124183065),(1984,63309473306874201240126078047389745177),(1986,1585320401456832537),(1992,549492486692315196),(1994,1121531561441304745),(1995,314468809833462620075262853136),(1997,136904768676053),(2006,208913316675613),(2007,1121531562515169449),(2009,140204444418241),(2019,9187446939738518765720),(2023,16624611794784794387357705),(2027,257522661221276436268543426585),(2039,105565330546713),(2040,208914390417453),(2046,1693419987257458729),(2051,12987079838376621506589),(2052,36573991008492344140259364),(2054,208914390753340),(2055,229255422902357),(2056,15369470115),(2058,567044848352589449061510848568),(2065,186922815889437),(2073,8560194579840548241553),(2075,100059920670745),(2078,16712130686),(2085,141303955857534),(2097,1744924),(2098,3984933613069609967641),(2099,1107991623756079270),(2106,206716306907192),(2127,549486988999753757),(2129,1693419987324641321),(2133,25993897577256564964868112),(2137,6715371514091954159641),(2140,84628386293598462681464849),(2141,7748194942241507995822901554790476),(2142,186923486978116),(2144,186931137445973),(2150,125357748199465),(2152,69218973125754597615673480),(2155,11437427216151650689062),(2157,9150611997834485768276),(2161,117112149655684),(2165,9187478466035421749398),(2173,756693258285949060),(2181,117659958960231),(2187,140204578652364),(2191,100609542119447),(2193,109959283810345),(2198,9224480048271284650147),(2199,1053968221517553861),(2215,141304358969440),(2219,17047404663),(2232,176479737282616),(2233,11806353092076257083421),(2244,96718529974003135836135456),(2245,96717644530288698027515933),(2246,732891031327407791653662302216),(2247,549492487161913373),(2249,1693419988264460329),(2268,12550774941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478386 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c55480850f49 0x8c00883590efa 0x1144fc83cb0726 0x3c53e8013154e) (w 0x17200bc02513ba 0x28ac14287bb0c0a 0xeec1f383a91552 0x290417b803117d6)) (q (w 0xf2c53e8343002e 0x10e40078393033a 0x8c008804513f2 0x4c553802513ba) (w 0x297c01f8010802f 0x17444574031802e 0x335c1728a9b1552 0x408c2b2897d19fe))) (q (q (w 0x403c1a183d1031e 0x2d1c41c8ad515ea 0x272c4cd89a7133a 0xe340188a7d0bda) (w 0x297c1b58a410efa 0x944ee8041002e 0x1144fc80110046 0x772008c013154e)) (q (w 0x284c54d8d9508fa 0x19f2009c77d0022 0x11b45158013081a 0x154414483cd0e2e) (w 0xdfc807897d1b82 0x26745758ad515ea 0x284c1ca87a51336 0x4e2f6877d0022)))) (q (q (q (w 0x29f200bc4170571 0x3b6435140138026 0x1e4c313858b094a 0x34ac01788208047) (w 0xce419d84a111f2 0x24bc073868b1a8e 0x964d388391336 0x33ac00682191925)) (q (w 0x13a472b8a2b05be 0x235c13e8a9b1b2a 0x4f409d81390342 0x1f4420b899311b6) (w 0x1d6419b8a5100ae 0xf7c1ac80111426 0x2044011403194be 0x2b3c0cb8adc8047))) (q (q (w 0x32d485c825b0ba2 0xac11288d71536 0x44509836f0442 0x2b542f18dc115ea) (w 0x2b741e08c128057 0x2554302868304de 0x365465a825b03b6 0x284c1ca800f1536)) (q (w 0x266c575877d0022 0x255c5d189a7114e 0x2b542f18dc1134a 0x2a0c80a403f933a) (w 0x38c01f840d0dbe 0x2a2401880230056 0xe5425681b5004a 0x1df41ac80111426))))) (q (q (q (q (w 0x2bac3c9800f14be 0x269c41c899b125e 0x26944ab899d1746 0xc62948d028057) (w 0x3744b3868114a1 0x1dcc2be86070fa2 0x284c48680310aee 0xc61ac81050022)) (q (w 0xba467e81f31301 0x1c5c3aa8c1306de 0x14f413681f10d32 0x1304072846d15ba) (w 0x2a6c20680310936 0x3af46e08491181e 0x4143cf85e30b5e 0x1e4c007877d072a))) (q (q (w 0x229c41c899b15d6 0x24244ce8ad5134e 0xec89189a512ae 0x27e44e5802b14de) (w 0x445098a7d0026 0xcdc00b8a508063 0x2b742cf4017866a 0x304c1f3816508ce)) (q (w 0x3a7423989548083 0x13ac2eb8e8b054a 0x103c560830d065e 0x2fbc4038a6508ce) (w 0x1df41ca80410102 0x5c0088a130076 0x3c52f88110c4e 0x13142ea8412802f)))) (q (q (q (w 0x189c00b8475181e 0xf7c01881c71022 0x266c575800f14be 0x26745d18ad5114e) (w 0x349c89189a51212 0x27e40158a6f0076 0x4c4e589a71072 0x29f40088a13072a)) (q (w 0x5c6958a88802f 0x20e40158a6f0076 0x284c1ca89cb134e 0x29f400989f90022) (w 0x28ac10d801a802f 0x2674248883f1536 0x6e57f89a7114e 0x29f45548d6f0bc6))) (q (q (w 0xae0088a13072a 0x152c3ad89fb007d 0x184c4ce8ad506b2 0x255c3dd899b168e) (w 0x445098aff134a 0x1cc544877d0bc6 0xac53740319552 0x1df41ca8d8f0062)) (q (w 0x5c55487bb14fa 0x3512015c0111426 0x2aa453e8d910036 0x445098395002e) (w 0x30c8608aac8037 0x6d454487990b16 0x41400d8a6f004a 0x27e43be8359072a)))))) (q (q (q (q (q (w 0x266c4978a7d0026 0x5c57f899d15aa 0x6e01580111426 0x1d645c08407115d) (w 0x2a6c6ca8e570736 0x12b40128a8913f6 0x1eec3be8359072a 0x266c5a38aeb1552)) (q (w 0x284c57f899d1746 0x962f585dd0022 0x284c54d860515ed 0x44a018c77d0022) (w 0x1df41ca840706ce 0x151c0a3893a807f 0x1ccc361849b0982 0x884114803f0fda))) (q (q (w 0x2f343dd877d001e 0x1f6a020c3950076 0x14f413681590566 0x44a022c03b072a) (w 0x1e6454480e704ce 0x1034022803f0082 0x29bc89180310cf6 0x6cc8dc8a2b004a)) (q (w 0xac0e3801b0baa 0x20e44538af51212 0x26744d28aeb168e 0x2bfc3dd899b134e) (w 0x4c4fc80171552 0x445098395020a 0x1df453e800f14be 0x20940b288268027)))) (q (q (q (w 0x7e41088317061e 0x25dc59280b9179a 0x102a00bc22d0076 0x127c47087e902e6) (w 0x3c3ac83370d5a 0x6e17a88d911f2 0x38c67e831710ad 0x208417a801b06de)) (q (w 0x7cc116882d03f2 0x1ab4073849e804b 0x23e401290d706d2 0x20b40fc81f31042) (w 0x3bac00d4025845a 0xbc0fa821106de 0x94135808b103a 0x25a44978001002e))) (q (q (w 0x20b44d388a71072 0x1b3c3d3899b15d6 0x5e1ca877d045a 0xce400d82231041) (w 0x6e116882d06de 0x3bec734808f1301 0x3b441364025801e 0x38c01281f5006a)) (q (w 0x24bc00082f50036 0x269c453883912d2 0x1b3c3d3899b15d6 0x5c1ca877d045a) (w 0x208200dc0111426 0xc1447c82eb004a 0x1ab407380e3093e 0x31cc86b83690672))))) (q (q (q (q (w 0x20e44b480010036 0x2bac41689a7114e 0x8b436787a71336 0x284c00b83950efa) (w 0x594108401b8022 0xbac1b0898101c6 0x5c00d803b0172 0x269c5758839114e)) (q (w 0x8b400087a71336 0xe543be80130d9e 0x29f400780111426 0x5e2d0854c8027) (w 0x36fc0e382df0365 0x284c2ea85ed13f2 0x3c52f81050022 0x7c47b4401b94fa))) (q (q (w 0x3c52f80131482 0x207418f402594fa 0x3da4515402b84d2 0x3c52f80131482) (w 0x22c015402f94fa 0x2b3c45e82270d56 0x25f43bc86cf126e 0x82410c800d014e)) (q (w 0x30e438c871f005e 0x2a6c3308cb5004a 0x3c52f8a2b10de 0x25a40098a410682) (w 0x2b544d388a71336 0x1b3c3d3899d1746 0x284c1ca8a7d0ef2 0xf341bf40258022)))) (q (q (q (w 0xae8088dbf13f2 0xc3c11585db02bd 0x1d5c55a8969103a 0x152c38e87251046) (w 0x17b442d895d1b82 0xf7c1e889f914a2 0x2a6c4be802b0772 0x2b545d1802515c2)) (q (w 0x267441c887d114e 0x1de43d3899b134e 0x4450983950d9e 0x9653e800f14be) (w 0xf7c01586591535 0x3c52f80111426 0xbc1bf89f8805f 0x92c1e78268805f))) (q (q (w 0x104445a81fb0442 0x27e45288a9b1b2a 0xee41e683c30056 0x269c4ce88a7005e) (w 0x297c0088a13072a 0x34c21d402b801e 0x264c05b817f001a 0x303420e83d10fa2)) (q (w 0x2b02018ce830682 0x365438b8805141a 0x15ac66e86b30c0e 0x8c544877b0a56) (w 0x27e42f6819f1022 0x43c01d8a6f1b7e 0xbc49888670222 0xc452887c10786))))))) (q (q (q (q (q (q (w 0x1074606880d01ba 0x284c1ca802b15fe 0xd040078a5f0022 0x36fa015c2a50f36) (w 0x754441402f901a 0x2df46df801b12fa 0xbc55486390f76 0x2bd456a879f07c6)) (q (w 0x365454d899d196a 0x940158a2b10de 0x297c0098a410682 0x445098a7d001e) (w 0x244c1258b3e8037 0x1a0c20888b502aa 0x22c46c885d114a2 0x4450983951552))) (q (q (w 0x2a242f6800f14be 0x3a22017c4792046 0xbc606802301ba 0x5c2488a8914de) (w 0x6c4fc85ed2046 0x2e8c57a8cb512ae 0x26744d288a715aa 0x2a6c1ee8395134e)) (q (w 0xac515886f1b2a 0x4c5208341004a 0x284c53e800f14be 0x21bc6ca87a90022) (w 0xd04012802b1456 0x284c1ca80131482 0x29f40078a5f0022 0x1dec0218a888027)))) (q (q (q (w 0x2a244779074802f 0xf2400e8a410086 0x365436783910bc6 0x6e0088a132246) (w 0x2e0c1a28ea51511 0x1f3c2a0846d001a 0xe9410d82d50d2e 0x103412e801b1456)) (q (w 0x365436c91230f26 0x178c36286d50d9e 0x6e0088a130722 0x760648cff1d71) (w 0x8e1c883c910f1 0x267456a8af50039 0xc554801b2146 0x178c4ee80111426))) (q (q (w 0x1ddc3ea8aa88037 0x2d348c98a891482 0x284c6ca8a9b1a5e 0xf7445c40258022) (w 0x1814017ca2b0057 0x942f1899d201e 0x301c34b402593ba 0x15442a5846d0e9a)) (q (w 0xc6598800d0ce6 0x1b3c891879d01e5 0x1ddc39887a11512 0xc40788c0d1552) (w 0x18c5208341019a 0x346c4d98927167a 0xf7c1e889f914a2 0x297c0128b170772))))) (q (q (q (q (w 0x4450985e30036 0x323c018401b93ba 0x2a22012c0cd0192 0x1ddc3bd87750faa) (w 0x94018ca9b2326 0x284c0318a41017e 0x5c89140258022 0x1e945548ffd1b2a)) (q (w 0x290400183912146 0xe0088a1300c6 0xf444fc828914a1 0xc400bcb170192) (w 0x297c01289271366 0x284c0318a410006 0x2bd400b40038022 0x17b46b2401793ba))) (q (q (w 0xbc0bb8d64804b 0x284c00b8a9b1b2a 0x6c001899d0022 0x9400e401793ba) (w 0x5c52f8af515aa 0x6c4ee8003133a 0x35e2001ca7d0026 0x27e41e685ed0f76)) (q (w 0x2aa40158a2b0192 0x204c2148a890a56 0x399a009caa70542 0xbf421b832f1b72) (w 0x30c1ef817108ca 0x2b5481189f9038e 0x2aa41cb8c1f1186 0x10a454480e706b2)))) (q (q (q (w 0x4450983891026 0x29bc8668b64802f 0x18141868c670666 0x22440b88abd1536) (w 0xe2440984291512 0x7c41e880111426 0x8a47e7401b98b6 0xdb41b48d2b031e)) (q (w 0xec4575883907ce 0x408c0598923125a 0x6c4fc8de901b6 0xd0c1e88c5b004e) (w 0x39c1c4801714a2 0x44509801313ba 0x10a48ab8a8914fa 0xc55382a11026))) (q (q (w 0x210c1e881788027 0x60a00bc41120ce 0x92c1bd80070836 0x36fc03580b10a7e) (w 0x9c6fe81e1001a 0x1e4421480111bce 0x2dd42d383411c2a 0x1e0018aa71026)) (q (w 0x1c1ef8cf713f1 0x29043c8801714a2 0x10a4544852b0026 0x2aa4150801f1026) (w 0x4e0018aa714fa 0x1814005824f13b5 0x28ac03e86b30202 0xf7c1ee82fb13f2)))))) (q (q (q (q (q (w 0x100c7418c0d0772 0x3c5448a5f000e 0xd045ba89dd0b1a 0x1e2c53e80110106) (w 0xc5538013229e 0xec1db80fe800f 0x29bc29580e70712 0x169c2d18a8913ba)) (q (w 0x445098fb30852 0x2772005ca41229e 0x2c52f800f1576 0x4c3c5914f000e) (w 0x1e0018aa714fa 0x2d7a005c90b14f9 0x27d41f883f31d1e 0x2bd44ab818914de))) (q (q (w 0x23944748af90aa6 0x13ec38e86050e4a 0xf5c51584950652 0x27e40d2833d14a2) (w 0x1c2f183b90016 0x2a9c53e800f13ba 0x284c52083830006 0xed4528400b8022)) (q (w 0x2c06489f9067a 0x445098a410706 0x3c4ee878b000e 0x2e0018aa714fa) (w 0x7942fa83e71845 0x3430281a5092a 0x33459889f91456 0x379c06488b9017e)))) (q (q (q (w 0x3c4ee83230022 0xb041768f708027 0x255c5a4844f1b86 0x26dc5448ad7116e) (w 0x17d41cb86b51372 0x125430281fb07ca 0x27740088a13054a 0x27e40d28359001e)) (q (w 0xfda00bca9b14be 0x211454480811aa2 0x39bc34284791f22 0x172433089b910fa) (w 0x3a6c53785fb0d96 0x4450989270f82 0x178c68d89b312c6 0x340ea8b608037))) (q (q (w 0x1c6438f80cd132a 0x1b2c18385c90036 0x21f449389630bf6 0x3a6c4dc89b314de) (w 0xf5c52887c11a36 0x284c54d80171456 0x277419185e30022 0x2a9c3c58013001e)) (q (w 0x4e52f89f9034a 0x2ea00bc7c1213d 0x24ac00685d303d2 0x5c52880a50fa2) (w 0x3342a985311512 0xc8c1a089f90026 0x297c005800f13ba 0xc55380070f16))))) (q (q (q (q (w 0x3c4ee80c914fa 0x29ba005ca7d14be 0x284c3878c4f0dc6 0xa8a009c6c50022) (w 0xf4c2b98a89023e 0x276c374837514de 0xf7451580131536 0x88406e81790772)) (q (w 0xd0420e8e83181a 0x1e2c20185e30022 0x23dc3628fb3101e 0xd8c491803c802f) (w 0x1274019847508de 0x29f42f18a890b5a 0x29bc0088a13045a 0x23044198b248037))) (q (q (w 0xe24654803b10d6 0xcdc00d859513ba 0xf744fc8a511456 0x1b147d983df07a2) (w 0x203c4ed822d0f0e 0x29f400380171482 0x1ba453780111426 0x6e0018aa711ee)) (q (w 0x1194642818d1945 0x80459283e7114a 0x3b8c34c401d8712 0x86c16a876f068e) (w 0x2b6400e8a2b10de 0xe2401d88c101ba 0x29444ee8943066e 0x178c1658b172022)))) (q (q (q (w 0x8b43c386c50f16 0x4450980171482 0x29bc40789db0952 0x6c55388f70dd2) (w 0x6e003800314fa 0x2a2429580e70325 0xe2454d86f30b22 0x29c200ec0111426)) (q (w 0x743718a6f1c12 0xb2c1c48a51066e 0x4941ee8db913ba 0x3ecc3c580111426) (w 0x7654d8aa711ee 0xee41e182cb14a1 0x2a6c00e8a2b0026 0x100c00b8a410036))) (q (q (w 0x1e2c005880f11ee 0x1c2f18003154e 0x1874371400b94fa 0x7643028a6f0fb2) (w 0x1eec2f180111426 0x188453740139536 0x18dc1c48a891c12 0x2af401589f913ba)) (q (w 0x5e0088a131456 0x1ec44d98afd0f19 0x5c30280130fb2 0x1eec2f180111426) (w 0x6d44ee40179536 0x2b843c68a830bf6 0x26b44d9892f12c6 0x87c53787d903ce)))))))) (q (q (q (q (q (q (q (w 0x284c15281d90c0a 0x2a6c3dd85e30022 0x29ba00dc78306b2 0x2a24704878f1c4e) (w 0x27e44ee86370712 0x6c5158abd0056 0x9c54d80111426 0x3764371401b98b6)) (q (w 0x3d2453789710936 0xe245448e091e0a 0x2d44ee819f0c6e 0x2af440c802b13f2) (w 0x1eac00987ad1456 0x316c01380170036 0x2a6c2f180111426 0x14a47c0401b86b2))) (q (q (w 0x27e40cf8cf71a36 0x178c00b8abd0f5a 0x1e3c0088a130712 0xac4ee86371512) (w 0x2c1a00bc0131456 0x145c6cc8ebd1df2 0xec46188671206 0x1644537849109fe)) (q (w 0xe24544878f0f6a 0x178c0088a130c6e 0x1c3c50f401d8f06 0x7f41e18a6f1512) (w 0x27740158a2b03b2 0x6c5288017003a 0x1eec2f180111426 0x27e200bca9b154e)))) (q (q (q (w 0x7641e28a2b11e2 0x1eec0088a131d36 0xf1455e89f88037 0x164454486150786) (w 0x2f9c70a801b14de 0x210c4438c5a803b 0x8e440c40258822 0x36e47b4821900d6)) (q (w 0x1b8c51583dd0056 0x6c00e8a6f0026 0x29043c8802514a2 0x7c0088a9b002e) (w 0x46420c4013954e 0x36fc1a689f907ce 0x1e446f390111662 0x5e1a0886f1456))) (q (q (w 0x1a840e985172155 0x243c4ee401b8076 0x27e456f84a90036 0xbbc00b83df06aa) (w 0x1d6c3a6852f02da 0x35e423684750a52 0x1eec0088a13217a 0x26b45a388cd06b2)) (q (w 0x26dc4ab89b3124e 0x2ba453785e31ace 0x28ac1e187311512 0x94528834110de) (w 0x5e0098aa70f22 0x110406e90eb13b9 0x13c11684a906e6 0x1e0c0088a1315d2))))) (q (q (q (q (w 0x181c57583ff066e 0x6e4d68b4711be 0x346c00d87311511 0x32a4537401b878a) (w 0x111c544886715d2 0x27741e686370712 0xf440998b171456 0x3afc4fc801b14a2)) (q (w 0xa8400980171482 0x1c2f1800b1552 0x2a9c53e80111426 0xf74515400b8006) (w 0x5e1958a2a8027 0x28aa00dc2191455 0x1cac515401d85b2 0x9e16d8a2a804b))) (q (q (w 0x1cba015c2971455 0xa4c5154031854a 0xd66758a2a8067 0x28aa01ec86f1455) (w 0x361c515403f8e2a 0x10e0998a2a8083 0x28aa027ccfb1455 0x36e451540538126)) (q (w 0x16e06a8a2a80af 0x26a202ec3a11455 0x12e45154063854a 0x15602a8a2a80d3) (w 0x1be283850b0ac1 0xa82039cfef1399 0x13da03ac79f1026 0x40f40e287b30b4e)))) (q (q (q (w 0x2a03dc79f003e 0x1ec52f407d838a 0x1664373407b80ea 0x15c02a800b038a) (w 0x15603a807b0026 0x1548a7878b00f9 0x1d62a2800a80ab 0x299a02ec7d100b9)) (q (w 0x1ee81b8a351586 0x1761a28c1500b9 0x1f681b833d1481 0x273419e817d164d) (w 0x418c02a80d100fa 0x36402e8b1c80fb 0x2d9a02ec07d14a2 0x29d41bc806d0fee))) (q (q (w 0x3140c2800d0492 0x7c81e80d101b2 0x17602e83410f3e 0x294403ec12313b9) (w 0x15c6fe83b9182a 0x1e7c00f903d00aa 0x29440b4807c8107 0x34406b808280fb)) (q (w 0x10b2041cf3503d6 0x1bfc31680ad166a 0x161c3b68aaf0952 0x3c4426484a8810f) (w 0x21c17c8be70ffa 0x3cd40418587054e 0x15409f80c501a2 0x1743cf801f207a)))))) (q (q (q (q (q (w 0x27b44e189c68107 0x1ce5938072810f 0x2f440040898872 0x1e7c00f903d1196) (w 0x463c4e3408b8ece 0x77c8c78086811f 0x1ca047c7c1011e 0x22c303808f02fa)) (q (w 0x30542ce8dfd14a2 0x15402b87b316ce 0x20c579805d0872 0x3cd40f5867901ae) (w 0x15e3cf801f207a 0x2bd42658f191a31 0x1ce47188e515d6 0x12741be8e0b05e5))) (q (q (w 0x28f451a81270d96 0x39243e08a39139a 0x442c735806716ae 0x7040438073010e) (w 0x1f3c59040678112 0x14dc38585be80e7 0x20e88b877309d2 0x16743d880110de5)) (q (w 0x1e7c00f903d00de 0x1bc2aa87b280df 0x1cc041802500ba 0x1e7c00f903d00ae) (w 0x35c03e406f80aa 0x21e2ce86f28107 0x1bca044c1d70829 0x7c81e87b119e6)))) (q (q (q (w 0x19c528408b8f3e 0x167404580770f3e 0x31400687b316ce 0xee4762808901b2) (w 0x1dcc3e687d100d2 0x1cc02e843900aa 0x7c81e8af300ae 0x438a033c06f0f3e)) (q (w 0x1da460a80d900b6 0x20c2aa8b7480b7 0x2bcc033853700b6 0x40f402b807300aa) (w 0x152033c79f003e 0x1f34067406f80fa 0x161c15387731e92 0x1dca03ec0730a6e))) (q (q (w 0x1ba02dc7d100b6 0x15409f805d00fa 0x40f402b807300b6 0x1bca037c79f003e) (w 0x6fc5f38561225e 0x1542f489f880fb 0x29bc3288a888107 0x6ac1c78a9b021e)) (q (w 0x13c4ee8a1300aa 0x1f43d6806b0c8e 0xde406e8221037e 0x1dcc3e687f706f6) (w 0x154033813f00ba 0x40f402b807300de 0x438a027c79f003e 0x253200dc01b0c8e))))) (q (q (q (q (w 0x181c4dc880b15ae 0xe3c4fc8b511a36 0x6ac3cf801f207a 0x20c50987c100aa) (w 0x386c038802680d7 0xdec272810100f2 0x28b43fd87451546 0xefc035402796b6)) (q (w 0x1cc02d8a5113ba 0x3cd4123802700ae 0x6c06c8b5b0ed2 0x19c037804f0a76) (w 0x1e7c00f903d00ba 0x1f3403e401b8872 0x6c29b85870ee6 0x15c039805d00de))) (q (q (w 0x1e7c00f903d027e 0x16c21c807700aa 0x40f406b805700e6 0x6e068879f003e) (w 0x6c1a283471e65 0x1a200dca5f0242 0x2c00d80278026 0x1df41c681368037)) (q (w 0x1560088a12809f 0x4454a831d035d 0x16e1e68ec080af 0x462202ec55d0d2d) (w 0x38408740678792 0x1a4415b88ec80d7 0x1c6048851a80df 0x211a039c1cf0119)))) (q (q (q (w 0x1de0fd8721079a 0x276c4c3851f13fd 0x1e63c6840d153a 0x1f65e08a230f69) (w 0x44b2041c3f316bd 0x5c00e4089868a 0xac1a7843d170a 0x2f1200bc2f11d2a)) (q (w 0x204c214401d878a 0x22e0e389f88057 0xce12380331b25 0x293a046c5f913f1) (w 0x6440d8407580ea 0x2bd411b844d1682 0xf2c4d3899d15ae 0x122c31e8072811f))) (q (q (w 0x3eb430b8ecc80e7 0x2b5c57a83f308a6 0x23e4d3899d011e 0x1a1a048c49d055d) (w 0x129a049c6630e36 0x25654b8ac50f32 0x6da04bc7771811 0x17dc625409987fe)) (q (w 0x2761e888728137 0x23aa052c6271551 0x29e3bc86cf062a 0xd040ca817906f5) (w 0x3f4314857a8157 0x156434c40ad8f3a 0xd4409540af8eda 0xe4402a40b1881a))))))) (q (q (q (q (q (q (w 0x2d600d8aa68167 0x72205bc01105ad 0x73c01940bb8d9e 0x2f600889428067) (w 0x215205fc38912ed 0x1b7403c40c18eee 0x5e0e7801680f3 0x912010c77b0041)) (q (w 0xf1402c40c38522 0x2463c2809080b3 0xaf204bc097003d 0xe4405340c78796) (w 0x3263688b24814f 0x3e2065c7830e01 0x161459540cd8f06 0x34e3ca8aa8819f))) (q (q (w 0x2aa206ac7cd1551 0x1e4c55440d78f9e 0x3863fa8aa881b7 0x2aa2072c41d1551) (w 0x103c55440e9882e 0x3b620f8aa881d7 0x2aa2077c4211551 0x204455440f18e82)) (q (w 0x3d63158aa881e7 0x2aa207bc8071551 0x1f8c3a340f9900a 0x3f63f1863481f7) (w 0x27e207fc7e3102d 0x70c4fc41018bfa 0x41e0a286008207 0xc2407d870b10e9)))) (q (q (q (w 0x1e3435f86b9142e 0x3f2088c40d0dba 0x23207ec57d030e 0x149a046c5d500ee) (w 0x13626b84d3009a 0x25fa089c49d0981 0x160c06980a5019e 0x133c3d240cf8a6e)) (q (w 0xe2c1c689c8822b 0x46485989cc8233 0x46e3bb899e8233 0x47606b80d509d1) (w 0x1e8208fc6cd0235 0x1eec7ba41219082 0x3bc076807e8247 0x4961a08d3e81df))) (q (q (w 0x2761a180e90139 0x49e05280d30555 0x26aa094c55f06b5 0x3cd2096d063033a) (w 0xc5404b40418082 0x3940798468812f 0x29040b08aa6825f 0x433402a413194a2)) (q (w 0x4d65478aa68267 0x4de77d8c870f51 0x4e653d8c150081 0x4ee07280a317a1) (w 0x322a09ec0d501f1 0x49c06780bb01ba 0x23c3d240bb8eee 0x39405180aa811f))))) (q (q (q (q (w 0x1e9c578836e8157 0x4fe1c6877d01ce 0x39c411680e306d1 0xc5c0378b5e81c7) (w 0x2b3c06f90b880df 0x1bc4a08e9f16be 0x20b4750406f8efa 0x2444037830f0452)) (q (w 0x418c53e406f8efa 0x51676380688283 0x7120a3c545000d 0x51c0a04149a07a) (w 0x51e03a89dc8283 0x51a0a5c3c5148d 0x54652f8a7d001e 0xde2f7871f006d))) (q (q (w 0x20a034cc1500d1 0xe6c2f0844905da 0x1dc4738dc30582 0x228423888b31746) (w 0xec8c684bb113e 0x1ebc19986c514de 0x319c0ce83cb0b32 0x2a9c390831503f6)) (q (w 0xc543908c6701b6 0x5444ee80b503f6 0x50452f80751536 0x2a9c1bb8a408107) (w 0x20e0a881350106 0x4260848a8f0291 0x2d7a05dc0bb1511 0xfb438c8af51f5a)))) (q (q (q (w 0xdc5728ac9133a 0x4d63e083cb0f46 0x4c205dc77b0175 0x4e4528406980d2) (w 0xc4c18d83e7026a 0x1b541e588eb15ca 0x67405d819d1092 0x50454d808313ba)) (q (w 0x297c0a880750212 0x33cc58e408380aa 0x52205dc0d90146 0x45c32b410981e6) (w 0x20a08bc0a5019e 0x45a084c00b0212 0x42455341178b06 0x4c600980aa8213))) (q (q (w 0x4d61e88a7b097d 0x17cc00080f109d1 0x3dc32b87330bee 0x54606880028293) (w 0x119a0a9c9dd0212 0x304a045c08b1d76 0x3a1c77789811d26 0x2bac4538a51066e)) (q (w 0x1df43d3899b134e 0xf9c1ca86d50872 0x2904077808101d2 0x119a040ca9b0106) (w 0x75441241558026 0x63c58e80df104e 0xc06c819b021e 0x1e9c4d388391df6)))))) (q (q (q (q (q (w 0x2946af83950daa 0x2cfc171818d0116 0x3cc07a803502aa 0x452040359482) (w 0x4fa045c73301d6 0x129c54486bf0442 0x5242cb85830dee 0x29ec52883370006)) (q (w 0x37e06d80f90ece 0x22c59f8a410002 0x20401a80f70e66 0x1b543cf808301e6) (w 0x20c07981311536 0xd602a81530212 0x266c57584431481 0x1b5439087a72012))) (q (q (w 0x357c1f3839503f6 0x282040c0e5014a 0x26740018583011a 0x1df402787a71512) (w 0x1c841ca90091482 0x3bc04081fb0daa 0x13e07983e701ca 0x2e8c2b587571cad)) (q (w 0x1e9c4cd899d125e 0x1b545208a8901ce 0x181c0528d5f072a 0x2bbc06f40819536) (w 0x1b54390879f1482 0x3dc0458b3f0e66 0x2a6c079804f0102 0xd0473a40818106)))) (q (q (q (w 0x24bc5d18e570eae 0x1dec3d3899b133a 0x2941ca86d51512 0x2a6c041804f0c0e) (w 0x54c01a80810146 0x3934234408b8212 0x269c59f8195114e 0x1dec44087a701d6)) (q (w 0xe540fd86d501e6 0x1adc093408d8146 0x2a244408003032a 0x28c1ca8721011a) (w 0x22c079804f01ee 0x54c08480830102 0x4402a8a9b006a 0x13e3cf80b6806b))) (q (q (w 0x2063b685370255 0x994479801908fd 0x22cc5d185ab0592 0x1d4477388e50bce) (w 0x1c841e4810b092e 0x2d4445831503f6 0xe3c0d5800f1536 0x1f9c00a4019806a)) (q (w 0x1a3434385e70cc6 0x2e8c4d388391076 0x1ea44ce8af511da 0x640118144802b) (w 0x297c0078a7d1536 0x53c05a400f828e 0x1c840634019806a 0xe3c0078019062a))))) (q (q (q (q (w 0x51c01a8a9b14be 0x337a007c0111426 0x48200cc6c70ef2 0x8e39083cd0bd2) (w 0x7ec00cc7210031 0x358c030884a8107 0x1ec404387b280c3 0x3ba043caa7207a)) (q (w 0x3acc231846b0206 0x954043800a8117 0x412c553408780aa 0x21e0078087011b) (w 0x2a6c043808300a9 0xc347928a408107 0x21e759808b0156 0x12bc77a874b18f5))) (q (q (w 0x39bc701847719ea 0x2acc4b1868d0736 0x24c44a885131366 0x67c03b90650fc2) (w 0xec04383cd0bd2 0x2d9c3628a6f1512 0x2c82587b11436 0x1d44ee8721154e)) (q (w 0x20c06d800f006a 0x1de54d805503f6 0x67c831408382a2 0x20c4ee8395002a) (w 0x15436a81fb095a 0x151401a8a9b0e42 0x1c4a00ac0770006 0x1d241e685e91eee)))) (q (q (q (w 0x418c36a872103f6 0x1dc001801514de 0x5654d8055006a 0x54007802f13b9) (w 0x1de00a80b4805f 0x1dc041d0630005 0x29ec0748040810f 0x74009800314a2)) (q (w 0x1ea44ce8af50bd2 0x1dc04386d5072a 0x3c00a802f00aa 0x2a007ca9b006a) (w 0x2a467a4015a0c6 0x1a340a681d3200e 0x4cc01d80931cde 0x21f44b1895714de))) (q (q (w 0x26e44d989b707aa 0x17a40058c3d0e1e 0x67c39087bb079a 0x2a9c02a81fb002a) (w 0x3c54d807513ba 0x290412488b4802b 0x292c032839b00de 0x20e44538ba315ea)) (q (w 0x645438aeb168e 0x269c4ce85d90bce 0x48c0fd83951336 0x436c504800d0f42) (w 0x1e7c83182dd02ae 0x1eec54d87210eee 0x2de200cc015001e 0x3c54d80b30792))))))))) (q (q (q (q (q (q (q (w 0xd60a88014805f 0xd44ee80230031 0xc2a2802f14be 0x543bb804f0022) (w 0x418a00ac00f1536 0x1edc02b86c500b6 0x1d440985991542 0x1eec00f8a5f154e)) (q (w 0x540038011001e 0x50200cca9b00aa 0xe540b1401f802a 0x2a6c00f83cd16f2) (w 0x3c00a800700aa 0x296200ac019009e 0x665758099019a 0x2b2a00fc0150169))) (q (q (w 0x3f42bb4023a066 0x291a01ac5c5005f 0x2d0200cca330032 0x2b5c4cd801904c6) (w 0x3d6a00ccc45134e 0xf2c0a540298052 0xda419d85108083 0xe2c4e6404f86de)) (q (w 0xf140654057872a 0x9e00a802680b7 0x6fa032c81306ed 0x9c52f406fa1c6) (w 0x1c6038813680ef 0x3eb47658edb1f2d 0xf2c5a0900d006e 0x267457a86d500ee)))) (q (q (q (w 0x10bc1b889a715ae 0x27743bb8a9b04aa 0x34402a8027001e 0x3c00a8144801f) (w 0x1514001801e801f 0x9e1148368803f 0x2d400f800f14f9 0x5633d800f802a)) (q (w 0x10342c18ed300d9 0x20e4695401f801e 0x3201bc03b134e 0x1c5c52880d9002e) (w 0x3dac6c88059018a 0x1de00785e90eee 0xebc79a81e3015d 0x29ec07480090ee6))) (q (q (w 0x164528834307a2 0x1dc06d8a410efa 0x41402b800f081a 0x2944004801680ef) (w 0x75c79a834500b6 0x34aa00bc00f081a 0x29bc544805b8076 0x21e62289a71072)) (q (w 0x22bc5af80e7004d 0x24dc0cd818f1ce2 0x35147f88fad0bde 0x1ddc3dd8017079a) (w 0x20e44cd8b4715d6 0x31144ce8af5134e 0x5e03b810500ae 0x9e0828057010d))))) (q (q (q (q (w 0x9c2b1818f0c35 0x17bc85d88291292 0x4c6a28ff11f5a 0x1ddc3dd80170772) (w 0x269c41c899b168e 0x15c622899d15ea 0x3c03b8351020a 0x37464640179482)) (q (w 0xec01b8a89019e 0x2904537877d1b16 0xd440828057002e 0x154831800f00ee) (w 0x10461e4017954e 0x2bd402190630032 0x75c4f58c45133a 0x212013c00f1fde))) (q (q (w 0xde5028a010792 0x418c38b83cd0fb5 0x3fbc01b82150cde 0x3c4ce8af50f76) (w 0x1060858a5e806f 0x21452a805b14b1 0x19a021c9a71072 0x7c0218a33033a)) (q (w 0xd442ea80190686 0x418c1e68f6b0fba 0x267456b8af5006e 0x1eec0138c45134e) (w 0x6600780171fde 0xc2013c11d00d9 0x1a5c35c848f01e2 0x103437082150cde)))) (q (q (q (w 0x297a01bc00f01b6 0x27ac02a912300d2 0x19ba021c00f03ae 0x28144e582150d3e) (w 0x3c0a785e91466 0x45c070809480b7 0x314094800d0396 0xdc34b84a7091e)) (q (w 0x10343708c47042a 0x23a033c00f06a2 0x2814500819d0efa 0xf347f7805b00ce) (w 0x33546058a3480b7 0xd4452f8315033a 0x418c02183cd00b6 0x5e00780170032))) (q (q (w 0x27ac253848f004d 0x1b8410a80370d2e 0x2a9a00cc00f081a 0x6200bc163002e) (w 0x10343708c47166e 0xe547b54019801e 0xde374800e804f 0x3a021c6ed001d)) (q (w 0x854007405b8916 0x1a6375800e80cf 0x3a03bc671001d 0x124c00740858ce6) (w 0x22e247800e810f 0x3a012c025001d 0x874007408f841a 0x25634b800e8127)))))) (q (q (q (q (q (w 0x1c9a04cc699001d 0x3ebc00740a9802a 0x2ce808800e815f 0x3a01fc03f001d) (w 0x44bc00740b78912 0x32e598800e818f 0x3a066d0d1001d 0x1a3c00740cf90ea)) (q (w 0x37e1d3800e81b7 0x3a028c051001d 0x542a740e99d2a 0x3d656f800e81d7) (w 0x3a07bc9db001d 0x27fc00740f98dba 0x40e206800e81fb 0x3a082c5bd001d))) (q (q (w 0xe64007410986a2 0x45e17f800e821f 0x27a090c63d001d 0x11640074015802a) (w 0x4a6103800e813f 0x3a095c5d3001d 0xf400740c38186 0x4c6105800e807b)) (q (w 0x3a099c1bd001d 0xcc007413f83ae 0x226044800e8067 0x3a039c073001d) (w 0x174007407980f2 0x2c6058800e80bb 0x3a088c111001d 0x3a5c007409b8136)))) (q (q (q (w 0x6541f382e6801f 0x11401d82211c0e 0x2d1c4538af514de 0x31144cd89a7133a) (w 0x418c1e6879b072a 0x1ddc3dd8341007a 0x4244ee80552246 0x92c38880fa8283)) (q (w 0x1e6c08186bf0d72 0x3440a08aa6828b 0xe547444141802e 0x51e1a0837b01ba) (w 0x3cd20a4d12313ba 0x1e6c07281950492 0x2520a0c0170282 0x25a043c0870126))) (q (q (w 0xe5452f83c90356 0x24e14a89dd00aa 0x25e52f85f114a1 0x160c05680a100fd) (w 0x2c404085f30b96 0x14c02480fb09d2 0x40c831803f0066 0x3fc14a83410f36)) (q (w 0x92404789dd0212 0xfe061842e8067 0xa6c00f80fb0161 0x351404b85d51ad6) (w 0x418c1e6803f188a 0x9240f780330126 0x1e6c0818f35011e 0x34408482950682))))) (q (q (q (q (w 0x13a40128098803f 0x45c40204025818e 0x42401f80552246 0x35c29c8ae28067) (w 0x14c012403f8206 0x17dc2598a74804b 0x10601f84e9018e 0x354078806d0161)) (q (w 0x943cd80330082 0xd0401f808f0492 0x3cd455389dd0206 0x5c0a080d1003e) (w 0x1e40338110802f 0x3e407b824d2096 0xa3c044800c803f 0x47435c84a70a6e))) (q (q (w 0x3f404580310e16 0xf54081808701ea 0x7c00d879f052a 0x2a0a012c78d01f2) (w 0xa5400c8025049a 0x40c00d879f003e 0x38200cc78d01f2 0x9343b986b9028a)) (q (w 0x2f9c1a08e15021e 0x5c07c878d0032 0x1c5c06040178206 0x6604a80990d8a) (w 0x2a00fd12300a9 0x1645254017802e 0xd5c16e80ca804b 0x46a018c3411d66)))) (q (q (q (w 0xdfc6bf401f803e 0x13a019c19f072a 0x26e457588392172 0x1e1c1c4822d135a) (w 0xaec091403f802e 0x1e9c4ce8af51ace 0x10600b87790d9e 0x1ba024c083154d)) (q (w 0x11c27184e50202 0x37c066804d0252 0x11e01b805b0b3a 0x13e81e904b0f61) (w 0xdc03e80470015 0x2da2023c0170092 0xdc02380539026 0x45a023c0750092))) (q (q (w 0x3a4006406d80ce 0x3dac6c8813f0e2e 0x1e944d28f0501a6 0x36402d85e9033e) (w 0x1de406285850a6e 0x1b408c89dd002e 0x2a9c06c80c5001e 0x3a2006c00b008e)) (q (w 0x41c79a850b020a 0x31400781250b8e 0x16c29b80b701b2 0x10c033802280db) (w 0x9c02a40238682 0x92013c341007a 0x4d402a83950066 0x6541bd8a2d01ba))))))) (q (q (q (q (q (q (w 0x1e743bc802701ca 0x5c1a0803d079a 0x1b401189dd154e 0x3cd2006c047001a) (w 0x9600580238252 0x84485c82f500c1 0x407386cf026e 0x5c0cf8a4100aa)) (q (w 0x3e145448b330c22 0x2694575883912ae 0x1e9402c899b134e 0x67c2f484390232) (w 0x3940a34027808e 0xe543678f6b0146 0x9c1a08055007a 0x2a9c4ee8017008e))) (q (q (w 0x5c012800d14d2 0x1414689400d80ea 0x16c01b804d1f2a 0x1f400580df0b3a) (w 0x1d400b800d006e 0x13a4077813c801b 0x3cc05280d31452 0x165c29b809b0242)) (q (w 0x1cc1e68018804b 0x277479a80cb072a 0x66062805b154e 0x364062800f00aa) (w 0x3e0068047004a 0x11c098876d0031 0x15fa00cc00d00aa 0x13a41ca8133079a)))) (q (q (q (w 0x17542fb8aa713ba 0x16c02387bb0032 0x8c02886c50242 0x3c255800d0b2e) (w 0x94200cc01700aa 0x7bc09d8bd101da 0x9600b870d0e16 0x1a9c26a90fb0cb9)) (q (w 0x32c06c80e9004a 0x1db43b887690a76 0x16c0988d131e6a 0x3cc01185970242) (w 0x2746ad87de804b 0x31406580990e2e 0x1e9c1e6899d15ea 0x13a41ca80770266))) (q (q (w 0x29a402d8aa713ba 0x12ac01180510d8a 0x942ea85f7002e 0x3c25580550032) (w 0x3402381210b2e 0x3e03a800b002e 0x34007803700a5 0x34c2c28f7c801b)) (q (w 0x2592007c537016e 0x17b408d40198a2e 0xc5c01c826c804b 0x9e00b822d1ce2) (w 0xd42e6802901b5 0x14dc2c38f9b005e 0x2fea014c7911e22 0x2d1c6fb856f223e))))) (q (q (q (q (w 0x1274307892f12d2 0x34537402f802e 0xd608f80168067 0x50a00dc01b0091) (w 0x178c4538af5008a 0x309402089a7133a 0xcc36887bb00ae 0x154520801b045a)) (q (w 0x2cc02f401b802e 0x2c7e38a88806f 0x27741c48fd7006e 0x12a4520822d0036) (w 0xcc02a86d1001a 0x2d7a00dc0171d66 0x67c00c896f200e 0x5c39a87390bd2))) (q (q (w 0x2d1c309800113ba 0x30944d289571336 0x5c3bf87bb0bd2 0x6465489cc8033) (w 0x15c61289a71072 0x2d4019801b00aa 0x227c57a8c3c8033 0xacc01f87e0806f)) (q (w 0x2fc05c80c903f2 0x27741168389006e 0xcc00c83cd1482 0x5c00d85e900aa) (w 0xecc270401980ea 0x6e01382110866 0x1bd400480cf1e69 0x4c3cf800d0016)))) (q (q (q (w 0x1540028255002e 0x38c4294009802e 0x274c4168ea1062e 0x6c00b822d0efe) (w 0x13e433a8911126e 0xf345228d671f5a 0x439c87350012 0x3436780190f76)) (q (w 0x269c453899b15d6 0x15c7fe899d15ea 0x290400b808300aa 0x3401580bc8003) (w 0x640008aa7002e 0x4ac79a400180ea 0x2944069853714f6 0x400680bd0006))) (q (q (w 0x5c02a8005002e 0x246c03840039482 0x3fc47d6881f002a 0xa002c4ed079a) (w 0x344003400380ea 0xc000808c8013 0x2a9c5b380bc8003 0x5c0008003001a)) (q (w 0xc4000c0750016 0xf342f4801e8007 0xd0401e800d0006 0xbc4a740138002) (w 0x4c55340159666 0x15400a8a888027 0x43dd877f033e 0x277400b80030bd2)))))) (q (q (q (q (q (w 0x12a400580290066 0x5c0098001001a 0x52402a401380ea 0x28c072800d0006) (w 0x5655380010026 0x2a2404888650219 0x2c0cf803b16ce 0x3740ca822113ba)) (q (w 0x28c1a080e506f6 0x3acc02a804f0d8a 0x4c00a904b0156 0x1d400b80330002) (w 0x123400281128027 0xd0401e803b072a 0x267457a80130002 0x1b343d089a51212))) (q (q (w 0x19aa002c017093a 0x1c5c29b8583019e 0xd40608a890baa 0x441ca80050dea) (w 0x4c00689dd00aa 0xf340128a7d0efe 0xc0008341007a 0x2a9c00b80330d9a)) (q (w 0xc03280068007 0x4ba001c0130002 0x3146fd843f00c6 0xd04072837b007a) (w 0x12a409380010146 0x4400b8013001a 0x2400980070006 0x20c14a40018026)))) (q (q (q (w 0x452f40038002 0x3640168b1c800b 0xc3438b83ef14a2 0x1b3c475842315ca) (w 0x1dfc02a87bb0796 0x67400b8001052a 0x277400282c70726 0x1e0008003052a)) (q (w 0x5c004c0a700a9 0x1c002819d078e 0x414a89dd0006 0xe0398f348003) (w 0x1e831814f0009 0x45cc4e783e70271 0x1400084e700b2 0x5c00390630ef2))) (q (q (w 0x29c01189c8801b 0x418c00683c7034a 0x4600b8007000a 0x144c4ab828316bd) (w 0x1ef44d283110632 0x1a4460481152316 0x274c27386230f4a 0x6943bc85e90022)) (q (w 0x418c00683c7000e 0x2922003c017000a 0x16cc075400d80f6 0x1de45268a31093a) (w 0x5c36683cb1f5a 0x4e01080a88023 0x5845cb85ef1472 0x343668011003a))))) (q (q (q (q (w 0x12a409380bb0272 0x6744cd8969125e 0xf2c4ce8af51f5a 0x269c56b8b4107ce) (w 0x1c00080030f4a 0x5c00290630ef2 0x460008138801b 0x209468282270d55)) (q (w 0x1ac02588270bde 0x4dc18d82d1003a 0x45038a4914ce 0x3eb441c899b12d2) (w 0x2d04174899d15ea 0x30243d289a715ae 0x141e5819d0ef2 0x4a00ac01713ee))) (q (q (w 0x282c00e8b970bde 0x5c1e58fad1406 0x340088015025a 0x20e457a8b4107ce) (w 0x1e944d3899d15ae 0x49c00290630ef2 0x400380030952 0x6740044003802e)) (q (w 0x148318003078e 0x12001c9dd002e 0x2772001c0030426 0xe00180050726) (w 0xc5534007816a 0x239c4348ca88007 0x2600280070216 0x1a402e80851e69)))) (q (q (w 0x481e8067015e 0x37c00784aa801b 0x23a41c781ab0002 0xc00680550216) (w 0x1e00b8007000a 0x418c003800914dd 0x1e0028055071e 0x26000903d013d)) (q (w 0x14109800713b9 0x12a409380bc800f 0xc547800906ee 0x84c00b80070002) (w 0x580d1000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h64 h74 h90 h92 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),Z3982,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1568,(R Z2379 u126 126)⟩,⟨⟨Z334,Z3469,Z334,Z334⟩,⟨Z1023,Z4139,Z1023,Z1023⟩,(R Z1735 u33 33),Z2557⟩,⟨⟨(R Z541 u67 67),Z3651,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u71 Z1167 71),(R u101 Z1933 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z745 71),Z3816,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1393,Z2222,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z4008,Z917,Z917⟩,Z1589,(R Z2408 u39 39)⟩,⟨⟨(R u71 Z369 71),Z3510,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1072 u69 69),(R (R Z4158 u56 56) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2601⟩,⟨⟨Z581,Z3701,Z581,Z581⟩,Z1209,Z2052,(R u62 Z2771 62)⟩,⟨⟨Z772,Z3861,Z772,Z772⟩,Z1471,Z2265,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z179,Z3372,Z179,Z179⟩,⟨Z948,(R (R Z4046 u56 56) u120 120),Z948,Z948⟩,Z1611,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u74 Z470 74),Z3572,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1098,(R Z1842 u44 44),Z2645⟩,⟨⟨(R Z647 u69 69),Z3746,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 (R u90 Z1265 90) 121),(R u121 Z2109 121),Z2843⟩,⟨⟨Z796,Z3883,Z796,Z796⟩,Z1508,Z2299,(R u62 (R u57 Z3112 57) 62)⟩⟩,⟨⟨⟨Z267,Z3427,Z267,Z267⟩,⟨Z982,Z4076,Z982,Z982⟩,(R Z1653 u92 92),(R u57 Z2490 57)⟩,⟨⟨Z497,Z3613,Z497,Z497⟩,Z1128,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2677⟩,⟨⟨(R u7 Z707 7),Z3776,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1352,(R Z2164 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z840 65),Z3959,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1540,(R u62 Z2339 62),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3262,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z895 90),Z3990,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1574,Z2383⟩,⟨⟨(R u7 Z339 7),Z3479,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1034,(R (R Z4143 u56 56) u120 120),Z1034,Z1034⟩,Z1751,(R Z2565 u58 58)⟩,⟨⟨Z552,Z3658,Z552,Z552⟩,(R u71 Z1174 71),(R u101 Z1938 101),Z2722⟩,⟨⟨(R u71 Z751 71),Z3824,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1402,Z2253,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3324,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z922,Z4012,Z922,Z922⟩,Z1594,Z2415⟩,⟨⟨(R u1 Z398 1),Z3519,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1080,(R (R Z4164 u56 56) u120 120),Z1080,Z1080⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2615⟩,⟨⟨Z599,Z3712,Z599,Z599⟩,Z1220,Z2064,Z2786⟩,⟨⟨Z776,Z3866,Z776,Z776⟩,Z1477,Z2269,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z184,Z3382,Z184,Z184⟩,⟨Z958,Z4053,Z958,Z958⟩,Z1627,Z2468⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3578,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1102,Z1847,Z2650⟩,⟨⟨Z656,Z3754,Z656,Z656⟩,(R u121 Z1274 121),(R (R Z2138 u44 44) u58 58),(R u57 Z2919 57)⟩,⟨⟨Z801,Z3940,Z801,Z801⟩,(R u62 Z1515 62),(R u101 Z2311 101),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z288,Z3434,Z288,Z288⟩,⟨Z992,Z4107,Z992,Z992⟩,(R Z1657 u92 92),(R u57 Z2503 57)⟩,⟨⟨Z509,Z3618,Z509,Z509⟩,(R u7 Z1137 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2687⟩,⟨⟨(R u7 Z716 7),Z3784,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1362,(R Z2191 u44 44),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z849 65),Z3964,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1554,(R u62 Z2345 62),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3300,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,Z3994,Z902,Z902⟩,Z1580,Z2389⟩,⟨⟨(R u7 Z343 7),Z3498,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1049 u5 5),Z4148,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1757,Z2571⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z3665,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1184,Z2011,(R u101 Z2740 101)⟩,⟨⟨Z761,Z3835,Z761,Z761⟩,Z1412,Z2257,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z156,Z3333,Z156,Z156⟩,⟨Z935,Z4034,Z935,Z935⟩,Z1600,Z2427⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3527,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1088,Z1822,Z2626⟩,⟨⟨Z609,Z3718,Z609,Z609⟩,(R Z1232 u120 120),(R u57 Z2076 57),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z780,Z3875,Z780,Z780⟩,Z1496,(R u37 Z2278 37),(R (R Z3100 u92 92) u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3388,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z968 u67 67),(R (R Z4061 u56 56) u120 120),(R Z968 u67 67),(R Z968 u67 67)⟩,(R Z1631 u64 64),Z2480⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3593,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1109,Z1863,Z2657⟩,⟨⟨(R Z678 u10 10),Z3759,(R Z678 u10 10),(R Z678 u10 10)⟩,(R u121 Z1280 121),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z805,Z3945,Z805,Z805⟩,(R u90 Z1527 90),(R u101 Z2320 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3443,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1000,Z4111,Z1000,Z1000⟩,Z1724,(R u121 Z2519 121)⟩,⟨⟨Z522,Z3633,Z522,Z522⟩,(R u7 Z1146 7),(R u37 Z1908 37),(R Z2694 u120 120)⟩,⟨⟨(R u7 Z723 7),Z3791,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1366,Z2200,(R u121 Z2944 121)⟩,⟨⟨Z864,Z3972,Z864,Z864⟩,Z1558,Z2351,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3314 u120 120) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z907 90),Z4000,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1584,Z2401⟩,⟨⟨(R u71 Z365 71),Z3505,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,Z4153,Z1056,Z1056⟩,(R Z1763 u97 97),(R Z2592 u122 122)⟩,⟨⟨(R u74 Z574 74),Z3675,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1196,(R (R Z2034 u39 39) u56 56),(R u62 Z2758 62)⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,Z1450,Z2261,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z160,Z3339,Z160,Z160⟩,⟨(R Z943 u3 3),Z4042,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1606,Z2435⟩,⟨⟨(R u65 Z428 65),Z3536,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1092,Z1831,Z2641⟩,⟨⟨Z628,Z3724,Z628,Z628⟩,(R u57 Z1250 57),(R u121 Z2096 121),Z2824⟩,⟨⟨Z790,Z3879,Z790,Z790⟩,Z1500,(R u37 Z2287 37),Z3105⟩⟩,⟨⟨⟨Z261,Z3403,Z261,Z261⟩,⟨Z973,Z4071,Z973,Z973⟩,Z1636,Z2485⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3608,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1124,Z1869,Z2667⟩,⟨⟨(R u74 Z689 74),Z3763,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1341,(R u74 Z2152 74),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z823 1),Z3954,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u90 Z1532 90),(R u62 Z2332 62),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3452,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1018 u92 92),Z4134,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1729,(R u121 Z2532 121)⟩,⟨⟨Z529,Z3644,Z529,Z529⟩,(R u71 Z1158 71),(R u37 Z1913 37),Z2700⟩,⟨⟨(R u71 Z736 71),Z3803,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1389 u92 92),Z2218,(R u57 Z3001 57)⟩,⟨⟨Z876,(R (R Z3976 u56 56) u120 120),Z876,Z876⟩,Z1563,Z2368,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3259,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z891,Z3983,Z891,Z891⟩,Z1569,(R Z2380 u126 126)⟩,⟨⟨(R u7 Z335 7),Z3470,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1025,Z4140,Z1025,Z1025⟩,(R Z1737 u33 33),Z2560⟩,⟨⟨(R Z545 u67 67),Z3653,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1169 71),(R u101 Z1934 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z746 71),Z3820,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1399,Z2250,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z918,Z4009,Z918,Z918⟩,Z1590,Z2409⟩,⟨⟨(R u71 Z370 71),Z3512,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1073 u69 69),Z4159,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2606⟩,⟨⟨(R u74 Z583 74),Z3707,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1210,Z2055,Z2772⟩,⟨⟨Z773,Z3862,Z773,Z773⟩,Z1472,Z2266,(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨⟨Z180,Z3373,Z180,Z180⟩,⟨Z950,Z4047,Z950,Z950⟩,Z1612,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3574,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1099,(R Z1843 u44 44),Z2646⟩,⟨⟨(R Z651 u69 69),Z3750,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2112 u97 97),Z2850⟩,⟨⟨Z798,Z3885,Z798,Z798⟩,(R u62 Z1509 62),(R u101 Z2304 101),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3430,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z988,Z4078,Z988,Z988⟩,(R Z1654 u92 92),(R u57 Z2493 57)⟩,⟨⟨Z499,Z3614,Z499,Z499⟩,Z1129,(R u101 Z1891 101),Z2681⟩,⟨⟨(R u7 Z710 7),Z3778,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1353,Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z843 65),Z3960,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u90 Z1543 90),(R u62 Z2341 62),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3991,Z897,Z897⟩,Z1577,Z2385⟩,⟨⟨(R u7 Z340 7),Z3488,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨(R Z567 u10 10),Z3660,(R Z567 u10 10),(R Z567 u10 10)⟩,(R u71 Z1175 71),(R u101 Z1939 101),(R u101 Z2729 101)⟩,⟨⟨Z754,Z3825,Z754,Z754⟩,Z1403,Z2254,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R (R Z4013 u56 56) u120 120),Z924,Z924⟩,Z1595,Z2418⟩,⟨⟨(R u1 Z402 1),Z3522,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1081,Z4166,Z1081,Z1081⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2616⟩,⟨⟨Z602,Z3713,Z602,Z602⟩,Z1222,(R u57 Z2067 57),Z2798⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,Z1490,Z2270,Z3083⟩⟩,⟨⟨⟨Z185,Z3384,Z185,Z185⟩,⟨Z961,Z4056,Z961,Z961⟩,(R Z1628 u64 64),Z2471⟩,⟨⟨(R u74 Z479 74),Z3579,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1103,Z1852,Z2651⟩,⟨⟨Z668,Z3756,Z668,Z668⟩,(R u121 Z1276 121),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z2920 57)⟩,⟨⟨Z802,Z3941,Z802,Z802⟩,(R u62 Z1516 62),(R u101 Z2313 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z290,Z3436,Z290,Z290⟩,⟨Z994,Z4108,Z994,Z994⟩,(R Z1658 u92 92),(R u57 Z2506 57)⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,(R u7 Z1139 7),Z1905,Z2688⟩,⟨⟨(R u7 Z719 7),Z3786,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1363,(R Z2193 u44 44),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z853 65),Z3965,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1555,(R u62 Z2346 62),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3309,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z904 90),(R (R Z3995 u56 56) u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,Z1581,Z2392⟩,⟨⟨(R u7 Z344 7),Z3500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1050,(R (R Z4149 u56 56) u120 120),Z1050,Z1050⟩,Z1758,(R Z2588 u122 122)⟩,⟨⟨(R Z571 u44 44),Z3666,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1187,Z2022,(R u101 Z2742 101)⟩,⟨⟨Z762,Z3837,Z762,Z762⟩,Z1413,Z2258,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z157,Z3335,Z157,Z157⟩,⟨(R Z938 u3 3),Z4035,(R Z938 u3 3),(R Z938 u3 3)⟩,Z1603,(R Z2430 u103 103)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3528,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1089,Z1824,Z2627⟩,⟨⟨(R Z620 u5 5),Z3719,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1233 u120 120),(R u57 Z2080 57),Z2806⟩,⟨⟨Z782,Z3876,Z782,Z782⟩,Z1497,(R u37 Z2281 37),(R (R Z3101 u92 92) u122 122)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3390,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z969 u67 67),Z4064,(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1632 u64 64),Z2482⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3596,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1117,Z1865,Z2661⟩,⟨⟨(R u74 Z679 74),Z3760,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u90 (R u74 Z1320 74) 90),Z2145,(R u57 Z2924 57)⟩,⟨⟨Z806,Z3948,Z806,Z806⟩,Z1528,Z2325,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3445,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1003,Z4113,Z1003,Z1003⟩,Z1726,(R u121 Z2523 121)⟩,⟨⟨Z523,Z3635,Z523,Z523⟩,(R u7 Z1148 7),(R u37 Z1910 37),(R Z2696 u120 120)⟩,⟨⟨(R u7 Z725 7),Z3792,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1367,Z2203,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z865,Z3973,Z865,Z865⟩,Z1559,Z2356,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3316 u120 120) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z908 90),Z4001,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1585,(R Z2404 u39 39)⟩,⟨⟨(R u71 Z366 71),Z3506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1060,(R (R Z4154 u56 56) u120 120),Z1060,Z1060⟩,Z1765,(R Z2593 u122 122)⟩,⟨⟨(R u74 Z576 74),Z3689,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1199,(R (R Z2035 u39 39) u56 56),Z2760⟩,⟨⟨Z769,Z3858,Z769,Z769⟩,Z1452,Z2262,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z161,Z3351,Z161,Z161⟩,⟨Z944,Z4043,Z944,Z944⟩,Z1607,Z2437⟩,⟨⟨(R u65 Z431 65),Z3545,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1094,Z1834,Z2642⟩,⟨⟨Z631,Z3733,Z631,Z631⟩,(R u57 Z1251 57),(R u121 Z2100 121),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z791,Z3880,Z791,Z791⟩,Z1502,(R u37 Z2290 37),(R u62 (R u57 Z3106 57) 62)⟩⟩,⟨⟨⟨Z262,Z3410,Z262,Z262⟩,⟨Z977,Z4072,Z977,Z977⟩,Z1641,Z2486⟩,⟨⟨(R u74 Z488 74),Z3610,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1125,Z1870,(R Z2670 u56 56)⟩,⟨⟨(R u74 Z691 74),Z3764,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1346,(R u74 Z2156 74),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z825 1),Z3955,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1534,Z2333,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3454,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1020 u92 92),Z4135,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1730,Z2541⟩,⟨⟨Z535,Z3645,Z535,Z535⟩,(R u71 Z1161 71),(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z739 71),Z3805,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1390 u92 92),Z2219,(R u57 Z3002 57)⟩,⟨⟨Z877,Z3977,Z877,Z877⟩,Z1564,Z2370,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3260,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u90 Z892 90),Z3984,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1571,(R Z2381 u126 126)⟩,⟨⟨(R u7 Z336 7),Z3475,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1028,Z4141,Z1028,Z1028⟩,Z1749,(R Z2562 u58 58)⟩,⟨⟨Z546,Z3654,Z546,Z546⟩,(R u71 Z1171 71),(R u101 Z1936 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z748 71),Z3821,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1400,Z2251,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,Z4010,Z919,Z919⟩,Z1591,Z2411⟩,⟨⟨Z386,Z3514,Z386,Z386⟩,⟨Z1076,Z4161,Z1076,Z1076⟩,Z1799,Z2610⟩,⟨⟨(R u74 Z585 74),Z3708,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1213,(R (R Z2060 u103 103) u120 120),(R u62 Z2773 62)⟩,⟨⟨Z774,Z3863,Z774,Z774⟩,Z1473,Z2267,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨Z181,Z3375,Z181,Z181⟩,⟨Z952,Z4049,Z952,Z952⟩,Z1614,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3575,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1100,(R Z1844 u44 44),Z2647⟩,⟨⟨Z652,Z3752,Z652,Z652⟩,(R u121 (R u90 Z1270 90) 121),Z2117,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z799,Z3886,Z799,Z799⟩,(R u62 Z1510 62),(R u101 Z2307 101),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3432,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z989,Z4105,Z989,Z989⟩,(R Z1655 u92 92),(R u57 Z2497 57)⟩,⟨⟨Z500,Z3615,Z500,Z500⟩,(R u7 Z1132 7),(R u101 Z1892 101),Z2682⟩,⟨⟨(R u7 Z713 7),Z3780,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1355,Z2185,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z845 65),Z3961,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1550 u126 126),Z2342,Z3226⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3296,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u90 Z899 90),Z3992,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1578,Z2386⟩,⟨⟨(R u7 Z341 7),Z3489,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1046 u5 5),Z4146,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1754,(R Z2567 u58 58)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z3661,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1182,(R u101 Z1940 101),(R u101 Z2736 101)⟩,⟨⟨Z758,Z3830,Z758,Z758⟩,Z1404,Z2255,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z141,Z3328,Z141,Z141⟩,⟨Z926,Z4014,Z926,Z926⟩,Z1597,Z2420⟩,⟨⟨(R u1 Z404 1),Z3524,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1083,Z1818,Z2618⟩,⟨⟨Z605,Z3715,Z605,Z605⟩,Z1225,(R u57 Z2070 57),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z778,Z3873,Z778,Z778⟩,Z1494,Z2271,Z3095⟩⟩,⟨⟨⟨Z186,Z3385,Z186,Z186⟩,⟨(R Z964 u67 67),Z4057,(R Z964 u67 67),(R Z964 u67 67)⟩,(R Z1629 u64 64),Z2474⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3589,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1104,Z1854,Z2655⟩,⟨⟨(R Z675 u10 10),Z3757,(R Z675 u10 10),(R Z675 u10 10)⟩,(R u121 Z1277 121),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z2921 57)⟩,⟨⟨Z803,Z3943,Z803,Z803⟩,(R u62 Z1520 62),(R u101 Z2316 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z293,Z3437,Z293,Z293⟩,⟨Z995,Z4109,Z995,Z995⟩,Z1712,(R Z2511 u33 33)⟩,⟨⟨(R Z515 u3 3),Z3620,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u7 Z1143 7),(R u37 Z1906 37),Z2689⟩,⟨⟨(R u7 Z720 7),Z3787,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1364,(R Z2194 u44 44),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z856 65),Z3968,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1556,(R u62 Z2348 62),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3311 u120 120) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z905 90),Z3996,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1582,Z2394⟩,⟨⟨Z360,Z3501,Z360,Z360⟩,⟨Z1051,Z4150,Z1051,Z1051⟩,(R Z1760 u97 97),(R Z2589 u122 122)⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z3668,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1193,Z2026,Z2748⟩,⟨⟨Z764,Z3840,Z764,Z764⟩,Z1414,Z2259,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z158,Z3337,Z158,Z158⟩,⟨(R Z940 u3 3),Z4038,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1604,(R Z2432 u103 103)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3531,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1090,Z1825,Z2632⟩,⟨⟨(R Z621 u5 5),Z3721,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1235,(R Z2086 u33 33),Z2817⟩,⟨⟨Z787,Z3877,Z787,Z787⟩,Z1498,(R u37 Z2284 37),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3397,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z970,Z4067,Z970,Z970⟩,Z1634,Z2483⟩,⟨⟨(R u74 Z484 74),Z3599,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1121,Z1866,Z2662⟩,⟨⟨(R u74 Z683 74),Z3761,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u90 (R u74 Z1331 74) 90),(R u74 Z2147 74),(R u57 Z2925 57)⟩,⟨⟨Z811,Z3951,Z811,Z811⟩,Z1529,Z2329,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3446,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1006,Z4132,Z1006,Z1006⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨Z525,Z3639,Z525,Z525⟩,(R u7 Z1149 7),(R u37 Z1911 37),(R Z2698 u120 120)⟩,⟨⟨Z728,Z3799,Z728,Z728⟩,Z1378,Z2205,Z2999⟩,⟨⟨Z868,Z3974,Z868,Z868⟩,Z1560,Z2359,Z3239⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3317,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨(R u90 Z910 90),Z4002,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1586,(R Z2406 u39 39)⟩,⟨⟨(R u71 Z367 71),Z3508,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1062,Z4155,Z1062,Z1062⟩,Z1773,Z2594⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,(R Z1205 u56 56),Z2048,(R u62 Z2762 62)⟩,⟨⟨Z770,Z3859,Z770,Z770⟩,Z1469,Z2263,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3352,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z945,Z4044,Z945,Z945⟩,Z1608,Z2439⟩,⟨⟨(R u74 Z467 74),Z3546,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1095,(R Z1839 u44 44),Z2643⟩,⟨⟨Z635,Z3735,Z635,Z635⟩,(R u57 Z1253 57),(R u121 Z2102 121),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z794,Z3881,Z794,Z794⟩,Z1503,(R u37 Z2291 37),(R u62 (R u57 Z3110 57) 62)⟩⟩,⟨⟨⟨Z264,Z3424,Z264,Z264⟩,⟨Z979,Z4073,Z979,Z979⟩,Z1646,Z2487⟩,⟨⟨Z493,Z3611,Z493,Z493⟩,Z1126,(R u37 Z1875 37),Z2675⟩,⟨⟨Z702,Z3767,Z702,Z702⟩,Z1347,(R u74 Z2158 74),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z828 1),(R (R Z3956 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u90 Z1537 90),(R u62 Z2335 62),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3458,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1021 u92 92),(R (R Z4136 u56 56) u120 120),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1732,Z2551⟩,⟨⟨Z538,Z3647,Z538,Z538⟩,(R u71 Z1163 71),Z1931,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z740 71),Z3806,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1391 u92 92),Z2220,(R u57 Z3003 57)⟩,⟨⟨Z880,Z3979,Z880,Z880⟩,Z1565,Z2373,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3261,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3987,Z894,Z894⟩,Z1572,Z2382⟩,⟨⟨(R u7 Z338 7),Z3477,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1032,Z4142,Z1032,Z1032⟩,Z1750,(R Z2563 u58 58)⟩,⟨⟨Z551,Z3656,Z551,Z551⟩,(R u71 Z1172 71),(R u101 Z1937 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z749 71),Z3823,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1401,Z2252,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3323,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z921,Z4011,Z921,Z921⟩,Z1592,Z2414⟩,⟨⟨Z387,Z3515,Z387,Z387⟩,⟨Z1079,(R (R Z4162 u56 56) u120 120),Z1079,Z1079⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨(R Z597 u92 92),Z3710,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1219,(R (R Z2061 u103 103) u120 120),(R Z2776 u56 56)⟩,⟨⟨Z775,Z3864,Z775,Z775⟩,Z1475,Z2268,(R (R Z3076 u44 44) u58 58)⟩⟩,⟨⟨⟨Z183,Z3380,Z183,Z183⟩,⟨Z954,Z4050,Z954,Z954⟩,Z1618,Z2464⟩,⟨⟨(R u74 Z477 74),Z3577,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1101,Z1846,Z2649⟩,⟨⟨Z655,Z3753,Z655,Z655⟩,(R u121 (R u90 Z1271 90) 121),Z2122,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z800,Z3939,Z800,Z800⟩,Z1514,(R u101 Z2310 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z287,Z3433,Z287,Z287⟩,⟨Z991,Z4106,Z991,Z991⟩,Z1656,(R u57 Z2499 57)⟩,⟨⟨Z503,Z3616,Z503,Z503⟩,(R u7 Z1135 7),(R u101 Z1901 101),Z2683⟩,⟨⟨(R u7 Z714 7),Z3783,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1358,Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z847 65),Z3963,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1553,(R u62 Z2343 62),Z3230⟩⟩⟩,⟨⟨⟨⟨Z35,Z3297,Z35,Z35⟩,⟨(R u90 Z901 90),Z3993,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1579,Z2388⟩,⟨⟨(R u7 Z342 7),Z3495,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1047 u5 5),Z4147,(R Z1047 u5 5),(R Z1047 u5 5)⟩,Z1755,Z2570⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z3663,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1183,Z1957,(R u101 Z2738 101)⟩,⟨⟨Z759,Z3833,Z759,Z759⟩,Z1411,Z2256,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z155,Z3331,Z155,Z155⟩,⟨Z932,Z4016,Z932,Z932⟩,Z1598,Z2424⟩,⟨⟨(R Z410 u10 10),Z3525,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1087,Z1819,Z2619⟩,⟨⟨Z606,Z3716,Z606,Z606⟩,(R Z1231 u120 120),(R u57 Z2074 57),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z779,Z3874,Z779,Z779⟩,Z1495,Z2275,(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨(R Z966 u67 67),Z4058,(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1630 u64 64),Z2476⟩,⟨⟨(R u74 Z481 74),Z3591,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1106,Z1860,Z2656⟩,⟨⟨Z676,Z3758,Z676,Z676⟩,(R u121 Z1279 121),(R (R Z2142 u10 10) u58 58),(R u57 Z2922 57)⟩,⟨⟨Z804,Z3944,Z804,Z804⟩,(R Z1521 u26 26),(R u101 Z2317 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3439,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z996,(R (R Z4110 u56 56) u120 120),Z996,Z996⟩,Z1723,(R u121 Z2516 121)⟩,⟨⟨(R Z519 u3 3),Z3632,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u7 Z1145 7),(R u37 Z1907 37),Z2693⟩,⟨⟨(R u7 Z722 7),Z3789,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1365,(R Z2195 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z859,Z3971,Z859,Z859⟩,Z1557,(R u62 Z2349 62),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3312 u120 120) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z3998,Z906,Z906⟩,Z1583,Z2395⟩,⟨⟨(R u71 Z362 71),Z3503,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,Z4152,Z1054,Z1054⟩,(R Z1761 u97 97),(R Z2591 u122 122)⟩,⟨⟨(R u74 Z573 74),Z3670,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1194,Z2029,Z2753⟩,⟨⟨Z765,Z3841,Z765,Z765⟩,Z1447,Z2260,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z159,Z3338,Z159,Z159⟩,⟨(R Z942 u3 3),Z4041,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1605,(R Z2434 u103 103)⟩,⟨⟨(R u65 Z424 65),Z3534,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1091,Z1830,Z2639⟩,⟨⟨(R Z625 u5 5),Z3722,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1248 57),(R u121 Z2093 121),Z2821⟩,⟨⟨Z788,Z3878,Z788,Z788⟩,Z1499,(R u37 Z2285 37),(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨Z259,Z3401,Z259,Z259⟩,⟨Z971,Z4070,Z971,Z971⟩,Z1635,Z2484⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3606,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1123,Z1868,Z2663⟩,⟨⟨(R u74 Z685 74),Z3762,(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),(R u74 Z2150 74),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z814 1),Z3952,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u90 Z1531 90),Z2330,(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3449,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z1017 u92 92),Z4133,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1728,(R u121 Z2529 121)⟩,⟨⟨Z526,Z3641,Z526,Z526⟩,Z1151,(R u37 Z1912 37),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z733 71),Z3801,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1388 u92 92),Z2217,(R u57 Z3000 57)⟩,⟨⟨Z871,Z3975,Z871,Z871⟩,Z1562,Z2366,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3318,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z913,Z4005,Z913,Z913⟩,Z1588,(R Z2407 u39 39)⟩,⟨⟨(R u71 Z368 71),Z3509,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1067,Z4157,Z1067,Z1067⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2600⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,(R Z1206 u56 56),Z2050,(R u62 Z2770 62)⟩,⟨⟨Z771,Z3860,Z771,Z771⟩,Z1470,Z2264,Z3052⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3359,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z947,Z4045,Z947,Z947⟩,Z1609,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3550,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1097,(R Z1840 u44 44),Z2644⟩,⟨⟨Z644,Z3739,Z644,Z644⟩,(R u57 Z1254 57),(R u121 Z2106 121),(R (R Z2831 u39 39) u56 56)⟩,⟨⟨Z795,Z3882,Z795,Z795⟩,(R u62 Z1504 62),(R u37 Z2294 37),(R u62 (R u57 Z3111 57) 62)⟩⟩,⟨⟨⟨Z265,Z3425,Z265,Z265⟩,⟨Z980,(R (R Z4075 u56 56) u120 120),Z980,Z980⟩,Z1647,Z2488⟩,⟨⟨Z496,Z3612,Z496,Z496⟩,Z1127,(R u37 Z1885 37),Z2676⟩,⟨⟨Z705,Z3775,Z705,Z705⟩,Z1349,(R u74 Z2161 74),(R u121 Z2935 121)⟩,⟨⟨Z833,Z3957,Z833,Z833⟩,(R u90 Z1538 90),Z2336,(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3463,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z1022 u92 92),Z4137,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R Z1734 u33 33),Z2553⟩,⟨⟨(R Z540 u67 67),Z3649,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u71 Z1165 71),(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z742 71),Z3809,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1392 u92 92),Z2221,(R u57 Z3010 57)⟩,⟨⟨Z883,Z3980,Z883,Z883⟩,Z1566,(R Z2378 u126 126),Z3251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
