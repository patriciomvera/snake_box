import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2483662 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 139653278580836) (lf 1204357) (lf 1204357)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 141304224522429)) (node (lf 117110136283269) (lf 106115557138589) (lf 9445746397716005191840) (lf 3227973)) (node (lf 14966595743) (lf 1026937276964839556) (lf 16846282987) (lf 3506559)) (node (lf 1908903) (lf 119311307530437) (lf 2023669) (lf 117659824472116))) (node (node (lf 13490004101) (lf 3691421721) (lf 123709890928797) (lf 140203773386943)) (node (lf 963857191877664914) (lf 69823216705591) (lf 13134568226422340206628) (lf 3424599)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 139104127639781) (lf 2064508)) (node (lf 11611234469) (lf 9076798002144061571270) (lf 16980549861) (lf 139650191573046))) (node (node (lf 1187981) (lf 9224227824150619963546) (lf 69825498701911) (lf 141303419248833)) (node (lf 87421711769747) (lf 140200551833759) (lf 131407277777063) (lf 3424615)) (node (lf 12013887651) (lf 15906611405) (lf 132507192058031) (lf 139648178307096)) (node (lf 16174669997) (lf 53332287332425) (lf 17114783959) (lf 126456722931776))) (node (node (lf 1243039680132481045) (lf 35738221912093) (lf 1843297) (lf 3391797)) (node (lf 85837127663781805736280084) (lf 55530505183301) (lf 7584161865) (lf 3449251)) (node (lf 125906229502117) (lf 6107603027) (lf 1657386792527921232) (lf 102266124582956)) (node (lf 3959857203) (lf 123709622493385) (lf 16980599003) (lf 131955623329876)))) (node (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 9002857884217955877012) (lf 68725987057749) (lf 9445872513900345000124)) (node (lf 7822230220957683957892) (lf 103915996946589) (lf 1859683) (lf 3490121)) (node (lf 12819095703) (lf 15436792007) (lf 1941613) (lf 1409068)) (node (lf 127554490237064) (lf 8117540287063797563540) (lf 2007219) (lf 138550545711156))) (node (node (lf 13490135177) (lf 450585) (lf 139103053717709) (lf 9445881521099197104318)) (node (lf 88520954929301) (lf 140200686117051) (lf 130307497435301) (lf 3211615)) (node (lf 106113677893777) (lf 1925325) (lf 139104396091597) (lf 98966247473176)) (node (lf 1433771) (lf 9076798002144061472918) (lf 16443547829) (lf 117660227125306))) (node (node (lf 14027071633) (lf 35738222026805) (lf 140202833862875) (lf 3187075)) (node (lf 102815008776339) (lf 1581121) (lf 9076870068535266164902) (lf 3375473)) (node (lf 11611185315) (lf 62128917192777) (lf 140203773452463) (lf 102265050841116)) (node (lf 1581229) (lf 48933972287513) (lf 16577650871) (lf 116561655005256))) (node (node (lf 99516339626131) (lf 68723570810925) (lf 12986944727638820388896) (lf 3522869)) (node (lf 103914654638229) (lf 117111747322053) (lf 132506789404873) (lf 3219847)) (node (lf 15503515811) (lf 14698602707) (lf 9445818464107210014928) (lf 117659287601196)) (node (lf 12148170915) (lf 1008925627905638600) (lf 17114816699) (lf 125358687682646)))) (node (node (node (lf 13221601413) (lf 1396180759832092722) (lf 68725718491165) (lf 2089087)) (node (lf 118207768879251) (lf 7084401006900703232156) (lf 15772459235) (lf 3244369)) (node (lf 1318945) (lf 1477237858288402505) (lf 68727060930661) (lf 1572928)) (node (lf 102815948431523) (lf 9003002018649834291348) (lf 2023603) (lf 109963377180726))) (node (node (lf 918828891648401540) (lf 532505) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 119307280507017) (lf 140200686117039) (lf 9003056068993060733092) (lf 3490145)) (node (lf 123708011454617) (lf 6241787981) (lf 8855504637150434525356) (lf 109961363914776)) (node (lf 11745452199) (lf 48934106603593) (lf 974951) (lf 131953878499386))) (node (node (lf 10403111059) (lf 33539064504365) (lf 140202833862815) (lf 3514795)) (node (lf 981871590655615122) (lf 1441187619047702560) (lf 7047274597) (lf 3482023)) (node (lf 125906229436579) (lf 132506252353741) (lf 1974385) (lf 117658213859356)) (node (lf 16174817453) (lf 6510288921) (lf 8389615723) (lf 126457259802696))) (node (node (lf 99516339658901) (lf 106115557187741) (lf 123710025179297) (lf 3359035)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 16175145189) (lf 3441021)) (node (lf 100617059360931) (lf 1744981) (lf 974899) (lf 131952938975276)) (node (lf 12282388627) (lf 14967087323) (lf 1711436586065690716) (lf 139652339056726)))) (node (node (node (lf 7231862348606289805445) (lf 1107989974220161174) (lf 139103053766869) (lf 14093884496544902398014)) (node (lf 100615985488019) (lf 9298023808193998979228) (lf 15772442787) (lf 3473749)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 62129722466349) (lf 1835104)) (node (lf 1053944579064430763) (lf 1540295949653041234) (lf 1859795) (lf 125356540198966))) (node (node (lf 1433759) (lf 105016045559979) (lf 9298154428528259072156) (lf 141304358772929)) (node (lf 972865490711134344) (lf 140200551866551) (lf 13208400242012188368994) (lf 3424613)) (node (lf 11208532131) (lf 15906513101) (lf 69826572574823) (lf 125354526933016)) (node (lf 16040452263) (lf 6510288983) (lf 8523800663) (lf 116561118134336))) (node (node (lf 29139004497941) (lf 68723570860061) (lf 140202699579551) (lf 3522845)) (node (lf 51129505521691) (lf 17248559293) (lf 7047274569) (lf 3252619)) (node (lf 12148056197) (lf 1080978823225868432) (lf 13577312605488510992464) (lf 138548935098396)) (node (lf 16174817425) (lf 119311441764505) (lf 8255266875) (lf 117661971955796))) (node (node (lf 117110136316053) (lf 139100906021045) (lf 141302345474209) (lf 3522881)) (node (lf 8117414157133615890572) (lf 125907840311429) (lf 16040960235) (lf 3359103)) (node (lf 1368229) (lf 12544200349672429731860) (lf 811091) (lf 102266661453876)) (node (lf 3557072917) (lf 14967070931) (lf 1711436585126035516) (lf 139653010145376))))) (node (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 1098981675319574692) (lf 1810525) (lf 139104127525053)) (node (lf 6641530511650192507012) (lf 139101174472885) (lf 9445746397716005126304) (lf 3375433)) (node (lf 10671579287) (lf 127008023060679) (lf 16040943787) (lf 3539327)) (node (lf 15637733513) (lf 119311307415701) (lf 2056437) (lf 125356405981236))) (node (node (lf 10268844169) (lf 450613) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 963870386419859607) (lf 106115691405495) (lf 13134550210374361710628) (lf 3473751)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 130307900350637) (lf 2080894)) (node (lf 12684992683) (lf 8191327264458147414166) (lf 16980549845) (lf 105565599039546))) (node (node (lf 10805715081) (lf 9224218816401005428890) (lf 1576312652513886294) (lf 1157564759124345056)) (node (lf 102815008792731) (lf 7084410014100092207262) (lf 9076870068535266394310) (lf 3457383)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 140203907735727) (lf 94568469331996)) (node (lf 1581231) (lf 6510288981) (lf 17114783927) (lf 131954281152576))) (node (node (lf 86321931657363) (lf 68723839311917) (lf 53332690018385) (lf 3424565)) (node (lf 103914654638235) (lf 55531042054213) (lf 132506789404901) (lf 3473785)) (node (lf 125906229436549) (lf 14430150867) (lf 132507192107217) (lf 105564659515436)) (node (lf 3959873587) (lf 123709622493337) (lf 16980598971) (lf 138552693194836)))) (node (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 1098981675319459988) (lf 53332555767837) (lf 9445872513899808129212)) (node (lf 7822230220957885309060) (lf 139100905971885) (lf 6913040483) (lf 3162443)) (node (lf 14966579351) (lf 1646665) (lf 68727060930667) (lf 1474612)) (node (lf 1400875) (lf 9003002018649834406036) (lf 2056439) (lf 139650057355316))) (node (node (lf 900803498022609028) (lf 4362510361) (lf 121510330736797) (lf 9445881518900173848766)) (node (lf 84122774184073) (lf 106115691372719) (lf 9003074085041039229124) (lf 3375457)) (node (lf 123708011454621) (lf 1925339) (lf 139104396091565) (lf 100065759117336)) (node (lf 1433767) (lf 9076798001593970114710) (lf 16443416757) (lf 123157785346106))) (node (node (lf 1712273) (lf 35738222026797) (lf 123710025195679) (lf 3416479)) (node (lf 120409073901723) (lf 4362592317) (lf 9076870067985174806694) (lf 3408241)) (node (lf 12148056227) (lf 1513262256791060552) (lf 1080995317913796782) (lf 105563585773596)) (node (lf 1417361) (lf 5973385241) (lf 206716105719896) (lf 117661166649416))) (node (node (lf 117108525670547) (lf 68723570810909) (lf 123710025212121) (lf 3359031)) (node (lf 121508719763613) (lf 125907840344261) (lf 16175145191) (lf 3375485)) (node (lf 12282355879) (lf 14430134419) (lf 1007735) (lf 123156845821996)) (node (lf 12148170899) (lf 1008925627905540248) (lf 16846250171) (lf 126458199326806)))) (node (node (node (lf 11074183301) (lf 100617327796375) (lf 123709890978005) (lf 69826438225983)) (node (lf 100615985504407) (lf 9298023808194401697964) (lf 15369789603) (lf 3375445)) (node (lf 53328528777241) (lf 12101532535098593321028) (lf 62129722662957) (lf 1638472)) (node (lf 102816082649251) (lf 1761367) (lf 2056419) (lf 116560447045686))) (node (node (lf 918828892453732493) (lf 1531963) (lf 8265136760400524181660) (lf 141304359002305)) (node (lf 720660063086346376) (lf 140200686117023) (lf 9003074083391570215076) (lf 3514795)) (node (lf 123708011454609) (lf 6241755205) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 12819226795) (lf 5973401685) (lf 974935) (lf 138550948364346))) (node (node (lf 12013723795) (lf 33539064504349) (lf 140202699612375) (lf 3547567)) (node (lf 981886983952629915) (lf 12953575613) (lf 57731273498697) (lf 3506545)) (node (lf 12148121765) (lf 132506252353737) (lf 62129856946257) (lf 125354795368476)) (node (lf 1581201) (lf 5973286937) (lf 8389615707) (lf 131954818023496))) (node (node (lf 117108525703317) (lf 139101174472891) (lf 123709890961617) (lf 3522875)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 15638241481) (lf 3473789)) (node (lf 127005875298467) (lf 51133264076869) (lf 1007715) (lf 138550008840236)) (node (lf 12550824099) (lf 14832853203) (lf 1711436586065690684) (lf 125359358771296)))) (node (node (node (lf 84122371432581) (lf 1107986125593821334) (lf 139103053766813) (lf 14093884496544365527102)) (node (lf 118209782145171) (lf 1564735) (lf 1876069) (lf 3490133)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 68726792429613) (lf 1867876)) (node (lf 1417261) (lf 1540295950055702615) (lf 1859763) (lf 126456051843126))) (node (node (lf 11678236816) (lf 7010609527555859234970) (lf 9298167940976408625308) (lf 141304224686305)) (node (lf 972865490711117960) (lf 140200551866543) (lf 13208400242012188368994) (lf 3457381)) (node (lf 11476967587) (lf 14832738501) (lf 132507192090855) (lf 126454038577176)) (node (lf 16040583343) (lf 53332287348761) (lf 8523800631) (lf 117660629778496))) (node (node (lf 46731190542357) (lf 35738221977645) (lf 1008928926708973726) (lf 3211553)) (node (lf 18143888187405) (lf 17248559265) (lf 7584161893) (lf 3375481)) (node (lf 15369412773) (lf 1080987069898653840) (lf 1657386792662171752) (lf 139648446742556)) (node (lf 1080969475363537040) (lf 123709622509769) (lf 8255135803) (lf 123159530176596))) (node (node (lf 99516339626117) (lf 103916399599773) (lf 141302345375905) (lf 3547567)) (node (lf 10805829787) (lf 125908377182341) (lf 15906726115) (lf 3383707)) (node (lf 11208532105) (lf 12544182333624451366932) (lf 811059) (lf 105565196386356)) (node (lf 33538661720085) (lf 14967070875) (lf 141304224768189) (lf 126459138850916))))) (node (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 1098981675319574676) (lf 68725718605909) (lf 9445872513900345131228)) (node (lf 7822122132367603810436) (lf 106115557073053) (lf 9445746397715736690848) (lf 3408201)) (node (lf 12819095707) (lf 14362935495) (lf 16846250155) (lf 1245208)) (node (lf 1351817) (lf 121510330671253) (lf 2007267) (lf 126455917625396))) (node (node (lf 110511187435657) (lf 4362526745) (lf 123709890863261) (lf 9445881521099734106302)) (node (lf 963870386419851410) (lf 106115691405487) (lf 13134568226422339960868) (lf 3490135)) (node (lf 106113677893785) (lf 181426532859980) (lf 139104396091621) (lf 85772107743256)) (node (lf 12684992653) (lf 9076798002144061571222) (lf 16980549813) (lf 109963645616186))) (node (node (lf 1187977) (lf 9224227823600260169882) (lf 1576329145255452762) (lf 1157564759124345024)) (node (lf 102814874558611) (lf 9371810785588751483038) (lf 9076870068535266394278) (lf 3506535)) (node (lf 1351717) (lf 8707854109071898083468) (lf 140203773485287) (lf 98966515908636)) (node (lf 1974447) (lf 53332287332377) (lf 16577781975) (lf 138551351017536))) (node (node (lf 99516071190675) (lf 68723839311901) (lf 12986944728738600517712) (lf 3473717)) (node (lf 103914386186389) (lf 1459212463857270853) (lf 128108608659657) (lf 3506553)) (node (lf 8412526040113556504708) (lf 14698586323) (lf 16175194349) (lf 109962706092076)) (node (lf 12282405043) (lf 119311307448473) (lf 17114816747) (lf 139652204838996)))) (node (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 68725987057693) (lf 9335178535360133824700)) (node (lf 87421443301523) (lf 139100905971869) (lf 7181492323) (lf 3195211)) (node (lf 14966841503) (lf 12101532535098593321028) (lf 62129722712109) (lf 1490998)) (node (lf 58827831877675) (lf 9002984002601856041108) (lf 2023651) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 532533) (lf 139103053717661) (lf 9408965512754617893054)) (node (lf 119307280507029) (lf 106115691372703) (lf 9003074085041039229092) (lf 3408225)) (node (lf 106113677861009) (lf 15705260236) (lf 139104127590605) (lf 102264782405656)) (node (lf 1564847) (lf 1777753) (lf 2023543) (lf 125356808634426))) (node (node (lf 10134659219) (lf 35738222026781) (lf 140202833862871) (lf 3449251)) (node (lf 120409073868947) (lf 35738356260897) (lf 1908841) (lf 3441009)) (node (lf 15369281699) (lf 123709085556937) (lf 1144046262788374702) (lf 109961632350236)) (node (lf 1974445) (lf 6510288969) (lf 2056315) (lf 123158724870216))) (node (node (lf 117110136283283) (lf 68723570745373) (lf 123710025212113) (lf 3424567)) (node (lf 121508719730837) (lf 112713432342661) (lf 15638257865) (lf 3391869)) (node (lf 15503581351) (lf 14698569875) (lf 974947) (lf 125355869110316)) (node (lf 12550856883) (lf 6376104027) (lf 16846119099) (lf 131955757547606)))) (node (node (node (lf 13221666949) (lf 855784546461073558) (lf 139103322218715) (lf 14093884496544902529118)) (node (lf 118208171548823) (lf 9298023808194401632412) (lf 15772475619) (lf 3391829)) (node (lf 53330676293661) (lf 119310502125765) (lf 68727060930637) (lf 1736788)) (node (lf 837765199746654370) (lf 12618104422856315822162) (lf 2056403) (lf 117659958689846))) (node (node (lf 1302673) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 141304358904033)) (node (lf 972865490711134356) (lf 105015911309487) (lf 9003074085041038983332) (lf 3375461)) (node (lf 7084274890716363292816) (lf 14027432133) (lf 1957999) (lf 117657945423896)) (node (lf 16040452267) (lf 48934106603545) (lf 974903) (lf 139650460008506))) (node (node (lf 7748434236364146507923) (lf 68723570860085) (lf 122610245099679) (lf 3383707)) (node (lf 981886983952621714) (lf 17248559295) (lf 7584161895) (lf 3359091)) (node (lf 11611185285) (lf 123709085524113) (lf 62129856913489) (lf 126454307012636)) (node (lf 1974465) (lf 123709622509781) (lf 8389615675) (lf 138551887888456))) (node (node (lf 99516071190661) (lf 103916399665325) (lf 141302345474265) (lf 3350935)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 16175145161) (lf 3506557)) (node (lf 127005875364007) (lf 48933972254741) (lf 1007699) (lf 139649520484396)) (node (lf 12550824083) (lf 16846135515) (lf 1711436586065559612) (lf 126458870415456)))) (node (node (node (lf 10268778629) (lf 1107989974220062870) (lf 123709890928845) (lf 14093884494345342271550)) (node (lf 118209782210711) (lf 69823350956091) (lf 57731139264581) (lf 3359063)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 132507057873125) (lf 1884262)) (node (lf 59927477723173) (lf 122610110881943) (lf 1728691) (lf 131953610063926))) (node (node (lf 9731940489) (lf 9224227824150620029098) (lf 1826911) (lf 141304224686273)) (node (lf 1269787) (lf 140200551866527) (lf 1612353544764842082) (lf 3359079)) (node (lf 12013838499) (lf 15906480325) (lf 140203907735787) (lf 131951596797976)) (node (lf 1433773) (lf 5973401673) (lf 7986798679) (lf 123158187999296))) (node (node (lf 46732801155093) (lf 35738221977629) (lf 1144037465621479582) (lf 3375405)) (node (lf 33537319477269) (lf 1153027620231151776) (lf 62129454227529) (lf 3408249)) (node (lf 15369281669) (lf 1728595) (lf 1657386792662171728) (lf 98967589650476)) (node (lf 1466419) (lf 123709622509721) (lf 17114833147) (lf 125358553464916))) (node (node (lf 117108525670533) (lf 139100906021021) (lf 9445746397716005191888) (lf 3178821)) (node (lf 10805829783) (lf 954875284611965060) (lf 16846266603) (lf 3408255)) (node (lf 15637733541) (lf 12544200348022960848916) (lf 679987) (lf 109963242962996)) (node (lf 11363464594523139899412) (lf 14698569883) (lf 141304224653533) (lf 131956697071716))))) (node (node (node (node (node (lf 10872832132) (lf 139653412798566) (lf 10872832132) (lf 10872832132)) (lf 1098977826827436180) (lf 51133398294557) (lf 9445872513900345131196)) (node (lf 7822230220957885309074) (lf 139101174472861) (lf 9445746396616225063072) (lf 3457353)) (node (lf 14966579355) (lf 15436677319) (lf 9224444023324234498218) (lf 1277980)) (node (lf 1908901) (lf 9003002018649834406084) (lf 2007251) (lf 131953475846196))) (node (node (lf 13490069641) (lf 532535) (lf 139103322218653) (lf 9445881521099733975230)) (node (lf 1253401) (lf 106115691405471) (lf 134705812644037) (lf 3359067)) (node (lf 123705863938201) (lf 1794253) (lf 132507057823949) (lf 94568200896536)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 16443547861) (lf 116560715481146))) (node (node (lf 1319057) (lf 1548349) (lf 123710025195735) (lf 1157564758318907584)) (node (lf 120407060603027) (lf 9371810785588483047582) (lf 9076843046387410583718) (lf 3441003)) (node (lf 55528894341157) (lf 1712209) (lf 140203773485231) (lf 100066027552796)) (node (lf 16174817455) (lf 5973385289) (lf 16577781943) (lf 139650862661696))) (node (node (lf 117108257235091) (lf 33538661785629) (lf 12986944728738600517664) (lf 3506485)) (node (lf 121506572230805) (lf 1459221259950293061) (lf 15638257893) (lf 3539321)) (node (lf 12282290339) (lf 14295916691) (lf 16175177937) (lf 116559775957036)) (node (lf 12550840499) (lf 123709622395033) (lf 17114816731) (lf 123159664394326)))) (node (node (node (lf 10000375941) (lf 4228309043) (lf 68725718556701) (lf 9445872510601273245884)) (node (lf 100615582834835) (lf 139100905906333) (lf 15504023779) (lf 3342667)) (node (lf 8191210140627843104918) (lf 1477237858288345156) (lf 59930565189677) (lf 1523770)) (node (lf 102816082665643) (lf 9003002017000365523092) (lf 2023635) (lf 105565330604086))) (node (node (lf 774704907479523460) (lf 434201) (lf 139103053652125) (lf 141304359002353)) (node (lf 119307817394327) (lf 140200686117047) (lf 8707908163813707907236) (lf 3440993)) (node (lf 123705863905425) (lf 5436448837) (lf 139104127590573) (lf 105563317338136)) (node (lf 1958063) (lf 53332287348821) (lf 1040503) (lf 126456320278586))) (node (node (lf 10403094675) (lf 68723839311931) (lf 123710025162911) (lf 3482023)) (node (lf 837756402579759250) (lf 4362575905) (lf 62129454243941) (lf 3457393)) (node (lf 99517413499043) (lf 132505178579145) (lf 1144045712696983726) (lf 116558702215196)) (node (lf 12953428113) (lf 53332287234073) (lf 8523849851) (lf 125357748158536))) (node (node (lf 86321931657349) (lf 106115557187765) (lf 123710025212065) (lf 3506487)) (node (lf 6936696433977169445004) (lf 125908377215173) (lf 132506789388489) (lf 3416479)) (node (lf 15503646887) (lf 981902380739747986) (lf 974931) (lf 126455380754476)) (node (lf 12282388643) (lf 104576584825608357357961242) (lf 2072701) (lf 138552827412566)))) (node (node (node (lf 13221798021) (lf 1107989974220161190) (lf 123709890977949) (lf 14093884496544902529086)) (node (lf 118209782161559) (lf 9298010295745849426076) (lf 15504007331) (lf 3424597)) (node (lf 1297071879269613592) (lf 128107668906183) (lf 68727060930605) (lf 1753174)) (node (lf 1053937981860438178) (lf 12618104422856315822162) (lf 2056371) (lf 123157516910646))) (node (node (lf 1433745) (lf 94905178124558541550600218) (lf 9298167940976811278492) (lf 141304358904001)) (node (lf 972861642219094152) (lf 105015911309471) (lf 1892455) (lf 3391845)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 62129856929895) (lf 123155503644696)) (node (lf 12819226791) (lf 53332287348809) (lf 8523800679) (lf 109964048269376))) (node (node (lf 1220629) (lf 68723570860077) (lf 140202699612319) (lf 3326229)) (node (lf 1286173) (lf 141300197744801) (lf 62129454243913) (lf 3391859)) (node (lf 15369347237) (lf 132506252353681) (lf 62129722695761) (lf 131951865233436)) (node (lf 1974417) (lf 119311441764553) (lf 8523833403) (lf 139651399532616))) (node (node (lf 117108257235077) (lf 103916399665309) (lf 123709890896033) (lf 3506497)) (node (lf 8117414155484147122316) (lf 117111747289221) (lf 109412288176133265261609002) (lf 3539325)) (node (lf 1035927981531652258) (lf 12544200349672429731908) (lf 1007667) (lf 100067638165556)) (node (lf 1482805) (lf 14832853147) (lf 14020088513050138345532) (lf 131956428636256)))) (node (node (node (lf 110511187370117) (lf 4362526773) (lf 139103322218709) (lf 141304358887615)) (node (lf 819742003801809042) (lf 69823350956087) (lf 13134568226422340206660) (lf 3408215)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 139104396091627) (lf 1966192)) (node (lf 11068532865973856010252) (lf 119311441649815) (lf 9224480056518695862450) (lf 138550679928886))) (node (node (lf 10805715085) (lf 9224227824150620029082) (lf 69825498701915) (lf 141304224555201)) (node (lf 50031738724379) (lf 140200551833775) (lf 1612353545167503463) (lf 3408231)) (node (lf 11476983971) (lf 13758931085) (lf 140203907735783) (lf 138548666662936)) (node (lf 12953444525) (lf 5973401625) (lf 17114783975) (lf 125357211287616))) (node (node (lf 46732801187861) (lf 68723839311925) (lf 1144036915530088606) (lf 3375413)) (node (lf 51131384602653) (lf 1613893) (lf 7047258185) (lf 3424633)) (node (lf 99517413499013) (lf 5839167571) (lf 1657386792662138960) (lf 100067101294636)) (node (lf 3691421747) (lf 119311441666201) (lf 16980599019) (lf 126458065109076))) (node (node (lf 117110136348821) (lf 106115557138605) (lf 8302034753247350751392) (lf 3195205)) (node (lf 12819112095) (lf 1026932878649892996) (lf 15906726059) (lf 3441023)) (node (lf 1368201) (lf 12544200349672429617172) (lf 13651140118577370775602) (lf 116560312827956)) (node (lf 103915996881045) (lf 16846119067) (lf 141304224653501) (lf 138553766936676))))))
set_option maxRecDepth 524288 in
private def p2483662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c4788976918f231c1bc49d982b6080a4ebc33f096527561a4846893a7026c10d49d18916127a4e7c2e309ba1292331c0510cc5273620589cb8782272a46bc2e311ad272e171837e93930b7c1bf49c7824a03e24e2c5b1100d270e2c9858309e612b24e0c097043126fe27384ac937b023c00341d9928e177c2ca858303b119960b382168cc7040c06a464f85e612c2326c6630cca193432786f10d7617dc2b984a09317123c273898a9377264c0ae89b9831212b4258833d001a0bf24dbc15d11d1216e08f885a936b025c10d80b50172002443c431186920c424d9c0970435082e24785c50606139426342018402162410546b78d6e1bb44d8c4a10ae617ca4cec419133926be37d869c935b07b4151823e9357013c1fb80d0935309bc0f38202934f136c28885cb134b20bc2f949a382ba06224d0c0470075265e2ca8996933f0bd41c3499d86ca0e3a4cdc2830c11266624782ef09ca12c24cbc3870bbe17844cac2f50659264e2d3815d05f612c24c8c2eb0659263e049803a931b0d941c3498b829a12b24c4c1c50075261e28e8985892212aa4c1c0770719260600f82f1063d076641d82e9070d071e0ec81c7007525fe28f897d8a520cb2345c047035e00ea324c6490d160c924bdc09706060e9a4bcc5390882186a4bbc48b094125d618484ed060925ce2e785f29067078412a81fd106617ca4b8c10707f611724b7c35f072d187608c803a8c3718742b5861a92db15c42bb8618805b16242c1802d031d0df6204837c8c1f049409387bc86fb183c0fe85770afa17d41be890d8de2194637086968c1f198c333864d0ca21bc434d890c8c17182c2c1860e92c7116401d418f831e00ec06182b7047d063e0c7896292d70bbc25549698a7215624b3c5c904311a36346832492cb09d411f4963856a08f24b0c24b0f65257e0ad820692bb170c10c495b899a172a4acc78d04a21d7a15dc2bb057a00ea4abc86903f921e60f7887892ab01cc21685a306c60e2a485c1ed01860adc48542a7854a0a9a4a9c4410c3124c607d823f048603fc4984951837a00ea4a7c5810c11039611e80e50489253615c8218929705ac15a8214929301a441449478bbe178419649458b46250e21682870c11250612d82490ec124fe44786ea927b0ac4159803a9277049405c493982ce086a49bc16b007524d612d825f0ee524ce0fa81f3000d24c60d9803a925f05340c4492d829e0822297c52f0959248e2d2814f124524ae29284ac92530cf419d8604924f05bc0c449258b4a248e145820292431774302491f8b7e189a48ec31f06420bac1ad464b8c96246e36e85ca92330c0c2e283a6922f173c28d85f2922b0d9c1c6491382ce001a488c8450979243e2ea85f4921b0df42ba85f492170864484c58b047d241e36886f2920b169c17784b09207059c0f7821a9203122c26884a291ff1a6c2e586510dc90a9e153803a91fb1aec36886988cb305ac32c82ab11f7164410e48f982ce07bc10a48f78d661bd247ac1ad11e703fc01d465985560852329c6530cb123c641686b691df070c01d48ed8d9623ae37786b691d3053400348e78296080a472c1e90405238e1b2838a91c30c8418f83350601237e32686ae91bb177c41d48db8b4e166424988c1071923661d988d786be0dea46ac5c10749234e03688be91a316941418204919f07ac03282049147228c34a48cd919a07240e687c2919b1d8c0ea877091971684297860691930f9403380b6918f20e436e48c586a60c82461c77d02b61f3a460c067000d22fe1b38054917b1b8435c48bb87ce04c405c48b98f9e13c43e948b780f20f9405b48b58b4a16ac3f148b389e6056c0c448b18a4221b2457c88f0d5522b6374868c9157085c10d810901410e062cc8381096122a621686088cef19dc358c6b30d61229e23388a58dda228e37786ac91430d8c1d3489f90921b2a44ec88f0d91226e0f5806d040922660368006912f07ac00346c18dc21b0244ac74d1127102c08a846691232204103488f8df61be2446c6e10dbd222e24784e70989222642186da910f0bec442c1eb110707a4003488182a2058c003487f80da21f6040800690f710f430a413d827a21e60f8800690ef10b4306466d8dc219b243ac1e502de085c26384c9092a06ec2a64873872e21c637f886f8dc21a82436c52d065921ae1df87ca90d3194c334486786c60e82432c06706ce0e2a431c38b070e019c00a800690c316a403c807500ca001c249885d89622174256485f881e17d242ec33d05f9216e097803a8dab1b542bf46bd8db6195632a86bd097d216603f820890af16ac03c820a90ab0474096803a90a710342334851824204cc01d484f891612ea426c2df06f520ce41986f09097194434d48498dde1bb2423c36d0b3d211635a88438df61af2335c6fb0cd5210636d86550d7a12ea41fc665107b1b4435d46798ca619e241dc41908520cb241cc6ef0d2920de01a8037058520d619584389067193433148318baa17ca417c6ed105b1bbc36e46618dde1982415c5e50bce0cb2414c14b104f056400348258276001a411c065000d208620d842f0659207e1dc83d10e6920763ec83b90fb5206e3cd881989aa1e7240bc7f509aa1fda40ac2ef070d204e40887fb09aa1ff2408c4db09a2200a407c79909b61e72112c14b000d087e10f82250e51) (q (ReplayFast.packedGroup 6 0x7dc49e82dd094e20d4212841711ee152c28086270b5a088c3ca881b137b0d7c48fc5cb0732243e4d786da91ef129c2a2832c906b129c14b83750bd2247c2a54833875a18ae2428451007518a60ea8a22894f18ac2c5862886eb0ca441a40ef8b02188a00dc22f06e217bc21a801b03aa1cbc0778a22852705340ae89bc81df075c0e2861d0b86075c0e2803b0582024c10e821902fe21e403780b28083088c395401b8bde0dc41ba83c3086a08bc134819b080628e400d872f0f86145c2fc86ed0de21bbc37086dd0d7201043df81470ae1010613485170bf21bc437086970dda1bbc36e86eb0df619c40cd85ef03ee129c26684d509c21f043db85bf091e00a451782230f1e28b40b7829b05720b040c484c50f460a4c01d81450d1607842ea8833046a010402b80bd01dd129e1e1818f0b96088c3dd85ad0ade16c43c7809706ee1f0416f848f09ce05bc25585890435006e2f78371033628e42018375078608bc134801b0e7a145c2fc86ed0de21bbc37086dd0d2e1ae40fc82230e560abc2e185710e72129c26684e70b9616c439d457189b612842b685ca894f0f0c253837705be12d40a6815d000e04f410c8217013605bc39a873b09aa063a253c56f06be172c39a84d509c21cec515873083f31bc43708697078605140a385710e72133425a82df03f1006e2f78371033628e420183750786006c0a284a711ee0abc2e1890f096a0cec218832b0bce0fc451a862c83f307e41bf4a35945a1302487c269099a15c448785f90a2e1ec40f68181042d23de1e1826911ee13342b885f90a2e1c7a47bc4a7028a12d416f83c304d2088c0fc879d06fe145c34dc69b11ee17e22bbc6df0dba1b8437786f10d2a17d42ba8376896b12d42c284ae894f051c0a283c304d215dc2fc8571094e088c40745718de21b8434b86ed0dde1b742e581f90ade0de2253c7fd099a204c270816f0f9e00a40c4401b88060dd41e1826906e2006c25382af0b8615dc2fc86ed0dde1b742b8881302de0874519c1c3123b024c0e9803a8f3705bc10e80970d6f1fb4326c35f073115de28d85170ff915c625385c3080609a40c785cb0ae215ac2b685b10bea1bdc378867b0dc219a435c81fd00ae28d2253c40304d2088c3ce880f0f32145c32685770bf21adc0fe86f10dde015c37086cb0dba1ae4253401b8446006c38644a7894e16fc25b818f0b9615b451944a790361e6c21dc5b10b95006e1ba85ef06e210d4092819b14720abc2e1837d003616142cd84930432085c04b808f000e01bc21d84b50306049403780bb09e60fa221dc00d14810df61be8219042e023c09c843a86fb057443c401b880609a41e182230bde0dc40cd8a3900360c9c194833b096612bc2c485810b0628ec1be82af0432025c049845a86fb133451e401b880609a41e182230bde0dc421a8125033628e4218832b0bce0fc451d82df06fa015c00d84ad099a28f415785c30c5a129c260c1af0a95129e27284c105fa08740068097147d006e16f83710b121604253891d055e086410b862d012e023c04981b90076152c0b98007003629061798a3f87d202ea48ec79d0a2e17e437686f10dde1b8436e869706ee15bc1af85cb0f2a138440d81d30f2200a41ef8303123928ee25984af0b1216042668a3b147b1e7428b84e70bf21e6c37685b10c9528ee15782170c5a06e4260854a94730d04299832b086128d615785ef086a049451a8a39012e1fb43f58517145a12843f44a398cb202cc51bc023007528d61578125012608740bf80b2946717bc21a81250f3a1e6c3ca851709421e64273848f03a628bc01d8095016600a43c88a3186921582517c16d0a92131221dc15d000d0dd611787bd0e6e17bc1ba819b03ee28bc1118796886b10ec1938434945f0abc2e181d3145e05ac01d8093023a086416e81ed02fe0a5c07680b2945f170c10b821d0b2e025c049862707e2116a1bac4030c6e088c3cb82af0b860dd42d985b10fce1fd404b816f04390dd613487f70a2e17e437886e10d721bdc33d86690dda1bbc36e8a2f0fe6051c26d85cb094a15dc1ba81fc945f28b440b85cb075a0f1c1d987cd0fce00a404b82db017128b6273816f091e085c10e84c710f2025c18289a38042268a515c16f041528a616f8322944f140c0cb45418b0216140b68541098928960f0825503f91b662e78618831f16cc2e5402d8b0616240c7802d024603e2340c6d90d01288e111878e944316cc26d85ca943f02e450ec0bb009a029233fc5cb0abe196e36f86e10d99045e08b867f0dd2196a46fc31b12ea0c8a350c8df0d41286e2c585810a52181250cc3a707520da422e4a17897a210c3754a158baa284e20685f48d1f1a3c1924a1183ce09d41044a0f885a0e2a506c36307ae0e2a505c419080123ce10d8219036e23ca504c5eb1359243e12a890e872316ac103859d07190e261c485870721281e2c58216940b01bc501c063000d15de2bb857b0bee280635d84a093ff00a418f49fd88120de24fdc57506f127e62d489d893ef0b8c4e849f5921a0de24f9c8bd093d27c62f981cf913e15820dfc1cf037e00ea4f7c6bb093d241e08984688d77241c35d49ed84fe080a4f5c5110be527a603c8204907f20fc0fe49e780fe08124f2c10d08bd278e2ee8722820f041c06a49e18cf20b424efc1a9033127760b7821693b7) (ReplayFast.packedGroup 6 0x26661b28a0a93030f944c0497789a225da4a5c1ed129522ce01488b28a8313ac2a049758b4e2662491c5a31339226e0f48922903b16ac44d46978d2e20724adc1b5144d039e07389aa909f14e442746e189b21e9236fc56b0ade1e8234ac6df0dba1b8437786f10d2a27ec2fa493b803a21e2489c5c50606130a456c30313fd0c9619288ad0d5123d6111870c91df14d425d467b887a18b2339c67b0ce519c637d8670905b011c47a46ed8dda20b435c48df8926050a45dc09b043121ee26c85ca8dab1bec36a4851832208f241ac88f0db5206e0e981c305ba205e08d803a900f0ecc1e587348ff3172404e82188d6f0f1c35b47a193ea17d23cdc6dd12b51e5e04b83a28e7700a405d473792ea131237cc82f0be11ae62d884d50b951ade27085ca8cfb072438443a9905e17d21d1c3a30b1e0ea2324c5cf0be90906324867c8037006c38481c90e2108ee120859704751a761e183cb0e6d1a5e1e183b30fcd19a62d985b50f29192e3d587b508821ea230fc223045e1caa21cc0d70871183e04883a48037006c0ea87108ae30d7c1bc455584461e42257c64b0dd90df610c8217012624da1bac475042d07e61af861e827b05ac10b401b803608bc134840306e217bc09e87c30e7a202c2e785af0bea1bac37686fb0dde1a7437c86dd03f21f4c1be86b70052088c3ce83df06ea025c49d843486fb0f0c1d987f70fda0dd6111879d012e00a445d41f98b5e0f1c2e58223099a136426f879d10061ff42e3816f0f36123c1ba413d803608bc13484030a2e17e437686ef0dba04f40fc8817095e0df42e544af89aa13843e841f983f20df61e3871283f307e413485170bf21bc437086970dda1bbc36e84af0b9613341be44af8b5a15bc2d785b506f21f1c3a087f10f42015c02f80970eb60494059801d02de10c643c821a86fb09a428b85f90dda1bbc36e86eb0df61be42e5822309b613843e787d70e621e443e5848f0b9e17240b78a2d06eb1314149c29b0a6a185a0fcc2690a2e17e437686ef0dba0e4c2d983b30b96288411184cd09c21f3c3c8848f02de171c18284c6827b100c13485170bf21bc437086970dda1bbc36e86ad0dd61bec37c869d003608bc0cd83710bde0dd421a8a390cd204f42d9835f0766172c1bc83771442088c266805705be07e41be87a10e8200a4149437d8b9e110430a855508c90a4e2e3896f08821f1c40081250386074c51680b3021200ea0fcc7370c1e1fcc3cb8029091e12bc14980b2827b100c117801b06ea17bc1b884350cd204f41e187370fce13b4218413d880608bc00d83750bde0dc421a866904d2145c2fc86ed0dde1b7409e87370ff21f9c21885af12b504f6201822f0bde0dc40cd83751472006c21a866903f209a401484ed08621fc43dd8a350b9e16bc0b785c70386269c0c487e903a6057409e837d0076042410d443187be1714181842508620fce1f983f1074107e613485170bf21bb437786dd04461bc437086b90e6a07e4395857102de082c39c466984d2145c2fc86ed0dde1b7433488170e320f0c2e5880709aa1cea403c2690a2e17e437686ef0dba201c2e5812509aa1f0240bc5af1389201e13485170bf21bb437786dd0b96088c26a881b0fd6025c1ef8029017119a613485170bf21bb437786dd0dd61bec34e85b306be0ecc2e5881709aa201c30fc441072d0dd6117870506ea1c42212c33b066e0c6220bc53510f50dd620182690a2e17e437586fb0d3a006c1b8861f06ea16cc1af83b307310dd620182690a2e17e409883e70dee19ec334819b0bde07dc3f885cf005202ec05c804d082e0dd404480150026237c1a383370a6627c426684db096a1fa220bc02907ce04c405c80bb009a015c212841701da039c037832d000e088c3ca816714121ea45128145028e062427987e88c3f088c01488bb012e1c3223ac2ad055600ea020c3410659006e00d822f04d2066c2f781f70082170c23a861f0e5e0abc41a86270b2e17a44158217084a05ac14b885105b920d6228862b83a623ba30fc61f02620abc0e981d503861404236846b0c5514062e184a70c4e165c280821702de152a30fc5c30c3e16cc2d887bb0f820f74226809702de0e942ce821a8c3f187c2018835122611bc0978a2e9227244c20189b508d6075c517c5c31456129c31385430b2e00ec04982189227170c011801d10f228ac10c8217011e244a515c2bf058200ea4dac5c3017602e402b809701261eec1af83790d261bec34e8397087a12141ab8351007620ac15f8626906b170c0cd87c30a2e17e437686ef0dba172c26684db09aa13843df87c10f6e123c0b78a2d07ce28bc262885b0c42076c314c3550909187e2e183ad078e0ecc3db87bb0052113404b80b9074a04bc2ce88f288eb170c20186350c7211d423c872f0f86145c2fc86ed0dde1b74314861f0b960f1c1d987b70f7600a4419c0970171187e2e184cd09b613543df87c1091e05bc516861f098918a62d985b10f761f040b789b48083006c020863914450106314801b045e0dc44198041144611b423984771456066c2f781f7144620d450fc0350046287a41ac33706b224f40e1802905ba20d405d4a3584461e5241ac0ed106928ae0e9833706b2070c01488bb012a00ea47bc93d0c4d20ce11780410c52006c511813103a6070c419862b08d60f740cd83710bde))) (q (ReplayFast.packedGroup 6 0x2d360d9819696970ac42a18624969314445a3c48b099e1282568cad108cd2d162dc8b39888226bc4b7421f843e1caa115c2890401088611582210f1d08ae1158b389687212448b4b418a721bac59fc8431675022e220853901162cea59ec1e30542084259dc48b099e12ea110c77b04421cba59cc21f0eed2cde08180a0966b131418b84ca95b701cc1f2838892d32b6c00344638de61a9c375888f099e14e44b484630c292cce0f7817304352cc60c98142965f02d400480b8965b14e454d43b5881e0ed2595c1ef000d0116022818880b3017c02c87329653173c51dc40d114d284e2e78a1293a707c44e9496583ce259247dc8a308c9085647d82148d8316e41db84410d8215cc2bc8a3a949b169452644c98b8a13b418184c8836f06cc0db814293af0d0c4eb48e58b52054447249fb93f617c2593c37b0af2127a10ec1d3038611d401d809304392c9604b85c907b22282500ca01122d263e2e3898e957f2afc36d4b2391e21282590c09301712c7e05d80fd016d2c7605d80b701fa262258dc01d000d235610d859d11a92c6617188d8962f123c58ac5a10955205e21785290c1904a60948816962715d41cb4b1184d22c442d487789623091c134826d0ef21d240ad8a8495f32be42f9496b8b4e25aa587c6db161b210c4d78a89072925264a48a848d531d8428d87ac888b1aa42224b0b935e0e6a584c619115e119a44ec89d0c2d2ab62888aac960f28b429c889c960b01cc1c44b03911e28b2580c9af0c992bfe29c87b095fb163c1c64afb82160292343c6870d3123be21e88ee95f315cc24f41cf839e17e257bc38907160bc457ac367000d229e45385f495e70024009818895e30d2426b896895df01ac03e800690a7044c4294ad195a21ab2350c6a10729213e26785b7109d2bb62b685730df31be42e54aeb82be001a574c07907212b9e16f849e95ab09fc51f466f948e0e6a04fc3a70742042c026809e86030cec180466d8cde19b435286ff15a92b9603a800694330e8c1d38a190b3a04343fc492582a62492439c217053621cc30d42fd85fa12aa451c8a306ed2b8e1b1838695c301c41024adf8af212e256ec4950b3d2b6e03b838d001a02da56cc41907152b5e17889828a9f15a40d7854e95ab0e5c2ba895285fb005c17e4ad38a26156a568c83906f11b0625c808b8d8a1b0435286ff072a15d454c4087810e00040454acf8a3e0cb2566c49f11fa0dda565c10108bd2b2603b88c0958f0bec00984b4958b22c4259456188160d241e081150ac12b0e14189f89583223c4a94a478d4a1b122b0c469148e1582477c8ef0c45221e103888707212afe42184bc957b123c2634abb8b3a0e2a55cc32d05f6248a55bc15b040124ae278892a956b0f941c64ab38f1a17543cf4ab184be093c3bc49f580b6103c4fa8a8a955f06c4557485183e62142557c13f032d26260eb8988955b23b424f4aab82a6079c13a8202955303f404f4aa786a60c8a552c01505fd014e02980a4931f11d410b821902ea263a551c1e504352a862d5807914212a7e2d382ef096216142cc838c953b0a043a44685893e1a141894a9b92e6227e44f855a953316e42208614952f17cc44f8558951f016c2078a8f15152a5624f857906ed0a163a282850eb92a4e04d836b12310ed61da857095230db40f5859e951f1bc4328837e951b1bc432883769517175412c885e951315e425e4a878b8e125c0b984c4950b080c10081eb03d229924f6c5a902c227b2541c09d0075095612782550ef52a0615086168c83190438c47718eae0a243b84a7f87a61f224aec2af12b929f6140827f0e85266e2d2899a94f7124c2594a798b521ffa53bc43d0c3129d61a3847e94e71684292860494e30cb429487c294df1e1c292878294db16cc4b74a6b851a1c1a534c5b50eed299e0348a6580f6001a531c6330e45101e0f28204866718c431787f686630cc4197837e84f70de4199837a81bf037c1bc40bf86c202fc20383ed04f5110e1f6844294c329843e3862f0f852986319863d1015297e3c586330ef50fb61b083ed06f129760af820094b70a7430c4a59853a290252bc493000d295621e8a538a7216dc30a4a5185d61394255489d913a156a527c5df0a421832526c28d0c11272641c89c88d0b23ac3424a4b8bae0a744a94a49842e086c084804d014123b6476855a948f1ac43694a45809a001a521c5d712a529062eb8a2c947f07941014a3d850e03e251dc8730c2928e616f830c92a716e44a94a2f881604542344a2d8b6e14e430b4a27891612f2512c105021a1002295c52b0c15282e2ef85e110d9282628989ce93ff07a40a78202938b07ac0348204936b0c0c2618599074126ae0818051014926762c18595071525460e58950829307b40c8814902ce050c2c6821b042e024c15a8999839600ea484c583047d21d63c883d30e5521ae43a886b0e6121d61de83d30e6920561e883cd0e611bee2d384910b3d1bbe2d388148dd317b406589ac8daf0d0419e838e8d8717b4361823e8da3164448446cf8b4e12ca363c5890b3a0e3a361c0cd000d1ace2e388748ceb17844cc46578cea195a346c6e90d1913de37784f68d4b1acc35246898d661a22353c6d10d9d1a1e36886c28aff1b44343427b8df609ea27bc6d70afd0fbe36384f684f71a9c1f7402d84f600b20c7c3b9031d) (q (ReplayFast.packedGroup 6 0x25c1ec8968934716242cd816f134621e2629cc4d1846025c6254c518b6a1c32465c0150961208612385a11196181c30485210ebe20841338746989f2f0c19649838b4e260a291c5230d9d31361178704886305bc61a8430989705bc10a498385f6260a624c16f0439311e0068b6a988b012c01d452f8b42055c297495587b22552621c2eb0961310605a80bb012a28da582c42d160930fe0258568987b28ac1be492f82ce24ba61dcc3b075e0f043e54c3b8fb20edc3e44c37804a30da61cc025007530de09180ba913f227c2f94c35803a05bc10a8af3186720b405949a389ce268a618c82d165d30b6546864894ff0f2c53f473787a61c4a12fc737099509560fb8c2d04aa097c3d14c2d985a1f12129c253185f09741248748985b09243d942538f46094c3a54b89850e2e22615c5b10b661faa094c12901f11bee2f286fa862b0e2c18a838e9853139c247899310f2167a613cc270ffa137c3e94c2789c2136c3e74923924622c25e3c36307ae2f1a612c36b0b3d308e2d987169843248c19649438c66250a4a6c1ed1299307e0268082983b05cc4554c1b85e20e22538c7c30a3e29c260cc2e90659305e2d787229153278c4544c158fb6109c3a74c138a7e1312282c505028530361b18c0c926b24d43e282690ec500ae273802a98230e1c00a838a813b18ac16a809d04292a961c3838b12522a9241ec83d093d00ae24789b7134600aa607c2d7043130361eb86ee9817005418d4c0985e6001a603c01510f130161778388980707b410d4c0183ca2b0a336c4410cd92fee1468bfa938317240f689c097ff05645f94bfd8a22136c5d94be387b22f8a54dc5171535104628a84110bf12cde28b85f290b316ac42c42a5854a08fa06fc217166e085206ec0dd01bd2fee2d28bf980e2101a5fbc57514a52fd61ae839697e701d4100490d85c614441bb890d0be10b3e16782cb16112fc60ad892a93cf16ac4f34bef83ca081a5f6c5c913812fae13c8204942316a40b08a1097d3054c1004be787b2219a5a7c07f0b562d3a488c48b122227da5f2c5c910cd2f8e03c888697c316944734b9d8ff62e743f948ed8a262dfc26788ec903709c40e982a710352f7e11082b500752f7602b8b7a97b7171c0b9821697b3088c3ce4bd79086213a5eac5eb0bd21532241c4830e312f4e2f18bd18b4622a25e7c88f179b173c4a94bcb8f0e28b43c24bc98a2212925e3c2e908560e1a5e2c2f100fa0e325e1c607068218225e0c56b0be500fe07980f7007e00c25dfc2190b12165c0f286050f112ef60f382049777293c436860c921f0e5448785ca97730bec3634bb7905e245a5dac4d10b952ece20483c30df12c9e17183c7164d2ec6204837e975f22342e54bad8a360b8c5b94b7b907221244fd4acf8a3a12b240bc607102e106c567460f86d6183a5bac40f06be0ec43d04b578442085c0a181b305892bae0388b56829f053c575430d8d120c325b2c9e30b4610643024b45804602ca045c3af0115118e2db846292f717244bd49bb8812173c2fa85db0dd5105e2e2841690e716e443945db875e2d1205fc5db017d22662d58898914b099445248878b4e221a4d1c9a3137525ee1ef897a942b096450a4b1184ae2c42066c5ed019926162d389848427164410945658aca2dea4fbc4d313ed2cf62dd8b3c969718dc5a54a6d8b862d92495c5a1125529462478a5092630ecc5364035806a24c24e9c5c913a529f62e48b74850b29f41424a4f8b42293a5d5c3e7154d2ea61f8845e8d0f122c1af83b105c612f4343837a974f16042c6885c974b01d45d1c159040d029658f80a481cb162c2c880e497430bbc1c64b9f8692135c1864b9d8f9e1b043f44b4d866a0d62361c48b09a61282152c2a5048604ec0cb40cd819a07d4002800106561b0c5a682429737135c4d7884315be0e625ccc22f0e152e5e0b785c715792e56171837a966f172459b4b8389da171c0b78303098e074c0e18b82862f0eac18b83a4934713cc4d14b93909217c25c8c4f30955261617784f313092e3e577838e971b01ac0034b8b80fa01ac4744b8995a2206a59cc5cb16721b6a55ec4e715792e1e2908606970b0a6c521484d891215e442684b08427167410983aa9707166c3fcc4750ff200ea015c0450056062215ac1ed02d60ad410b4b81850e10bc3054b7f828e144c5a34b7d845e08a43bb46c189ae14e43604b7b834e13e42994b7980062bcc00a84b10356123c0bb493f927e29025bbc49702d213125a1cb430df92dd61b5809b07552da62698a268443086c0848216843f088410f872e87df20e44e6418d8a6e06341f7483f8a26051c41f8b46879f0f3c1a48b6896e717dc3788651117a2a525b8c269028e07f25b7c3671052167410348a5881a04544524b6d871a0e2c16f8403093e1aec2fc4b6b871a0e2c19d82fe96d3044c20688a588d222942fc4b67808a076a5b2c16b057e085a5b1c1ef0cc92d861b3804d071d2a26544839896bf05bc10d4b5d8a2e25ca59bc051166d2b460e98474882f0c0c489841707411576284855c8d5f04542058ad08aa70ebc20484410b9e1bc435786ff0be211942a98a9896b7207441448e783d2239a5acc2a114852d5e13b82048d37016c207869b06f12d5620787a096a7178c0f38279047d2d461318916969f0a04203408b8b72022a44cc8990715) (ReplayFast.packedGroup 6 0x9942fa86f10dea194444686b10b9611a426684d1068e0c743f482df02b616a4356837e805b00a41f281e5075a00b42e586b9099a134432b88c3087e0b3c01481e50b4a307452d8b090fb9296e52d88af915e224a60ec5a5005207943a98b0982b62bfe4978bcf040d296e1af8c5d14961abc3d6805712bd10fe21f87a914b61aaa461c07118ee02cc08c8aff126d195e0f283ad05c2195c28782cf859e1f8c3a785cf18b10b3e1af88950b9e102416789ba912b1d643ff86af02b616a4356c057040d1a3e36c82cb1375195e3ec8751087e1fb43f4840b0d5a07340ad85a910921da4101826104f219243f7402d875a1b6c372888f0d6200b432b843f18ba292c44987a68caf01c45fd8c770166316c08c86d9053624da016c6e50d621b7442483ad05c210fc28786570fc61d3c0168a128caf1b9435886db111e224c63787588a1f169413c840711ce2f3a21fc7d911261d42170c1e500e22bac05985811839018663f861903ca07dc02283ad014e0fa41b885ab00f208141038247028a052c0a9815902b622544618bd3161210fc22087cb0ed2001c3f4875106ce22fc08a80bd0b961b9c36e865311d6240436182df05c2143c1c7868f0806195c03080e097a71fac3b787fb0b961b6c36e888f1092292c5a887af04f22012584c04518fe07dc30c83e90b56079403c820702b622541d685cb075a31fc30c8c7a918707945fd8aeb157a172a44ac8950fa2137c3fd489589b21344461461983ca01142e483d907be240c10c830712e2186421e83ab14fa161c380c829000e01d4103461985361c541d686190eaa04542058b090b9e175c4028bd30f5d18661d686190e021bfc358888d0b96136444a46198c32175c6418bd30e1d320e36c872092e30794038897099031eec1d68931135e1b6c35c897a961f2c3c2e54c7f98fa1c4230ec01d00de31dc30e80b298db136463685ca93d313644f44c7d845a1c2a63dc6db135e0e6c38b4c7992960074011803b056e23e40034c778046048c0594c75845a1dfa52dc88f14b531ce13289ba98e31ae411689890f0d296620586a108cd186e26685cb0db6223c27a861b0882192c52c87ec926f24dc10a4aff835a0b1230dc4cd09ea172c36d888f0c32186c2eb8afe9847102c3834a7786ba15d453b83aa97f308b43be4b2b845a1d122d6c06300de2cac2e485ac94b7175c52d4b1b845a1de24b8c0970b92086c611897102ce2c6a5d7c0dd08cd27a65d786fe805b0794123802d059b16ac4f4402d848e1b6c4478a4b0dca1ac422087e30f4e0b34132826308061d3c3b38071005a2fe25e9c5a503ca09e41028203015a2a8c09c8bd298df26ec20482cd8db20b342334c6598ca1b6a636cb0b0db52c4e58986da98af08b43c040b184ba1d0a022c5c7008a05bc551808f1052171c0b78aa3016202b404b81e518ad319e414820698c7173c2208c59822a099451d4c33848e08025e9c5a504f2101c5e7c06515c92c4e4d7844107352af636d86dd111e212462d8c5916a21fa4352ca4b0f5907e638086a5073501162e383ad02de319c3bd87c70f7a01143a581f90f76272c34986db0b962af41f287b90ae3102c02f857093971eec47fc441162507e60b785c7075a025c1ec83df04361ee43db89a30816017c3df89cb09be23fa022cc670f7a1f1c0b785c7075a30cc3dd80450f46175c63187010dfe1a9444685cb157a0f940fc87b8808b319c3de87c718661eec220816f0b8e0eb40f68c03042e08845ef808f0536262432387c3179e0f9427687b9008a24c44db89af0f7e1b6c5104bcf8f761ef41d68abd17a6172c13e8bce986705bc04b89d318962ac4003806f003a30ca55ec7b7060a137c55e87be97a71eec3de83ad0f6e0fa42708bd30b962f3e3e28bcf0db5319e633871898d71ac44ea4c698db6172a633c16f0b8e0eb4116878b18d61e042208c6918d61e041d683e90efe00a427685db124e1b6c2e58c670ef20a744b74c6782de171c0f68c030442023c4c489b718ce1e1a635c16f0b8e0eb404b83d907be274c10d8ab10efe1df400389a3186a1e0c26684eb05c6172c3c386e506920c32634c3e50efa0c1455e878309be172c36d8b13935e223c5898c6298cf136c3c14c65935e24c2631c44102de171c4a98615053614d410b859b04bd2c6e58d80b298c31b6c4d78c5f8c9a1c5a62ec75114961d2262dc7ef14961eca62cc76914961d82599c6db111e292a558c5c7166525064a0877904961d7212acab104aa1e2262bc927040e13b42d583e897d716945f548a388820d7c4dd87590faa1ffc08a840b05c6228c233496f8882290c438896e98ab110452586fd0e022124352896f0fc61d9c5a887dc98a705bc2e384eb098e166c628c22113112dd62e78b74984702bc60ec12311e525c61b5809b00aa25c453e4c178b56081c0ac8b6a95bb05bc0f2849702962d5a49cc5df15b923560028c1c85830b042d8871c9193232405b807710f216b649c8006858331441608c170b5a05bc611844d189a025c1ee88d4858316d4160870c9827031402a497b93121f0a4b4c22f045a1cba4b1c1d312c6189a160c5ad189a31246268c170ada16b4611809718a60b040b789d30436166c2c4859d03de25ec4d18969182608b43dc87bd0f6e1efc1e182e3145626240e587c30ec60d242898684982713346098c2692d3)))) (q (q (ReplayFast.packedGroup 6 0x81c1238bd300e22494451439798761fac3ec87cb1052134410385cb00ae01c436e83ef0ea1060e2e485810b1a00a400e81e502b62e9c58082070306015c03880ab042a0a6c1cb87f50fee31e434b86b90f561b6c4478a40872f30ec1cb844114961f7c3aa835f0d5d0e5e61d87eb0fb21f2c3f687510d7204542058c6b0dc908960d1802318fe0794016822500ca023c47980b4844b00b40d18029060e286463f8225072e192e3fa87db0f9a1fcc34b84d105c6172c187857f0dc50e5e0148023003a0e5c2208c3b0c961f7c63687c88c9730ec0f2837d0536192c003816717be25bc3d7464b86be110461d86a118da19bc517864b0e99154e5fb87fa872f00a461d801d03ca001c48180ab0c961ab2112c01d03ca056c2d48c590405068e63f81e5005a30740de81a3044a13b44148926844b07942e3816f0442262410b8c1d176a27840de82250fb61f343f387f30fee1a5c510882d0dba02ec41c805711ad08960f285c702de08844c489e1060a1acc2668217183a2ed40de8c3b044a23fc634422598761f643e587e90b9620b436e80bb1072015c03889cd0ea106f603c85ab040e2e9411241a3805a31fc60e81e5037a154c2c685810b920c245d28803099a13d42798397000e1fdc3f987f51052059c47385390d2e050c35c81a30dc61dac3538ad2872f0c240f28ba5100613d4266871707722a2422085cb0db626bc4478aff072e1f82401cc1d063e24bc4704553837a00b463f8c1d0f360c245588b390aa61fcc3fb87f509aa14e434b85cb167e1b6a2a9c309183a1c5c22083b911862c3c3ef88030aa62882461c441137a230c3f086b914b21b6a461c4411026230a4dec7fd102614e435c86db112b210c44784bb0ae6294a3cdc0970f36186e4818ae4837b00b463f81bd0b9226f42e485811876225430d844114961f7c3e8880309c2172c2a9c6e5111a1ac42a9866f17f5292e55e87d309aa292a517c05700e21abc3a6461b98761fac3ec87cb0fda1ae41a4861b0dca1d443588a2e912b172461d85810b1a079444a844116022bac3fd87df0fa2137c4614aeb98762fdc1dbc4d1076e292e22081e50f92172c36d86e5111e1ac4525866f0f4a2bac58643b788820eda580c15b09e2081c03a885c912b17242c08c1d03ca20a444a82070fd201d42788ba6837b0c1c0168a19037a26f63fa87db0f9a1f9c34b84d9137923ee58086da837b00b41838a1918fe307461d8b3918b606f444a844118ba1f7c3e8880306be0b8c1a488fb081610245fdc75517f6201262ecabd0f92022c3e948958fd61344245889498b707940ad85a9040e080c03a8c59800e31560b38b6309262d5c11c81429673079459c4c1d80ca023c05b4b399312075c04988f316412a2659c87de912b30ec0f287d90f960b8c2e586dd107223ac42484a3028a186c3a889cd112a015c2d282068c3707940388bfb1512186a5fbcc3b0fd22af43e7439797ee0e5a507c5a3141d302623380610b952ed627389b7124d21ce0b785c71346222c29a8872974300a45cec2ef09e60c7a586c74d09b22c32594c5c90e2d2c3e3fd84f3063e24be4978c08957b136455e4a0f80e6283a584c92f000d12f625e88899112172a57fc5db0db52af62208b0e956300a4279892f06420c7c179800710f2023c05c804911e52a260478063016d296e11687828cdf0ebc44943b796d20edc3374a598a722cfa50cc097143127860f2809700862ac45e7497184ea1dca44ac0d70fde099444a48c78772015c03880790e961ee4205835f118e172a3cdc5c9012e286402180b70f360c1a461cc650b9522be17784ef063122563f78a130ea121be2d2827904051e6e00f88788087172404b80b7016a010c479468f8b4e2e8230cc5a109610b8625785f4805b00b439142cf90862a22124c24d04921d120decb9d0ff904460de861c808b172c36d884316d100b638c804518fe079401687c10222025c0478093015a1eec2208c81059e1ee2088c02d008a1f0463f83ad0c321eec34783e500521ee41af811100ae019403880750e96001c205816702960de40c488390f3504461f287b906be00a422083ad016604441708a590e950b8601482e111851a3e0f283ad0f6e0fa426c85ab00f2172c10386db02b6210c5b487be8c3301143e081e5075a17241ec83df04321ee418387b7053625c426c874b0b96102c36d86dd111e20e453b837906ee015c17187bf02b616a4103402d98fe01140168097011e02b40f283ad0c320f9432586ad08821a3c414874f040e080408a88b5048e2ca2347c44103ca0d7c49889af10de1aac36d86ff1126172c3aa8c5d09a21a3c28788948d5b1fac3ec88290ea2081c100840b0b4a16a412387ef0fd2173c2fa865789a212ba325c1e517f6186c3258829040e08042d48277051231543d3464b888224c44d7886f0db61bfc2e58a4b0d1e20143d984d114f22baa30dc7eb1052081c10085a904ee0a243f48abd176918660f283e9059f16ac63340618d621b92016cc7f008a0eb430c806107ca00a401687df0fd6110416787af1186292c4578754859f1f7c170850f0eaa31cc402402d8052011430c830903ca0eb40168441059e192c14e861b11861d4408a824d0cae172c26887e902b616a457f4657853a10fe4f086e6859f0f943ec802903ca0eb41708751022a102c28787ef0b9e) (q (ReplayFast.packedGroup 6 0x6244c484cd02bf08b43c2875d02061e1a09fc21501262542073c7850efa31b426c861304e903260f6808f043202cc2c7802300aa012e064803a80132c6c0f685ef0c220b2400480ed042e08542c586d1012602b4054823d01ce06a44a8898903b61914025848681db015c0b38a051382315c2e7813e801317bc30882c91382315c0048217042a024c05680a912a2262414c864501da039424381a91889002602b85cf0012018c09fc22d06be1d141d98b54801305ac42d816700ae001c037800902be00ec59083e7027d057e2f782c903960a6209fc22d0e8a2dd43be4139808a03461168728808b0a7c14d8139008a0e5c395879f03ce169413c85e30d59011609c829d053625bc0f2804501a228bc14d81ff1052023c10a817b02d62592068c72d0e7e154c13c85e316a6004c11e804f104901160f2813902be066c14e829b01a2011409f82030b4a1eca022c29b03ca0a744b78611059201143d985a5040e2e94032800702ce2d8c47c858d0b9202b404980a9028626244ef81a903b6012c195845f08fe1804242404583ca09e44e087ef076612fc10385810b52086410b87a10ffe05bc1f38823100a01143ea44bf9382079403a8065000e059c5b188f90b1a02b404980a90286064c4c481db0c8a012c2428ba9090d09d61d8864d148e12fa068c72d0e7e09e40684139853e1c34382829b0272266441487050272057c100866500e209d209cc70502be0b2c14e829b12de0b243ef81390b8e056c0a2894b04ee1eb43d789170a361aec4bb494b83fe17bc0cd829502960564003808f042a252c0bd896590b602ca09cc1e50432085c0478139104d1f7e14d81e50e0a17bc0af819b053a25bc16487df052a01c410385810b52086410b87a10f5a05bc1f388230a361ebc48887a48fbf0a6c0f2870502be25bc13b866504ea081c2c085a90432085c3d0875302de0f9c411851b0eaa24443a642758536079403a8065000e059c47c8093015606244c484cd04e9199614d81e50e0a173c165896f081e17d437589af0cca081c2c08219012e1f7c62f482381260f9c4c48c268fbf0eb43d0c37d004604bc05d46658b9e103c2fa86f10ca20a6c02b807500ca1d7c59486648ebf0d7c1d983788ccb2d8c003427585960a6c003875717b6145c59687548323171c4ee41038a2e2cb2068c1e7040608042c085830432085c11f823d009a040c0b38aaf14ce0cac068415f853a0a6c0c8827502be19941db87b305161d821dbc27912e1057e14f83970f3e1d7c43785531136057c4114275853e1cac393897b0e7d064614f829d03221f7c1db839704ea1d7a1dbc29d0e1e07942e782cb053625bc13a82770e86103c2fa86f10ca222344e0876906be0ecc3d083770b96015c16f84cd12ca081c414815b011e1db41db8c4b10220f9c0148aa692cb133416f81e50b0216a410b837d0eda0edc0b78023175620423efc72d04ea1c9a0c8c29f0536184416489650cca0e5c3af8aab02a606443ef466583ca266451782030402160403a8665000d28be4cc8828827f26640f28203040216042c18075042e08f409f80069333079404788cf0b0208624b2c29b053a0a7c396872b0e4e079c55585810b06086415a89650206266250cc8e713c329943ac49cb84621cfa437c1e710dd25be30882c912dd25b613a8161040521c6438896c937b0dac04d83a4925f08c4382442f885e24ba4bdc1e5124925be118896e92931694146894892df00b4382492f8a5a183234bc5e304fa1a5a34ec3d10d3a1cca115c0710455249e003807502c6080247fc07711b5235e2cd8206918f239c0db48c3919e1f6a451c1eb00ca081a44ac5a306ca2b62439c5ab16dd21462d58201103a239c413484780f206f41b3883d840e056c60b42c78f3a1e543608790836f233c00341918b0616242c2819110a2090c0db8105058d205e02b82008fef144c44e47f589ba144c518402d805a1c423f9c8e70fcf233c5ff80068fbf2f3c100402d844e00b233bc9d50cee0b423edc82904011f063e082028fa301d444247cd8b4a2b823e0cbf311091ef62d2827903ce239c5f58ba510451eae0d182008f3711041dc8466802f005c003476b8ee6093c3b046b385e612d2357c53911290a3e147852a8d5b2fac11e820300ca01d441246a180ea29721d1c09507451a660fa88468d2f205c304466f91c2005c18f464b83ce2f3c5f5402d805a1c32008c01105fd154e0f38bea844b07d411243ef8d3215cc41e43b78eda0b8c3b24397853e0a743c6422586d6304a0d1cb6b002e0e32045c82d042d00b6391802d18fe022c0c1c1e5044a30740de408b83061ef463f81e5005a1ee41e1808b0b8e27840b789cb0f76088436d844106be21cc3df8a2112f5022e0c187bd0f720f0c01687c1011600a43db8307157a1eec2e48a188117060c3de8c7f03ca00b460e808b0b0217245d287bb000e059c0a58189040e1334463408b805a31fc60e81830f821ef43dc83c30f360c243dd844118da1edc59c8ab1137a022c3e1418398fe079401681a3003a008c11281830b8e05bc5518bdf011e2b7400342258052007403c85ab040e052c0ad8af516d5060e0d1802318fe079401682250b02163c0c18065011e015405a820501f6038c09b41838b921604014801d0306192c2a98c3b03ca0e5c1db87df000e1f440a588e709be) (ReplayFast.packedGroup 6 0x13c003476591962172112c09b044900262d780088d7b1af43b047558f9a01c40f587da8e0316842d287828da31ef43bb429d89ce0a7235ec4cd09aa136c3d7829d0f591ab60a686ac81db098c07646298b56211a30dc3bd0c5114362d3861a8863171c218418d8a1a06322b8c3af0ae11aee2e18c3c8abb171c2ae452f89da14ba287c1e70a1d11ee2ee847a8d5f0cdc19c860a8d5b07bc62a469d8b82258a343c1ef16ad19c62d5883c8cdf15bc53b46658b462a92076c26501d919162db86ae8c5316f44f4461b8b8e30a2218c4e7086117662de8b9a831b17640c6461382ba2de2300c5c7189115760f788d48a5f0f7c45641398b7a04e204cc1f10131143e2d4896c815716f405544bf87ca2b5a251c5bd16d10e062d383808937168c454447b8b46250a23bc12d168910be2e489bc876f118434e436f8b86253218dc28317c10b2e13f8be880230cfc00842c59292154a14ec48f0a5d0a66394897b0e4d09d62d0842e84bf16845dd425582a61c2211bc64d0f0103b6164824f04aa1d24076876a845717244d941cb8a222d044b9418b8d120c3a0bdc75900d22782060c26315350026118800881330264060805482ab17144da400980120526113870c827f089c3c840e7844e1e52072c2270f3d036601180ba815b057c35c85731081002663e8705001225bc30883710592079405680d901ce1c742e3816f042e086c110808f0276097c29a81bb10b60b1401d802313122ed42a68bd506560dbc22f859f0b4a191407287d50f9e1f4c61385cf0a222272072c3e70c5103660f2896f0c220dc4164830b078e03942d480e702b627645d28305040e091c02b807100ca2e5c3f58755000e0d7c5ba816718aa124c0a18805174e062c0a484cd0f5e03442eb86db0dce1b743388679107208dc16880d906f1039618581e512de18441b882c901ce0c14072871d0b8e05bc10b821b0442023c09d825f098e14d40dd84cd09d60b14068854d17aa1b6c36e832b111e20e4475836f0c2e167c2b985a50ffe1fbc40482e30946127c46c81450a26015c1db820081cb0c2c4b780e7060a07942e780e50b8e05bc10d808f0276097c2638535099a185c41a80d08277161424b870081cb173c1e387fb0fd60b8c26f835f01a2039436e875510922d44076876e81cb103c54680e4815b0794382800912de0dc425b80ad027604fc2d480e702b62e94184820700ca05ec0a481cb0f4a175c0aa41cb87ce00a4279880282ab1f2c0aa83b302bd05ee3ea800702ce22ca0afca2d106a1ae20a4c5a904f221bc4678880827f25bc25b81e501ce0c240a485d702be16945d281cb07ce00a409f881302f6143c3d441cb8b4a1e9413c88c682bf12dc07383090ffe1fbc3ea84d107660f9c01485cb027e1b6c52c8808829312dc0f2896f0612057c492871307ce00a409f8813029205ee1d98c610b95052625b87e902921da429c87f682bf12dc18487ff0fde1f5426883b307ce00a42e5813f0db62c0c404413b8e0a25bc26c80d1078e1b6c4d78c5f01cf07941ee85c9012e010c4818bce815b07943828009015a039c09d815b0b522e94103806502aa00a42798b0882ab126c45c88608277173c25b81e512de04ec072815f07ce00a460e817b02aa04fa0bdc7fd0eae20a45a880710ee208020afc7cf0e9a2d440768764827712dc0f286eb0de2223c44686d9087a04ec2e584cd09a2204c3e7835307ce00a41908c1d02ab0554184413b83ca0eb41d9813b005230740a481558b92025c30d804282930c243f6813f89ea231209dc3070f2e1f2a073c4b706160c1c382800912de136406883c70db626bc44786d9087a317c1ee8796815b173c0f28a2d0dfa1bfc424888d01ca039c056813b02b616a41038ba500e2019426a800701a2059c459874c815b133c28880ac82771d4c3b680ed82a608aa073c26316b90396132885e81a30f1c2e540ad8b9e2c1a055c35f07620e52022c145102d002614f80450016002402280d1045a0a7458d829b03da270407382170b8e0c2410a8093011e162c2c08c5712de1e143c483b3015603243be83e7005231c405d86db0dba1b8c4d788eb0d4e24c430980ad028a03941a3847b08ee0d4c302855d0f0d0396190831b09e60b7c4808782815b00a410a8093027e06243ae8989099a13cc3c3855b0a261e0a055c3b306e225bc02b80a9015a02ac0728189131213343c385cb0a721b6c36e86e3135e20e435389310ebe157c21e840314e9039e14d829d1636270462b896f02ce05bc0b5830901ce08b4076413989a61a1a076c7850efa0ecc06440e790b60f9c0148b21017602e401d804d06aa302c00340c998da136430986bd0b950026022829f0012002e1168776801317bc14e804516360b2c14d896f06e20b2409c81ed138200240a280c9042e08542c585c7011e0c24072800b000e05240a6813b01ce08f41f380290532049c05d400b828a002c0aa815d01ce0f9c33784cd09ea057a073c22d0f0a1d743be8783122e146c35d86c281cb004c044800702760392064c009008a04e414e8b1b0536270462b82cb12de05bc0b5817b10b603b40734009808a04e414e8b1b0536270462b82cb12de00240e5816702de05ac42d80c9000e0074073c0bb075a0f9c11680e683972c6c0f68217042a16342e3808f012604fc0e5801d0046001c598803a8397))) (q (q (ReplayFast.packedGroup 6 0xb6317863b00592cc62d0852d13152cb62e28303098d00b6160802d12d12ca61e8870491b70bbc1f288da95fb160457e494984fe252204fc5c50606027a592c1e90296081a340c28113cd0d2e19782e50d020d2a591c56b0ae62c8c2e54a7582d22772417c5d514ea20bc35b412d89e6193a06cc12d01b12c6e1ec8628882f13b420b4b1984d2134424587f6962f2edc423467f83da19fa587c33b066e0c8a3efc2ef0b4e1f7c540814d02ba0c24003836300ce0e3254fcb4b00750e062d382ef153e0e041c74b0d881e2eb2584c383040d2c1e08e81c6874f0c0c1d3477183ca1dc2581c51d0c4510fe21f85ca90270f5c4094b018bbe125429d850695ff13746344af988ea0df2474c3e511d129ee296814d14f52326464830716492bae13e88768667154419985dd0b7e147427586250c4630fc08682bb035a28ac16142a7854e08fa572c5a1170d06760ce855a92eb0b54315884d81260852149c57b0dba20e4373886903fa0514426417382e625d4149821695c301e453c42cf935e0b3a56ec2dd035603f44d049bf86c617142cf497787ae0e824b0c27912c1137629c85d88983150c15884a68783102426e82e30a220f042ba857912ed12de25b84c0836b12dc0da471d937e1c724eec9dd0e390c5e25b8316915322a438e415582aa1c7256ccb770e3904ee09d871c8ed31da438e4ad7972e1c7214ec29d0e392b3e629871c957b2ed438e493992721c72300c6010e3915762ae871c957312dc615488b91161c724d1c9a30e392abe625871c8a1b143438e452f8a5e1c72555cc350e3910c6218871c805700ac38e4aa997061c72549c4b71795105e20b871c8993132438e4a87966a1c722a7c4b70a9d244e489871c931f263c38e4a5195261c724c5ca510e3925d6543871c8a83150438e491993161c72486c9750e39082e105871c9027246438e417582ea1c720b6c16d0e3905a60b4871c82e705cc38e430386061c722a4c5490e3915162a2871c8a7714ec38e4497892e1c720b7c16f0e3916fe2df871c8b8b171438e44eb89d61c72273c4e70e3913b6276871c8b8f171c38e44e589ca1c72274c4e90e39152e25b854a82ef12dc0bb44cb89961c72262c4c50e39131e263871c8987130c38e4811896e204229fc4b71025147629f871c892b125438e448f891e1c72184c4b706110c1e25b830689c7138c38e43c185c60f04204890d07df0fbc1bb44058a3a15a21b0c40506c1148e0b084910a452a9e13982dd154b074c1534a9b8baa29d206fcaaf01bd2a2601480971066196442a49fb854607b411e41fb8582172c36e884911d620e4204851113f612840fd85f893f7102428889fa815f2154057865895030f945d045ad812e16b2419c3df106529e61b183d9071521de2d1887694ef18bc49048d383d6234a53ac257166d1d9610082030b361d9247ec8fd1411053e40e85ab029e27fc43ec87d0401299e0f389f894cb102c48341a1834206a40cb4a6195a20b7252ec40f0ebd2966131851b15f1292e30e8006948f023c0f88c770d7529060b380de947b293c55c4a2f8b960c3618686e4944f01cc51e4a018c7a181a4f4c1e9029621624f0c82f0bf110ae21582e915b5128657684a093bb00a42768188937f123c4df48c980520f642e4809711911ace27986b2820f0fec08349d9858207842eb86d4874f0dac04883a6937b103434849b58b560bec0b188d70d9d25c65a18bcc908b2dac1c6800112e11b0e25188450d8519c60f5806d0ce126ce054804d155123a63ef84f3132623a24d8c2c10b661e024ccc89506590e661ae8398932f175c540437f881e17c437a805b10960dfa496c1e9125909de13b874a92ef27bc2f84971801a029245cc36316d91a4628b826d0bf11a0634086908cff170c45c431f863a0c7c1a383ad0cfd25be32d85ca92db16841d683c7132e1cca4b2c823000d257e0f2895e8473136c5e441b3847206cc0ca449b94c2126a4b1c327065614c24b0c5e30c1125365c287ba82cb0004002808d02ca019405948fd91fa2c624a5c40d05c125262d58b5b147d250e28d89b0814b029405b492998ee00ea3b5c76b0f8a1d8c12b87a29203172c41786a891ff07945d146a98bea17e42ea86a891ab03f405043a987521ae2462c12f10aa00b245dc1e5042d208e0f888ba8ec32654411474392f61d8212dc97b0e8502c612d80b10eb9096e130825b0e891c063808a790f110ed602d83b4862f0eac18b830683bf077c0f0878c81ff03fc16148b98572085a456c52709de15a2454c9290a5a2c5a0dac503036a152a1b0c36106f122760f2819183221c722f4c5e90e45226613b870690bf16a442e485b8a4a181a41ec5eb10791dae3b5826312c10bf617e84ac851f0a3c384482585d62092423c4df077a172a413c0090e291f6e2d288cf11ce209c03887da904f1d24413886e8f0b1e141818780908307945f6483d89fe090a295c28b0a55209629384b4807b00f407847f7828e1fda411c5270955200e401838a902f0d9c5b5480598222262401cc1117191fee0f3827713cd1fde28d8a008fd7124456747df85de13cc48288ff153d1f3603b8c1a8f5f004407847a9805200745b547a18b5601fc216828d0716167410241cb8b6e072a3b8c07502c6081a3b7c6db1086289a3b4c5c716bd013e0f38b530b4a080c10288e70026) (ReplayFast.packedGroup 6 0x86e53c8865014903de224832c80bb088c0ab878e8027017438889e301ee004c116815b00121dfa0efc3b30f0104a61a8848680bb23744a3805d1416164c2d0812905d62e42094c1d50e160a1c12380f7028a004c4f185e3025215540ef84e10e3d077e0ef85af148a034411186e70e8e255a094c9e30b5e03dc0ae814d000e0a1c12381450026178c09487d30fc21ec43ab83c703c2017c0fe86610dba21ec0abcad702de274c182412993c616bc1438247141603dc0a280130bba17842ef85e30b9a162c2ca85970b2604a42be81e10f4e25943d283c709c2034436e8839045e0dec10d82df162904a6094829b08ea0ab415580d30a9a055c0bec16f1115055e0af8a2d075a1c0c43481fd00ae015406c809b10d504a62d781911046086426a8539011e21ac2e5822f0db61cc42ec873480bb2374009805d0efe08bc1118b570e650176505896d13c616bc07b815d0bc617342c58597078601743bc8129099a139c27984f10b960be436d4129941625b44f185af0b262c5416f833b05d6182c3be863d0f0e13841a48a2e80bb282c4b683c313c616bc2c9805d045e172c11184cd162a0cec175860b16aa00b427084d90e7a18043ce405d941625b41e189e301ee05740a68007002617342c585950b2e164c36d888f02ae015c02e805f02fa2c5419f833b1256198c0e181290e4905f627384f309e2086c5ec8a53044610f4163872b01220c5a0abc6dd1072282c4b683c301ee278c2f185cd0b16165c2c985a102ae15f40f081df06f60b7c25584e709e205f43d88a7b042d055e07b81450dce21a411181570bc607f411789590cc61c9c128872c8437139c0be821b042e023c14d815f0e7925b631f8b3691bb056c07b45fb850628fa07bc5fb01ee1c2a17cc88f0efa1e1c549829b05421ddc5b1821909ba001c04d878081ef17842ef832d11ba004c2f085e30b16165c2c985a10a5a275c259833b045e0be402b892b0cc6016407b87249257015c111861f0e8e0a1c4e342f996b623742d085930a5a12cc19d822f04460bac5aa896d05f2278c2e6858b0b2e198c495871d0e7a1ae40af86db053613745b182190e6a026c0034b5b91ba16842c9852d09660cec117822305d62d544b684ad099a0b7c00989e30b5e1e4c495871d0f3a1ae429c86db0dba210c41c8adf06f525b600983c712da2d5e331879296ab1e44398866383a62be207bc287170203dc07c8663181d2be62c5859715f11d1e3a389c380be1e4a4b2c7a700be1d2246ec5fb0026278c46e800918e923762c9892b0026278c2d785e10bbe178c2e6858b0b420cb43dc87c30a5a12cc4e184ad0e3a0be43db84cd11ba0f1c068815f0db60a6c26e8b6312ca1eea562c77f148b088c3c945fb8b2e16842fd820691bb1ee43db87a30f861e3c460c3c70d5b0a840af45fb8b42164c4a3852d0966005400985dd0b16165c10182830bf61ee411882270e661e4c03286ad000d17ee2cb85a104060a0c2fd8593128e14b4259801506760bac0fb89e30bc617342c585ef00121edc3d1892b0e3a0f1c3e1815f05360a843c78b63148a2efa436c0090e2120ee5cc87288027177c2f089950b26004c5aa408381ae020a009c5df0bc226542c985a1002621b4259401382ba05340be815b0026237446040138bbe20ec2ef85e1132a162c2ca85970b420e3c00980070e52013410d8b7c802708bc2ef85e1132a164c50586cf02ba05340be801301ae177c2f089950b1616542cb85a103ee23741c788c101060134111821b0e5529ee14d815e9183177c2f089950b2a1684460838e802716842ef85e1132a165441d838f0b262b144a3852d14f61b3c009800700ce08bc3924b5591622c52562c5a10bbe17844ca859510760e3c2c98b8b15890ffe117873087fb0ff41ff859e96a717544a546958786102434a85ca96a317e40a28c3292030f0c204890096970d540998484968b11442534b4382b6228a5a0c13101690fe61f883f9070d2cfe1a8841d08f92ce61ab893c92d71394247896a92ef0c0c4bb40498902012423e4b378846182a59ac41f08fa0d4c29285630cca163c3114a2783b2265e20f8608918b0f9c0988486819316dc06447f78b6e31b23b0c3270ec119b613487f68b7316e433647df87ca1f7a456c125144d0e9e1ef83a68b7716ec4cb434f869e22b2076c5ef01d907661f081d8898318dc26047cd806e231238cc3e50f99190e20f8c14805b18f4016446188c2190a1f4c46107d104de2308136886f118421b443388c210ca1f5c46107d5191e230864686b711841ad445d88c2117222dc46108b510d62308434890b121438c447f88fe1c62240c4810e3111f623e8718890f121c38c412f825e1c62099c1330e31047e08f87188243048438c4447888e1c6220ac4150e3111e623c87188827104c38c413182621c62238c4710e310f561ea871887bb0f7438c43db87b61c621f3c3e70e3111ce239871886af0d5c38c435586aa1c621a9c3530e3111be237871888db11b438c444f889e1c62228c4510e31112e22587188893112438c444d889a1c621a8c3510e31107620e87188847108c38c434d869a1c6231ac6350e3110862108718824f049c38c4427884e1c62235c46b0e310f8e1f18718883f107c38c463b8c761c62318c6310e3118e631c8718825704ac38c463f8c7e1c621f0c3e10e31)) (q (ReplayFast.packedGroup 6 0x1ff42eb8251028e122c0fe865f0cce1b54425835f0fda2a241ee89cd0fa5176e38d86010a722cec35f88eb16fe1c22218c05f11f905f656b8a4d02fa10c44d18191060a008c0dd8a8287430f541b185c107410e062798380823f04bc08f803a8b730c2452642bb8b820f7443d862300920aec240457983360a422abc5a3132d154e07481348a83160427bc6230c4e0aee51582bb037603fa1aac12f06aa12121cdc4cd0b4222c41cd84ad096a136424889910fa5125e24b816916590e56134870a862b0f8414fc353090d08d6193835113ca120a107c5e30c86168c304420387c6107c432415387ce1cea08bc2230009013e5fa8314800b013c00282a1053e11041dc86110b6a0e540a9854106be08a410789310d3e26bc35586db0b96080c41c85cf081213dc23381170469080e3e287b304061d622a0c1530e160e5400282a1053e150411481f88a8309dc2a087490e9e079c16645418a821e9c3d285ab13ce0f942ce8bc5110915063fd871483f31ccc39687fb0e49054e385804f000a0a8414f829b077218440a985410f8a1ecc13781f90069054e1148005009e0a8414f85b502a61f143d987e304de2d420a9c40d08820ee458586eb0c9209b438487150e0a1c3c0a98aa08a831034220835f1376176c34986ab175d11964148a84872b11940ea8394893b08a43824465800a0a7c38843958e3e0ee42da84e10b961b6c4d7839484ef1194137827688cb2a743d142c583862152101c81b03f30754230419f810228f206dc78714de2802027c3b90b6a013c58985ca809f013c0a28229000a0a8414f82850b4a16e4100886f04061f44396404f84520014150829f053611042da8223093a197434986ab050a16e406d804f03f1036e2dc83b906be036c02780dd8f4607543d840db858a102c233846506f203742ab805701b6067c2a986bc893b11041dc8b0a825b0574096439b891e12b21cac3b9088216d41cd4211935e11042bc839483f31de43d3872d0b7201e440e8b78811b18f442d400584220e4c04683090452088c11383b90b6a07e42e785d70a82172c36d888f093a175c2e788b51702001440e85b905ce1f122dcc27905061e8a2a0c4d909a2150438084d509a216e429f81d50f7d16e60ad85b910de26a43e245b98dc216e439641f988820ee42da81f912a516e654087b903aa1f822a0c77f0e521df45408782893b0234111822707721dec24e86db111e25e4197449d8d720cbe0ea878685cf173c2eb873f0f662ddc13788ce858b1f6c39282c50e5908d61bb8465093a0cbc173408d811a084622083b90b6a24c42dc88710421023604682350b561c5211ac08d0452088c1138441077216d4106877f0e521dec2d185a70f121e0c36c86ff111a211c510877d0f0e08d42a0806710aa078a046c08d050b088c385423587720e4c276802907ca029403b800702d2125c0e4818903aa23a43ae81450f0e1e0c510851309b61b6c5918ac083c700a41f280ba811b2e0c0f58229044e001440e806d048e081c0ad8153011a1cbc39c8727050625c439f408d83d601b4103815302b6207412383670b6a089c1dc8611050a1efc3b189710f8a09e43d185d703c62d6438186ff0ce6223411a8a21108e02f43e1808d0f6d0a160f5806d040e056c40e824706ce16d41118441077218442aa826f05060a143ff87b30bae078c5ac87030dfe19cc44682351442211c05e88090faa023602a802907ca02345a14285848e1b6437e8849142625cc142851b0ea5001600287330f7225dc3f98957166e1d9c12389710fb92e0e2da8227045211041dc81f917032d645e68b7716f22e0439989570f712e0603c8081000e0c6c3974b798aa61e8c172c82905c92dde3e2882913521eca5bac5250c192dbe31f89c714c12da61e685ca83eb07ac612404b83ea012c1534b5f903a001a323c02d0c8d2d761e684df05c12d0e0e28b428ff313cc482413d8b9211d409e87f896b7146c2fc4b5785062d425aac15b0fd52d462d5881d11ce21f6414887c82ef06ac0bb4b4589ea0d4c19148339066025c3e688f289432d442504b4381761f3401d4a9583ca05bc62845fb8b4a17ea3b8c83911d62a5204cc15b0b52000c00e8771031207140bb4063811e018c63b809900752cde2d48b42957b168c20f8604949b10c40478abc8e8f1d1c39949a188362932493c5a9091e139c0ad84b1001a005445980bb163e06ac4d0456991ca16a44678926866b12ac19a85688fef13643fb4b0382d2001a549c449062d29ee0e382d3168928be090844f090920c612b88309417120419b84848fef10f422683cd022a30222f5c4230c0906861de84410fed00d60f382dd0c5600d407d85830bd608ec4d488e70341275e16e89c7824218aa4dcc30509850e8622683a092ef09fc35081b692db08a43994133824204cc01d4965906a18524acc01314e5255e3f188b5125b0a0c3f948b3891e056c2d484e7116626e2495c5b3108d23761a9832090b716a4141801310b521ee2e0844d0c4d05f62e3817c8e8f0efc3ec4663882a108c196466180f216ac0d180bb188e0e422ecc3fb08b9104e1b284130ddd15f61778c0d130e0aaa2aac281138914ee0f285c70b3d101629d8404862f16fc58142f9887a0bae2e2836312ed0b9614182008483090417242c780f224b2077c0ef0c0d0aae20e84130659) (ReplayFast.packedGroup 6 0x5ac0b780ed007502c603187170b92025c1ee80b110f208ac0b5816f01a623cc01d821101db0434183879681a7008c09780b881631c5c1ee8063012e30c2031c7170b92025c5f6859d00c60f7443c83a5165e113c097893680c71c5c04b8aaf1192210402a8063091616c42688abf0b960f0c63a406381621c4c1e6806281631c5c5f685890b36210402a8879025a296a031c0550e2e025c55785b11082232410a816b17da172441189030e260c1c0bc8b6904261b9421e86b118ea292c4498b2a80ab02bc388404380860f7404b836b00c6015453e810507f617641b780d2815b172404b8903015e091c05880ad0fe616943e28bcf17d208043b1876b105209b4112874a815b02c412385c9012e02bc3bd82c101da1e8c0f689c106de0ad460182b705361f1c0b7803b1192008c3e687b9106602cc05c83070f6e015c1d683dd02f2034405686db0dba1f0c44788390cde2e544fe83790f7e1f1420185a100262dd2076c0b10b92025c48180af0466094412981110ec502c612385c9012e240c0588233049a093c12580ed049204444a040ed81da1d5412d40ed8ee605ec5f440b1848e025c058825d03ca0b34413872306de1d0c07687b284bb172404b890304ba1de44a08c2f022307f4088800684bb172404b836f180605bc46482b904ba209c3c542b98b92025c601816f1192270415b82b50076008c1b7890305720b043e680b30b5a1d3c004875a85731d145028c768163091c2e480971206066c13082630572250405882b51216281449442b9812e079416687db12ce209c3d982b9101908862d28ba4843b16ac5f74193817628dc0b381ef056a064c2c685810b1e050c0a687a883fb07c4115836b02d6018a0f0c0750b5223fa0e4c5ab11fd06260b3814b031105e605784cd09aa136426887d30f6e1f3c09c8179000e02645fc417989b213443e780af0f6e2cdc5fc413983de059c0a688df035226240e68093044208542c082b70fd60662057c13902f202ba056c5b1015905fe1578722827318ac156884c81bb07842ed40db87722882057c1d5063e0b140bf80b9075a072430085b103fa04e40578a8917da1f4c14d80ad89aa02b2057c13903fa18042d881d501ba0b1418f817f0166015c05c83ad059e059c0578a61048e036c0e487cb0fda2b241f384d50a721f6434a80ad0b961fbc14d86db0bf608644218781030216043198293097504e60fe86010b62075406e831f058a05fc05c83ad01660b3c0b380db03920c2c26c81390fda2b243ec80d1015a1b6c14d8843043218cc0c0821c827318040fe81d5058a0c7c0bf80b300ae02e41d682cf02ce072446485c907ba2fb414d8715140a0c2c18384d90b62034405686db0dba04e43ab41fd81b61c8a09cc88f1072102c337837881bb0b1418f817f016602e41d682cf015e298406d81c90c02037410883e305a604e2056c539015904e62de8057043207540c0821d05aa04e43e788010fba135426e86db01a104e616a8715099e16f409c888903f90b563e987e102721ff210ec5810b1a08720bfc17f059d084601483e70171037630085bd063e0b3c0b380af058a298412380db01ba0b5401480b901660eb41f281d510161f841af89bb101228142fd8aa70eae1e1c3d882110ae10df62e5883514850b561c9831f058a0b541be847500460fa405c437d863e0b3c16281d3126e05fc1f48b2085ab0b5418fc2cf02d6247216ac2cf02ce0b140bf8ac901650b3e05782c514c218ac169884c81bb02bc1628a6101b6180431582d3012623e410a817f164202cc1d68ac909aa16f42e586db0dba20e406e8bcf140a1f94321878a81bb110432240db8392074c35d40c9877a13642d880c8815f28cc057897502d621540bf80b88193172c16786da815f036c31f83e307ce190431c83dd015e0eb40e486010c56074c4ba82d501260df40c0817f016603242c6858101ba08764658ba681bb18042d8853f0b961b6c421821d0c65036e05781c901b618ac0e98975012604f40b3817f01662b241f440db83aa1804544830907ca00a416c85b1015e0eb40e4862b0386074c4ba82d501262be435d837d02ce0604059858d0b02015c06d87ed0fe21f6450284d50d7214e43a886dd063e102c4e440db88c217ec02b80930c0216c4164845b09aa14fc408880b01b61f841cd84b106be1ba416f80dd11b208462eb81e10d26084436a445b88c216c42e586db0dba20e4326845b0c3a280a326ca5f0fca281432146338fda18cc3f846438ae21d6a319c84f0fd1116e22086450fc21d5c2b88786843b26bc30085b10c9907f63e987cf109e1f5a0eec3f108b503265f683ad12ba11841f187e50fc61f243f087d90b9e03240af41c9927607bc0f681f103ca165c2c8858903ba166c300862b043a0474156809303022c8405981fd180e12c42d88a051592015c04480150e16070c31581c903aa1c7c32187ad0eda1f7412884d50cba18e431989010ffd197626a865c8c87190c2ed870e8c87133c1d687670c86197634e86270c4a0c242288535063e0fa2321c6390c6607ec3b941fd8c56047449d80930166015c5908591043a06040e481d503da07942c481dd0b36180443c807700de005425886430b6e07f2321c80b0f161ed440087750bb7094441f41fd83ca1c2c0e481d503da077430082c90bb61ec446687e10eae))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec027822f0e5e049c0f1404f80e625a201fc711007e017438a842d0e1218f404580c701aa037c43b85310e3e10b406f887709fe13e427d85090c7a11ec07a859d06ba163c02789fb0e19013e2d1842d141a26c423d818501a620043cc87ad0fd2175c1dc844103261b6c4d7888f009e294c0b784ca83270ee411786b90e720f9461b898e81a7168c2168a0d09b6064c2e583ad0772207c0698794832710b436e88eb01e62dfc16f83890e1a05bc54341859362297c3c1878109b60ee4220890e81eb037c2d18a0d071e0e2c16f82f1075a1c344fd88790b3e171c29f86b90dba03d447589d10f0503d636d86dd111e23ac07988010f5a1fa429c85d7153103ce26d849481bf168c2ca85df0bc230641c740d5818e1c344a387090c7a1c7c035807d00e621dc29884f909fe001c4fd883b03de015c11787390e5a059c06e84c90b8e2922063c2ef092e2bbc04ec14d04a1022e142803f8e2a168c21682d50e2a168c03f803f00ba251c3df88770a12022c203878e8117168c216807f141a1eec1dc81170936136c51086dd13d211d447582df05e21294003814503d6216202ec7150e220ba421585a3178e10b4063805d128a027401e405d885a031c194805d011600f2063c07f0d8e279a045c3270b4610b404e88770686022c16b82ad01f203d403580d4813b165c2ca858b071e29240b38aee8117027457781ef011502761c781fd01f1022e16d8a4101e901762f187fb007a26b44fd81ed0546037a01ec61f0e1500c628c85588047008c38a402d8bbe2b92011c023050e083c01682c108f6168c216830b00620f3430f8b890c7a08bc39e8741069213842e586e5007a1a241b18a39171e059c04e403d86160fac39a822b03422bbc401816f0b8e0b4c1b388aa80630a1c2d1842d12aa22b40928073015e03cc4d5847701660074018833f08b60e3c2ca8876805b0a1c107847b0b4610b416a878b17321ca40578955000b1ddc00287808047168c011877b051a271423240238b4610b438482c1005a008c4b4895500e62c143dd838f075a0d74270891e80471c2416f802312d201ac2d1830b12aa080c3dd8223018e01743c786c1148e1f1a011c7090116001c4b4830b12aa0c143dd807305be07dc384818504461e3c43c80c700260bd4249814d15ae008c09383e3007a064c4cc827d15d6030c41e4023829a1b0401187c6807b0f8c01e8a0f0b1e1a1a063c9550f760b043df80c711d61b74423418582ce288a045c2df05f61efc28980c70d6a22f442186cd011625a44aa87bb094605bc511408b85f61efc26f800d00fa25a42d1842d030a283c10d82d30176163c045418594620f8a016c5a3085a0c2c3e1802d030a09743df822312d2051c3c7895500860c140cf8acf03421f1c53b85090d85067e03985a3085a088409383e30406041c3d78b04818f137c2898494807f004c43b842d149e09d403f819f092e00fc4ca84a9018e220c42c42d585aa11d224bc42d149e308222dc5a3085a0cf41a186d7071222b422d4495828e129223ac07f071e1b1c1b3882910b1083e06b863f02560ad410785950bbe1784196842d0c16168c35786d70686120c035810701e9116e1b183ea8737168c1cd444f8b2612543038bc30a6111161628aa688270f6c226887b169624f21f6c5a505061f021d5c40d120d0e961f98a0c873718fc51343998b560bc4040838c86f30d8c1ea838a86df0f84209436b86ce20a218fc07903c50b5603f85ab13d208042aa801683e7124c0f9859e85a7162455d4185805a25620b2c62b030a0592168cb23134d0b3e2d4876485730a0c2d28406856f03f401d42b58c7e155a148c84f032109ee31b84c10266120a12ec02d0d2d096e1ea8ae2807b168c10183e3083e18c42ab829100e6283c11081270b3a041c05d803d0d75094e276849684a3124c3fc424f8ba214dc44f424d821a0772125c4190bc20d94332424988322632119c41f0cc908ae1c986c10ab908961f18b408443049c1f184210901084e19183d7061107f62ce858f06ce0d8c46a821882f7304460f838a825f24fc54d40ed893214142cf409789ea025a011c04307261aec01183cd0cfe170c526849311be169c55c89df0df613fc1cc84b30d460b7c2bf8b9e815b09ec1f6868d0889025e01483e711b9019625f800680c7100419640438e2e025c2e4805501a60f7c1ec8043060e05bc5518827045a1e2c38b80970b92034c1ef8043060e05bc551890313a6001c55584eb015a0154031829b01620eb41ec822d0f0e1df43bf82bf0c3a1d1408a840b0ced010e097871700c607c44e9816b008601940fe80d307b20154116871501da1d12097c717012e172448180070e2e025c0bd861d025d05ee38b80d307b2018c02a82bf02f3209c391412f8e2e034c1ec871500aa03b45958717012e015405680d300121d6c1b7874907be1d3405881e503c208843b487530eb216c420485d516b903b638b80d307be03b4389411183ca1da2076c0b10816015411687170012025c2e480ed0756018c097878b0c4204440b784cb0b3608aa097c1e50ed21c8c088c5b10fed03b638b80d30b3a161c1b585c9012e240c0038ba5045605ac30e816f07be0eb405880630536015405685b102f2172c373867905a2045459540d381a620b403140d380c61c5c04b80b9165e00a401188790456) (q (ReplayFast.packedGroup 6 0x177431d8b3514fe1c1438983bd078e198c15d87d883270d1c18b84f6820b03bc082844912fa04142358a770b4a064c3828231036325a43bd4193866604142358a770b4a11340c98c570f75064e31d85dd020a11ac53b8a730bde064c3df822d0e01064e31d85dd0bbe1c5408283e708d629dc2d2819317f21eda0c9c581036104161d680ef0bba18ec29e834706a20d5c1a9847303260b1c1f187130d1e1c5418b86230ac6150c53b803b0b0e041403143178c76177453983170b022484284871b0916134c17186848d1f177431384a70b02158c49041938b86064a343c2290f1d14f631d80ef0d0e177429e863b0c4e129c3478543023e24ba347c5430b8618ec07786630f1e120c08f849c8d0f198c241453d81de198c31d882d090503be29e868701dd1a3611387108d0f11444c442c78e0a08a416340ef8bba18ec28f862301de170c53d81490e21065e0d481968d070eb423f4681803a0e7605d80b3073a2bea33fc223045a1e3a33cc2c114d119ce3228722801719cc005878e8ce7089c111877a8cdf199c111877f00121dea333c78f00121e4a332c2df028a08e203fc07f0e0d12be54d84e1095d197e1b183d70d1d197602b807118461d7a1bec3b906f9195e2d488908c9f2a4c391464d8a5e1e52323c86d0e45191641387108ba3049c38342438faa1b043f7423b9356090c11d810900a501ce03987068b730bcc29740678b4e0bbc474806706ce2ad2286c5c50ba1094656b84e7091e14344c982508843108438340b181620e4c1f380290b722ac2095c12b0e0d190e28b826d079d0c3616f830c836705040d9463d8c7e2af21c8c2ef0b4e0f9403c8915072118ce26f8b68856b0a0c15a462187ca2ba230fc26316b518761f281828c0301e412a821c86270d241e683128bbf18c455e45db86c6204a2ecc1451791011626d88eb1072273c0228b268ba3094c1d380068b7b01d400e80ba8b5b16944b042d58c820b522bec1bb023d14fe2c489088a4f0204036853f000d0e1e1f083530b4e13bc17788af06de0e1c4c3832d0612149c4c543878b4e15f217fc2ff070d0ec658484b085ff304417f832706a22cfc5658486854709b4151430f80861e520d8c4d305c6122c1d881b10d060c3a13ec7d504fa1034340874c8b3f1c141c2c0550e190c061c280150601162e0e6871e899b12c425984cd0a122eca2bfc1e5110a01d439542c78f1e08c4395404180821c220cdc2c70e1105960cd816481ab066c06a455d8336258a011c19b0045113e0cd844e829f053c38445598d421c222aac9490e1114fe4ff87088367066c0d9453383361aa214ec29d0e11143e28787088a6325ec384452b92a21c22291c19b12690b2e16587088a33284438442a583360a92066c19b0199141656a87088a072494384450183362d9a274c9ed0e1106fe0df870889cb066c4ef41a5834a1c220e0c1c10e11132e0cd8532834f069c38444c9833614c2019c19b006500be0cd802e83b7066c0ed41978336065a0ccc19b03310a560cd8294852f066c14b41cd839a1c22144c2890e1109fe13f8708894323ac5ee84a0898b09bc552803489830d6424244bb82b6221a254c3dd0901126e2b289b8855f06ec2a541ad8c720abc53681ad0a0104ee2cd813a8933056c0f38206866f1214240833706b1125e01c811d188112561ec836310c5123618185c509da094c1d38981000d11ee58f862a88ef0eb41e683b91652088c116847500861e543c880b98172025431540b980520b1405c447580861e3a0b0c5af0a721354178404182c201e4177845b0a46010436742c784fe1a8416381b688cb02e402680ba88b7169c2cc84bf11b50e4603c888107210b9640e887f05c90a2e1458708885b136c50488f101a108ae568822a8857201c39942498b4609221f5c5a902b6310a19ac52706690eee2748912875f16ac4df439b82c61394327436187c21bba1a1c89b0e110cfe295870884a30d8c1b38af5060a26dc12842f58692144445241f986a607e215dc44d05750bc64b285ca85d30f7409883630cc10b6e2ef84f90a06181c2c4823c85af0eb424042d586a62312151c5cf022611041dd8a3a80831a3c6028365008103d631c85e7089203d213ec7c908121f5213ac26d0d35097628b855a831b12340c6422b93460642110c5af0cae245a107c4e10406196c518420389c22da20fec3530c6a11f20fcc11f090907461b083250885055e24f834b0ab100ae0ab816f0055073e20485f0836316f44d7884311de02aa0d6c4510c5506864588abc832b074438441939456189a0c5c347039d06160d6862481eb2d2c47b40df875e0dda06ac95b032a06c426240d389460ef426f818b0d89031e4a38abc81170f54433404f8916137c2d883cd097900fe0fc872880471c240118715007e0a1c3db808b050e0a343bd804f12d2049c0a9404f850e0a34027877a8117022c143828d0ef6168c216804f01be181406387bf05de248a063c2870b4610b4146877b009e28343dd83b90116037c30280c7144225a43e183e500522c72063c509050e0a343bd85a3085a1b74475896915b60f9416f88e301e629c2045c287051a1dec3238a23050e0a343bd804f050e0a343bd842d12d20f9438c8879186e1aea01fc023007e1c4a02ec0af0f2100fe38a805d007e251c5e8403f8e2a00fc1cd83e10f42) (ReplayFast.packedGroup 6 0x36e20484db01b607bc36e42958186043a06bc0d7052904de06b81368867035c219443781ae10da14bc0d7052d021606b80848113035c044443581ae10d2019c0d70065033e06b80ce810f035c04340f181e21c1a144c2890e0d109e213870682330464383411b82361c1a075c0eb0e0d01be037870680fb01f4383407b80f61c1a091c1230e0d0496092870684e309c43834287850e1c1a140c2810e0d01ae035870680d301a4383407180e21c1a061c0c30e0d0316062870688b3184423044578c221172229c6110a9911463168722889f188c391444d8c4e1c8a225c6250e4511262538722888f1144391441b8c721c8a209c5450e45101622b87228803151c39142bd857a1c8a159c2b30e450ac61588722857f0afc39143fb88a61c8a1f5c4590e450f562a4872285530aa439143c58a3a1c8a1ddc6370e450ec63178722874f16fc39143a18bce1c8a1cdc5e50e450e0e2e0872286fb170c39141ef909212820b9c1ef02e50de62d483b085e316bc178416582ca19f2127c50b049d0b9e16482e686db09b45864357877a137209dc5c502750d562d9837c805705f401543518b0a113a1a2c5b3162d07ee1e181fa8343004c0d0431389c20c4a020c3e5008107e61f381f8833716ac0cd40f38a2603ca04cc4f101310cfe2d088a886670f14532432986ce19c212fc01304bd0c9e0098820842b31f410a42138b56084a18bc5ed0d310c562d4849885ff123c1cd413989e204e201ac26f00690bde1f383548577138c20242b789e22d52040c08113690a3e2d58804835b10540d6428d89de209213dc26f14cd096e2d58ae0839302040e4424b84fe1562122c51f160108d60ae86b2846716a44af421f8b92208a10cc4f307d508563bd822308e9084e43f86d683db16042c8820680cf116c03341d98a6a19ec39141cd88921c8a0e0c6310e4506c60f288bb15ba08620d6c63f0bc2266a0d5c5a706521d820d4c733045e1dfa09dc3a702760eea0d2c6350e45067e2268722830f0e640c0cb25000d05e62cb8a0682eb056410040f981f21c1a0a8c2130639050e2498151120904d65a78706825301e41f18886824f16a4258820705be015c5d8410188361c1a02ec22300b903f62d3841d133d03d6135870a81d307dc07a80e90e4503ee3ca8791000e0d8c1cc40f581de13542d88b4f0e0e14e42e785550a2e09b42f986550dd503be114870c81d31c2c1e583d1075a1c542d580ef0b820e8418380e901ea179460c825b083a20aa077c551077e0f44114879503ca06b2074c6390825038e3c98795076a1caa063c4470951003e0ea800e81532e643824049845a1c42011c16f0b8e22aa007c63b001e10542f080230092169407186048093012406380a9014e05e40d840c78c76003c20a8023064e031c071c5670906112c4c440a9804618ec007841512b21784382827b06ca0f8c18a823280470124391863b001e178401185570151008e023882d00921c8c31d800f082a178401189a101461c1409a80fb01fa040420086750b3a163c413822904321e3a051c1c5023d008e41680490e46008c08f8127038206a42bc80a307c602a641386470f71028e31d800f082a25642f080490e46028c12283fb08fa0d4c125827a814716242ce893303da304433740238c76003c20a85e10046262407d810108fa10042b385870c09008e023882d001e10542f08471043e008c09a803b01c606ac200821506d20db446a4023905a03ec07e84010b3a163c10c400f8c760754011897f0252107c2d180c7157a182c1a885930b2a178c0c0804702ea02a405180e9001e0a3410f400f808e182c19480ef0b4604d407d800f071e22fc17b800702860cfc10f41438af213940a5802f82d2050a007c383068a0694007802e81d311f44ce81010aa502a60c081d512fe18ec0948abd0bc6107c30580a901d20f8c0cf811f133a070403c857882eb0604023882d12fe04a420f863b018e286c0778023042e08640ba82b6830301240ea897f0c7604a420f80c714360d44077848709060f8c1ea845f0e0a08d4085821902f7052434340a381fa26cc1bc80a28253075413d4023804603a631d81d500921c8c4ac841f0c89008e011851f0c76075415d40238046075431d832d0a5209ec054c1d91579008e02481d50c760c1c18b832d0cc614a450d860b06661c542d18abd0b2a060405482ff07c61c14074828f0462008a074c63b03aa0c5c19686630a52182c1998715157a06042f18579039902a61ea8379114204a407480a902f506060ea8049062e0cb4294863b06661c5455e85e30b26168c1a8854f0cc603bc0e6818703021394103814310fd0cce0ea80490c8d0c5e31d851f05770ca4063827b809219ca0c2c11f07ba3102082ca2f038d02fe02d80be81ef0a0c38540ef8b12165c302404981de041429480f7030a012431d827b16721a3a082c049020a061413d8451038d06160778662820b03bc331804906ae24f42ee863b14ee1a3c2c08451153d01262ee863b020a01242118a1b0252061408f81fd8e0a064e1188710830b150c0c2404981de0cb40c981050bba18ec2248415090201242a08a76832714a4292810501de177431d82bb03fa0cb4224841504961c4c23e84810092064c38a41fd81de07f215dc529020a03bc15d81fd81ee198c0fe42bb8a5203bc07b810501de))) (q (ReplayFast.packedGroup 6 0x1e42090c1d30a4a278c20d82dd02421124225846f129d06d61aa81b484df0374209424f8c0e2f0c27c84c88483153c38d4035806a1c82099c383069500d601c80350093075438f4035860200e438d834d006a19f44e3826d0e36144426d83010072106c16e862b052e111c224853504ba227c36586cd0ad6212444682d704dd00d61a6867d04da17a420d80350a22136c0e9862b0266111c224844d0a6a0e9c12e889f0092093c47686cb0d9a174c3c08849111a24ac3488411081e09021a6c51109b6106c095867d0c56111c22481b50a6a097416e86cb048e0a0447588491062250c0a387788603155c01c42c381de1c12155c3ad143d07e639a8493061d048616e81210d1506d620d85e904e207542268591036907c61d3839b0826112a083c27f083604c408341c5839a0cb20ddc447069900e63888231007104262d5842100fe0e2a01cc7050e2231f401c83e30b5601e443987a9071602ec155811f08f211bc200882d089100e638882310072278c0e08705045a06ec1c98043021106ee01c800f0e3e1c6c388871504621c141138423061d042611386d1021206ea0b5c28b0ab2231a01cc711125e0e8c38a87210072067c388871b02f205ac38f81a50e2607140fc416b8e361c440bc803918fa1c4c2be82c30b6205aa0bcc2630a36137c17181790ada27bc5e0416b881e1c6c24584cf142e1a42024c89f0ae62ab201cc7210e221c6c01c80430b6605e4024870b03ca05ac08f83ef0e3e0694389830103e10fbe02185b3076611fc510403987de1c7c0d280390cd21c4c0bcc4df05c605e406843ef8cd208b438583ef0ba201c40a98713105e10b4113878d028a22641004039807226222c2ca8d0bed15d601483e7143a08421d1c1fd0e361c441d183930983010c0a44423876616cc6308a20874708c4382871508460e8c390447f91f6010a1d1c043076616cc1d18265081e162c218c4db0a221372211c721074631f42c583ef89b611fc07343a398fa0a2612a8289072d09d613683cb04ea103c2b784dc82d70df40b5429f828e10c20ddc00f0382278c1c1819f07ba0a7c2a1844d084606ec07f8837098104ce0cf83830bd2150c099844c8587067c1f384ed0a1a0c0c0aa85bd07461a2a15fc40f04da0db42ba83ee82130e0c0cf8543089a06ec07f82c3021208420b5c16b057d11d62d985b508e915f62e8807102a512de2b688b90cd111fe207847e87df146c17183ef175911fe1d985b30a2212a215ec2590f4500e601c847e853f07044f1819f0a8612042be844c83e30f9c14f407b80f6001a0bcc6dd11d6212452c413383760af401d40a18142298433e862b052e111c2f484a0814305fc20d80af06fa0484099816b0cb2085c0bc81f10942067c050447f888e07e20dfc37d083605fc0ea862b088e11342248597073612dc0c8410785ba0acc0df405180a2041c23f40d388420f8c03980d289f713ec27c89128b030aa42254579882a04c406345678a4a1132299c175112e2342137c24704fe09bc299423d87760a0409281c705b906d62f48449047a11340da83a68ac7135429c86b90cb60972153cad11139030e15380c30075035603f80d48abb05fc1be81b08aaf074c292449f8aba10ca15fc2bf042d0b4e0ac82010b7a03ac1694215842a25a216bc5cb08060b5a242c1310c821212220c39b0899075e1d38525048a075a1d1c3dd088e0e8a1cbc07104010d56223862a8697067c2264279878a112a10ec4c30a860c120ebc3c50776112a0bbc37d0b92090a001c00302ee2bca07cc5b90a1903562d58bbc81a703e41c4408f811e31f205bc34b093d023e41382c90b561c84113823116a21c1413c8a6b00f221cc04783e5063e00a430e84bf071602dc58f83970f1a221420f81bd026e02440eb8795101e0d52047c82716a229ac1458279048e08c4382822701a6100c20f842908320454196808f0c52060c2cd859103d204fc1cb8799079a19dc027879d09d60352047c82716a229ac13c80d3083e045420182310e0a01e41d683d90aae072410e8043029611040038467011e1aac088888f0e26013c35240d3904e08c4382807910e616ac12d838f07160b7c1f1855703920874021814b000e023c088871301a6186c3524557844e04fc3c687950f322ccc49545478b560eb42a388288aa707a40a582088a9f136c38f454d8b5601fc2108a0c81f3004407c454993960f94164818301c9151e00088168147028c18f4545878e1c522a1c19f0706113a045c19f0706022a2a0c00f0e4114f653f83c70e6114ee09883e30cc114a603c85ab10e6068c57440e581ca1f12292c2b3056200ea28fcc7d14450c061f3802902a60c045a2451d8e7e08a43cf44f7821a2622272c1a5048a193c19644e38b9e1be226ec9e10b95134e26c82e18b5e173c17044a78b52129a254c1ef1235129e247853a89430df40bf844c893308a4398424587420e6c19641c78566071a06ac0d50489124e11187808217176c08582ea88fb0b242cf4473815e2912238c8cf0636001a235c4db15a511861ef830888bf0f8c0398421071501f60398a7880d701ac03e8006871301cc210838888bb225422b410b8216115a062c0c5000d0d3629a844881bf0d7c06f401f803e01bc05d42ed869a0bb4191445b80f601a4003412f854204ba157c44f055e1132080c1010659) (q (ReplayFast.packedGroup 6 0x278c01c80530506298c2d2803503aa02945ab80dc814b0a0c18d845b0a6502462d8871b09a2036c01c818901220c1c01a81bd0e3e144c05283cd0406098c36d86dd028a210c47589f70946051c02787e3026e1fba0a3c281072d029601a81bd0e3e1c6c2898039015e16c426880db0312024418387d5038e051c02787c9075a16ac03c8873026e0ca43d480a4838f00e401a871b050201c41cb814504c60f0c2a387c8837b00e42d8871b09a2036c0c48091006a08f438983cd027504de01a838307b2096c5f383fb0a520cec21b40db831200e41418a63032204dc06d4191838e2c1c16e41898e16061e01c80eb84460b241c240918e36122c01c803501d603dc38f8513099e16c40298137028e02440a281870d72013c36e87e311d62b9c31041878e3600d401c80eb01ee1c7c0298137012205141d681890b5601e443988a3030d062601a871b007203ac07b871f00a604dc0a387148123051c2898029168e098c45e83ad07721bc44de88b50fc61fbc45b807910e602440c341478b62133c1e1813b809e1c8209bc039006a298c4f185a505060c6c5ff8b5f01b9014e38d803501ee014c38f40fb8706278c53181d30c5614940fe40f783aa00e2075c029024a075438f851300a60a040388397017605141d6826281cb01cc0f1405380a61c2a06dc12514c60a1c2ab82dc80a7144c0a3847704c5013e28d826d081a1372023c3c3095100e638880eb01f600d438d8c7d008e00e4118870509b6144c1308115009e089c0298791079a1fd42b086cd0da61c5444686b100f2080c4ea88730cd2100c1ec82f5116a0e2a029c04303ca06441dc85b3053610fa01cc71f125e011c01a871b18fa03ec01c804f01b60a2c02940db874e2a52029c71b006a03ec075826118fa011c01c80530e2a01e42d58873027e039426f83cd081a2bb426e8b6d07b219a2029c71b006a03ec075804700720f0c09f80e509be0afa01cc9e30762013c1d383c5007213dc227404f809e1c4a023c2310e0a03dc63e80eb01f600d438d802900a6036c38a8079063e0f9458f8047026d036e09d84ed00520dc40de80db0b2e160c2f480e5174a035c0c481b68277136c2898261091604ec38a80790b560f942a480e790e62db2029c02918fa03dc07580fb006a1c6c4f185a501ce0e9c27681bd0e2a01e430e83e5116e12344398895163e086c587805312720cb20dec3a709b6144c130811508160f0c11381bd0ada15bc2d98acd05be010c32641bd89b610fc2e5829b0dca1b8c35886a708ce076423540e78b4a00a438d851302761c5403c861d07ca22dc4398399110a06f41038091028a039c1dc8262827716c424584db07862afc35c40f7925e1c6c01a80fb01d631f407b871f021a1c5409d828b8a361c82086c029021904ee014871f09ea0454205828b074e2a540a440f78e3e0454497802901ee1c54086c07907ca2c7207bc3b10b4a278c205810d0a12181414b83a7078a04ec07b42978786122c26885b10979043601483b113c613d44c4828b074e0f1401c810d089d0a2e1e184d10b62172c36e86e50ee21ac416f8469068e07ea131c4d10b62276a0fec3eb089907ee1918461063905e6363838f06d60822075c711125e1c440758c7d0b4a29ac03888c281d71c44075892e8243001c04d811081d71c8438d803501f6048438f871118fa01c40bc87150b5621cc075868d0e3600d407d81210e3e1c4463e807102f21c5443985ab04c6146c38981fb09be0f34027830f060a0e9c27583c50b66130c0fe814511ad05e61e181790812187c37586f1135e223414584d108750a2e1e183c5074e1c4c09d8a950cd2317a0fec5cb16462692090c12103f909be160826e824300d407d871b0a260484116870b051601c443985ab044e0a5c075c31f07ca12fc1c5888501d60b3214bc07110e607ec18785b3041e1c4a145c72101b71c541e1822d0e16136c289826302f2102406d8227095207bc02187950b6209e616f852f0f21048638d87c508ea048438a807304de1dec2d588730fe6091c13b85d5134e0eb41c587a901d602ea137c4db0a26148c0a3847705a1093618f83e501d60e2a0fdc5ab00e20f6458d82d316d503ee38880fb0d1a07ec63e8531058d07ee0538c7d04aa0a2c281857f040107e612a885682470b8c18941198246046401d416b8b4a05aa07dc71104621c8407d858a83df17e45b986f10ae627ca07dc711006a1c6c38284db0a2208b4113870b04aa0a2420682650bf21bc4446818f00860c3c0f787150b5601e41ec88a3040e12dc0f4820301f507be11384db081a144413285f90de222340c7830f00860f0c1e088a50d7204fc1a38303005213b41ef832082430f0c204847509b614442e581fb0dba07bc3bd40f7878a00e4126844e81bb2f0c303849f0c1100e61d38278806b00e401a89e3024203dc06e412188360d5425040f782420a0c5be40dd806a003c4f1803908361c14057813101ba0f8c31e841f090e0ce42408447033e15d450f835881bb00e401a8705015e0484141871b001e106c22282870e1e1c7c33e89e301ee18ac223844d074e1c2c11189c301b903de01c871b006a07e407b812083f30ac4159841b0e0a11140908283050e1c3c098867d001e1c7c4f181f90af2067c1ee81850a86282c02b826f065907e609880af0aea07e41118793053e) (ReplayFast.packedGroup 6 0xeb4470850d146a1e1208fcbb3022311cc3bf40c1806a008c2e780970aa209042d7871b0a2603040aa81110e0a0f4c11884af09c6172c4d387a308061b74123826904da23ac3bd807f0b56079c0bc820905be1762088c1550616044401185ef023e16ac1f1807910e618a40d1845f03ce035c100411f804600d438d870b04d20d1410a40c1822200d401185cf012e154412085af0e36144c63f811f0e0a05542d580c10462060c3db84e3134e0f84201824704da01fc2a98af683070eb439b83bf0f760d8c1298399000e29440bd40c186e2008c04b8551048200d429c80b702ae03041368737077e15343dd4159806a008c2b18096823f31fc08880350046173c04b871b02aa0dc42d583e300f221cc0b281830176117c1c6811f04da0b7c4f580b70de205b445e8239028a277409f87b682ab191401a4121804600d438d8b190e15044601a80970b5e1c6c289820f00461c6c04b85ef04de1c2c28980350b5e154412085cf17661c542d581110e0a08c411083d10f6e01fc27189a70806091c50684070f76045c3c7411180461c6c04b85ef04de1c2c28980350b5e154412085cf17661c542d587f30e36025c2898023006a16bc2a882410b9e2ecc38a85ef04de1c2c03c88730b56091c0fa89eb1296035c37883ad03ce22f41c68665040d008e3908155031e0624011828316de1c32026c28303dd008e390818902aa063c14185a5012e1c6c289831b0fce06740e381e50bf60ae40a28121103e098c088804d004504862fd8159028a1694141831b0fce1c141e882630241071e18d828305ca1e4a0cec097006a154412085af0e360f0c2e586db10861c3442782a683130624390417582ea001a0c4c49d02aa1694496818e82af00d42d7871b012e154412085cb0dc61a9c36e88eb0a2614e4245815682ab0a143858035011e0e14626410d8a5e0f7c2868015031102de01a85cf012e1c6c4f586f1117a144c29c848b099e02dc54b40e78b9e1b6430b843d0a6a0552072c71b012e133c01a85390a261ad436486eb169206744b940a3922613ec59681b908a5026e09280e4812f1c7c0ea819303aa1c1408685ef013606dc04b80a30e2a16ac1f180790c5221cc5a881e701ae117a051c10d006a16bc2e7871b0a3606dc1b888270f6e137c1e3836d05c6034436e88eb109212944b98145048e0e5a04bc1b701ce00d408685cf0e36146c04d857d01460f9c04b802904da1c544138303168a103c3dd82df07660d7c2c240e78e361344245810d0a36026c0db81c703ba1c542d583e300f2039c43987aa83bb1c6c26880350b5e0dc441389110f6d071e0db871b021a146c04d80350afa0f9c014826d168a245c16f89ee821b043438f416580f221cc3d4410d8a82026e38f81b70136078c0ee81d50219042e01a810b0e62071c3e5410b8b56059439a83d70b8a042c18183a4821b1c54110810d0e09088638d826d006a284c37a86b1081a16bc2e78b5d04620f4415187b70442214c17c87ba821b103401a85af04da1c6c2e78b5d0bde04343db8b5101ae079c58d86290f960eb4631421b83ca07f60e9813c83df2ffc2d2847082e70a0c390409b83aa078c0ee81b70e2a2d440f780350b9e16bc38d8247122e1bac44784eb03ea1c1411882c704ee171c0e4817302222274003809b129907d601a85af0e36091c48b86f1111a18cc389807f10e616ac12641ef80fe2d44073c71b09a2122c2d580350a36091c11083ad01cd078e0ea886d006907760ea818e836f1c2c117822308fa31fa0c8c5af06be03444ec86da831f00d40478710826f0e0c1d083fb0899046e1dd819082030a2439980f780fe0b2a061c2c108ee10c2052c17f16c501be12581b680730fc41574035807200d433e405382021822023cbb30e2900d638d806f01ee1c7c2898241014a00e40298137018600d408d872104da26f437886f5111a1ac4023818f03b21cac1e7879083b316d411482030e61063e0c781d90e561e543c983d105f2214a0ecc4ed031e16d4114896d009e1cd41d682eb04a60c0c1b183fb051e109421b404784ea011c2da872a8237029401c8053026e030c38d806f006a03dc38f82410a261c84136840d137a1bc4446818f023605940de8079038e19a410187ca838f0f6424b862a837b1e4c3e485b516d105960b280dd0fb20f7c0c4c02908f5059603c80750a1a1f6208dc3c30782011c0f785b504f219a206ec2c503c5029601c8053026e030c38d806f006a046c1dd871f0482144c052870d0b6a1c84114818881ab1c5406a870e818705fc44e40a5807204dc1408397024a0594414406f826e014c1d38039006a298c4f185a513360a0c0ea8351049e112c22782b303ba07d405280dd075e07a443e404b824a02bc33c806f0096172a037c3c3079a1dfc072877c80971b7437188490d4e2a6c3bc85e9055209c40e181d30ab6012c0618535126611440378680826f04dc38541878bd2160209bc1871899036e111859e812302bc3c940538b621c6c26880db012200d402987211652013a029c0350e3600e4048805301b604dc38f85130e421c6c26880350e3e00e42d8818907a21dbc35c41898502011c399813b80fe2142023c409008d04de1dd811b0b62134409b83d1027504de1dd811b0b621344245873f0a3609b42068a170bf1046e14081d30c56149408d82dc81b7)))) (q (q (ReplayFast.packedGroup 6 0x4210ac7df0021082e4c3801083c307840084209966200420fcc4e7002107de445801083eb1c7400841ef891e00420f1c2cf0021077648c801083970cfc00841c3921a00420dacc050021068e1058010833b237c008419b962a0042040c0810021063e11a8010831308cc0084183980200420c0c34f002105ee17e801082f3097c0084175973a00420b5c85d0021059630c801082c7260c008415d864e00420adcc0d0021056628c801082af2f8c0084155930a00420a6c8e50021052e3098010828b2fc4008413b96220042091cac70021048655b8010823f2b0c008411591620042088c9f9002104364c9801082171484008410989620042080c14d002103de0ae801081e7058c00840f190c20042077c4ef002103a6179801081cf14b400840e585f6004206ec4ab0021036e256801081b312cc00840d5896a0042069c4910021030e27880108183056c00840b78b52004204fc5a10021026e1778010811f13cc00840778b4e0042032c011050215a202ac70b01de1c14027c01100f2123c2d384e713262cdc0c040478a2e09b44b9403f8ef200d615481b480470d2418640118022011c01a804f011e08c41328115081a1c1450986f50d62026c260401180461c5403b805511ea01dc0238035013e1dec3c781170f760d8c12d84030ef616ac03c80350b5e011c008871b007e07e412a85cf048e228c1038b5d03d201943db409f802201dc0cd870a80ef313401187150e22027c00880770aaa2e6204fc7110046004401e827f029e01760618732809f0174116804e8137011c3cd803480bb017401187150022026c300870a813724bc027c04f0e210176027809b0e0a19fc02780110512017204dc17b009f026c008804f01ee1c2a027c22f009d026e0118714809f0b2401180110202036c385402386e2008c01a83710c8a013c01a85af0e36011c1e184db0b961b9434486db108626bc62f884f1552048c389404f81de026c008809f016e013c14c873e809f027c04d803506e2209c008804f007d02de382809f006a16bc38d80470786136c2e586db0cd6026c00887210e1a1c2c59e83430c961c3a04fc03506e2209c06d409b806a173c1b880470e36008c2d78bfc812f0d64241407f8b9e28b427680e6808f013c01a80470c8901de2aa872880bb31f43bd405184ca0af2023c011008e0f8c0278c7f0b5601e40b28b1f0a55013e008867c808f24bc023871100220112023c0110e1619f44b4404584fe053a01fc7c502d61dea011c011006a209c4664011802200d401185cf012e16bc38d80450b56011c0088045018200fc18583ad079a0f4c38285ab015e18a417480790b3a2112022c011007e00d401185cf012e154412085af0e36144c02784af0b96269c36e824704da011406a404f8a8a00fa008c0350046173c04b85af0e36017401f83d30e0a00fc1e683ad009e0c2c0608023012e1544008826d018202bc38d80350046173c04b89eb0dee21a42a88241007e0f341de82850eee1e54336857b16e2015c0e18184802304c421080730712034c06c822500222d34138805101e1013e01f80c1006a008c2e780970b5e1c6c027805d872a269a027c3d3078e1dfc2398732807f017403b85ab006a008c2e785af012e1c6c01f8047934e091c136881d11ce01fc0ba403f809e017403b8023075a026c13683ad0182011c02e8077009e00fc2d580350046173c04b8551048216bc38d851313d61bac44780b70e6e0efc11482a70f2a0d8c04f841709122db205bc0470e09026e03f8873021100fe1b881f70046025c05b815704da095c074803e809f01740608077008e00d401180970aa209042d7871b013603740278281027503761b883d1103e0ee4398810b04a621fa03bc05d008e030403b873301360a9c061c2290f25026e01a80970e36008c5eb80e480ef01dc15382c280ef00d401185cf012e1544120871b0a2614e4245856304ba2ab436583731725017602380c100ba030c03b81210135030e1ff877c8137008c1f0839509da00d401185cf012e1c6c4f5803d0dd61bc4385816f15a2210c45e829101e616242ce887905be2bcc1c6407780460e5401a80230b9e025c2d7871b134e11dc385405d808e030401a80230b9e16bc04b871b00ee269c02e853d0f9101de1ca802280bb00d401185cf012e16bc38d89a7007a1c2c58c822f155210aa023c0c100ba011c03c887301ba14ec05780970aa200d4011807901ba1e441b880a70bde116426287a5022e04bc0854047818200d404b85510e36144c120802300ba011c0988713004615f401483e704da11942de8077000e052c53a40778e3600d401181cb012d011e2e785af008d0176060805d00ee043202ec05d0ef901de06183e302620dc401a80230b9e025c2a882410e36144c014809b02a61194136807713d602dc37884ed117a001c0b489dd13e205141a38a290471030e01a80230b9e025c2a882410b5e1c6c061804f134e026c134877c818700d401185cf0e36025c28983b90e26026c13689bd081a118c061848d0f010436060811101821c6c04b80350b5e154412080230b9e047c2e589a70db609a44d7877d02b2043411b411f81821c6c04b8513006a16bc2a882410046173c08f8131075a1c4c0148153024213b40aa8015003e0c8c1a3826d13e1055606080af0e260ecc09084ed0052) (q (ReplayFast.packedGroup 6 0x13840688579044206443ca4055802e07bc09683e70052054c01fc465011100ee20a8114804718fc009809f084e0a1c304400d829a116c102400180020e9c01180b7003a005c0f781f90182028c0798109067a0034112823102d2001c12780150166078a006c01d0046000416380a3016e07e40f780c102120cf401f841b0cfa074c02a84ca80031c8401180a303f214242d7801d002e173c038882700021e4c3c7840f04f6032c0ea85f10f1a091c13f871f0de220bc32887910076037c05380e28003005c05180b70452000438282250fe605a45e7825b01ad00062e780a30a1201f420785f10de2223411480b7018207bc0fc8109067a16bc00b80cb048e09fc0ea871f09961adc19581d30872037c149849901e20d64000800d02620e7416c848281bf02dc06081ef03f2042416f80a3002e093c01d80df044a08c458140df8e6a201c1af8c2c80e3008c05180b7018207bc0fc8109067a007400b8075058e01c411283970afa07b40b680b3830a126a03ac281019500fe1e284eb034a00fc1a98181046e1392011c70b00461c8400b8679007a147c11181d50f2619f438f805f081e1a443788651111a297435b879501f21e4202ac52503e1008e011800a807f00fc2c181ef078a06941208244807f0e9c0f783c5034a0872011c01d00aa008c00b8679006a075438f867d007e1c845228713105e1c3a01fc77f0f1200fc417877c80ab005c3228023002e19f40ea871f0e161c8433c85cf04d2145c2f986f1111a291435b87128047002c00e803d02560f9c0148465003e001c0808a74803b007402a8075058e1ef405b8023002e07bc13081f9028a030405180f30a0208c4073810b02d2001c127832d0496078c1f481db0bfe20dc09b401d80ea015401183a701e60b1c05b81f90182028c00b8225046205a4003824f049600741f480b3174a078c0f380d781ae069a059c0b703de042419e8071023208040598565073e130a06cc2df01b101d663f805580aa039403a40d584fe094c2ac888480eb015405b8023002e07bc0fc827b0182028c03a81090a120edc16f80cb050203543c9879f15660dfc39540d583f202dc0f780c10212032c140824701460cf416f8017076e1424390840d0bf2017437885770ca2049c0f481eb000e093c0e981d903ae1c7a065c0b7022204840a680ca80a7298c009809f050e2f0c009809f050e00b402940c58052046c38f867d0a2e1e04204883910922dec06f85f9039e26f402b82df0276173405982a9135608ec06280d5047d037628b84dc81ab13fc0a08196818b063c06a80dd0202031429f40f3874e0f540b140c7824a0aa4315809507d60a52011c0c701e6043400b8715078616bc0f781f9028a030405181650cce1c7c08b80090f7600ec3db84e10046080a086cc7f01e7031c02a80e58506027c0fc80cf823e0c6c09080cb83d6052c00340c7802e191402a80c700eb02dc00b8225046205b40b48855000e16f41278075003a0fa431580950165031e0518509002e017428e81f9016e07bc060810905be005c1db85cf039e1bc43288bb100ae0484140805b0e0901be05b824704da053403740a3816e03040fa407d802e1c5202ac8f50e15013e2f68369144a047404a84550196043a01dc1ef09da028a00bc10d00aa013c63f801700fa03cc53183a7002601540f7806703f20c140e584c7098606e40e984130a4a00ec1968405089901f6079801714c6004c02a807703de0f644df80c701ca039c085832d08320fec09b886500fa19d415980ce81cb070c079801300ee07bc3028b650c0e10a4196841303e206cc28340c7802e03cc0f78077002601541ec8a63074e09cc15480e5030e0b6c627401781e6075402a8017083e0f8c0c9863f0262068424380c70492287c5a6401781e623d40fc8055009e075403b80050b8a005c08581150832125456c81af08a5005e2e2805507b207e403b81ef03ea07740cd80171592183c24b845c83870984079c10d01e5058e0b681f681cb01dc1b2831701ca058c003410d80aa019c0be4055821a0154009825080ab1c1411780548357004c15a4193849a08f4104814382160cb2086c70501e600f40fc81ef021a064c141831b16bd030e061871e81e723d402a40e58bda07ca02ac0550e1603940798077049a070c2768143049e095457a8291042613f426540e581ca03ce03b802a81cb07bc27580e5035607942e380770136050c1058af5065a0a441fe800707ea2d8446940e580ee039407981088023295c008429390be004207cc0f900210a462538010851b0a340084129825200420d5c1ab002103f607e801083430684008428f870e0042145cbb90021049e093801082fb05f400841438286004213dc27b002109e632b801084a30944008406780ce004213bc4cd002109d61bc8010816302c400842718cbe0042137c3910021098e25d8010845708ac008404180820042130c29d0021086610c801084bf143c008425b862a004212bc3610021094e2748010805700ac008424f85fe00420f9c1f3002104e609c8010813b0274008424d92d60042016c02d0021092e49380108027004c0084241866a0042046c08d0021026604c8010847b0dbc00842398ff2004211bc2bb002108d615b801084670e040084231966e0042116ca4d002108964598010825b04b400842218526) (ReplayFast.packedGroup 6 0x1c2c07580a8803b223c52a401b8e6e14f43994019878e103c170400b803a0c92002c7130007002c002863f00fa008400c80af000a006c00c81310016000c011400580320014026800a800b00640578019004a000400580050092014c385807107861ae411186dd107215c407d8794805300041958038800b0004018867d009214e426a85b10016027c047807107861ae436d8843111e0014133805f044212e2002c0010052023c29c800b0026027c002877707be16ec3bc8273088a00d458785fd0866063c19583f7019a24cc00882a501b500d6005827302f2013c31540318002002c14380490a7213542d88013013e023c014807107861ae436d86dd0dc6210c41c86a70ab6157c28483470c1a07ec20182df15be0dda012c0670031008614181ad00a9007619880308037002c31f807d002608f40a1863c8033002c054818300160a0c04f808f019d002e3908019006a0084000801d020e09bc0058309004a1c7c28b801b0e2a103c13683e700021354047802903160c82010c019006a000400d802109aa000433e826d02050086000826f0041002e00e841b02620f9c00d819f07061204505800b087100d600c801d0262006c03380af000700041f3808f0052054c001803e80430084184871f004b00741f3801b05aa0d4c0778425090a0fc421c4021803a0f9c38f83530c82041200cc02500320084000801d08361c5402480350dba1ae41d68807033e2d2c29281370266164c1cd8219065900d600d840f10921a4401a4021803200940104035816e0954282827f011e032a010c0010b9e007400d81d50e3e00842078027006a09b41d4880704f6086c396812f0e5500d605b82cb04a6166c0f5812d0109009e000840f09aa173c2db83cb02c21ae427186dd0a16145441c80268043000402e81e504a6086c02380210dd900ce12f872c804f016c1e583b503a1006600e80190836006c050803c8033000402480270b9e009400d8019006a00864038746803300f400c80e910f207f200cc01b01ea0004047801b003a00942e78027009200ec2db80870c921bac385888f045e088c03f8a530e560a6c21e85c9085e2d8c00381d301ee0084176867d0066006201dc001075a0f6c01ac6b907521b7413588390e521e041da877e804f009400d840f0e29009600f8001004a0c2400e801b007600d400e841d08360f8411e809b011e05d418c802708da1494224832d09f2055201dc001003a0a3c38f80250612006c2e78539006a100c385826b0bea000437986a7051e1c7c1f0809b011e0c641a384d50abd00d61f0807704ae06d42cc83670069009600e83e1051e08f400d836304e203f4025803b0732009201dc15b080609c403b871f00761c2a025c3e106c603f411e841b033e0e0c5a5832d0a4a110201dc0010b9e09ac32486eb111e28b414d832d007a034c10f8035825a020a00ec721003a019c000801b0cfa09b4206803b15721c541e18034807700741ef80b8803f030405b809d003e166c43f8206803b1c84000801b081a007455c881f0cfa09b401ac0490057000426a80dc803b1c8400e821b006a0074000827b003610341db802b0e5a09642ea83a9009100ae00083b70182023c21a80b7081a044c02e822900b61e345598a8b04b22a3c4fa86f70056229c16f835d0ca6206421e810901c208d41468593017a018a01ac01d07ae0d8c1cc8271004b01b4008801f818208e200ec001003a006c2d881a9003e09ac02c869509aa012200fc0010b621ca402d867d04da1a5426a832e803b00f400d800107ae09c40ad809b011e007404181230042074c1a0815103aa0d6a00ec077043e10bc156817f07f2115a00dc01b00ca1c8400f801b015e1c34000867d03aa1c7c26a801d083600d4111877915361bcc35381d30c5614940dd825c803b0004038867d03aa1c7c0958223042218ac2b1809503bd006e00e8721003e0b24385803d0cfa09a4012801b000216c409581bf0b9e075438f84d50a2e14e454b8973068e1bac378888f111a18542e5843d0d0500961178733084200ec04e806a803f01a40328069003e19f439080af000210241e185b1024a023c0ea871f09aa1ae428b86dd09ba138c123813b04d2031c025858d0189007e0928071041a024403b809b07ca01cc55a8afd003e02d405d859d15ea024c0128c3902e20dd2038c067158901a6054801d850202dc00e808f00e900ee04e809b00ee08cc1c780f715e900be3f187c90c861cca00bc1eb00d20812007c05703fe03641bd40018002005c007402b87861b7c34a400f800200ac007401d947e0074203402b83ca02dc2e3816f005606240d18a48801b079405b8281001900760348828802f05f4014822c801f31fc11580008017106c1d081cd05ee159a000c01d0002002c038800f0026027c0f782610146039c0858017074e0704079803b033200bc0448007049e0cb420a81cd089a20dc07f80968113004c04f8a91022900be06081ef03d200ba01dc03b0b59005e000800b002e007432280718c7e0a0c0d6807d00ab00b4196400b80160074000805500e101f6009809f01ce17aa038c1c1002607e40e5855703820e9c009844d03e2071202ac0170c8a007400080230c7e005c33c800f0026027c0f781f90e3e072c01e8131088a01540bd810b050a1e4c3bb815d0f220cb43c6805f078e))) (q (q (ReplayFast.packedGroup 5 0x17bc010801303ca094c001827d0fa600ac1238110802b004c0578003102a00540ea871f0002135401d85b70026008400181830e7e1f541218177069200a438a803181a2018419940298042004c0f2813d006e062413d80c104a602dc1b181c900da001c0b380ed0332067200ac0010042004c0f282530006173c01d826d081a0ea401e81d50fa5004e0148013002a00b601081730099004e00080150836008400980c102521c540018307028e01341418131006a091c083803f0b6200c42078525055600aa014c0130042030401483ed0e4100a60008013007e0084060814704f616c42068029079a011409d802a80530004009803f004203040a384d50b62000c03780530baa28544a586f107720f0c44687cb02ae06f2009c015004202dc019849d0f3e004c5318283011a266c0168bc3065a00a42c8811e809b106c2ab89d68097298c1dd8808802f008405b8281002e286409040338e1a005402480010b62000c01980250d721b74424804b009a12bc33e404d804202dc114872d018226a2025c053153619f2019c003102a076402786dd0dca0d2442486b10066285401d4033804200ec1d589bd0065005602c804b002a0084001804d0f221e7c02a83c7038d0136010827b0182029c02d81290e2a01340008021016e000c3ea82e711821eca02dc021009a0004010827b014e02dc00187d505ce1ecc1e686ac80b3000c24e887500ab000401080150f3e0a0c0018791009613542db81c704f603443c686e50bae1a240af8311053618fc4eb40538042000c13d87a480971c7c00a8027804202343904015800200840138015018204a413d803f007616dc001804b01aa1e443c6882f0121012e000802104f600fc2db8003008a011c09786f10f4a1e9c44686b6804f0004024803b002a16dc01080b70006012c43a87910e5609ec013878d0f2612bc13f85270595012e000802104f6012c097805280970004010827b0b9e000c13f80530542012a029c2290e59013e00184988097057c0a7801a80730f344a540158002001400a803b081a00fc01c804581aa008201fc001004208c406080b700061c7c0618099002205ac003807904c607a413a40158002001401d840d007e005401cc6910a2e00e200ac0010b6e173c010803b016e095412982cb0b3607ac02280850e2a005413b4045808a008201fc03b081a001438f83cd032a09b401ec4d3000100ee01080b70502005c0a6882900f6080201cc6f30d4e2bc201ac19f07060f742408a0b07e610e2018c00109aa1544098841b0b62000c0e9862b088e112419b8535075a25bc12e402580020c1c435808b0035008e42480468043) (ReplayFast.packedGroup 4 0x3412d83cd0f4601445a940158002004c2d881b7002a145c107801f0e250056144800a8027002c0db80790002002c38f82310132220c13c400d8006002c00082150f6d002e49780058e22000e00980af000a00540168705001a006400085b7000a0054010801303ca094c001818304f6005c0c4871f0faa1f8c3d980570a72135c1e485d70b960bc436d86dd0dc622341ab88390d4e063422180bf001500660028026801b00042db8005002a1c14010800303561f5439b84d903aa20240068aff0fdd003600985c90051001600980af00020054002801302fe106c01081e506fa085c0ea8019157206c4140800d0e2a103c38f824704a6000c012802a803300040cf813308920e6c0dc854a801b0014009802106fa0624052887e800b0004010801303ca094c00d826d000a173c001830709b2006438a8049001a011c1d6801d10d5006e0ea801a803b1bac00e8be48037004c0108003026a006c38f800d8002008400981e504a61ae436e80230019005600980af002a00cc0098021005e05cc2ae402f800216c400a803500260df401081e504a6000c531804b0e7e1f5426a834901921fbc0148031005d00d600980210502005c531855c8067000c40a81d5000216c4010801303ca094c01984d916d21b74424803b137a1c7a019c0010b62)) (q (ReplayFast.packedGroup 3 0x1424012855b0e26004c0108018800f06dc007801b0e3e007400f8006801f05240024003801e000a005c0030cba002a012c0b10015008e021800a804302b4001401f8272002a00ec2310015006e0f0800a80031ae400040098012000a00cc0010156000a00bc35f000500561d98002802714dc000400d89aa0002001c715036e002c03c800307c6098a001c00b000606dc03c8231018209e410088850102180c14540038e42002c000801309aa16c40db8079002a10340018265001a00ac1d68262801b00040058015036e004c26a800304ca16c403c85ef008218040ac8227027e2acc01c40038016000400185b100f2) (ReplayFast.packedGroup 1 0xdb80b7001e006c003800d000a002400e80c1031228fc011837d0022015c00b801500021b6c36e86e3135e20e435380030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483662 : (runProg 6 (evenMask 217) (s2483662,get4 s2483662 0) p2483662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h58 h64 h84 h88 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2483662 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1335 u92 92),Z2325,Z3200⟩,⟨Z486,Z1538,Z2484,Z3635⟩,⟨(R u71 Z740 71),(R Z1763 u97 97),(R u101 Z2740 101),Z3885⟩,⟨(R u88 (R u84 Z1003 84) 88),Z2145,(R u121 Z2930 121),Z4026⟩⟩,⟨⟨(R u84 Z183 84),(R u28 Z1397 28),Z2368,Z3257⟩,⟨(R Z541 u67 67),Z1566,(R Z2563 u58 58),Z3719⟩,⟨Z794,Z1869,Z2784,(R u3 Z3935 3)⟩,⟨(R u88 Z1103 88),Z2217,(R u121 Z2977 121),Z4049⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z1497,Z2388,Z3310⟩,⟨Z626,Z1598,Z2627,Z3787⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),Z2839,Z3959⟩,⟨(R u88 Z1212 88),Z2234,(R u121 Z3037 121),Z4074⟩⟩,⟨⟨(R (R Z464 u2 2) u9 9),Z1514,Z2435,Z3564⟩,⟨Z675,Z1724,(R u60 Z2664 60),Z3861⟩,⟨Z908,(R u57 Z2070 57),(R (R Z2885 u24 24) u64 64),Z4001⟩,⟨(R u57 Z1242 57),Z2260,(R u121 Z3137 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1339,Z2341,Z3207⟩,⟨Z491,Z1543,Z2488,Z3658⟩,⟨(R u71 Z748 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753,(R u3 Z3901 3)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2165,(R u121 Z2934 121),Z4032⟩⟩,⟨⟨(R u84 Z187 84),(R u60 (R u28 Z1404 28) 60),Z2372,Z3261⟩,⟨Z573,Z1583,Z2586,Z3752⟩,⟨Z798,(R u101 Z1892 101),Z2793,Z3942⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2221,(R u121 Z2981 121),Z4057⟩⟩,⟨⟨(R u71 Z369 71),Z1501,Z2411,Z3318⟩,⟨Z637,Z1606,Z2645,Z3826⟩,⟨(R u84 Z891 84),Z2028,Z2850,Z3964⟩,⟨(R u88 (R u84 Z1219 84) 88),Z2238,(R u121 Z3041 121),Z4105⟩⟩,⟨⟨Z472,Z1518,(R Z2461 u64 64),Z3570⟩,⟨Z690,Z1749,Z2679,Z3868⟩,⟨(R u84 Z947 84),(R u121 Z2102 121),Z2906,Z4009⟩,⟨(R u121 Z1270 121),(R Z2270 u124 124),(R u121 Z3144 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1367 u11 11) u19 19),Z2349,Z3211⟩,⟨Z523,Z1547,(R u121 Z2519 121),Z3691⟩,⟨Z758,(R (R Z1843 u4 4) u35 35),Z2764,(R u3 Z3909 3)⟩,⟨Z1054,Z2169,(R u121 Z2938 121),Z4038⟩⟩,⟨⟨(R Z296 u69 69),(R u60 (R u28 Z1413 28) 60),Z2376,Z3293⟩,⟨Z581,Z1588,Z2591,Z3762⟩,⟨Z803,(R u37 Z1907 37),Z2802,Z3948⟩,⟨(R u71 Z1167 71),Z2225,(R u60 (R u57 Z3001 57) 60),Z4061⟩⟩,⟨⟨(R u65 Z424 65),Z1505,Z2418,Z3337⟩,⟨(R Z647 u69 69),(R (R Z1630 u24 24) u64 64),(R u60 Z2649 60),Z3830⟩,⟨Z899,Z2051,Z2859,Z3972⟩,⟨(R u88 Z1223 88),(R u60 Z2242 60),(R u57 Z3110 57),Z4109⟩⟩,⟨⟨Z478,Z1529,Z2468,Z3589⟩,⟨Z700,Z1753,(R u84 Z2686 84),Z3876⟩,⟨Z954,Z2117,(R u57 Z2922 57),Z4013⟩,⟨(R u121 Z1277 121),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64),Z4146⟩⟩⟩,⟨⟨⟨Z87,(R Z1390 u92 92),Z2361,(R Z3234 u64 64)⟩,⟨Z531,Z1552,(R u121 Z2532 121),Z3712⟩,⟨Z785,Z1865,Z2769,(R u3 Z3925 3)⟩,⟨(R Z1073 u69 69),(R (R Z2194 u11 11) u35 35),(R u121 Z2942 121),Z4044⟩⟩,⟨⟨(R u71 Z330 71),Z1475,Z2380,Z3300⟩,⟨(R Z597 u92 92),Z1592,(R Z2615 u35 35),Z3778⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z2811,Z3954⟩,⟨(R u71 Z1174 71),(R u60 Z2229 60),(R u57 Z3011 57),Z4070⟩⟩,⟨⟨Z452,Z1510,Z2427,Z3458⟩,⟨Z656,(R u88 Z1647 88),(R u60 Z2655 60),Z3854⟩,⟨(R u84 Z904 84),(R Z2060 u103 103),(R Z2880 u64 64),Z3978⟩,⟨(R u88 Z1228 88),Z2253,(R u57 Z3123 57),Z4132⟩⟩,⟨⟨Z482,Z1533,Z2477,Z3619⟩,⟨Z704,Z1757,(R u101 Z2729 101),Z3880⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z2140 u58 58),(R u57 Z2926 57),Z4018⟩,⟨(R u28 Z1302 28),(R u101 Z2313 101),(R (R Z3184 u58 58) u64 64),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1336 u92 92),Z2329,Z3204⟩,⟨Z487,Z1539,Z2485,Z3652⟩,⟨(R u71 Z742 71),Z1799,(R u101 Z2742 101),Z3886⟩,⟨(R u84 Z1006 84),Z2158,(R u121 Z2931 121),Z4028⟩⟩,⟨⟨(R u84 Z184 84),(R u60 (R u28 Z1398 28) 60),Z2369,Z3258⟩,⟨(R Z544 u67 67),Z1580,(R Z2565 u58 58),Z3721⟩,⟨Z795,Z1870,Z2786,(R u3 Z3937 3)⟩,⟨(R u88 Z1104 88),Z2218,(R u121 Z2978 121),Z4050⟩⟩,⟨⟨(R u71 Z365 71),Z1498,(R (R Z2404 u15 15) u39 39),(R Z3311 u124 124)⟩,⟨Z628,Z1600,Z2641,Z3789⟩,⟨Z859,(R u101 Z1941 101),Z2841,Z3961⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u60 Z2235 60),(R u121 Z3038 121),Z4075⟩⟩,⟨⟨Z467,Z1515,Z2440,Z3566⟩,⟨Z681,Z1726,Z2674,Z3862⟩,⟨Z910,(R u121 Z2093 121),Z2888,Z4002⟩,⟨(R u57 Z1248 57),Z2262,(R u121 Z3138 121),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1340 u92 92),Z2342,Z3208⟩,⟨Z492,Z1544,(R u57 Z2490 57),Z3661⟩,⟨(R u71 Z749 71),Z1818,Z2755,(R u3 Z3903 3)⟩,⟨Z1023,Z2166,(R u121 Z2935 121),Z4033⟩⟩,⟨⟨(R Z189 u67 67),(R u28 Z1406 28),Z2373,Z3262⟩,⟨Z574,Z1584,Z2588,Z3758⟩,⟨Z800,(R u101 Z1901 101),Z2794,Z3943⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2222,(R u121 Z2982 121),Z4058⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z1502,Z2412,Z3331⟩,⟨Z641,(R u28 Z1607 28),Z2646,Z3827⟩,⟨(R u84 Z892 84),(R (R Z2033 u8 8) u39 39),(R Z2855 u103 103),Z3965⟩,⟨(R u88 (R u84 Z1220 84) 88),(R u60 Z2239 60),(R (R u60 (R Z3073 u58 58) 60) u64 64),Z4106⟩⟩,⟨⟨Z473,Z1519,Z2462,Z3572⟩,⟨Z694,Z1750,(R u84 Z2680 84),Z3873⟩,⟨(R u84 Z948 84),(R u121 Z2106 121),(R u57 Z2919 57),Z4010⟩,⟨(R u121 Z1271 121),(R Z2274 u124 124),(R u121 Z3149 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1381,Z2356,Z3231⟩,⟨Z525,Z1548,(R u121 Z2523 121),Z3707⟩,⟨Z771,(R Z1844 u4 4),Z2766,(R u3 Z3915 3)⟩,⟨Z1060,Z2170,(R u121 Z2939 121),Z4041⟩⟩,⟨⟨(R Z297 u69 69),Z1447,Z2377,Z3294⟩,⟨(R Z593 u92 92),Z1589,Z2592,Z3763⟩,⟨Z804,(R u37 Z1910 37),Z2803,Z3951⟩,⟨(R u71 Z1169 71),(R u60 Z2226 60),(R u60 (R u57 Z3002 57) 60),Z4063⟩⟩,⟨⟨(R u65 Z427 65),Z1506,Z2420,Z3339⟩,⟨(R Z649 u69 69),(R u88 Z1634 88),Z2650,Z3831⟩,⟨(R u84 Z901 84),Z2054,Z2862,Z3974⟩,⟨(R u88 (R u84 Z1225 84) 88),(R u60 Z2243 60),(R u57 Z3111 57),Z4110⟩⟩,⟨⟨Z479,Z1530,Z2472,Z3596⟩,⟨Z701,Z1754,(R u84 Z2689 84),Z3877⟩,⟨Z958,Z2128,(R u57 Z2923 57),Z4015⟩,⟨(R u121 Z1279 121),(R u101 Z2307 101),(R (R Z3180 u58 58) u64 64),Z4147⟩⟩⟩,⟨⟨⟨Z178,(R Z1391 u92 92),Z2365,(R Z3235 u64 64)⟩,⟨Z535,Z1553,Z2541,Z3713⟩,⟨Z787,Z1866,Z2771,(R u3 Z3927 3)⟩,⟨Z1076,(R (R Z2195 u11 11) u35 35),(R u121 Z2943 121),Z4045⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1494,Z2381,Z3304⟩,⟨(R Z598 u92 92),Z1594,(R Z2616 u19 19),Z3780⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),Z2833,Z3955⟩,⟨(R u71 Z1175 71),Z2230,(R u57 Z3012 57),Z4071⟩⟩,⟨⟨Z453,Z1511,(R Z2430 u103 103),Z3470⟩,⟨Z663,(R u88 Z1652 88),(R u60 Z2658 60),Z3858⟩,⟨(R u84 Z905 84),(R Z2061 u103 103),(R (R Z2881 u24 24) u64 64),Z3979⟩,⟨(R u88 Z1232 88),Z2254,(R u57 Z3124 57),Z4133⟩⟩,⟨⟨Z483,Z1534,Z2481,Z3620⟩,⟨(R u71 Z733 71),Z1758,(R u101 Z2732 101),Z3881⟩,⟨(R u84 Z999 84),(R Z2141 u58 58),(R u57 Z2927 57),Z4019⟩,⟨Z1305,(R u101 Z2317 101),Z3188,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1337 u92 92),Z2335,Z3205⟩,⟨Z488,Z1540,Z2486,Z3653⟩,⟨(R u71 Z745 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2746 101),(R u3 Z3895 3)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z2161,(R u121 Z2932 121),Z4029⟩⟩,⟨⟨Z185,(R u28 Z1400 28),Z2370,Z3259⟩,⟨(R Z545 u67 67),Z1581,(R Z2567 u58 58),Z3722⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2790,Z3939⟩,⟨(R u88 Z1116 88),Z2219,(R u121 Z2979 121),Z4053⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z1499,(R (R Z2406 u15 15) u39 39),(R Z3312 u124 124)⟩,⟨Z631,Z1603,Z2642,Z3791⟩,⟨Z864,Z1957,Z2843,Z3962⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2236,(R u121 Z3039 121),Z4077⟩⟩,⟨⟨Z469,Z1516,(R Z2456 u64 64),Z3568⟩,⟨Z684,(R (R Z1734 u2 2) u33 33),Z2676,Z3863⟩,⟨Z915,(R u121 Z2096 121),(R u88 Z2889 88),Z4005⟩,⟨(R u121 Z1265 121),Z2264,(R u121 Z3142 121),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,Z2345,Z3209⟩,⟨Z520,Z1545,(R u57 Z2499 57),Z3663⟩,⟨(R u71 Z751 71),(R Z1839 u35 35),Z2757,(R u3 Z3905 3)⟩,⟨Z1032,Z2167,(R u121 Z2936 121),Z4034⟩⟩,⟨⟨Z287,(R u60 (R u28 Z1407 28) 60),Z2374,Z3263⟩,⟨Z576,Z1585,Z2589,Z3759⟩,⟨Z801,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2796,Z3944⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2223,Z2999,Z4059⟩⟩,⟨⟨(R u65 Z415 65),Z1503,Z2414,Z3333⟩,⟨Z644,Z1609,Z2647,Z3828⟩,⟨(R u84 Z894 84),Z2048,(R Z2856 u103 103),Z3968⟩,⟨(R u88 (R u84 Z1221 84) 88),(R u60 Z2240 60),Z3105,Z4107⟩⟩,⟨⟨Z476,Z1520,Z2463,Z3575⟩,⟨Z697,Z1751,(R u84 Z2683 84),Z3874⟩,⟨(R u84 Z950 84),(R u121 Z2109 121),(R u57 Z2920 57),Z4011⟩,⟨(R u121 Z1274 121),(R u37 Z2278 37),(R u121 Z3150 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1388 u92 92),Z2358,(R Z3232 u64 64)⟩,⟨Z526,Z1550,(R u121 Z2525 121),Z3708⟩,⟨Z774,Z1846,Z2767,(R u3 Z3921 3)⟩,⟨(R Z1070 u69 69),(R Z2191 u35 35),(R u121 Z2940 121),Z4042⟩⟩,⟨⟨(R u71 Z320 71),Z1470,Z2378,Z3298⟩,⟨(R Z595 u92 92),Z1590,Z2593,Z3775⟩,⟨Z805,(R u101 Z1932 101),Z2806,Z3952⟩,⟨(R u71 Z1171 71),Z2227,(R u60 (R u57 Z3003 57) 60),Z4064⟩⟩,⟨⟨Z436,Z1507,Z2421,Z3341⟩,⟨(R Z651 u69 69),(R u88 Z1641 88),(R u60 Z2652 60),Z3833⟩,⟨(R u84 Z902 84),Z2055,Z2865,Z3975⟩,⟨(R u88 (R u84 Z1226 84) 88),Z2250,(R u57 Z3112 57),Z4112⟩⟩,⟨⟨Z480,Z1531,Z2473,Z3613⟩,⟨Z702,Z1755,(R u84 Z2692 84),Z3878⟩,⟨Z961,Z2132,(R u57 Z2924 57),Z4016⟩,⟨(R u121 Z1280 121),(R u101 Z2310 101),(R (R Z3181 u58 58) u64 64),Z4148⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z1392 u92 92),Z2366,(R Z3236 u64 64)⟩,⟨Z538,Z1557,Z2544,Z3716⟩,⟨Z790,Z1867,Z2780,(R u3 Z3929 3)⟩,⟨Z1094,Z2203,(R u121 Z2944 121),Z4046⟩⟩,⟨⟨(R u71 Z361 71),Z1495,Z2382,Z3305⟩,⟨Z599,Z1595,(R (R Z2618 u19 19) u35 35),Z3784⟩,⟨(R u65 Z845 65),(R u101 Z1937 101),Z2834,Z3956⟩,⟨(R u88 (R u84 Z1209 84) 88),(R u60 Z2231 60),(R u57 Z3013 57),Z4072⟩⟩,⟨⟨Z456,Z1512,(R Z2432 u103 103),Z3527⟩,⟨Z664,(R Z1655 u92 92),Z2659,Z3859⟩,⟨(R u84 Z906 84),Z2064,(R (R Z2883 u24 24) u64 64),Z3999⟩,⟨Z1235,Z2256,(R u121 Z3132 121),Z4134⟩⟩,⟨⟨Z484,Z1536,Z2482,Z3632⟩,⟨(R u71 Z736 71),(R Z1760 u97 97),(R u101 Z2734 101),Z3882⟩,⟨(R u84 Z1000 84),(R Z2142 u58 58),(R u57 Z2928 57),Z4022⟩,⟨(R Z1313 u58 58),(R u101 Z2320 101),Z3198,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4161,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z1338 u92 92),Z2336,Z3206⟩,⟨Z489,Z1542,Z2487,Z3656⟩,⟨(R u71 Z746 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2748,(R u3 Z3897 3)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z2164,(R u121 Z2933 121),Z4030⟩⟩,⟨⟨(R u84 Z186 84),(R u60 (R u28 Z1401 28) 60),Z2371,Z3260⟩,⟨Z546,Z1582,Z2581,Z3733⟩,⟨Z797,(R u101 Z1891 101),Z2791,Z3941⟩,⟨(R u88 Z1117 88),Z2220,(R u121 Z2980 121),Z4056⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z1500,Z2409,(R Z3315 u124 124)⟩,⟨Z632,Z1604,Z2644,Z3805⟩,⟨Z882,Z2011,Z2847,Z3963⟩,⟨(R u88 Z1217 88),(R u60 Z2237 60),(R u121 Z3040 121),Z4078⟩⟩,⟨⟨Z470,Z1517,(R Z2458 u64 64),Z3569⟩,⟨Z685,(R (R Z1735 u2 2) u33 33),(R u84 Z2677 84),Z3864⟩,⟨(R u84 Z945 84),(R u121 Z2100 121),(R u88 Z2901 88),Z4008⟩,⟨(R u121 Z1268 121),Z2267,(R u121 Z3143 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u28 Z1342 28),Z2348,Z3210⟩,⟨Z522,Z1546,(R u121 Z2516 121),Z3670⟩,⟨Z754,(R (R Z1842 u4 4) u35 35),Z2760,(R u3 Z3907 3)⟩,⟨Z1051,Z2168,(R u121 Z2937 121),Z4035⟩⟩,⟨⟨(R Z294 u69 69),(R u60 (R u28 Z1410 28) 60),Z2375,Z3292⟩,⟨Z579,Z1586,Z2590,Z3760⟩,⟨Z802,(R u37 Z1906 37),Z2797,Z3945⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2224,(R u60 (R u57 Z3000 57) 60),Z4060⟩⟩,⟨⟨(R u65 Z418 65),Z1504,Z2415,Z3335⟩,⟨(R Z646 u69 69),(R u28 Z1618 28),Z2648,Z3829⟩,⟨Z895,Z2049,(R Z2858 u103 103),Z3971⟩,⟨(R u88 Z1222 88),Z2241,(R u57 Z3106 57),Z4108⟩⟩,⟨⟨Z477,Z1527,Z2465,Z3578⟩,⟨Z699,Z1752,Z2685,Z3875⟩,⟨(R u84 Z952 84),(R Z2112 u97 97),(R u57 Z2921 57),Z4012⟩,⟨(R u121 Z1276 121),Z2299,Z3158,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1389 u92 92),Z2359,(R Z3233 u64 64)⟩,⟨Z529,Z1551,(R u121 Z2529 121),Z3710⟩,⟨(R (R Z779 u8 8) u15 15),Z1852,Z2768,(R u3 Z3923 3)⟩,⟨(R Z1072 u69 69),(R Z2193 u11 11),(R u121 Z2941 121),Z4043⟩⟩,⟨⟨(R u71 Z321 71),Z1471,Z2379,Z3299⟩,⟨(R Z596 u92 92),Z1591,Z2594,Z3776⟩,⟨Z808,(R u101 Z1933 101),Z2807,Z3953⟩,⟨(R u71 Z1172 71),Z2228,(R u57 Z3010 57),Z4067⟩⟩,⟨⟨Z440,Z1509,Z2424,Z3420⟩,⟨Z652,Z1642,Z2653,Z3835⟩,⟨(R u84 Z903 84),Z2057,Z2871,Z3976⟩,⟨(R u88 (R u84 Z1227 84) 88),Z2251,(R u57 Z3118 57),Z4113⟩⟩,⟨⟨Z481,Z1532,Z2476,Z3618⟩,⟨Z703,Z1756,Z2722,Z3879⟩,⟨(R Z969 u67 67),(R Z2138 u58 58),(R u57 Z2925 57),Z4017⟩,⟨Z1288,(R u101 Z2311 101),(R Z3183 u58 58),Z4149⟩⟩⟩,⟨⟨⟨Z182,(R u28 Z1395 28),Z2367,Z3246⟩,⟨(R Z540 u67 67),Z1560,(R Z2562 u58 58),Z3718⟩,⟨Z791,Z1868,Z2781,(R u3 Z3931 3)⟩,⟨(R Z1102 u24 24),Z2205,(R u121 Z2945 121),Z4048⟩⟩,⟨⟨(R u71 Z362 71),Z1496,Z2385,Z3306⟩,⟨Z609,Z1597,(R (R Z2619 u19 19) u35 35),Z3786⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2837,Z3958⟩,⟨(R u88 Z1210 88),(R u60 Z2233 60),(R u121 Z3036 121),Z4073⟩⟩,⟨⟨Z459,Z1513,(R Z2434 u103 103),Z3563⟩,⟨Z668,Z1712,(R u60 Z2661 60),Z3860⟩,⟨Z907,(R u57 Z2067 57),(R (R Z2884 u24 24) u64 64),Z4000⟩,⟨(R u57 Z1239 57),Z2258,(R u121 Z3136 121),Z4135⟩⟩,⟨⟨Z485,Z1537,Z2483,Z3633⟩,⟨(R u71 Z739 71),(R Z1761 u97 97),(R u101 Z2736 101),Z3883⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z2143 u58 58),(R (R u57 Z2929 57) u58 58),Z4025⟩,⟨Z1331,(R u101 Z2322 101),Z3199,Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483662 ok2483662)
