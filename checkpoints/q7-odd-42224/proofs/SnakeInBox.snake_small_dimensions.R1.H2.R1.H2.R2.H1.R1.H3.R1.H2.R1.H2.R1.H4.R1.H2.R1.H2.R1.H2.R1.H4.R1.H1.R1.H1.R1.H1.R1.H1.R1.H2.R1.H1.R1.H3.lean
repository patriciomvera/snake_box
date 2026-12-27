import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2459455 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 1405158271937314840) (lf 139103322218701) (lf 3211543)) (node (lf 1237015) (lf 35738356244511) (lf 130307497435301) (lf 3244399)) (node (lf 87046200935750735069642768) (lf 126458200178887) (lf 9298226494919463764140) (lf 116558702215196)) (node (lf 8707709976289488486564) (lf 14698602707) (lf 17114833147) (lf 17046683715))) (node (node (lf 95118293082253) (lf 1126004372998013082) (lf 123710025195679) (lf 3211569)) (node (lf 119859250970779) (lf 17114325179) (lf 1108013067185963206) (lf 3391869)) (node (lf 55528894341157) (lf 745551) (lf 17248936173) (lf 123156845821996)) (node (lf 16040468655) (lf 1108003719927611542) (lf 1711436585126035516) (lf 16912449615))) (node (node (lf 3288473613) (lf 68723839311917) (lf 123710025113761) (lf 3440961)) (node (lf 8117414157133615939732) (lf 141300197744829) (lf 1908937) (lf 13422362631)) (node (lf 15637880969) (lf 15906513101) (lf 679987) (lf 138550545711156)) (node (lf 11879686289) (lf 6241869851) (lf 9445881521099733975230) (lf 126458870415456))) (node (node (lf 1220629) (lf 106115557138605) (lf 1892579) (lf 3244381)) (node (lf 14966579355) (lf 55530236715013) (lf 68726792233005) (lf 1695768)) (node (lf 1053944579064430763) (lf 1958095) (lf 16443547861) (lf 12885549120)) (node (lf 846777897163456660) (lf 53332555702301) (lf 3227907) (lf 846777897163456660)))) (node (node (node (lf 4630814725) (lf 12953526453) (lf 121510330736797) (lf 3195163)) (node (lf 2214797333) (lf 69823216705583) (lf 9003056068993060733092) (lf 3424627)) (node (lf 106113677893777) (lf 99135754491495030974873608) (lf 13503584176538449985582) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 17114816747) (lf 123158724870216))) (node (node (lf 112161730035853) (lf 35738222026781) (lf 140202699612375) (lf 3375413)) (node (lf 85837127663781805736280076) (lf 17114325151) (lf 57731273498697) (lf 3506557)) (node (lf 1417381) (lf 1695949) (lf 17248936113) (lf 139649520484396)) (node (lf 1450033) (lf 712777) (lf 9445872513899808129212) (lf 117661971955796))) (node (node (lf 10805715085) (lf 68723570810909) (lf 1153045214564942032) (lf 3227973)) (node (lf 2214846491) (lf 9445602264933595545776) (lf 7449960491) (lf 15301640199)) (node (lf 127555698196616) (lf 13758931085) (lf 2007267) (lf 109963645616186)) (node (lf 12953460881) (lf 14832853203) (lf 141304359002337) (lf 138553766936676))) (node (node (lf 29139004497941) (lf 139101174472877) (lf 57731139264549) (lf 3318163)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 15906726061) (lf 15301640216)) (node (lf 33538393350181) (lf 123709085556937) (lf 17114783959) (lf 123158187999296)) (node (lf 1098981675319459988) (lf 68725718491165) (lf 3350935) (lf 1098981675319459988)))) (node (node (node (lf 319495) (lf 94905178124558541550600218) (lf 9298154428528259072156) (lf 3178785)) (node (lf 50031738724379) (lf 140200686117051) (lf 13208364209916567371846) (lf 3424633)) (node (lf 864779649745649808) (lf 128107132035269) (lf 17114718439) (lf 102266124582956)) (node (lf 4228259887) (lf 1098999269653364884) (lf 16846119099) (lf 139651399532616))) (node (node (lf 647215) (lf 68723570860085) (lf 9371950412022486253726) (lf 3522869)) (node (lf 121506572230797) (lf 35738356162593) (lf 128108608659657) (lf 3408255)) (node (lf 15369347237) (lf 1925339) (lf 1153052362330144944) (lf 109963242962996)) (node (lf 11879702701) (lf 696345) (lf 69826438225983) (lf 138552693194836))) (node (node (lf 14026940553) (lf 106115557187741) (lf 1153045214564843680) (lf 3195211)) (node (lf 6375596059) (lf 9445602263833815416992) (lf 16040943787) (lf 10469212184)) (node (lf 1342130966160048171) (lf 8707854109071898083468) (lf 2023635) (lf 117660227125306)) (node (lf 1482805) (lf 16846151899) (lf 141304358772929) (lf 139654889193596))) (node (node (lf 29139004465157) (lf 139100905971869) (lf 59930430971941) (lf 3424613)) (node (lf 53330676293663) (lf 125358554316997) (lf 16980484325) (lf 94568469331996)) (node (lf 90673421238059478307602444) (lf 15101206729) (lf 2023639) (lf 139650862661696)) (node (lf 16510288022) (lf 139103322218715) (lf 3547567) (lf 16510288022)))) (node (node (node (lf 9740205138888510980100) (lf 855787295844155546) (lf 69825364451415) (lf 3227943)) (node (lf 102815008792731) (lf 140200686117039) (lf 135805726941383) (lf 3539321)) (node (lf 1859755) (lf 1044949476249731208) (lf 140203773485231) (lf 11543371820)) (node (lf 7449468967) (lf 1761367) (lf 68726792364093) (lf 14362992726))) (node (node (lf 1433759) (lf 35738221977645) (lf 123710025212113) (lf 3522875)) (node (lf 121508719730837) (lf 11806208975238779502624) (lf 15638257865) (lf 10469212167)) (node (lf 15369412773) (lf 7315497029) (lf 1153051262549885104) (lf 117659824472116)) (node (lf 12953460909) (lf 1794139) (lf 141304358985919) (lf 126458199326806))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 15504023779) (lf 3244369)) (node (lf 12819112095) (lf 811075) (lf 68726792478821) (lf 12885426200)) (node (lf 12550774955) (lf 909391) (lf 1126035163149254866) (lf 138550948364346)) (node (lf 11363446580124630417428) (lf 68725987057755) (lf 17248821441) (lf 11363446580124630417428))) (node (node (lf 117110136348821) (lf 9298010295745849426076) (lf 13134568226422340206628) (lf 3424615)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 16980484269) (lf 10469531676)) (node (lf 130303739125901) (lf 8265082710607389065360) (lf 8389615723) (lf 15033172035)) (node (lf 35737953542169) (lf 139103053766813) (lf 3244303) (lf 35737953542169))))) (node (node (node (node (lf 2483101701) (lf 12953526453) (lf 123709890863261) (lf 3424537)) (node (lf 10256777031044682629126) (lf 69823350956091) (lf 9003074085041039229124) (lf 3482023)) (node (lf 106113677910173) (lf 1646665) (lf 1957999) (lf 117658213859356)) (node (lf 8707655931444491223180) (lf 1744981) (lf 16980599019) (lf 13422420040))) (node (node (lf 112711552868493) (lf 1548349) (lf 140202833862871) (lf 3244337)) (node (lf 1286173) (lf 140200551866543) (lf 1108016365787996358) (lf 3416479)) (node (lf 55528357404677) (lf 876623) (lf 16040960209) (lf 125355869110316)) (node (lf 12819226795) (lf 1108007568553853078) (lf 9445872513900345131228) (lf 16913129596))) (node (node (lf 3288473609) (lf 68723839311901) (lf 141302345474257) (lf 3522881)) (node (lf 8117414157133615939724) (lf 141300197744801) (lf 1925227) (lf 14227767303)) (node (lf 101166882259080) (lf 14027432077) (lf 1666398938913718322) (lf 139650057355316)) (node (lf 12953460881) (lf 6376087635) (lf 9445881521099197104318) (lf 138553498501216))) (node (node (lf 29138736029715) (lf 106115557138589) (lf 1925347) (lf 3277149)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 14227767320)) (node (lf 1417261) (lf 1712209) (lf 16443547829) (lf 13893107776)) (node (lf 1098981675520925860) (lf 68725987057693) (lf 3252619) (lf 1098981675520925860)))) (node (node (node (lf 78582687194285503361908741) (lf 1531963) (lf 139103053717661) (lf 3244315)) (node (lf 84626873552489231146975240) (lf 12953575611) (lf 9003074083391570215076) (lf 3252619)) (node (lf 123705863938193) (lf 114912455614661) (lf 16040943847) (lf 138548935098396)) (node (lf 1433647) (lf 134705007206549) (lf 17114816731) (lf 125357748158536))) (node (node (lf 253969) (lf 68723839311931) (lf 140202699579551) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 9371810785588751483038) (lf 7047274569) (lf 3539325)) (node (lf 1482917) (lf 1794253) (lf 17248919785) (lf 102266661453876)) (node (lf 35737416622125) (lf 712729) (lf 9335178535360133824700) (lf 123159530176596))) (node (node (lf 14026940557) (lf 68723570745373) (lf 1013431976714698912) (lf 3211591)) (node (lf 4228128799) (lf 9445602264933595545760) (lf 16040960235) (lf 15435874311)) (node (lf 127555698294920) (lf 15906611405) (lf 2007251) (lf 12482895930)) (node (lf 3959857203) (lf 16846135515) (lf 141304359002305) (lf 139653278580836))) (node (node (lf 46731190542357) (lf 139101174472861) (lf 59930162520133) (lf 3342687)) (node (lf 1318945) (lf 125908377247941) (lf 139104127639781) (lf 15435874328)) (node (lf 26941055082509) (lf 14027432137) (lf 2089207) (lf 125357211287616)) (node (lf 12752191638) (lf 105180088500219139439820828) (lf 3449251) (lf 12752191638)))) (node (node (node (lf 581639) (lf 94905178115550791936065562) (lf 9298167940976408625308) (lf 3178789)) (node (lf 50031738707987) (lf 12953575599) (lf 13208364209916567371814) (lf 3449251)) (node (lf 1008894837821505680) (lf 114912455598217) (lf 16040911023) (lf 105564659515436)) (node (lf 7449485359) (lf 1098995421161226388) (lf 9372081034554964132026) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 33539064438813) (lf 1843297) (lf 3178809)) (node (lf 121508719730843) (lf 35738221944865) (lf 15638257893) (lf 3441023)) (node (lf 15369412773) (lf 128657491869900) (lf 1071986469257216176) (lf 12080242740)) (node (lf 106114751783085) (lf 794697) (lf 1720444884832075870) (lf 139652204838996))) (node (node (lf 11879587985) (lf 139101174472891) (lf 1153045214430625952) (lf 3244363)) (node (lf 4228112407) (lf 565315) (lf 16846250155) (lf 11543085080)) (node (lf 11745468587) (lf 663631) (lf 2056419) (lf 123157785346106)) (node (lf 29140480991253) (lf 14967070875) (lf 17249050849) (lf 29140480991253))) (node (node (lf 46732801187861) (lf 139100905906333) (lf 57731139018789) (lf 3457381)) (node (lf 35736342732825) (lf 1630279) (lf 15906676941) (lf 98966515908636)) (node (lf 103915728511147) (lf 123709085524113) (lf 25233784888) (lf 13422362691)) (node (lf 135252682408086) (lf 123709890977949) (lf 3211529) (lf 135252682408086)))) (node (node (node (lf 13490069641) (lf 1126004373065261226) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 120409073885339) (lf 140200686117023) (lf 9076870068535266394310) (lf 3187075)) (node (lf 15167996068) (lf 647245) (lf 140203773452463) (lf 13892943916)) (node (lf 7449600047) (lf 1108007568553951430) (lf 1711436586065690716) (lf 15033172047))) (node (node (lf 113261375897744) (lf 35738221977629) (lf 141302345490653) (lf 3350935)) (node (lf 121508719730829) (lf 11806208974138999439392) (lf 15638241481) (lf 11543085063)) (node (lf 125906229502117) (lf 7315628109) (lf 1007715) (lf 123157382692916)) (node (lf 1450157) (lf 6376104027) (lf 140203773386943) (lf 138552827412566))) (node (node (lf 1812111379) (lf 103916399599773) (lf 15772459235) (lf 3342675)) (node (lf 14966595743) (lf 1613893) (lf 68726792478765) (lf 548888)) (node (lf 129205167038635) (lf 1712335) (lf 16980549861) (lf 139650460008506)) (node (lf 11363464596172608667668) (lf 68725718605909) (lf 1157564759124213952) (lf 11363464596172608667668))) (node (node (lf 12080873621) (lf 9298023808193998979228) (lf 13134550210374361710628) (lf 3178861)) (node (lf 35736342700049) (lf 127008023060679) (lf 15906480301) (lf 109961632350236)) (node (lf 103915460010125) (lf 102157552558725185994768402) (lf 8389615707) (lf 15301640259)) (node (lf 4362543157) (lf 123709890928845) (lf 3293455) (lf 4362543157))))) (node (node (node (node (lf 2483200005) (lf 1515701) (lf 139103322218653) (lf 3522841)) (node (lf 14429708439) (lf 69823350956079) (lf 9003074085041039229092) (lf 3359091)) (node (lf 123705863954589) (lf 4899528773) (lf 69826438291503) (lf 123155772080156)) (node (lf 8707709976289488486540) (lf 6241820693) (lf 16980599003) (lf 116561655005256))) (node (node (lf 112711552966797) (lf 35738222026805) (lf 123710025162911) (lf 3309873)) (node (lf 18143888236565) (lf 140200551866527) (lf 1908841) (lf 3441021)) (node (lf 55528894275589) (lf 876635) (lf 16040960177) (lf 126455380754476)) (node (lf 16040452267) (lf 712789) (lf 9445872513900345131196) (lf 17046683727))) (node (node (lf 3288604689) (lf 33538661785629) (lf 123709890896033) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 7449976939) (lf 14362001415)) (node (lf 127555698294948) (lf 14832738501) (lf 2023669) (lf 105565599039546)) (node (lf 1581233) (lf 6376087579) (lf 9445881518900173848766) (lf 139653010145376))) (node (node (lf 29139004465171) (lf 139101174472885) (lf 1876069) (lf 3211615)) (node (lf 14966579351) (lf 117111747322053) (lf 15906726117) (lf 14362001432)) (node (lf 59926672416811) (lf 12396644407632502292552) (lf 16443416757) (lf 116561118134336)) (node (lf 1098981675520925844) (lf 68725718556749) (lf 3285391) (lf 1098981675520925844)))) (node (node (node (lf 73735) (lf 94905178124558541550665770) (lf 139103053652125) (lf 3326235)) (node (lf 1269787) (lf 106115691405487) (lf 9003074085041038983332) (lf 3375481)) (node (lf 123708011454621) (lf 110514274869385) (lf 17114718443) (lf 139648446742556)) (node (lf 3288719403) (lf 1098999269653364932) (lf 17114816699) (lf 126457259802696))) (node (node (lf 647185) (lf 33539064504365) (lf 8265145767599913156766) (lf 3424565)) (node (lf 103914654638235) (lf 1581121) (lf 7047258185) (lf 3359103)) (node (lf 1876133) (lf 1925325) (lf 15906709713) (lf 105565196386356)) (node (lf 35737416605713) (lf 794709) (lf 9445872510601273245884) (lf 125358553464916))) (node (node (lf 10805715081) (lf 106115557187765) (lf 1153045214564941984) (lf 3490121)) (node (lf 6375612447) (lf 9445602264933595480224) (lf 15906726115) (lf 16912449543)) (node (lf 1044936280432214152) (lf 14832738445) (lf 2056439) (lf 13893058618)) (node (lf 3557187603) (lf 14832853147) (lf 17249067233) (lf 138553901154406))) (node (node (lf 29138736029701) (lf 103915996946589) (lf 59930162520101) (lf 3514795)) (node (lf 35736342749213) (lf 116561924391109) (lf 130307900350637) (lf 16912449560)) (node (lf 59926672416805) (lf 15101206733) (lf 16577781975) (lf 126456722931776)) (node (lf 16510337208) (lf 105181121517887267174711324) (lf 3482023) (lf 16510337208)))) (node (node (node (lf 1122313) (lf 105016045559979) (lf 1826911) (lf 3162407)) (node (lf 10404368998033204142098) (lf 12953575583) (lf 13208337187768711561254) (lf 3473785)) (node (lf 1400997) (lf 1044949476249747652) (lf 17114718383) (lf 11543273516)) (node (lf 7449468971) (lf 9003002017000365523092) (lf 2072701) (lf 14228774996))) (node (node (lf 1302673) (lf 68723570860077) (lf 6510338141) (lf 3359035)) (node (lf 88521223348365) (lf 11806208975238779568176) (lf 15638257865) (lf 3539327)) (node (lf 12148121765) (lf 1679437) (lf 1153052362329948336) (lf 13893009460)) (node (lf 12953460911) (lf 794649) (lf 1720444884832075838) (lf 123159664394326))) (node (node (lf 14027071633) (lf 103916399665325) (lf 1859683) (lf 3260747)) (node (lf 10805829787) (lf 581699) (lf 9224444023324234498218) (lf 12080021528)) (node (lf 102816082665643) (lf 647239) (lf 2056403) (lf 125356808634426)) (node (lf 11363464596172608782372) (lf 9224371956933029675162) (lf 17249050817) (lf 11363464596172608782372))) (node (node (lf 46732801122309) (lf 7084401006900703232156) (lf 59930162274341) (lf 3539301)) (node (lf 53328528777241) (lf 56630687899719) (lf 15906676909) (lf 102265050841116)) (node (lf 95119232770189) (lf 14027399313) (lf 2056315) (lf 14227767363)) (node (lf 16510337174) (lf 139103053766869) (lf 3162383) (lf 16510337174)))) (node (node (node (lf 13422952585) (lf 1126004373065261210) (lf 123710025195735) (lf 3326251)) (node (lf 102265185861787) (lf 12819325103) (lf 1108016365787996386) (lf 3219847)) (node (lf 1351717) (lf 745549) (lf 9372022478413690945710) (lf 116559775957036)) (node (lf 11879702699) (lf 999917328870719638) (lf 1711436586065690684) (lf 15301640271))) (node (node (lf 1187857) (lf 68723839311925) (lf 123710025212065) (lf 3375425)) (node (lf 6936696433977169445004) (lf 106115691421873) (lf 1908965) (lf 12482723847)) (node (lf 161631296610310) (lf 14027432133) (lf 1007667) (lf 125356405981236)) (node (lf 106114751766673) (lf 6241869907) (lf 9445881521099734106334) (lf 139652339056726))) (node (node (lf 3422724115) (lf 139100906021037) (lf 1876195) (lf 3424597)) (node (lf 10671579287) (lf 55530505183301) (lf 68726792429645) (lf 13422362648)) (node (lf 129205167055019) (lf 1695943) (lf 16980549845) (lf 12885450816)) (node (lf 103916265447573) (lf 68725718605853) (lf 3162371) (lf 103916265447573))) (node (node (lf 14228357269) (lf 1564735) (lf 13134568224772871192612) (lf 3342701)) (node (lf 53330676293657) (lf 117661570236615) (lf 139104127590573) (lf 10469629980)) (node (lf 130304812884133) (lf 14430150867) (lf 8389615675) (lf 15435874371)) (node (lf 3825639449) (lf 139103322218709) (lf 3326223) (lf 3825639449))))) (node (node (node (node (lf 4630683653) (lf 1581241) (lf 139103053717709) (lf 3162395)) (node (lf 14362591383) (lf 69823350956063) (lf 8707908163813707907236) (lf 3391859)) (node (lf 123708011454623) (lf 5436416069) (lf 13503516619794991923246) (lf 125354795368476)) (node (lf 8707709974640019669132) (lf 5704818709) (lf 16980598971) (lf 117661166649416))) (node (node (lf 112160656195725) (lf 35738222026797) (lf 140202833862815) (lf 3326257)) (node (lf 85835946946058649289785356) (lf 17114325167) (lf 7047274597) (lf 3473789)) (node (lf 1315106069726666756) (lf 12175328519692063703106) (lf 16040927409) (lf 138550008840236)) (node (lf 16040583343) (lf 794711) (lf 9445872513900345000124) (lf 17047347326))) (node (node (lf 9731940489) (lf 68723570810925) (lf 141302345474209) (lf 3178821)) (node (lf 1302559) (lf 7121298999747529801888) (lf 7315742763) (lf 15033171975)) (node (lf 127555161325704) (lf 15906480325) (lf 2056437) (lf 12482797626)) (node (lf 1450129) (lf 14967087323) (lf 17249067261) (lf 126459138850916))) (node (node (lf 46732801122323) (lf 106115557073053) (lf 59930430972003) (lf 3244383)) (node (lf 14966841503) (lf 125907840344261) (lf 16980484331) (lf 15033171992)) (node (lf 59926403964965) (lf 12396644407632502259728) (lf 17114783975) (lf 117660629778496)) (node (lf 1098979476296204436) (lf 68725718556701) (lf 3326211) (lf 1098979476296204436)))) (node (node (node (lf 188423) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 3522845)) (node (lf 32437673631771) (lf 106115691405471) (lf 1892455) (lf 3408249)) (node (lf 123708011454609) (lf 128106595147913) (lf 16040943791) (lf 98967589650476)) (node (lf 3288719399) (lf 990909030104334484) (lf 16846250171) (lf 138551887888456))) (node (node (lf 647199) (lf 33539064504349) (lf 9371954918371161129118) (lf 3473717)) (node (lf 121506572230805) (lf 35738356260913) (lf 15638257893) (lf 3383707)) (node (lf 12148121765) (lf 1794255) (lf 1153052362330144976) (lf 12080144436)) (node (lf 1369121227842879504) (lf 696393) (lf 2089087) (lf 126458065109076))) (node (node (lf 11879456905) (lf 106115557187757) (lf 9445746397716005126304) (lf 3162443)) (node (lf 4228112411) (lf 9445602264933327044768) (lf 16846266603) (lf 17046683655)) (node (lf 1400875) (lf 15906480269) (lf 2023651) (lf 116560715481146)) (node (lf 3959840787) (lf 14967070931) (lf 17249067201) (lf 139653412798566))) (node (node (lf 46732801155093) (lf 139100905971885) (lf 55531981545509) (lf 3391845)) (node (lf 35736342749209) (lf 125358017413317) (lf 139104127639725) (lf 17046683672)) (node (lf 59927477755949) (lf 14027432081) (lf 2023655) (lf 138551351017536)) (node (lf 135252682408086) (lf 123709890978005) (lf 3490053) (lf 135252682408086)))) (node (node (node (lf 9739988966106397196292) (lf 138001528627387) (lf 69825498701911) (lf 3211559)) (node (lf 10404369013426501148690) (lf 17114341567) (lf 131407143526599) (lf 3506553)) (node (lf 1859749) (lf 1044949476249747592) (lf 140203773485287) (lf 109962706092076)) (node (lf 4228243495) (lf 1098999269653250196) (lf 68727732019293) (lf 14362001487))) (node (node (lf 1433745) (lf 68723570860061) (lf 6510321697) (lf 3440955)) (node (lf 103914654638229) (lf 11806208975238779568160) (lf 1908967) (lf 196615)) (node (lf 15369347237) (lf 6241755205) (lf 1153052362061512880) (lf 116560312827956)) (node (lf 1450159) (lf 598041) (lf 1720444884831944766) (lf 125358687682646))) (node (node (lf 14027202705) (lf 103916399665309) (lf 6913040483) (lf 3342667)) (node (lf 10805829783) (lf 680003) (lf 1941613) (lf 12482723864)) (node (lf 129204361732267) (lf 778319) (lf 1859795) (lf 126456320278586)) (node (lf 11363464596172608782356) (lf 1810525) (lf 141304224555201) (lf 11363464596172608782356))) (node (node (lf 83418980732527781374738436) (lf 9298023808194401632412) (lf 13134568226422340206660) (lf 3359079)) (node (lf 35736342732817) (lf 98530627489893313900199942) (lf 16980484301) (lf 105563585773596)) (node (lf 103915460059277) (lf 15101206673) (lf 8523849851) (lf 14362001475)) (node (lf 1515577) (lf 121510733455517) (lf 3211535) (lf 1515577)))) (node (node (node (lf 1155085) (lf 1126003273486385306) (lf 140202833862875) (lf 3522861)) (node (lf 119857371906203) (lf 12819325087) (lf 1071984270166999238) (lf 3375485)) (node (lf 29140078338053) (lf 876621) (lf 16040960233) (lf 117659287601196)) (node (lf 12819243183) (lf 1108007568553951382) (lf 1711436586065559612) (lf 15435874383))) (node (node (lf 2214731789) (lf 35738221912093) (lf 141302345490641) (lf 3408193)) (node (lf 8117288054694580748428) (lf 106115691421857) (lf 15638241481) (lf 12885426183)) (node (lf 15637880997) (lf 14832771277) (lf 811059) (lf 126455917625396)) (node (lf 12953460909) (lf 8255152219) (lf 9445881521099734106302) (lf 125359358771296))) (node (node (lf 5570207763) (lf 139100906021021) (lf 15772475619) (lf 3178845)) (node (lf 12819095707) (lf 55531042054213) (lf 68726792429613) (lf 647192)) (node (lf 15772115115) (lf 1827023) (lf 16980549813) (lf 109964048269376)) (node (lf 103915996881045) (lf 68725987057741) (lf 3195139) (lf 103915996881045))) (node (node (lf 14228553877) (lf 35738356244527) (lf 13134568226422339960868) (lf 3211631)) (node (lf 53330676293649) (lf 126457663258823) (lf 139104127393965) (lf 13892812828)) (node (lf 6936768500368374268044) (lf 14698586323) (lf 8523833403) (lf 16912449603)) (node (lf 4362543129) (lf 123709890928797) (lf 3178773) (lf 4362543129))))))
set_option maxRecDepth 524288 in
private def p2459455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16044c087c50f4e160c45e87b30fee22fc2c385550aa6151c27b836d0b5a0994138826f0722226c0ef803702c3058408d45f18be218124c1c63f056d17de2fb8032930316044bfc3b50ddd25f622b849092f715542a3839092f309f4167497784e201e40f249758b021e9c2c188bd0f661fdc2aa8547071925ce2aa854708a60cf41c6497181c202824b7c36b0a7125b610281ec8b5b174c2d6496b84121f4a4b4c54712cf04e44b2c20903c5258e11489608ca7194c193496181e60ada4afc20503c5257622b847692b7154c2a38959897e12124abc4b30909255617d85530a9a128245ec5810cc70ec437746558b021e9c45e45e58cc60c9c2f2865492a700940c441c98aaa151c0e447f38ab6154c22d87f30b45254609681448b5b16b42d285830fe5253e22c856d05f612c4250494d896605124a5c56f0ae21ebc1d287b8929311e429d859c91ff23fc2d28345117d24ee1fa893a928f01bc0ed4945851608724a1c24703a925061e6809e927f036c2ffc053007501de00080770bba1a6c2ff493d85d60e3249dc37f072921061328840927309942d34877896221da48cc919126f1bec1db86d0805300ec00d8028926b156c27885a292631434497492789ce142c29749198ae62464493492f89ce14ba493c705094a1bfc49389310e060bec2b68371062a24cc49783330a16117c24d492f85ca24ba499c41d07020e6a498c3ab0da1249e38284a50dfe1c24253870706e2249c3818301074a0c541748700924f1c142538707094a1bfc493892f8e0224b61d886d092571ab43578628925304b4242492786fa1584174838d10262496272892388b6120a48cc57307661bec1d683a70e021c0c48c84a512430bec2b6891f88c2128248ec2fb0945246e288849c92331c2425388730e0d245e14b85be8d2b160434a4915898214e243ac37108910726172838c80b3072443a402980520162489c3750075244627b8332921f0ddc228490d80a6068401d490b839608940ea490988ae11e2483c69d0bbd24162bb859c9207205c2ce49018d261a9247fc5a90b4e22f627384f7117923f62bf820c91f714f42db48f98ba61eaa47bc515036e14da32ec6930cb916a62d485470b5923d62e9886e91e714f42cf48d591aa00ec478c099053e0872477c3d7072923b62ec82ce9117082444548eb85d2120a474c5650fa5239e104855f10ad23960ac821a91c715c40f748418b9621020f4c12b03d123862af88df840a1f4a46ec45d0909236e328832691b30bec46bc56d094123560aa829d0435234e14f803a854b071416842a385460a9401d48d1838a0b1a467c4230ad21702466c555073d232e0ac821e9193102c2ae88c786fa0e42147c28d051d23160d8803a9187155c1c848c18aca01e440148bf8b0622f62c2833291771574205826b0b4d21ce25f8872917317b444348b78472089438848b5907a1a7a14dc299053600ea459c23d0dd922c60ac8180915f08e411e8726915b218c15d48ab8fc215ca454c4590905229e09781e889fb13f424248a58576228e43181da9143135c299489f89e2121244ec1bb09f214e244dc44908a6036c0884899868e0d142d148978b02168a34ac5110b7d17b633985730bda1a52400c801057522562bb84df0b39224e32182ba912315f42cf488f82561cf2446c54d04391a0e34186a6911706e409a814c91130ba4244488788ae129c23d4885852e15ac2df47fd8ffa11ea441c17f03020d3c013428f851e00ea440c29503d521fe0cf80d9007521f60db803a90f70a4c0f548738ac221ca43cc5410711183e2f8860e90ef1584174884e90eb06d401d466f8d4619ba439c2e908ba04b42444871836a052a437c4f90b4921b61bf839090d716942d685830fed21a612483e3015520761b885d90a71190e321881d0ae5219e17d84a08c13025c300869d0c1121960dd81c50e25218e315863e90c3129c2b9485f8aae0e3242ec7950075216e1b884528ce31a4c33848598b921da242bc2650fa521560e2853090a7157c2b287b090a3071429b484f88ba1222426c4630ab1212e070809e909300cc19385f70d3a1942423c1ed03e2038c043484587fe0e42421c40b0b4d21062c085a4907f0ff41c846798d2619e241ec6af0d591a46349869090771164259849c907319dc3464837882a16ca41ac37d073d20ce20585aa906313d40e08189009614e2417c40307e60cca3c3c3ab0f0d20b62f8863090570df41cd482987ce167a342c6850a85209e04c821c904b01e40f445fd804206222f4c0330bd217f2411c247104304840ea481f820e043c01d481d8be21a6240dc4f50276121240cc4f50909205e2f586a4902b072c0eb4115831204540c2481387de0fec1994811856e203e31f880d8d461a82405c13903cd20261bb844e900f08241644805840a051233bc6af0ced200e09581e690031a4434986408bc7000401985df0d3a17da2f0c0010bc617823ffc4790ffb18bc3fdc6830ce51fe62f886428fef0fd420383328feb0bb424147f387e2100419947f180020c9c2f0868b0ca51fbe1fe85a28fdb0cc420845eb8bd618b23f5c57d0b391fa62b585bc8fcf16743f2c5730fc71a84351868e8fc31a3c315c6a30c551f7e09a81e28fbb042c082803a8fb712dc0a547d987f2103419947d7874e0ed437247d585d20e323e9c12b03c5) (q (ReplayFast.packedGroup 6 0x173c413463b84b62352180c35d06010bf61ae82fc85ff0d7417f42f986aa0be217bc35505ed0be616a82f885ef0b5417b40018c760002313c63b0c4d186e31d861a8c1b18ec30640338cd200ca30cc68b0c31187e34e88da8bbf1a742ef45ef8d3617ba30ac69b0c29181e34d86068bf7191430f45438d26150a2fac6a30be9002e336800a8bf319b432645438d12150a2fac6870a850dee32d837a806717ec01945ef8bea00ca2f3c5f90065002e2f7800a8003179c00046ad9366270a328c3590ca118d626089a48c3b171c498451d894e2422284c1fb1215141e1038870827b004409e437b85ae0dea20dc3590a110d961ac850685c70d5c20d401985a60b8a006c00d0031005e006801685f3004c17c42f780260bda1a9c35306c90d9e1a983668107003c04144c98ac6206a218c4b7134d0d861b089ac885f0d84486442d86be24fa1bcc55d12750d6e1ad8378859b0d7c217415186be10c2050c35f0859023e1b0851c80ff279c0b180b100fe02844f082cd03ee07f41d683a50da2123436b83e70746072c4c389eb0d3e1abc31a86ad011e09f4476409186e600ea047c57d041a083c4cf85b509920654047809106ae054420d89dd0c3918c614b85cf059d0e8e14b85d1059d0b361d783ad0c620f9c1d18749059a1d4a318c9190dea1a641d18645070a18c440a40a193ce093c05049f38ada0bec24d49078002241c30049af87ce26ba166c5d910b501fe03f83b10dc1028614589e480ff279c058807f091a099c2ec82cd052a26f4010880901860f4c050407f93ce02c41c181d1051601fa4f6c30d0941177e2ef8000938f1aac10786398c8a18e243fc6af0c69193e029887e82f3154c24e41758a7e11e203fc25b0c5a05e403f802502ea0ccc04d821882f327b40bc89c68bbb000409385dd0d36184a193c3270c9e1a6c33d84e293e30a740f649ef884621d20bcc25b004a05e24e3c25b00ff01fc06246858d5e1a12462c1c1118905e60bc82190436026c4e349ed84b622c2328c3270a0e194434e867e937720f434640b1937602c416349d3838626f2487c1c3036a0b2c3f6c10300750b1e1d886d2816302c44f381bf058d103e1d283b10dc90f362b8808503dd0b1e3f683d7058e243c0fb81fd074a1b94194c57103d90b1e19485770fda16541c1840f07ae093c16383cd03ee10441a5834d031204741d886d1049201cc4e6c59f102e076a487c3a3088f0ec436b4329840e0ca2163c2c7088e0b22194c7ed0b2a0e0c194840f07ae176416482cf049e27344f547ed85160a5c13e859507060ca43f6840f07ae274c34f86af0d5a27ac4cf8415137a043c2ec890e93d71bbc3ad81fd0745279e1d886d892030e943b340b1891a02c40df810d04ce081c2ec82d0816302c44dd8864816302c4417c1fd0db11a861d7875e888714c422185328c5b096c05dc58f02b6086a058c48d0ec620bc1eb84e90162088c12d80bb0e8a072c4c386a10d561a8c322868f0c62075408e818309a215cc1d784a50ebe0dc429940b18ec620bc27483d70162279c3a289010c5927a628685be93cf1d8c41784e901621d1440a806f0db1279610382c693c715bc0f648d383da0a7446949d589ea121a472c58d05422392413c251104e27524f0c24904621bd2058c82f02b6163c058818493bf135c29a40b184b602c2413c58d0522094441380588c23184401949dd8c7619aa308c5f50d3618424edc4f5026e121a4d7c24900e626ba4ecc35f06b611421d1c9870d421aac35186450d1e18c448c807310290e761ce85510745274e1eb898713a61d6c124832f8aee167a194c329065e1042480c901130d0f361e583cd0439275e27d853493ab0a4416649d3905e1bd24e8c4b50a2214da4e7c50d09d214d24e6c43d021e207c14d85150b85271e2c78332816302c410f49bb876226ec36c89c713970ebc36e49c9897a121a4e3c24702c61bbc4e383710bb20f5c2bb859f0d3e1abc35686e10b2a074426081c50a6e270c28183f307960f342da827d040e0b3c164881f04f2069411049c7875a1b9a4e2c29303d9270e29b85390696132c19949c184fa140c2da49bf868a0cfc18a48378a0620da4dec295052600ea4ddc3b10ad626e636c8297136f081c0f649b5854e0aa401d45c582421ba22e1c5c50a9a170a3f6c32d0fd926ce1b0835b0a6d12361d689b2890f12342a4848693670ec437344138976120a207c4130656103a4d7c9af03ad0206040839e933311644cc49b1838a0b3a4d7c62d1202167a4d6c45908b614724d5c5710ab105fe094815902fd26a609481590235269e2a285490a2612724d2c1c71347006c0a549a18a8a1524250499f8aee16da4cec69b0bba0002324c68b0c91266e15485be9333159c288849a932f15342a284f70b4521ee103887a932b013400e49938afa26461f1859e931f08240f046578cae0c9a4c6c3ab0f79262e26585369313072c11281d6930f08c4448439784561faa1c7c38f0a960e5a4c2c67308f1260612b81e292eb158c4b34815846220524b9c1f903b5257616f895c8d0706f40d9803a8ce71a0c33946038d26180a45ec581117a1ecc3d388bf12ea0b94435c791076e1bba32ac8ab03ad16b62c087a70b0622f43d987f70aaa151c1c885810f4e22f43d985470caa21ac2d689810f8a160c3fb88bf12e6181605b807a8b5b) (ReplayFast.packedGroup 6 0x24cc5404307847607ec18381da88df15741fe846b87220e3403082db0ffa076a233c0650bc1025e01580f70082029c05583c1012d0d9e2ae87ee86a715a41cd4309847607ec2b9868d0d3219dc3fc882d056e03b407b818f0bce178414f8aac831f064c0c7849285f30be43a4430780d21b5a17cc3b70dad005e11d81fb0d7a1d1c29f8457060e0d4c3a484ad0ae61a6434b87f9105a17e40eb81d500ca01a4038846f0bbe192c2f982f9002e03dc02182ba85f30c241d482f886a7115c3ab84b908ae1d5c22a83530ea60e9c54d43638b8e159c34a435386e20d4c3ac84570eae1d342e9836306ce249c199436786a61d642e982ad0146074427b84010b522ac413a436388ae1d5c1a98759055a028c55883f10b0a174c0e882750b4e15743a783a506ce1d42183c36306a61d6422b8757055a028c0e88307094a12b43a48a3d0ea6174c558827506ce1d441d28a9886cf1d342b682fb15460c5449983170666006c1a2889a860f0d4c3ac823b03f61af43a385730d3220b45558659060d0d4e29d823b03f60d4c2ce846708d62aca1a9c53f0d561a94416869103aa11a42b9430788ae1d5c18382ad01461d2425a874d06ce1d3c1d283ad0ea21d4c1a9856d05f62a8c19a893306650d9e1b38a3d876a1b5a1b3c3630ea60d9c2e983fd007a226a183c53f047607ec25683a9075e0ecc18387510e9e1d4c1be8ab30eb215741fe839100c228f2559c53f0ae61a64347882d0cde20340ea846d14e92ac62e9889c955f049414f85df155b01940eb4aab8a7e075c03280710bc12aa60ea853f08f52a9e09081ae945312bc5144aa5881a13dc2d547ed82121fb2551c50b08be27ca550c1c50412051254fc50b08be12723ecc74d0fb12a760dd895292bf04d44af4a9b91b21d4254cc74f0fef15743fb4a97840e051254ac5d915270dc429b48ff8ab623fa489c9d11336244a461c55d118510be14b856b05960b24536842e933312bc4cc4a7594ea1672548c4230b9a16f2475c56111d5266e288856713352a3e3a68812951b177c30b813c9517130429b4a89837614c2543c57909b61672542c33d05d92a0e16d838c95030b94199484580f2211253fc66f08ed29f6090871094f70f6453cc57b0b3d29de2cf859d06760f643294a758a7611da539c3d7072129c64b981d500da0a7a537c5f70bce177c14f806303ad05d60ba81d494db035c0f746838212040c4de868294d713643294a6985d221dc1c7811d00c2076a533c285050e2122532c37d0cd1298e20a882a94c309844b24a5f84820ad2341c683059129761eb8a5586fa0e32529c3f50721068629c852f0342023a3fbc74d14a6139c27b87f714aa0cca52dc10903860b4252cc4f70b51295e06d81509187294c46184ef0fed29562c285a694a716942d485830fed29461be8558949f081442347f78e9a1fda47fc4f10b4a23fc2a98482949b0e441a282ee949722641774a498b5a24d2523c4bd113d150e2a186a4948b03c415b4a43847a08ac395436b86d60d420ecc12503b121f60e3887c948304d412a81e2947b07ec32a4091889a114c21380908947128c1a2897a93af01a411781d686df057c08d41c183820dbc4eb44898ac20ba451e8488947f108c4154a3d8a92155c1c94a3b84c61bd228cc5190b7d1a9e3fd86a70b3928e620b85b2946f06fc13082d0946b04ec4ea460d841a083c26380950c1a195a519c6f304ce1c3a518ca0f12e928be2a58482945b0c2c2974a2b8a0616ca514c4590991289e14082b70192083a512c1930ca1288e28685890b79288635c86f91091287e0df807e943b12d450dc56f1433118424e4a1782a6060250ac22b04621cb2509c7bf0b9a1f2a508c3b70f0917962f283ea941f098c13086f08963116425884849273157c49c49d384060b444e982ca941b0a5c10182ca941703ec2f34a098ad6080c14b81ec8f471e8c1994a07882a16da502c0fd056d280e3ca8332940313dc3b149ff86e2113a4fec4f10e0d27ee14f8652917f1b8445f49f98396089410749f781f20ada4fac26504e21bda4f5c5cb0bae1f1242cc8590ee1278613782710de127760778281056d270e2e9879a936717542e38770935b19941714907920e020a065c0cb019a16da1abc35906ae16ca16bc2d705b21a12498c2251261269e14185b688270b9c20949a585ce12c4241493f8506258a49dc2710b4d24c64c48283126122b64c48225115924c643182b6859b0b341d0492b850a0a1c2f347358e6a0cca166c085059a0e6a488c26911852436134890989f216a2476c71b1221236e49585b48ec71d8c19948c38e9a230a46ac06f03ad126e17d849b0aae0e6a461c5a70b52160c2c284ff066521c643886f1044e1bd2438c229047e1c422fec25b0bf9209e2bb868d0d321a3c41e87f9101a267c15b82b50b3e03341dd82e3008a17a4335481b8a92230a3eac571013e0214070839e8f6b1bbc1da87c48f0f1f5c3da83ab0dcd1abe2c883d48d470edc3c8469d8d3a1e1c36e469d87520edc372469b8d161a4e37383b70f111a2e1da83b30db91a261ce839f0ada0bfa343c5610cdb116c2ac46698ac21f5214fc1cd0bc105060a081ec8433026414f82188cb7163410d464d8ac2122a309c5a10b3a0f741f485790ca5128e2a385550725127e24f854f0945049e4ce85e10c26194c26e81268c8b))) (q (ReplayFast.packedGroup 6 0xcca4dec35d1379193e1ae864e936b0d744da42a386ba0a8a14dc35d053519161ae8644918b0d74462405986ba01623f9c35d0fe5207e1ae881e8c770d7431d428f86ba0a3a01dc35d00751f761ae87dc8fff1ffc0ea4af58e52091c3e84af3915e1dbc12387128e9b1d34385823d0ded2bc60f9847c929b04b44a649a189720bec4d044b389662bc2568c25f15a1292e525838c95e304b40a44aef896a0dc418a4aed85f6118441582cd07a21562575c7b10e1610241fb87a295d3102c1fa84070d792b9e27c85aa95cb0a0c11282b695c709742d54ae187d21682412c1ed104a07aa561cac303b52b7e41e899e93ef153c08d48b1880a097c2d446e1847627da097c12f11610d761ae86e095bb00740a14adb85c616ca3cac56512d50d7e09a898e86bb0d741af83ab07621e523ccc23d1209119e23386528f2b1e643ca8571105529061028a4095b306b442445ed894e17b256bc1ff05692b5625e813915412b2e41685089197048425381fb0bdb17b428e480f8482297c40788948433096c0ac88cb04322b2a4a4c62f0bd61fec352894895a702c43b24ad18b0e2b3e2ae8842959b0ffc2254acb918a05fa465c8cb004a0084199858f0c7502be1c680af07252b26172840907192b1e2d2834b0b4d2b16315880d11e6075a561c071053d232e12d809b0b22232a32dc2910cb52ae62c6891c842714dc1a0853082cf072c123868d0d321a3c43f882d101a084c0ea81670b39057e0af8ab89583139c2d44abf8b9e14342e14abd8b6e066c2d949e98b1227a255dc82d10452ae62c7821e956f13942424ab58b22026c10e4ab389ce1692538c23d14e12ab626e8aab87be1682551ca7d03da046c0d182aa8c2313cc27287a28203184408049a988c226a254ec4fb09d21e8a357c09b0d5d28be2ab8a2e952316b4536c55d07ea168a444c563111127662b58a6c92bb07f44ae483f86fa20fa1b7c46306dd20de2b6883685bb0b4c16e468384ce1a0a048c9d9012106d610381b49443081c49d490f840e243a04bc2d3012d1bf637e8a20859b15c41664993846e264a444c4bf111129b61548a6c93af13ec54e495d8396275a491c561124512a6254895c907f157441f491d8b9e247251ec56b1479291e2b48a9092af11644ab4a338ab6291a4d2c4591349104e279841291db13e44764a0f896a2a8a4f5ca0f146521664f58858921b1754486471b8e360cca54dc349004d2a660d181a709a903fe15a82bb04fe03fc2f34a9582aa086a52dc2e90725267627785a48f4f1e9c199486788ae12a423c48258ae220920dac56f10ce070c0da8a9490cf12e4433854f09722672491c2e9097e248a487c90f14b626f2283c037003a141a54ac9bd079a00ea487c90f059105260278148951f04ac0a24a818376051253bc5f914ed230e46186ec85bb0b7417087f0829300740a44a7d83e2038c0f64a798dda1b5411e86d894df163415085be94d70e4c1c882db07ae11dc33985a0949b29341c94a3d854e07b24ffc557072927ce4f98741045a1c9a4f9c231046a1c3a4cec1ed0296006c4de483785f627cc41b839a8a0b0a1428285b4911304e4444489f8272227a4c8c2411129255615081ec92770a2c0f6492785160b2248ec299122f14542df49118996023a461c80d1129227600d814c8bc703fc158820d031a178a412c0dd010d207620f858b0b811ff645a899e809f051402781488fdf01cc03486e28e9b092411d876e8e8f15dc4c846ff83f20ada35ec6ff06651a5e2af893a8bff03542ff46958ada12e448e46138aca09b441245f98af213642ce446f8ace144448b44478ade07c2183c06103e70b6c1c74113838a081c2b78635137a0b3c0f980d702250036006807f947a1d4a006c00d03fa1b5a014c985112900360068745038a00343a2807f088e1d5c22b86d7001a1d1403f85d700520ec41d5874f0ea215741fe830706fa244453e846e888f175c22386d7076e0ec41d587490e9e1d4425c895506cd005e2b38016888f175c3a684b709ee139c19983f1088e207c28986d7152a0edc3a4444788a611341b8841d0e920ea43a84029801a1d1403f85d701461d3425284ad094e1d243ab8371038a207454a889d09ee139c2898333103e0fc44ff8421005101fe223800d0e8a11943a687590ae6129425684a70e921d5c1b885d9038a207454a807f0a16144c280881f0696114a03fc7450e9a129425684a70e921d5c1b885d9103a2a542748513103e01fc3a78a8f08a5111e35e87470e961a64347882d101a111c3ac82490c1604942fc81d700ca178430984dd09b2194c32cc3dd14f117e6124853d11e60a7c2fc460b8492076c0ea806500e214f447985e10bf316741ee83e914d517ce09084df128614f42ce4447801a1d142eb8699105a1b5c03483b10e9e15741fe8307122229f40ed43098a1a2212183c223048a0be64618710812f26743238018802f146c14c85be801b0034223874e801b1b5c32c800d0eae0be425c85f8801b0c1c09282f90606005c11d81fb0d7a1d1c3a584a70ae61a3434c86770ff220b42f8860f06121b5c03480f303ae0aec0e6829f031e177c30585f3012e003453780d301150c260fd85730d321fe411d830905690c1e0fd830711560be425284a70eae1b5c2fc8659876a1d4a2fcc5f907561d422fcc3710e9a0bec551856d062a) (q (ReplayFast.packedGroup 6 0xf162c88afe841f07e40798069126103460e58283047a07e42bb863d0c7e21fc41e862b101a083c4cf88150f32261c06883c500c618325edc991035a1aac2f3882d14e12f660928121047a18ac40681d70f3217e432c81cd024d228e0fc80f300d2228c15b48b5916a2642014c4df00512ade22d8ab697af2f04177834703052b8e2c38ae297ab01dc0ed4bd38aaa163c2c88bd195fe0e325e7c4f7117d25de2b289768c1b0cec3064bcd8a06286a5e5c4ab094e1e2a5e4c4bd1729004e009801109292f1e121822b04822c525e2c20513c5111e102844691c708144714bab856e0ad40228baa95b306ac56c49fb848e27ea0b3c57d02cd17ce12385f29767157c5d948f58abe23d2581c56116050d062b78846867f0cfc1a085a895b3090456c4a4d8aca2932525c55d149529c60fc8a709767174c5d948f58ba623d25e1c25911c123362b888cc968f07dc5a34b258ade2c92581c56f160510ae2b5842a96af2b445ab41798ad205e2206c27308192df612e8b7c913f156c44f431780360c5a4acc55b12b104be12a812e903312bc40c48438aba210a57dc56b15f52dc62198b70972b158c5ca4a43855a290a58ec56916392c1e2b58b06923f15bc48f435f84c20d7a54ec4f915391846278861097830d24177406780ce2efe0e681d6976310045d84bbd810a00ea413c5770d1a20f42da86990ff22ea42468433074a0ad40c98826836306c401d4bbb97221b425dcc3b905c52c6627c8b18976f13dc1994bb58b06161435e4bb38b0e09642d285a7158e139c5d8c3f1066523d613784f911ea16a45d7c401117d2eb626b8904975703340804a0b81de282a16cc2d305b211da5d4c1ff173d2e9e53e8ba589822e9244ec4c110fa227401d4ba590fa051224dc56d09350ae626b851c81ef08fc07b82b89747153c26a42b9835a0ae2414c24310510b5616a82d909212e6e2b78a7d03e212dc5cd808697431bac25b8b9b081d2e7e0fd86d503ee2e7620783af0dba13045cdc57114fa21f45474b9987b6167a339c89509be19cc28e4b9784fa07dc194840e96972d2c3ac826f0e212d2e12c8b4a972b04cc46e4b4797262d1c0ff86d6972707fc3764b9184321b4a478c4f50a71228628188a0919b23c404288cc971f129c25686eb13421b725c6c8b50b352e2e10281e097130864368434d869a045259fca7d167d2e1e051807c970b0b64169847d0ef52e0e0d2808e9703140c2994ad9950e2b624fdc80d150e27ea5bfcab506652d561f38b5493f718ac56281d707b627ea5abc58704be2d5a5bec4ef02b606025bdc45b09092de62738332881b103427f85aa96ef0ed43d54b75891a1eaa5b9c29f03a92dc61da8b6f891a1b8a5b6c13310ed2dae27387a694e71ac44068a73065d2da640b889494a715741bf8a5296cf159411187d296cb088c0f24a4d83ce04e4526489f896e227a5b1c2ef14a92abe2fb85e7155e2b0a44fc459113d25f6253897c96c3221c3b64b5984362d6410f4b5f88c22d0a5aec0f907c62d525adc27312112d6606f809e96af169c56385a507f223b62738a028c4b139c4764033806618940d74b0987ea2c225aac24310220cba16fc2df110d2d4e0e68076861f0c3c17f4b518242076a5a7c1e303da11745518215842a046a18bc4c1062d2d3627885a48fff14f429d87fe862f0dd418b40f18d3220b44c480f112152d2e12a872696930ba425d8314968f157c12c81e2968b0ce404b4ae784e62b9a5a1c5870aba156252dc56114b5218e4318ae4968304a44628142967f21f40a14b3d856e0ad402281ab02012cee2b2880281e3001411281cb050615fc346869910fe1fe41078ae501e20ad259cc57f134d2c662c38b18966f10343d342f585ea1bea59ac1ad057525662788958966708ec3784b31801a1d52597ca7d10f92cb607680f70bcd2cae27a87be96530a1c5224ac395860752457c8af0e82090438748b7916e1cac113870e9487290c50a8740957b161c2d24651957a19442d9486390c6242a593c23b03b529362b28a4c964b0814230812b15452c8e03c88c881e3016c0784b218b12162c1994b1f86ea2742589c58b162526164c2859c951312dc5444b1d8b1610a42de4b1b84fa0ada27ec55b026e13f258cc25d0b492c5e43e87da80af14bc02b85308bc700ec4da83cc81e303c42f1443f8a6210fc2994a25898a289258ac6d10da6086436b48b391661b62589c4290b812c361f786ac9527234c5804a4789822a4a0bcc51102f128461d88a1082f312dc0bc8a4695ef12dc57b48cf8542233a50ac1d1161a285411e8744961b2c343b74b118252051a587c23b044a1bd2586c2250eb12c2e135890e9207208c26f89029613101c1994b07854207d2575c38315d22baa582c37d15f92c0e22c855895930df45644b0180f60e4a477c68f101a1a6441685550a8e20544c3806111dd2bfe175833288df173c2374afd88ba15624a4c94903a92bee2c685589403139c500442b936a17042df842b0a2a00ea048c7dd012110be2178884908716b44214af98f5610143804af78a22127a40cc13708b22062269c4d30235234e1ff8a6486bb0d74469421986ba08620dac35d0369204e1ae88128bff0d742ff490f86ba243a089c35d02251a0e1ae868292270d7448947ed86ba1fb247fc35d11fd21f61ae887c93a70d744e9433386ba) (ReplayFast.packedGroup 6 0x246260837107fe02424eac4c1026e0ba44ea41b1809e06c40a242d795fe0b5a523c987102e20524fdc3f7066527be2e3889693030a7c0eb80630bc1219e0908866812323dc04849598e5208643ad494b824a1782499c91716661c3a48bc23f04721bca47ac87d0a6923361e78150918713dc5bc42a380760a8c48b48b186ea24520e7c5cd13dd02560e78094902320442ce489b958e16941fc8b6a90f313dc35e484b8b8e2d6a413c2190ea503862868332814303841e980a088871e5c22147f3918a14d2332c5cd08460db420185c3089e14543ee465d8fba100c40445fb87a6212a221c7770d8a21221f2c3e5088512a610c870c888713842d0443f8fe20f6e2bd8b98870b04d45c5435786ae15dc3d041f5825605761028ba481bf037c0fa40f7848612a201fc16d16de00fc11180c70ab613c42e985a9175e1692063cbc70dd900fe01f816d16de174c27887f3075e1b740968958807f05b406386d309ea2dbc5cf86df0db61adc376803f104e0ebc36e8371081e15cc252857708ca04dc0dd89d502e214cc17387f90a060adc2da80eb0d622034482832f07ae0f6c1f2844b064e10742618332818f2dbc5cf86df0db61adc376803f104e0ebc36e8371081e15cc252857702da03dc063887d02e21fe40ae82b70daa03ac065856302721ac455b880d120a0cbc26b83d7090e112c173841d066505c62bb86ab0d6a241445085b482bb15dc3fc882d056e057435880ca81ef2dbc5cf843301ee1b7c35b86ed007e0ebc36e8371081e0e94368816d167a1fe40b8403f81ee1b4437686df0db61adc5cf816d16de0a0c14386d704321b4c4c086d5074a103c1d786dd06e205c4416803f00ce06b449580758bc201d408f81da82e312f42bb86df0db610cc35586b5120a0cbc543843f09ae13841eb83db0c3e112c332810505c602ce43e8b810b6500fe5b78b9f0d6e1b6c36f86ed05060a1c142816d01ee1b4413e86d704321b4c4c086d5075e1b741b8840f097a15dc21987f9105a0aec0ae80eb02021ac401e803f087e02cc2258ab5119a100c199887d00761394287844282bb2034482832f09c20e140ed811f13f502ce1b885710da205c42a3854b087e112c1cf83f3080602cc5de833302ba088221fc4bd082a107421285b310fa140c21f84f30bef1394199417186e21b4425e817108960fcc2018473866610460968ab682e312f420a841d084a16cc2818171023a2adc199822785ce2f820b8c5fb02e2135c43e843e81ef05b407b86d30dda2e7c1d786dd097611cc352865d07ce15dc09b89d511360b6c36a807310f226ba07bc16d0dda2e7c1d786dd09762dbc1b884730d561fe434f883d074a028c2bb86df0d6e10cc1138b55133e16d415a80f701d603b420a8503035206ac2f4844b0a6619ac1a58bb90821089e37684730d5620b43fc8b9f0dbe1b6c35b8287050a226c36a822700ce047c2ef85e10bee2cb459a489b840a2e720b6c16d0dc5226623889049053160c19948238e7e0bec39c44a984761d02239c57710510e26138869705bf2f3c2d4422780e62c9a0b6c389173e11cc5b784330d6e1b7c37485d302da1b54113868d0d3220f43fc882d05be1b442028b5b0da608e40908b3d056e075429e80ca85bf2dbc3f78822844f174c2b984a5094e12b420786eb12961b745c78a0f05f624cc250833315de154c44c416d8ba62e7c5d988f50dae1b4c2bf8227113615cc34686990d1e20f43fc866f0b6a0ad428181a90a821bac0b68a470db905b6254816d05bd226e25386eb0a8308145cd4389973e11cc35b86df0dd21bb41c4823d104e15cc25284a7095a103c37589210db90e2637486ed0dbe1adc5cf84730daa0e2436b822b104e2e821c4c6e907121bb42a082411775150636a8389173e230c5dd43898dda2e7c1218bff07121b52239c6e3173e11cc141827d16de0ab437486d71766174c36a85410da21fbc1d786dd10461a642b984a7081e1bac17d8a0f1762226a411cb9f04760ebc36e8371105a076c09084c115621b4a2a0c5d304be22c455a84f70666101456044738dd22e5c23943898aee20a41f38073071111ce14186d70dda11cc1208243177511ce37186ed05061b5c60086d510461b4c5c485770fde20a41f38389935e1aac3528541105a197434881db071211cc2b9482389be225409086ab0d4a20b4338882303b614fc1c3847c98030a0c36b88c30da62e245ffc6ed0aee20a43528691174315cc2538ba09187230c5d0c20517412ff61d487a88ca30d5c30f89ad0ca12fee4e586e29187129c2b988c30d1d2e5e5cb86e297f312ec4754bf78a7e11f25d3c1df174d2fd60ef8ba497e7161c12c85aa909f12ec5ca480f85d2158425f8139109d120e241880e97e3081409a84c115012fbe2608a8e97db04b443b4beb871a2fa6172833291370dc418b889a961b2c3444d4be7850e0a140194be5840a23a25e8c5550b0616145e84be38b062c22484c26f1211228e11d88a297c313cc2434a25920a0cbc19d83bb14492d3e09c8205169d26062b18139040a26025efc905065e2a1c19d85e497bb138426d865697b7163c34348c1840a2302407c23d03f22644090880f0d5606ac5ed87f901de1bfa306c1210051120e1428287047a07e44c881210d562f6c3fc882d057629c450542d789e6120a068c20f039615dc31e82d701a1)))) (q (q (ReplayFast.packedGroup 6 0xf1611c8b50868325243ff853f1309068e2df81a309a908562888a6e82f7095c37b41618b1e0f12060c2830456289205fc9b3055a16bc05f81f703f61b542b288e90182200a09fc58f0ab103065e281df08c2085459240bf9366248406085730d3220b405f856f027e1a741be883f00c205844228b5f0daa262436b4161936602fc490813f0d3a0df441f856f055a16bc2308b43164a01ea09fc9b3124202fc1fe84b917da03042b98699105a15bc2d784611432247c17d8a4f06821b5409f806113121b5c5608b5e827f26cc529838f05ca04fc19984d1023503064d98921017e0ff425285410daa03040bd8161143505ee36e8899095a236c374416187fa174c28987dd10b5030636889b312420ff425281d114d21ba454a89ff066601ec52940bf92420ab43768577118229e405f83d70b3e1a943488a3f0ae502fe15686ed118229e436a856f124226cc23384a5156a1b440b0881b071e25ec250849d11322fb44f682e506161ba4285851306661f745558acd10b61b4c1e98529018202fc0bd814691331b7434e84ad06fa2c0c37441619366119c252856f08c2286444c86dd0d3a12b41be86e91606142c2898561025a2f4c40c8160913326cc4908467094a15bc55a86d11432140c03082ad0dda230453c86d50aee2fb4374851306e21f7456684150b661ad4358882d101a22640ed4ab59366248423384a5055a1bb44608a790daa15bc36f86db0d6e028c53486e9095a2a5436e89ff06662ad41dc86ab0d4a20b43388abb15de047409086d30376051c03d89ed903627b41c74aef83b60754030853f15e12aee23884d909ba2b0c3294ab592421bb446086d508ce129453486e9055a12b436e837114f21b7c36d86b7120a264423886d30c1606ec4168171050626a436b4a699366158455a8bed15760e42233c2ad0dda230453c86d50aee15bc4d9848f0dbe1b6c35b85730fce1a643478a25105a2034141832f0dae0cec57786d10cb2119c374856114d1119e406860b0bf204942338bd895df1b6c24789b30dda0ab44608a79144a0a0c36b868f101a1a6441686d50ade2bbc2b086e913222e42577c2190da617cc3748a6988b22f4c534855915770df434e48c193662aec46086d095772aec1218577091e1b6c5128573094a2bbc2da86b50ff20ad40d48205151d2bbe36d848f048628942b984a5179928962bb868d0d321a3c41e87f9101a267c2da8a25056929462b68a5095db18a434f889903a92b061fe83710ba6216c22488cd81b62332490c69b097224843c34abd8aca1e1c2b6837d15d92aee13e8bc4956b028c0e8807a955704844d981fb071e294c16d846b0dd92a564d984ad0dba28fc05181d105ca01ec1c74a3f894a26cc1f783fb066627fe2b78a9e936700fc371428d8a8e0a3454a48db8ab60ebc5e886e29173094c55e48878396048411681d4868b27fc326413f85b604740fb86e9103a1bac0b686d50ade04fc09486d30472286423585030dda15741a286d7121615fc14188da903b129c45c434585b60474374823908d61bb408b816d0ade28641a282e516860dfc285833288d7137c44a86ab0d4a20b43388bf703a90d16374811d0dba0bbc34e84ad068a0df42b9846b16be1a6429f8abb0dd9049e347880d0d3220b434686e70db61adc2f988870da61b5c09388f307c62e22093c6b70db61a3c406868d0d3220b444386d70be61b4c2fc86df03aa075c092881d0af626cc3f88127155526ce0328b88903b29dc2ce881d0bc1221e0e5857d075a242c40a89930b3a049403b881d88da207233ac56b03da18d44da42898512088c095872d00c2047409681290ed61c4c33a88d90db207f40ed862f0ff6221c25b876c91b31da4417c3b50db119d6095872d025a045c4d982890446018408e88d90cea20b441781da91b31b6403d80b9076e1d7c1d5876714aa0b6c46c8954936715843b5855d0a9204ac3968061023a04a436c81fd147e2bbc3b84289851226cc2ae85610ed604ac3968061023a2ad43b8812915dd2ad614489b30aba15843b5854902561cb40308a3f8ede0474094871315e6137c0ed862f0ff6147455a49b393660a26095882f0e590656144820d032a16d24d9c12b0e5a04b43b58061023a28fc3b88129022e01ec4d98af303b618ac3478ac0936726cc4214a3f82521b64095872d025a1dac030811d15de28fc1da876895df1c4c3b78af316d2076a560c861156b246c3b647e18ae61f840ed4ab18b0e169a198c32b0662140251fc5d307fa16a42d385851401221e443851d05b6135c26f876f0ba615741fe83670aaa0e320bbc22102ee0872478c4bd11e1246e2b584b7123527ee1da86ea9303035c043495596c21daa467c565040a200a422c37d0aca211242ecac906fa2f6c4fd8a64903b017c3424813823217ec11048099302047c5384179884615a451f8a231026073c0bc82fe83c30ec40f085cd16ed178e10285e283c30ec40f0865d87561ea20f0c3b10f62078439b865d16ed199627985388cbb233c3a784230ad6288c40487ef0e02199415382a90cba2172332c423144620743328a0290132ad452341e1876207845bb45e38ad625520f0c56b07620ab45278205147a15ac21185e31446233c32e8277025601f40f0465d821619745588808919f16344674ab587ae073c50844ed89da2dea558c3f31405) (q (ReplayFast.packedGroup 6 0x145414c85c28057123c0154375891e0dd210ac48f1705005610a801490eb2af400a486f9242005242dca510029211648d80149083123c4aa483f95ee005241dc8d70029126e24d8014906f286400a4447888e005240fcbc5002920664f180148fff2db400a47e1913e0052187c48f061d1f6e41d80148f9f2c7c00a47cd951200523e3c81900291f0658b80148f7322a400a446f88de00523d7c91f00291e7e4d080148f1b253400a44b3896600520dac1b500291df64d480148edb20dc00a46958d2a005200bc0170029044e08980148eaf28a400a41a1891e068239fc91300291c9650780148e132a7c00a46eb92ae00521b1c36300291b2e4cd80148c43266400a4601934a0052258c4b1002917ee50e80148b97286c00a4431886200522b7c9d1002915b643b80148acf253c00a42fb85f60052289c5130029146e28d80148a2f145c00a450b8a16005224bc4970029118623080148a23159c00a44d18ada005225bc4b7002912d62b78014895f12d400a449f893e005224ec49d0029128625080148933144400a446b8932005222fc45f0029116622c80148603123c180408f891e023a17fc48f05fd0e8e3ed801486cf12bc00a4313852216344ff43118abe210214ec5ed001211da0ecc06d03b1073e2e5893882f315342a285d510dd055627385a2829706e416840d1824211aa060c58d0b8217ec10e40918c561a3c41f401590ea1ebc00a83670f9900564b880150eda21d43d7873f15821bac4fd87c10f3e1df4365823d01221c2403480f307461f1c1d587b906fa03042e687cf1262120c3ab83b709a21c943c6887d06e213043ff80d1007a052c2f5882d0c8205c45f382ba829703cc034823d0a52076c4a58bd91256260a068c11100760a740aa8221128217ec22540c190ea1ebc375801501220eac3dc837d13f61f040bc83b709a21e3443e837109820dd4586409181220e8c3e3409181a21c9442280d112e21cfc00a876d047a21d43d786eb13f61f0406087cf0b9a02444a440d192e21cfc00a876d047a21d43d78ac10dd627ec3e0879f0efa1b2c241812109be1f3c1a085cd012212b43c6402b834e023a00ac20712e21cfc4fd87c10dd600543f087c6802b0c443e688d313f61f0437580150aee034200ac3130eae052c3b683110f9a25c439f89fb0f82216c56086eb0f3e1df4365801509ba137c26c872504321c24079814d0c5217ac41e86410d4a0adc15d859f0cb20edc0c883d70c3e0eac3c686210f7206bc0e7802b0ca21f3a0a6c06909b213742948973024a11c43f8857307ba034e562868e802b0c4c3ab814b0eda0c443e689710e7e234c42d8ac10dd61df4365859d0fce1aac35284a50ff220b42f886710a520eac40f811d024a04842ef87250c0206ec0a6801514f214a403480f3056e022c0698082903f25c439f8ac10dd627ec3e0897315de01a41ff870886270c443e689710e7e216c56081cb0afa0c4c1d189030f8d0e8e4b8873f0dd627ec3f087c081a303443e7431382961db418887cd12e21cfc46989fb0f82216c06087cf0dd603462e68179118103062be89710e7e072c56086eb13f61f043cf877d0d9603043f080d1050615cc3e389dd15ca0ad457680fb006621fc41e819486230d9c469414b91a627ec3e089710e7e2bc40a5885b0aba0ff454a414b91a625c439f86eb13f61f041d1806100d21c2408683ff15e2234c37589fb0f820eac1db838f08a611343dc878d06220c4c212805902950e8e4b8873f15822c0c0eb8629107a0e8a1b3c6eb07561ee41be83b70f1a27ec3e0855d07fa0d9c1c643a391a61bac1d587b906fa0edc3c68af113f61f042b889b10eae134402c83a3138a207a268c6eb07561ee42b889fb0f82021421288ea874727ec3e082cf074626f43e783730afe13424d8c6eb07561ee42b88af113f61f0414589f1103e26c2581caf112e21cfc0e58757051626c44b8873f03961d5c37589fb0f82207c4f8857111812c06260814495e327ec2ec87c0959b26f40f64ac18dd625c40fe873e957715ac2c082970b9617024cec26913392ad613988329557252c32941bd85a20b2c0de828e952b25c439f82230b4e2ac42d488290eae13fc116872494f308643844a758aba2b8a538c1cb04620752488c68d15da15ca1bac375006e130429b8911116129be129892694d312f44a848338aba20ca51fc37116911ffe3ff83fb039120a62c2882893ff15a42df44d389be1f9a231c46309a615624f6c2031005261612084df14e925c63758205025625c41d587b912f32e942b88a7c92e31bac4a4c3b70f1923ae1d5839f0f71236e07c823b0575234e3d7887587621baa42dc85b0f990d9e2e98875083a2fa42c184e706cd23061d587b8913315c4426485b848e092411887250e12211610c8756907f12b42b9403f876200fa3ffc5910b1e0cca3f1c3bd0be91f861d887af03a21f842b083ab076e1ee43c6837d05d22c023f0c3b10f5e0eac1db87b911a61e323eec94b14e115063f185a08a53018c5df443f80ce10fa28cc699105a07f40e5823111aa0f96347880d0d1a15f40e589870bf2167419d85e508da0ef434243db950e0f941ed865287a70f4c4b844fd86920bc205fc0bf0dd5135625e84fc89a3114420a84250b6e01644bc44b98b121462245c741046e1bca233c2e911d6122c252811d0fc1) (ReplayFast.packedGroup 6 0x27543694131826213b208bc5490939011e0238117029e1cec373848d03fe1eac0bf8768829f11fc023414791620ae43e741438036051a089c1b904c2201a05ec82d12b9011e05e87050226011c3a982370afa045c0a1873b029e072c3df89af0f5627542b087890f8e12ac32a80690dcd050e0a18769022e0984104848d11d21eaa0a7cb7502861da408b817f0e76011c3a980bd0e0a050c3b481130f361de4363814f094e12b4493878882ff09843ca414f839608dc2be87e70caa15cc26e84d900e20194347880d0cb21fc2023c0bd0e0a045c0a187690372044c127817f0efa04a40ac865b0302220c3e28049008e053c124873b0412222c29582d0829f044c26b81170c62129c59540bd822e209c08b81430ed2099c05e890e818b04dc27a84bd0302069429840bd8dce045c0a18769017a1cec1af8079118102f637381430ed2044c11881cb018a18dc2f588d5102a1eac03080bd030a21d2062c1430ed203140a780bd858602f20a7c1cb022608c42be86e7022e050c3b482670ef21b1c0a787c30d3e1aac41688d50a52205453887ab00da047439087bf00021f9c34d84a708d21e1c1d587250d0a275c19983b906f5061608986e70146050c3b4879b0ef2081c40c84a70ae61a6428c882d14e1053e08b81430ed2099c0dc89e5022e050c3b482670372135c3f68129142d0316089811702861da413381b900c220542f586a50f86135c062814f016a04520a7c11702861da413381b913c9031626b81cb022608c42be811704ce09f4106814f018a061205ec11304fa045c13380bd018b00844de40bd839608c42be80c5017a0f5c04689c7130d050e0a186e687cb0ebc25685730d320f9456542cd84fa129c40c4143822e04a41d887ab0286184c39d82cd0f7e028c089879b0ef2240c3a989070ae61e1c34d84a5094e1eba483c6990a322b2a481c219022d184e3098116859b0ec439087aa82870ec43d581130e0a050c39d82cd0d8e1de43cd85e310eb1efc390c11713aa1a6a2f1c0690486129c2b986550d3214f4416814d0fcd0b3608b89030e0a050c39d8949120d050e08b8135040a0b3208bc1431292050c37383b10f56045c39d88750d350d6e22c8bf8829308140a44143822e1cec08981430ed21b9c0ff872104820d6c3df84df094e253c3f387c50afa178c3a9435b822e1cec373814307621eac2b281130b2a04e425e8ab712ae1f142ed895509ae121c0d082e905d60d6c01b808f00ad255e25e81170e7604e410286750291255608b873b0dce050c3b483b10f56044c0ff8721048218c4255880f0f11253e2bb84a709a5253625a893a82871b9c0a188c09263173c55c89310181050e08b873b0aca050c382807913d9050e0a181130e42137c3df84d7022e2f2439d4143822e1cec56a81428c6315dc3f341438e42044c12581170e761efc0a187c50c62220609584b7154118c608981170e76241435286710aee1c84253851d09a604740fb87870d36057404288808287045c39d812b022e1cec10481c502862a8426089950c6125262308844928308240f3485d8412263c0f1856500f91cfe02c873e8edb12bc3b6460d848e129c22b860c907f091c26f8121094e0d0208bc7210f0e1a6c24687ab10ba17ac352862f0ff61b9c0898247107e1efc53283d7022e135c2d04117891a1eac34d82e909822fe408b8486907f044c3cd87790d8e137c090851d124e0bec3b4883f09061f1242ec5710dce07f4089879b0ef21b1c42e87bf09be0484443875314421da424185ed0f8a0bec41f485d86fa15c408981d105d215841c98061102a1d4c42e807a92631fb43224927840e18d44de8818882312f4208491f8336106a489c511093216fa1f3c24907ce16823e1c2310fd517fe24c85bc89ab12dc24f411382261cec10281130e7604ac166c7870ae229f45d2869a82271f0c5ba84d512260b34089847f83fa1b9a089c7210ed20dfc1fa85850aba17542d385a3126a22ec12984d70f7e1d4c09088870c5e1fec28e847f095a044c3c4447f950611fa166c4d516ea1f0c3b482cd0f0d10ae10385fe859b0df410386e70baa07145858a6f0e0a1d4c4ae86290cee1a6c49081b50982160c2738923123e22c429887bf0856140c22b82cd05e61242490c55d16122faa48fc4ab094e1e2449187be922713543b487c312262dd248dc461096a1562489c2690aba175427c890d17c61692349c1cb045e075226acb750f8621bc26a87210d261c1420589130f7e1e1c532869a9227102c0fd8121060f0f14183881c91a72c2428688d28d271b9c03484d50e421e1c34d83c50f7e13c4532892316110f160fd84a711560f1226ac55d09f206ec26a8ae3161204a45be44d589aa1c140dd84f90aba1d4c48385c713de2c24286853109821a4a483c7c5041e1b9a26ac4f9120e07ec205884b04e62ad453a87c50aa616142c187530dce135419981cb0f7e275c253811d0caa022443149078476089438287530b0e2ad2481c77d0ea51ebe17d87ae81db0a0407682b691d721f43e748d7893212dc469c5bf00ae26d2460c3b10f5522a6147821c8bff161c129828b043625141528927033a17fa44fc24516a121de2e589c103d905fe0dc817e8783056410c8b58845b1a3c406822d0afa16744c3816707822f72007c00f120d128612c8ab0891f12dc25a84a08533))) (q (q (ReplayFast.packedGroup 6 0x406016810081ff00b407f45ef805a29da16ec02d05b917a6016860a8bcf00b449545e5805a2122193c02d064d125e01685e4891300b430f446b805a195a221c02d0bd10f4601685ee879f00b4329435b805a179a037c7ef0da201bc380435786da114a18cc12d06310d56128873a8647043c4de432181d6114a18dc26512c90c662a98a32861b1a0c0a542c3820e00ea016c02d05850b361b9810f008d0ae6216844884370bec18a415f86e20c520a7c367027225d440f82bd028900c626b856308b204e41b38484805b086c016402f8aa20dfc3848be8805b053c2e8814f005a17343d2402d8ec20c3415c83570d62203441e87a1005a1ccc1aa815f03f608f43cc878309ae0d6c3ce899115da1c640e5877d0e9500b61028323005a00c4017831b06420ae41ab87a10dce1b7c1d5844306fa0edc3c1830d0d6a1fe418c80790dfa03cc121880f056e0b343ce43198aca2d94539430d85721c141ab414f829e0c34399835502be1e0c25786e10c890c360a7869b0f3a0ae43d08489094a12b4253878306e20c342858537038a21f40dd8761084e1c643d288b506ad0c363a383710aca053c1e7853710fa06dc210830d17d20c621e7c74706e215940a7846b0a26125c186831917d20f441e78558861b053c00d830d007619e406d833307f6114a3a3c371029e0c5c18a82e5093e144c285803b08420cca370c371083a0bec3928be9062912260a7869b0f3a0ae43d0864508461e941ab84890d621b9c40687610dc2088c13088950e311a6e0a7869b0ac20ba425d89250cf20ccc1fd885f082519e61e383cf0719122615c8357137615ca0a7c14f0d3511fe09c8ab6829f053c2b0846706e20ba425d8449124a0d4e1f78332829f1e7423f845705720c8c190831b006200bc01684a7029e19e435983570f4a12243c183a905fe110c1be835289130ae423f879d094e115c0a786790d660d5c3d2846706e2112402383ef066614342e1864f151511fe15c87a108ce1a6c25783710892011c1eb83ef06661ab4285864f0a5e170c26b87a50aee2e341ab446786da0fec2244055889a015422442b988fe1d8410d864513860ae41fe874709121e941cec5690846288a15cc21b08fe1d8432282b908461e94244821b0c8a0ae420e89c308ce057c399855f06fa1b7c0aa83b70f05055649083f702a90ae610d89c308fe1914233815f0e661134224805506e20bfc1ce80d705722c8c08842b98436270c224837105721e0a3a3c21b0cb7100432d447f843611fa39dc4010b511c861b88538885f080c21747058d661a442b986e783fe1b7a370c1f70d8f274c083810f00b226f4164469b86aa1e0a322c79707561b7a23fc5d508fe1ccc132855f0c8a1a6c2c283330802296234dc5a7158e196e1f883328c8b175423f873304ca157c2c18ab28c6f108c2de461387fa169a2edc03b00b2144c29b44d38aee134a068c24701a106562bf81948bb30ab450f401180222a3216bc32b05ad175e148893081db08a407642a5840e0a9214cc5cf0531174e25e89da88a30ff457c407f8baa01fa219c4330bb5011e22880468897112c023444f889e011a226c44d008d1126224804688a7114c023410f821e011a082c105008d041e0838046883b107402343f387e6011a1f8c3f1008d0fbe1f78046888b1114023437786ee011a220c441008d0dce1b9804686e30dc4023443d887a011a21cc439008d10962128046884f109c02344218842011a20fc41f008d108e2118046887710ec023436d86da011a1fdc3fb008d100e201804688031004023436986d2011a2e6c5cd008d0ffe1ff80468217042c0234405880a011a2e8c5d9008d0ff61fe80468b93174c02344ed8b92011a189c5d1008d0436086804684a3175c02340a18c8a04342e787ed0532163412881091152145418980a0891b142c497407f8b8e174c03f42c385861e4a244c03f0f2511fe0af846786aa1e0c25786df07561ebc3cb43f78aaa160c2c2892086b30bf424f4355876e1b7a161c3b10dbd0ae61d7879282bf0ae422b815f0f390ae60af879d094e053c33b868d0ae607f436f421b876a1b7a0afc6df05720edc3c181d102be0ec43c9415f8ac20ba451f830106fa2a4a0a7c35506b21242093c2fb107502e61fb807a80ff236402383b500fd02be3ac82190e4d01fe05786ed0dde2dbc2ae8047030a1f5c34d837d01721b4411d807f05d229941c98b0900c213ac22d846680ff08ec5b780470fae0df443786df0d6e1b6c37488610d3203c43fc882d00fe2ca437088db0ae2161c13e819116862abc08c81ad0436097436940b996de011c3eb837d0d3602bc376855d10de23242058ac900c219a445f86e9078a2b9c36940af830a053c46c823d057221bc5b780af0dd2049c43040af8ac2011c3eb869b06fa0ba45328ac9015e0e4c1eb83f700c202e41998a4702be01fa15cc3b5008d06965558326830b07f40fd86d8829f16543a68047057224640c281a5102e053a15cc5950e9a011c347880d034a011c0dcc3b50da106961da87470ddd061608e85950e9a011c2b9869b123212941da8b710f6a1b643a380f9017e1aac43087f90c1e1ba446d89d509121b4c030816b10d1053e2ca874d008e0ed45b8869b0f6a1b6c35b86df0db21b443a38b5d050a2b0c05f86ab0d4a0a1c2f387f90d22236c43081ad0dd2) (ReplayFast.packedGroup 6 0x7c3b2413b8ac604ec258401f803e008203ec51309320aaa010c135040a12dc540401f8046135c09a801f037606241c28bf100fa081409a802115b90d0e1408a44803f007c1a18371076a1b8a1a1c01f0046135c0a042e78552109c2e041418376245200fc0c904da1c0401184d7003e1d3c3c284ab0ae61a643fc82e7026a08140dd86e30a7224fc4b187b304fa15ac0a08b3e85cf007c3a7822b0afa03243c284ab0ae61a3c406859f07ae09b438086990ff21e1c1bb801f0e9e0814371893f12c61ecc13e856b147a07bc01d89d901ca113204ac2370cb1009e211839a8047008c3b280c9003e1d3c30387b10afa008c3b2822b0b3a02540b18157004e1eca0abc76504560a0c3a540278376009c3f384ab0f0a02d65b88720804f12643e64023804602540df8261026a08241af8189146e012405a8026804702540118157094a0b9a0abc01f0e9e181c3d8857d044609843ce4023812a1d5c0dd8023068614d2011c4a5065a007c3a786070f6215f404a8115004a008c3808237026a060425b821502ae1e763b280c90fcd055e5b881568eaf02540dd853906870d0c08a42e78eae1eb42b1813b0dd628d425582e70f091d5e2568785037625ba303c26f012a157c217c5a50b52160c2c28a0303760d3204ac09509f21ec204ac4f50f120ee43d6801f0e9e15f404a87b30b1610bc3b2822b0192252425387e6885f09842174095803e1d3c04a80a3046e241435587f9061a1d940b681ff05061e92186c13504c2217204ac01f0e9e058c380808d0eca08ac0b681ff05060252046c26d04060c3200fc01f0c0e1d9200fc08d003e1e743d9875702da07fc3d585730d321fe410c87010f6b05dc3d247ab803e1e743d9875702da1eb425681bb0f0a1e6c0ff8577048603cc1da872109ae1e86408817784fa207a00fc01f011b1ec44298b18803f1e743d98a410a8e158c3d6816d094e07fc2b986990d1e1fe4307880d03fe095409a81bb04321c0412180f30f421e940c4827d003e05dc046838500c2029a3d2c24312c11e8626b84f90f62090c482479d84aa23923cdc2190e01181e14581128bcb041c087803a886b08940fc83b9055a10d4141820f012a1c043d883f9042110d63d984c7086a1eb45b8871d076e1e141b881bb11e1131e2c584990bfe2c7420f83a70f5110d61da81f90d861dd419083f107e61ec42f1870084231ec421b816d0422032c190c3ab14220ed43d4837104bb10742244211886a1ec421b816d0b52168c429873706421c0410782110e9e097438e4321886e05b40ff87ad04be09cc3a7871d076e04841da878510c60dc419044358f6210dc0b681ff0f5a161c2c185850e9e280c06585a9086a1c0413982710e3a1cdc09083b510c60db419044358f62161c3a785850aea10dc0b68435041e1cda21bc319126910d63d880cb0b520964429874f0b460a0c18c858302da280c0ff893f16e218f41b6883d140e1122108c16301460ab42d482230e6e09d40fd8587126a1eb40b6812101e601a41da88a5142206a439040cb89ee23b2064c1ff0dc502562bb87650eea1d2c482859f0676025431e883d133e16d42628435092d025619d85770d861dd415b82b5008a02542da80cb098a064c2f2409586761ad431c843707d6125c32f84c70c0e084410680c901291d2e2bb87650d861a7c355883d0ff216d415b874b05691d1e47c85a50b4e2b1c27387468f2f137c2f6479586da0ddc01d8a030a1e139c29844418ac611023c9c377008d110613283191699055e22085d10536055c01d8427157e0db41b88a030f0a162c3c18bfc88830a6c0ab803b084e1744220804682af06fc2e885150532107c3c4853506da280c2c484b902ae2e8a3c4c4fb09d2280a220c1bf0ba2041c01d85150532107c22089cf0a6a13ec50147878fca264a390c4c10e411e0e2b484230b811da621385bb0ea721f429b428f89ca13cc50141bd849e06f4164810f051d19f64a5846d039a1a1402f81d6835f12d43ed40cd82c61b0c3ba823d03f603343d6816d035e18c42b9868d0d3220f44168753029a0a0c3bc8700835f03340b687ad0a06129425684a70f0a06ec1da83ab06e21ea4299849b0e4a13ec20e8a02819b07ec11e82ad0a0616542d784f5019a0cbc35286910ae612942e981bb0a6614c419e843306e20bb2066c46503f608f4281857702c61dd40668769067613143b084e307ba19f438086270f0616dc35a87f9056e0ad40228193035d1e0e141877984321d3a3b4c4f503f608f415685950b5e18c425281bb0a6614c421983710b63284437140cd83f608f42bb86c30eea16c41dd876110221e6406686ab0ff20ad4022819300651d8619d84c5064d1d4e2bb87f915ae0adc3a5c0450326032c019474787e2280a39dc23d04821cdc3ab871c8bb7174408781070bb51cce1bf83ef0cd11c661748a65124a1c161fd83ef0f4d1b861be84d105f60e6c25786e08bff14442ff466d8ad2162433646fd803219241e741cf8b02073a373c46110b5069601b808f0a6900b601681a487cb00b41f246df805a241a2f1c02d0bc50536016814c845b00b4116443f805a10fa1edc02d07b514660168518890700b4241469b805a2f72341c02d0fe119e60168bde8caf00b45334653805a282a322c02d1755187e0168ad8806700b4019460b805a2cf2078c02d01e1)) (q (ReplayFast.packedGroup 6 0xf6e00686f4804f0df42b4802685bb07ec2b98699105a17a409282dc86871a64347882d00cf203403383da81ff08e40fd83430bc2188407f46138aba184a34bc3730075198e2a28639936a1702310c1ad03560d6a16ec3e305b9187e2ae855b02d9181e1b88452898f1b5411886ec8953161c228855d0b4d127e1b8852e82f7127c126817a893f28ec3a2443590022462217c5650fbd0f9e03f8b18811b081c0e2808d0ba20b22046c5d10119049e26f81268793174442a4355840e2532176c36d05d908462ca823104922bd4254875a824f04841a0407580ea01fc048c2750e8501d609380910aba01d2048c0910b5a08442d1409186aa1d0c09384f109f21f2c39483c9044609ac12f87710eb6072c0fd8121012207521e4c84300e90d562d6855f0d2e09c444d41278f22049c108c40b0f660eb42024127824e139c2d685a30aba198c3d941278b5a049c377821107621ecc56780b7071e294c5f4421192fe0dc4377821106430ec43d9412787f22cda076c59501da049c3b842118e0a114a076c6cf01da0c8409282dd095a129c10842dd849215cc3f3868f0a7a14ec2bc857b0cde203432a84770b420f9c032833705ba025a076c3c904921e0436784d909ba0d543c086cf01d9049e3e887810d9e07ec1e48729024e0f8c076c4130ae6129425684a701da1e42209c6990d1e20b440685e887c7137426c81fb04920d5623885730d1e203432c802d039a019432a41278fa21b3c1aa81270f210d560fd8249095a15cc3f3868f0a7a14ec2bc857b0cde195423b806505b9049e3e88163024e0d5437743c98242137c190435587621ecc4ea87cb094e0ec43d983b50dc22632093c1fb04761ca43c086cf0ae61a6441686ef076201a43d981d713aa14f43e5814d0fcd03b6230812701d90c86124832103b601a4377432184920d0425687910bda17ac35283e70b421ecc1f186e101db03b43de42f1851620944a242c3896a2cbc3c6428f8ac215c4582427582561bbc102886b075625e43de4211924e1e42106c5711599078626f85a0831b0b6c52e41658ba228da0afca7d0f81053e25b870880eb0ebc3d940098012001c0ed406780ce01d2076c3ab0ddd03662ae83fd0b450336121824104561c04065c7790e3902563a78095019500160fd822503961a3434c887f0ff220b410682b5056e14244c48529031a194c00285e081972dc406580cd0f66144400f873703f621142a986e311ae131c3c481e0819b032c3d8857d003e1cdc0fd86c3050603642da8503019a06bc178871c81b30a0c2be822503961ad435887f90c72203415a8ae511fa289c3e18045031a059401940cb803e1cdc2ca86070f660844228840107e210bc25b820f0196117c246816d06e2156c3fa40b58982057a04ac09501b21eb425385b10f5a1b8c00f873703f61d3c2b98699105a221c38e81bb086a1e2405a40d98e0203642d886e316e21c8414783f3064103662d8887d0dc62dc41d58371020a0b0c3d44095803e1cdc0fd874f012a18fc31580d8812b007c39b81fb0e9e053c2f5862b0d4a1a3c2b984a50956129c3c287ad01da06a404a81ad0e3a13d405a40ed803e1cdc11288db056a0aec1b8828301d60d5402387b3084e21f204ac74f01da028c00f8737044a0ab4361877503520d5415b827f0066058c13a88ff0f62261c04a83e90c3d0d5607580f906e21c840238453078e0a3a0a7c01f0e6e07ec06cc7ef13110326085803a80470fe434b401f829e1d94064802306aa13c40a7876501b21ecc00f849e86ab008c5ca84bd0045036606c814f95aa008a06cc0d90046213c0a7802301b216bc2b18139097a121c55b8a85034103663b2814f0046007c38e84d709e21ec412080d90f0a12ac064863081b3008c0a785af06ea0a3c3718b7107560c841b887a907e60f1c023811101ae0364471414f8dc6008c1aa81f703fe053c3b243558046158c09c86eb051e1f8400f83c90f66188424c81e1163a1d941aa82fc8793008c3f087b10ac604e4375828f09ae0f2456a8764879315dc22c873b120a1a7c41e83ab14220c843d483c90ed90d5601184590ac6104c1aa84e51406162c36580170e7d0d5624c862106ce28b43dc4023803e1c7401183550b2a1d1c3b280c905e21ecc24fc1e10dc50bc612087ad02da26442bb84d30d3e1294256883d0f0a0ed41b883ab0f520bec10d849f05e2140c4df85b3082a11223a3c02311010d5642987b100462dc430387b30e960d543a387650b06196c108474b80461ec430387b3096e09943b282110cb6117c28584b50939181e25b858106c617fc365841f0ed221f43ca442f87e21004501435f820e0b0e212804685330dc421182cd05320b0c023402380460d7c3c282050ce9008e1af878500460dd60e38374804708143d9835f0f0a1eb42538457003e1c745b8842f0eca07144de8023059e181c083811d02b910be37187ad094e007c38e81ff0ae61a6434787f9101a26443d88853042210bc32d85830e8d181e111826500521ec225cc4c111ed06760cf819d174612e2258c4c1038a1ab21aac7470b0616140658355140511ee11a87ea885f09c412c8701127e1d3a18dc7b110a604ac18d435f876e1b8a186c12305c211ea046c9bd021e0a92011c20905920b2c0838058803f007c3d8885304de008c26b842e803f007c046830c803f) (ReplayFast.packedGroup 6 0x2b440614395876a1b721a7c3d3072a0d3c4148ace869f0d3c2ea86ba869f0d3c1e9439587a60b9425486af072a1aee03f872c872b15742058079072a155455246af8656102c50085a8895317542058a58867f0cfc1e9c3d30ec90cfe19f83d38baa2c2a19fc33f03ee0f4c4bb872c87a7061419fc33f04d60edc36c437986f20cca19fc3b3067d0d3e03c855d03d10cfe19f834f0b922b3a1a7c40b0b0e0c643a2876b095a0d3c396807912f50d3e3b5802d1156221a19fc0a304a2043405084a90187160c2c28333081616a419f834f089e0f4c061469788461e0c166829a8c970dc43998a6509761ab2312c5e5089a114c21386968bc724442bb85730c621a6434784d909ba20b440681d5065e19f423687e3079d0e762e6839c868b193c02342c7876205b20f7c07f086d070e2bc857b079d00b6163802c810f1eac01b803910f6083404340bd947a1eaa016c0bd005a1c3c3698203038608343fa41c3817a070c01b802d0e1e07bc3698203076a1eaa0f7c0bd052e26f40f782c10fb60d1438b456f858226f414b834586ea0bc20f7c7ed005b00b40f787df017a0bc43ca834485e312bc3a341ef817a074438e82ad05e21c9c03f855d10ca081c58586d3059e07bc1da83fd0f210bc6178856f0e2e1fac05e8207065115be05e82ad10ca1b4c26b83b50a9b174439043358ba204341ff860685e31efc17884a5066a1c443e186ab105a29c408e80bd055a219454b4345817a18940464335868a0cd43914345817a129c1aa42f1805a1ca43df8631044616540e889f305e21c4219ac0bd055a21943b642f1817a081c510854d05e10286128861280bf135c1a2402d8e3a178c05e805f0e36192c2b787270b9e0a5c3df82ad005a1c8c57f84f3066a244c44280a10e220d142b984ab0e2e219410387f10fae1e4a050c4f301422fe457d871706fa1faa050c0bd0142173c2b58297102617021a2c68f101a1a644168a71102a261c08e806107ae0d1219ac5530b1a0b5c38884a511de15ca016c0bd005a11bc184c5531089017e2e78589061100b622b84a70ade1c9c3df81d1066a017c2c6802c80bf02f42b58297123a017a325c0bd0b9e15ac14b8547123a2214286871b00bf017c312c3b50da5017e2e787830bca0fec02f402d8e2227cc016405f8c0e1b7c38f402d8afa072c38a86bb0ae619543f3868d0d321a3c26c8685105a203402f8a71130e0ef401645e38ad602f414b85cf0b161704312841e8adf02f42e7858115762214286856f0bc6189621483a70e3d178e2ae86250e36101c2d1456f8b02200406c449583a222dc0e88af31266157420dc07f16ad0dbe22b8493031e065c56b43698326106a17dc5cd0add066e1b885328327066c0c98ad6817b1f1c39182c70e3a1b4c05e87130f9a07ec0e887150d760ed41d583b70e3e1c5c1be857106de0da420e86af07361bc417d87910aba178c393436f876e1c5c1d5871f076a07ec38a86bb07fe0ff437887270bc61b821b4c3690da60b1c3e38723017a1f342c783b70e2e0eac38f83b50e3a1c4c38a86bb0dc20dbc16d82f70e4e01fc31280d885ef115c25383b7075607ec11e8573103a1a3434c81250cee20b429485df0c96185c17b81998922066424a436f87561c7c38e83b5076e1c5c37084a706fa1c4c0fd86bb071a157457985730d321a3c416866f0ffe04741b74369858e1c7436983ab0e3e0df41db8717076a1f1c39187130f9a07ec38a86bb0e3624845f483fb06d22bcc1c687ef0f3e1a3434c868f094e115c2608677105a19bc18a85290ffe0bcc09285df0922125430b8199833204f23e3c2c70e3a1b4c05e83b507560edc38f871706fa15c43e348178ac22bf2407c57115f9201e29480108fff07545548175039a00245a240bd817a0b1c38e40bd817a1b4a36fc3a90e2d02f605e83b50ffe1b7a400c41f0c491ffe1fe855d0f9a1c440e581d10e2622dc0fd83ab076e1c7c38b837d07ee0e4448d8061094e195236fc0bd076a0ff439183ab076e1c7c5328716817b1f343898727076e1c5c36f83b50e2e1c440fd80bd0e461fc43fac3ab0e3d1fc6174837d14ca0e4c1eb8061148d02f638b81fb0e2a02f42b984a707561b8438f46df8e221c4c3e687150ac21c8c1da87ef017b1a6405e86de8fdf1c4c3e681fb0ae6129c1d5879f0e3d1fb638e8be50e1d1fae1d4871e8fc30df42a88a4e8f9b1f343efc7170fb70edc3694417882a105c1fe85c906e211223d7c4af0f5d1f3e14186428f9b0b1c38e86d30e1e08145f288cf03be0eac38f857114fa05723e3c73314ca2f6c1fd871a8f8b0dc43ff830116911f062e689128f7f07f4369413f88be04fa3dcc3f50b0a0dfc52547938ba214542f287ab053616ec3c9479d86261e723d5c5d10f3b17941674795937a0b041ba41ef8aa20df44c081ee8f2301ec1c84787849e24ec3bcc82511191db61038a688ed3081c0f58981059d1d5e043887a8e9703741ea4747840e0a544de805913451cfe0dd85d1011a05f429c473b871e0b6c40e47058aca158c0b6464586e2112a321c643056d0ce608e851c832b072c141857f03f61a3434c887f107a1fe407885b7032a1912052c699105a1fe4346887f03f62b9419c80a513110ce62bf828313f1001e09081fb02da0f142f6881d0ae60e0c00383390d32025c41681cd03a917a62e887931379))))) (q (q (q (ReplayFast.packedGroup 6 0x187c05f89b3003a1f5c1d98a5516461b7417482e50da204ac37488bf01f2115c25382e10ae61a3c337847709ae16ac5f982230f9e1b5a170c1f712f1007605c861f017e26cc2d782ad0b9224242508389086e00b443886d70dd20a0c253811901d6190c00e837106ea1f8422481110842055200ec0bf13660e0c36e83a900390466229860706da2d8c34e40c7921200b205cc6ed017e26cc2d782ad02321ba42b082eb016a15c45a786ed0aee046437480c7017e26cc17580b50ac229541be8393097a249436a81fb05c213cc05c833285d712f42b082e905d61b7434e82ff076615c4415841d08e50b8625e8561016a121c517839314aa047403083d71399046627a84df005a06ec05f81190d3a02d426082db05c20f8c36a411989ea137c01681bb09ba02fc25389b307061adc36d81190606130417086d503f608f42b985e30d32073441683e30012025a1f1c6b70db608f405f84a703f6178c0e586d709be00b440e83e317110b8609a8804823315c44d984f509be00b40dd84d7017e129c23285af055a1b7417f83b310561074170860b178218c436a8705026a257c102818304aa0464551463189be00b426b84a70d6e1b6c0fd823d0bc620740e5811d07c61b5c0c4825b0da1182e05f84a709ea1b741d9857113660bfc415841d05c2137c01686b70db6182c36a81fb047a178c40e81cb07c62c52170c6dd09be00b44d983830d6e1b6c16d847505c2182c36a81fb047a15cc2f18699082607344168bd48c1715c44d9837d0e0a04d452a83fb08c60cca27ac0bf094e115c2bb89b3178e16743f3869f0d4a07dc41e867108f211dc08e82db016a15c40f68a7d04fa2e942db82ff14c502d634e83010fae02d2264c4d7097e26ca144c4f500590796418802c83c715940f1828903c912fe2e480d8895307fc36a44918aba101c4f743598e12142c2688358827704ec016448b86960cca1b9c3b10dd10d7e264802c86731b941d887a8826f04dc016430b94be06b41208a870c16110c32c869b15c211aa146c371031b17342244131876a04c42e483b507561ce41d88737076e1cc4098828d0ae206320dec37103790a362ae83fd0e7229541be830b037b112420e8154831b15741fb837d073610744268920828315741fe8a550ad2108c276882b06161122098c3b70e620ec439b83ab0e720ed407b872d02621d0c18986970b12162c39a83fb039104c61d8873707561ce41be83b70e620ed4098873d0ac20ba4399866907f61cd425f8924826304c43a080f70e5a0ec439b83ab0e720edc39883b5092205042e8837106be01640c684d70a9906362bb87e7120a07dc3528ba50ce20ce20a0c3b507561ce41d88737076e1b84398413181ee1cb41d88737076e1cc41da81310e560cd424541318e820ec439b83ab0e720df41db8731076a050439e85610e6619a41ff83fb0de61cd4125802d097604c20a0c74101ee1cb41d8873707561ce41db8731076a12442bb85af0ba20dc4370833506be1bcc02c824b005a06f40fb85730d1e19bc406845702820dd426b803b0b3611dc146818c81ef0dcc3a180f7044612a452140f783fe1d041b98743076a0eac39c83b10e6e0edc39880f70de60ffc532873d092215cc347880d0d1a20f42bb872f0d7600b431884d709b213742cf83710376130424b8533077628aa248c4a70dc103de1b98743076e1cc41d8873707561ce407b8a650d5e1cf207bc0f706e61d0c3a081ff07621cdc1d5873906fa0ed41eb83ef07f60cbc39a86ab0ff224fc395858f0d5e15c4343873c86e707fc1d8873707561ce41db8731076a15a4211882b10460dcc37980f309220fbc1fd839d0e69124639883730de603dc1be84230ad229943c8873d0a8e129c321827d0b9a17021b9c569084620ac17983ff14ca1cf425384570ae61a3433b84910a060dcc4da85cd0b850dce0858373089512a60ff8741076e1cc41d8873707561ce41da84a914ca1cf435786f3043200b445786bb929e1b82357c7410aee07fc1db873107621cdc1d58739076a1cbc07b80f306e21b8426084a70fce15cc449864309ae136426e868d0d1e06a4143883d101a14cc32c8503091226b42d944a98e8215dc0ff83b10e6e0eac39c837d076a0f5c1f783ff07f61cd4379858f01ee167c35587f90f4a09f410ec7d5043910ae1d886d4837f06fc016424f849e00b21e9c3d708a5067e0cf85be851b093c146421b86e212bc10d426984d200b21d0c1fd0da10e564fa82690de6221c016434f92ba2cc219fc5d508550c36034889e832f0ea40cb420b905203620cbc3af0766115c2568303032e1a3434c868f0cee20b43378013061a00744498643035a0edc17f827d0db61b8c37285711056108c4b686ef0daa179c0908b72832f15cc00ec1fb03fe07dc17f820b0dc61b9436a857106fa15944158415084610740f6827508c609f4199836d07f62cfc4ca801d08a600dc2e481970ffa1bb2105c12b0da9065e0fb82ad0dc61b9436a857106fa0e844158085084607b413a82ab1322082c0cb430d895a0c320cbcb470da905be30c819882d305bc0b4851c827b065c09e42ed823e0752064c1050191030e1b882ec81430cfc1e980a104e209ac396875f00fe030c1fb80d904d60d3c5298a00869f030c20580b70c0d030e135882e81430f4c19f834f0ebe0e54128810d0142) (q (ReplayFast.packedGroup 6 0x20fc02e85730a322562367c3b50ba21dc403f87d110d60ec43d983ab0f7a1b840fe87810d9e130431187cb094e01742b986550d1e0bdc29e880d08ea1672311c5610e31185e2ed825b16fd17be1c682ef06560db42338a5708a5177e2f78aad038510fe1b0853286df090440443698dda0ec43d842dd8dba0ec43c2429f894e15cc347866f08ae11dc2d087e7066e070a09ec4a70ae61a643fc84570279063e0928457094e15cc346867700261a643fc81cd053e177c31186810c2e01dc09ec2b50c86063c0228aa680ef247c09e849280bb129c2b9868f101a08f42fc84570d1a19dc0098699105a1fe441f85ed103a076c0ea84dd05a6002402e829f087e0b74340807706d20dbc40384928e2312f455b4373894e00821a4c3730f590d1e2778332830f15541c683330b260d1c1a4825502b2061a0b1c34706960e32016c73f005902860b180a08e1f1e1c016449582c612521a6c34d00591c160b189f28de31fcc01646df8f1200b2217c42f00590f9e1f3802c8043008401643c1878200b2369cab50059052e0a5802c82ff05fc01640c5818a00b2089c11300591b2e588802c8d771df401646af933a00b20bcc17900590cc60b183308d4f23c40164697914e00b21c2c385005919d64af802c836306c401645d38ba600b2334c84b005918ee5ad802c8c6f2f5c016440d881a00b2318cb41005918b60b18af28c3f2a740164219843200b230eca610059182e486802c8bfb17f401645ff918a00b205dc0bb0059176e316802c8bb3254c01645c58c7600b20a9c153005905ce0b9802c836706cc016415b82b600b2277c4ef005914060b1850082b305640164115822a00b20c3c1870059060e0c1802c804b009401644ff89fe00b20c0c181005906260c4802c84ef058c13b427982c609e2274c4e9005913ee27d802c89f313e4016417d82fa00b212ac255005904a6094802c837706ec0164135826a00b2133c2670059096e12d802c84db09b4016426184c200b213dc16304f5143e2b486368a130a8440c44f589c217840e144f185d20cbc48283d709ae28bc334412f825e00b2114c0f303fe08a43214343848e0d0a264c423089912462ec802c88e707ec0fb83b50db21f5c2b8847312761b5a239c3b50fae0ecc36e83ad0dc611cc2b880150dda15f40fd86d9036a07dc248802d099221cc37444c989be0484353851c892315c40f6820d052a006c5a04473876a11cc37684878fae15c400a4473846216541da88b30fae1b5c2b88a20889f1e6c016437582621b520b2c16500590d8e1b884bb0a710d1627880d88613107c14642df803e1cda139c2db17d211dc28789de84df1f243d6878b0f6e17240dec3fd0aba0df40de41c98ad600520a3c4b50029050e00386d881c309bc0164015802a1b641038acd002a1b6407081430dba17541ba892682870ecc02b40ff896e21da070c9b9002b001c37780e10dae0a8416f858100ae171c2df850d002a1ba421b8b09075a1b8a00ac0070dde0a842e080150392218436e868f0cde2c1c072887d054613040a3811d0285038602b8b7104e61b5416f800701c21b4420583090ae61a6441685090dde171c4258a490b8a00b2070c2730daa072c11282df000e1bbc2c080570d6e1b6c07c83090ae6190c32a869904fa01c403287f901fe00b42e384f90b7e2a4424880e08613129400386ef0b02171c18486e90392129c36e83630d9623ac4da4309800e1bbc2e3858109e2234c21b42738abe0814401855f000e1bbc46f81df040a09cc0f642df800e1bbc0fb85c7039219d436e42738552171c0ae8272833b0dc425785da80af172402b86ef000e1b640ce82df0daa243401684370dd2048418482530dae09ac1a288870c5e1fec22786dd075e1a74371837d0aba1e42227c0070db20f8e0e2854d09ae1474493434583ee0d141f142f18f2a0bc21a2c0570dde001c36c83090b920d121f1c0570dde001c36c819d0b9207dc1f18452868b071408782bf06890f8e0e285c906ee26f41a2c20d0ed10c2602b86ef000e023436c42df9272099416f419d8cb6139c02b86ef000e1b642e481c50e420ff45fd40578b92160418483450cb6139c286861d0a62015c21c819d00760e2615485c2868b0d1427b84e70666107c1c485c908910e2627b84e70666107c2c085c90a461fa21a2c5c9068a0dc413943458b92160418488970a8a14e443e84270b82193c227430989821b742e481c885d7108c1a2878284e71b740e4c56b04e60c0c17f830303920ebc34e882b0dc50b861d786e284e70c242ff81c987520ecc21186e48383070401641c78b9a108c2ff41958aca216a078c68d107a15dc2828285144902fe0e383770a6502e62e485a8814b02941128194803b172449a4007936602fc05c861f003a1b540fd807f000e0ff40f786e90232129c07585730d321fe457286d70b0e0f9c01684c91195001e05c89b307661b740038583117e2c240e4400793661f5c1be83b30172007436a807f0c3e02fc35b80f1161207bc1c885a70dd201ec1118273094e001c01640f187661b7400e86d5017201fc0fd861f017e26cc35b86db09ce248c2d286e90446129c430800701e200b41f386d6803b02e430f80bf1366007416d80b514aa101c58488bf05c100764d980b9003a2c241fe87d7080e22fc30f82e193660df444c401d8172) (ReplayFast.packedGroup 6 0x1bd42c3807d0de6232c26b84be80fb1bdc00e870700ba1c3402780b90d1e20344c8870b05062f0c37a40778dee01dc21a805d0e1a1bdc00e8707009e02e4347880d13221c2c11188e1122d01de49686f7003a1c1c02e870d009e02e4347880d13221c2c0dc84510e0215743378699105a00a425386b902d2190c14185c90dea065c25086f302421ffa02ec1b900ba013c00e870700521bdc496870101721a3c406813d0e16114403e8076827b09040f0407780ee232c09e86f280bb0f5c02e807703e60f5c027801d0e0e00a422b84a70dee24b438086f90172232c346868f0de619dc337880d0aca085c23b829d05b60cdc0a08a5507d60c0c381866105ea05ba0f9c04f003a1c1c0148457094e1bdc49686f9076602e4347866f101a11e423b812302830cdc00c86fd0c9219841f68241150d04f62b58a4e81731bdc10b891880fb009c0a082fe80bb0efc1dc83d7009e00a400e8707094e1bdc03b805d0e16090410b87e680bb171c02e4077809e0074383892d0e02135c26f870b0aba27ba02ec92d0e02157444b84e710f1013e00e870700521bdc49687010df2013c10b89190d1a1a643478677107a1fe440681b900ee1c2c02e822304aa17e437a83970afa135c26e859f07ae125c1dd83b9134e1c342e6856b014a03ac15b843504fa06a44f486bd06da14d4281897d05e61b44013807c814b17342648607045e1c0a03ec3ab0e0501de27c81b9125a013c4f0845101710176027892d0e02159433a404f803a1c1c0148457094e1bdc37c86f303f6246434686990d1e19dc416880d0586013c11e85f900ba177c53d8aad0c3211ac24486270cfe01f419788f300ee075203ec6f703f608f435c86f912321a3c00e8707101a177c3378699105a1a3401484a7125a0f5c03e8597076619f43ff407d803a1c1c37b81fb12321a3c337802908ae129c496870103e611da02ec01d0e0e1bdc37981fb12321a3c406804f047a17e4161866f0052115c253892d0df201f402e84770b420cdc24b405d8de60b0c027807d003a1c1c37b81fb12321a3c406823d0bf21a3433b802908ae129c49686f909ba125c2358489065e186c313867f00ba01de03b813c80fb0a0437b823d03f62464347880d003a1c1c0148457125a1c042bd859f07ae0ef42fa81d30e75013e379892d0e021c2c2ae86f703f6246434c87f90df21ae405284f907ce01fc37a807d0e1a16b44f780e30ad62bac4f4827d009e0ada161c6f703f6246434c882d125a1c0403089890dea0a04385828f8aba0f9a140c6d10052007438384a70dee08f40fd86f912321a6441681db0caa14f435c87e708ea0bda13dc9050aee16d44cf83bb0ec103060778032803b007409b892d0e02158414484bd11b900760dc86f7042e1bdc00e870b048203043798029123209ec347880d125a1c04386827f0b9a09cc01382ff06e20bac325427f925a1c042a985750b1616242ce8aff09ae04cc326427b8d1e2034346883d0dee0074385824101821bcc49687010ac21be4197867907ae0eec4cf82830dea09cc5e9828e84e724b438087030f8a08ba00ec92d0632114400e421783fe1b42108c3a90e0503060dc81d1125a084413d870b0dee07ec48c8699105a1fe411c86f90d7209cc10b82b504fa1b441b780fb0ca6179c13f80c08203040413ac36f06b509ce0e8892d042209ec38586f703f6246434c882d0ff208e437c86b9056e10d4139862106de1b42139c27d05020a1c060c6f50e1a17342b580c0842f1bdc49682110e1607ec48c868f101a1a6441687f90df21ae4158821701de1b42117c3a90df5085e0d5862106de0c2a108c45103dd038e27680d8814b1d341f38b0e80fb0014052402988c21bdc01486f303f6246437c86b9096e252438684b5091e053c2e5850300fa0e6417e80e30d761bd400286d081c71bdc0fd89190d1e203434c882d0d1a20f44968701092a038c29e857710421c2c57581ef0e0d038e49687010df228e42d98417083219e4385407d8e061ebc49b40058afe0a0c0024029840a00a2027c0fd0da100a649687010aca1f4c03e82590e16008425b8223096a142440c870d042e0d7416187e10ab218d4027870708aa1bec08e84ad005101f625b84b51032111c071807d106d063e1488313018104662bb85030a2616d413e87aa81db06ec39040e18ad60b9a063c17b0fa5024627c80e10abe16942c18585018e0ccc0dd834c80eb0ed408c80750fa2024413a874304220224076411987621ecc13986a281eb047438840758642024403a870d01ea03cc42c85ad01d60ff42ae834502310246048818f04221f4403a870d045e1d6c11d833f0ee1141e1b6866489e7071425e82070a0e1eaa19ac5d107de10745b1844d0a8a179441582ff086109ce1b8856109760ba45a487330c4624943d3830109e618020c7c3b507560ec443587bd0f66063c25d8622831f0ed443583ab0f7a0ec43d98519037a1f443e5827301db21ac1da83b10f660eac3de86e10f9607f4253878101da15cc32a870d0d321a3c19a882d101a1dc40ed85f9031d09ce43583b507621ecc1d587bd0dc2115c253851906e207f403080690e1a0cd41ff87710c0e11241c785731126032420e868f035219bc139451987621ecc1d587bd06fa21ac1da86e103fa1e0403f85d10fa21dc4367806100d2296c38687cb094e))) (q (ReplayFast.packedGroup 6 0xd0c03383ad08460b742b9863f0b9a0a341b884a5008e03ac15d82b7035209f402f86ac80cf18ac03340f58e5a2b4c3b740c780f2005a062c24d04ca15941be8571118e20ac0ef8afd083a118c2c940bd86e20bea039c073113d02e61338016814308e412280a1002d029610c801681270ffc00b407580ea1bba03bc19d0c0d013e08680168053129c24c401d846e224200bc01d002e01dc37a8029040e1c3a014c0770dea0a2c00e4017809e029400b870700522464347880d0d3220b449687010be61bcc2b28092809f01dc37a804f0e1a005c383802912321a3c406801d0446094c12788950e1501de00b87070052246434c882d003a0ab403b870b072a029600e870b0baa24b4380855d014a16942d384e715d5029600e870b0baa24b43808583176a2bac52c409392d6007203bc6b90df200a448c8699105a1a3c40680170e0e013c386807d0de601dc44a8135012501de027870d0052246435c86f90d3220b4347880d002e1c1c03e86f3003a24b43808223046a01da049c92d0e021ae437c802912321a64416868f101a005c383804f0e1a01f43798565003a225430e407d8462072c53887c308e2178a027c0170e0e00a448c868f101a1a64416868d0df21ae402780930de601f400e856b1441024e504801c80fb1bd403e823114e215f42ce867d0bbd01f600b87070052246434c882d003a24b4380870b00fa2bac0e7860b110e1bca03ec581125a1c042ae801d0b9e005c383802912321a6441686af09ce221c18886f280bf15a4589405d8b9e0dc425c84b10c49013e00e804f052e081c05e404f838a007200bc92d0e02007415680170e16013c574805d13ea07bc379405d802e1c2c4968701009e2ba418c856108ca27f42d5404f802e1c2c2758319125a1c042b0802912321a64416801d0baa11042d288b90de6088c37a81cb01ea0752025c25101b1005e49687010ac200740dc8017009e17440df8289026e0314025404f80522464347880d009e11ec37a8017003a0174482870d0ad6175a027c02912321a3c4068699105a1be435c805d009e1bcc049805f0b3e23cc17684f480bf1ae437c892d005224640dc84e109b6013c379805f0dea017426b80170e021584347880d07ae125c1dc83bb014a02e4386807d0df60ea4381837d17a6087205cc01d0ba224b438085d70b1a1e0c2a7870317f208ba052c02912321a3441e801d04fa0a444cf870c812700a448c8699105a14a4368405f8d1e203434c882d14e2261c1168167023e125c0498000809f005c4ba801c802f06e4496870100522464347880d003a0ab4111801702f615f42cf83d704e6299449b4017802e06e44968701009e1c3402f82e90df60bfc013821080bf1bcc49687010ac200a448c868f101a0074052824f0dea017c3e140a58de6088c496870100522464347880d0d3220b4052859d0b4214f41eb81d700c20e3a052c1b9003a013c38683130b2a09e42c682910f061c0c111802912321a3c40686f30d3220b426b80a511e6250c08e89c8814b007418983d7014a0ea416283630df5013e111892d0e02158401489190d1e203419783d7009e295438183a90df601f625d84f0809f00a448c868f101a088c19783d70de624b438085610d3220b400e82e90df6013c12786f5102a01844638210809f24b438082e90df600a448c868f101a088c0dc85950ac21be413c867902c20ee457f83a908b61c0c018c37d1355005e0dc892d00522464347880d0d1a20f400e86f9002e1c342bb804f04460cbc48284d700621bcc05c824f00fa19e2018c02912321a3c40680170e1a013c11180311209013e49687010ac200744b380170e1a15dc0dc892d00522464347880d0d1a20f400e86f90de602e40278247065e241433c84d700fb0eec2d983670a060f22027c04f125a1c0403e837f078101f625a892d102e1c02027c55500fa1bcc05c8591009d01f64b4801c802f12d40dc801d00fa063c37a80b90de6005c11a8a30802f06e400e84b500fa063c05c86f3062600a448c868f101a09fc00b85e5141902e637a892d0e02158401489190d1e203434c882d14e21f0c08e84d70dd501f649687010ac200a448c868f101a088c03e80b90aea16342c585890b3a1bd457f805e817311bc00e407d8446007401489190d1e2034379827f08dd012e0df81890ba612f454d81e5090a012c2e7843e80ef0824217405d803a088c12389750de5013e49687010ac212d422c8367027e0b5c35e40298da20ed400e81f700521c3451e8297038a1e72014c01d0ba200a4385805d00ee1c1c02786a50ce21a7c41e84df125a1c0400e83a10de615940fb86d1038a01f44a0811d0a3a12d425b814f02320f24109850080fb00740e2892d0e0207dc1d086f30aca1f4c0ef8145076e130437d4077803a0e8456a86f280bb00741d086f303ee24b438089eb085d013e26f892d0e0200741d086f30aca07dc156847b018d00a64968701003a0e84379856503ee215a00ec6f7042e1bdc00e870700ba1c3402780b90d1e20344c8870b037217240148699105a1a3441e892d0e0201dc2db88fb0aea15fc30986f50446096441086f280ef017438681b900ee03ac37b801d0e0e013c05c868f101a264438585c9125a114420a844c805306e437b801d0e0e0174386804f01721a3c40689910e1600a449687010506) (q (ReplayFast.packedGroup 6 0x1a6434787f9101a24fc482875f09ae25945ca836705fe031203dc573094a0522029c0370f1e1a74508837d076a07f4029878b0ac21174407838d022e05843a481cb0462205432a85eb094a1a943e184d71251014e0fe81d1006e1e3c34e8571005628441be83b508ca2d8c1778547071e0184029807b10560bfc04f8573031e129406e8332813f1a64347882d101a20542f9819480f31a741da839c80a70184508856506ea07f42b0878b0a8e1a742b880370f1e00ac1be83b5082a108c20e8075066615dc0b7868d0d321a3c41e882d101a16dc40a85f304fa1d242ed815b0faa088201bc02b0d3a28441be83b507fa15745b18319101d00ae1da832b0056061c3af816703fe284434e837d076a05a43c583fb0ee61b0401b804d06ea08f41b684670896173428c80eb0192120c2b8882b05fe118410c81530e92046c08e8862809b159403c88c6806f1a74508837d030e1d7c0b383b507f600dc0268565071a0cf40c6404d8d3a28441da8037004e0bfc1be83fb0f22151c0e34037830e1d7c00b869d14220df40b38689076a0fec03a836d0896035c0888053009a067c27d803706ea083c04f40378092014c01b80d707f6159409788c7055604542b881dd03d9067e508869d06fa0ed40b4878b030e1d7c12181ff0ee61b04241894f06ea08141d1418794220ed434e83fb030d065610c8748830f0db42e88453021e05ee103820c82cf0ed41958167005700ac3c74167876a1a74508837d07f60cac0bd83750aca058c4638079002e090c0b3417b876a1a74211807503fe109420a8a1106fa05a43c587730d82074411e8483030e17fc04fc7490d8228441da81690f161dcc1ba848303fe0fec19581590432005c03d809f02f60e3c110863704fa047445141878aee269c0e5883d1221059e21180750aee07fc1be81690f160fec2b288c700f2005c079816709be253c3d0416787f615944638079002e0df421180750b2a10940b4878b065a17fc09a812f030e1d240b38283094e08a20b4c56102d103763c586dd06fa15c43b986c106560fbc20e83d5066a2d8c0b3839f01ba1d7c218837510fa120c01d837708962654365401d82f61b741da83d707de0fec199801d0ebe090c19786a50d22063e343816e803b1b741da83ef07f60ccc1eb817b003a1d24145868702de1a3c406832f0446092c05d416f8ae62f2c0a7401d8dba0074355882d12ba05ba0bdc6dd076a25ec25183d707de0ffc19980170b1e1d2400e86ab0ff220b449f895d0ebe05be1ba8203149905a61fd893c82cf1594373415588be0cbc00e81550b1e1d220aac249032a0dd202ec3b50626017421181551422009c17f8167027a0c4c02a844d0536179428d85c282cf162428b850e82ab0ed402e8313053101760aa869d076a0c2402e415581be0ed41f7805d8d3a0ed402e413d87de04661fd8332822f01840348093118d04361d583b7076a0ec43a787550e921d443998a6507f60ccc22d84e517f1042e2138388813b0ddc085845280cf019c04e8a1100ad019e01583f10b920dc412e85c90046019c0e2808d05e21da2035c06b00d21cda04ec5c900560fc42c28023127222ec2ae807b10d9008e2e4802b07e210dc0118585013a157430987b910da1814303409d80ae027406fc3b10cb903661d5876681ab0edc3af40ad92021d9204ec09d00560fc420e858507020f542b885c9089a11241cd80c9015a0dc417f85130b52169c2968116813b00ac1f8841d0b0a0e041ea85c9089a035422680550221008e2e4802b07e2161401180d9083a0e041ea8571013a021406f409d8abe128404e40d98b92015c06c83b1003d03662e4802b07e216142af85a700461a741b88607089221b421081dd03be044401b889c816f12dc0a2402b918600ac2e480b706660db406c84b70a71036605b83330cb617240db836d05720d5a05bc02b096e00ac08c835880df134417e402b8b9200ac21b855b0822196a015c0670b9202dc1b8802b0abe01bc1fe860702aa11240de88cc80df00ac2e4810d003d00ae05b806700ea00ac2e4813d065a139c105804b00de16a4202801701b204f427385c901da02da037c5c901da019c03a804b0b9204343b280950e6e097c03783c4827b02dc1b880670b920ccc27b84c10341036608687650e6e05b403483c4816f019c03a802b0b9205a4199865b09ee16a40b3813d0aba03642aa816f0bde231c1ab80b70f2105be0158169066613dc2e4865b0b5209c40b741678056019c03a838302cd05be1b684f700ce196c2e483570892036c43e81a5022105a603380750b920cb4273820b027a059e16386a082831724202863a827b1d94508816c821b0ec402b404b8ed60b1c3d6402b8b9200ac27385830096015c0868a10823317241b884af091904360e2872080572edc03385c9066610041b68997038a14e429a84b7005626da033c5810b920464071810d08020db44cb8357027a019c0a080db0846126401d8301062e0b741d48338828314540cf8534827b04642c085c900aa198c4f7411989ee043608685810b920ccc20f83f100aa15ac31c410d8b021724286810d0fd1025604a8764821b139c28685c9084e23d421384e70b02172421c837713de00ec2a485450345019e2e484f7080214d41ab8997033e10b202fc62d070600fc03a86b70db61bb40fd840f075e) (ReplayFast.packedGroup 6 0x15dc0d682bb0c7a18fc50880df107a20341b887990b3e19e426b83bb0b66140c2998099836e21f45de80c901321094074406b812e033400380fb007a1b0c3ba803503a207fc2d780a300d60eac508807b06e202ec0d682bb114a18fc08f862b101a2b1429487990cb22a1c19d8682817712f414481370376174c2998a9b0306056c10a40258c2e096c2ec401183fe15dc3f385730d1e20342cf833b0d3220b405d82870bce0f44008836f0cbe19ec449802501e60faa05dc57703fe15cc347880d0b3e1a6441687f90d1a20f4321827b0f4a03bc08040a1855a025c2ca85af05be10cc0108044806b025c39b80cd000e07fc2bb84bd006a02843f340358e6e04e416f8563006a1bac29081ae806b1cdc2b182ad012e16542d782df097a11fc09c843309561e140ae8227007200d4501842101761ea42b88381177a0e7a05dc3ab000d028626b8b94812f1ec4036c067076a001a022c06d008a1eb400380010e6e1d3c11582830eea1b0c1b985730c861a6407880fb01de1fe40198ad6808b16540368007055a02543a7857f0456055c2cf85af08660a0c3ba86c308ca09ec35a86b30ff220b434889dd15ae0adc2b981a9008a022450884a5006626241b8818b0e6e14cc1b0835e80db07dc0ff816d037629a2031c2ad09ae0a241cb816d03fe055a010c2df0b9a01d403387b10aee008426b85210a560a2436f87ad02da07fc03186a50d2215cc50880df094e107424d40638b3a090c227402185be173403a80070e6e095416f85cd03fe00842b98a1101be12941b881bb026a14cc0c4818102b6085409d84fd0435008650880670f620b7c2e680750aee1cdc347880d06e2213c0b681ff0432005c121859d0b3e095434c87f90b32086400b80f30f4a0aec13e81a9098204d401080bb0a6608540c040298b9a01d2012c31d064a138a008c1f904ea00ca005c5610e660ba425d892506660b5c2ab816880030ed400081f907620edc1d580a1003900060fc823d076a0edc1d5801d0002135c26f84dd09b20dc40318573094a129c00586ab0d6a00a40dd80750aee05c41978011050e0eec328401186e202f42998a2b00e9002e0fc80630ae6129c25283b1076a0eac1db801d0002002c008837109b2137426f84d7047a1fe441685290fba076c485814d079e022400b83b9057606a4299850b066600940654063876207e41da83ab076e0074000800b0022136426e823d0d1a1a64347883d0ff220b4337880d0a521f740ed81d50ffe23cc34081c3079e022425380c507760aec2d981a9017a01d2005c0d3094e115c00988390ae500061da8063075600042ba85770afa01d40e387c105421d42000c3b100c60eac1db801d01a607e411e859d0fce1aac3fc882d0a521f7400580290d0201d4036819306ca0c94000406d847a07e42ce86ab105a002c29487dd0d4a19c42f887f90d3e20f435480630b6a16cc1428001078601b404b40298052173405e810b10f9034e36186e10d89002e29f853b03aa11a43f3400183f208f43fc8653056e09f4416852900c60ec400581d900020dec04b807501a615d41da87c081a7150c2ce40978aee1a14488400b83f208f43fc8653057606a415b882d0a5217c4340866700c60ec429e859d0fce1a7c35286a9095a20f433883b5003a02f403a82870bce0b8c02180410b660d9418f800a80db1a040fc852907620c7419280c50b6a0a1414385e70ca60aec02180410017025c092806d0012002a04bc097001e11f40e9808a818b064c1b2406383f208f425384570fce15cc29e868d0d321a3c32a8677105a203403180130fba0a7a008c1f9047a11c42b98699105a14a4347880d0d1a20f433b846d09b2137426b83b7003a0dc4092812107620eac05081bb098203b429985cd0a0601d42bb80f10b6a0cbc2d9828700220eec249865081431dd43bb86e106e220fc25385730d1a1a3c33b866f0376130416a88a105b1027e211807480f7159c3d440798aba088c050807f0836089417c40778aca1a5a02ec9bd057a0ddc29c40598406174436340538d4a2eb2026c5d100ed00961728024806f0fe400b402b901a1e62012c409004a0daa013c3d707fe0cbc1218016803b0ed4508869d06fa00ac01b878f004e0f5c1f783ff0666005c00e837503fa01a41248a47158a1d24347858f0ae2063a00ec02b076a284401383ef066600742b081390e21007634e8571009a1d7c02e8075076a284401383ff002e00dc3c7869d06fa014c2b2838b06ea07f400e4053809a1d7c02e8075076a284401383ff002e00ac1f7833307ae00dc3c7869d06fa014c0aa813f0d5620b41a783750256118a029c78b006e1e3c026875f00ba01d41da8a11004e0ffc00b83d70d3a0bfc5e5882b082a109421e843b00a60dd4101893b02ca01643a48233112a0b3c34f827d15bd014e0fe80690492034c2b9404d876a2844013802b07de0ccc026807900e901361da8a110d3a00dc3c7802707ae00ac1f7833307fe005c026824303fe0cbc35286910ae205ba026c24303fe0df40268075065e1aac3fc8571127e2f6c3a4404d8ac20df4336402780561a7450883b5009a01d40138b2105fe071a026c69d0056284402983750aca2d8c02681ff15aa1d7a026c0370f1e0ed4508869d00a60dd4026801706fa15941c6802b16c615c457e81610e9208dc09985af00f6)))) (q (q (ReplayFast.packedGroup 6 0x8e1638020802300fc010400f80421d92002c0c9002d000e20f8074800300041d88021076e0ed4005801c80030ec401081f9055a000c00b8005001e000409083b507fe008c1db83ab0f1e1eec18386e0801f0ed40018017076200841ff80330eaa00e40078005007a06ac0d681a9055a008c3e4877b0d92000c0fc83b100e2179c2bb801106de129431485eb107a1a9433c8905065e0eec26b83b70b661e2c281819a801f001401e81ab035a06a415680230f921dec364800303f201c402086ff01de0404315882d0d1e003a020c03d03520ab401187c903f201c432087f90d22003e2b983b7001e12943c5807506e205c201ec2ad00461f243bd86c9000a07e4038803d14be18fc406800f00ea02ec482403d855a008c3e480330eaa1dec36480050006005c1d8802103f201c4021803d06de18a42f5862b107a1a94347804080870ab401187c90ef6001400183b1004207e4038863d0c7e190441e880d0d2201062b983b70756003c252878b0f6e01d41b8837d0cf224141978577004e0eec26b80b2807b0ec401083ff0d920aec07d85e7007301d4509858d01c202742b582a280670ed41d587b7076200841be800f004e0edc43e803904dd009e2b88085084a0e7a007c3ab0f6e0edc3c583b50762010a002c3b507620084002807f00f50016001801700ea003c1da8027028200041d8802103f21b343bf8005076e15cc1d5878f094e00ca013c003002e003c00080af00060ed40a08016801f0ed40018017004e1f240dd800f00731dec364807503f201c400282830ae60edc00e84a506e205c404b882d01122622013c3b1004201e41fb803c801f08643aa400387620084007806901020edc1da83ab003a000c364877b00e201d4107875500821f241d880210f6e0df407980a303f207441b884c10dc206ec01c82bb0c7e20340138790810301a41d8802100fe0ed403d407f876200842c0807880d30ec40348595001e0ed41db83ab04dd01a6007877b0d9203cc03481f9076201c43e483b5076e0eac00e87b7008601d403f86ab120a2a1c32c832f06760f3c1b785eb0c821bfc15d81ad0cad01fe0fc80710ff220b437f82bb12e614a4143811f0049010e03f8020801f00040798069076200840fc8071001e229445683ab112604841db83b5003a0034253804100671b843dd400f800201a41d88021055a0edc1da83ab003a003c1e286e100461eea007c3b7003a0eac1da800101e601a41d8802103f201c415680230f761b343bf807b0dc201d425386550c8615cc0e68191050e1a64019882d0be2010c4b9808b024a003a020c3b10042161c03c4003800600f61db878a80071edc2ae87c9076a1dec36480f300d2152c2a281f900e20dc4370807f00ea15dc0dd84c10072229415d863d0c7e190441e862b101a2b143018529120a19643b085dd0b66000c20a8081011500e603a80f3012e0a1c038820f0aee028c0fc82ad032200cc01e80410086020c35586b5120a1964197802709ae0cec3b083270a6616cc261808f082a00e4088844a810701a441685f10c1e14a404580ab014e020c1ee8608812f01c437f87f902e100c601887b680f70edc00e800b076e0eac00e807b0f6e01fe211839d0b9a0a34233835280f700043dd8423073a1734146846707de1e8a03cc07907ea13e42ae807a80f3157403c833309fe101c03dc07f0b4501e61478079002e01ec03a8007041e0f6c086407b89de038c1da81c880f31574369840d068d01c603d807500e208ec00b8095000e0ec403c407b80e2089411d801700f6088c11c80970fb219a204bc58309de20cc04ac06b00cd01ee11d801704720862038c23b002e08e415682191429019603880650d0501ae1d68020806b07ec25440258bc21882010cb71004a008403a80350b1a15ac15084bd0b9a27a407085c110fa107c2838a0280c7096c00b4035804201d41568034808b095c00b40358b9a0252015c1db16a60752012c6e3004a1ec41da8066804b1eb400082df004201d41da85cc80430ab42d780970b2a00943d6816d00020b7c219802b00420284031874e8057025c012816d0f5a07fc12084d3129e12b43c287af01bd00960158007076a0092015c097019a001c01a81ff0aee0a141d58a1100f6141435a86b10ff2203456b87a50f3206a40d5801709ae011409b85fd12b61712012c6c30eea025c0668007006a1194035802b004a02f431f8098817b15dc406859f04f61ad43fc80998dfe030456b40258d86025c066800703fe01ac01581bb026e0a2402284bd0aee09f41438025088600cc00b866b075603cc15d8a110c7a18fc1b8883d101a14cc32c850315b500ae3618775012e03340038035097a07fc2bb802b04fa0a0c14385e70e9e110c1b786290bd620f435287990b3e135c34d83bb1422037c32c85b306e2005c2818533017e0262015c035012e033400387750d8602f431f80bb005502f63618775012e03340038035097a07fc37f8ad70f4a03bc08081a9105a05c41b88a108177136c27081ff0aee18f431f883d0c5620344cf836f0b3e0eec1e7406b806a025c066800703fe11942bb87750d8603ec03582b7102218f431f883d0c5620342da899f0b3e13141dd833b04f60dbc1e7406b84fa0a0c3a7806b002e02ec14481370376009205dc017012e033400380fb007a1dd401a84bd03fe) (q (ReplayFast.packedGroup 6 0x1b400f4017818e005c03b401f9726007c011804b0ae61a643fc820516ce224c15a82830eb21bb407980448097012c3c787c90046159404e82af050605dc1588197169619d204ec023003e012c04e82b30f1e15cc34c87f90aca1bb450280f30126031c4638156813b0274321404b803e008c04e80df0096224c0d4820517dd037e2b986990ff21a3441e86ed008a1d641418b390c86281420a80eb01261912022c0c70aca01140f4401f8f92008c25384ad003e1e3a017c02f071d02761028b66803f007c037c3b50dd9012e07986ec803f1b8437683ab0f75004600380470a6a0f1c069809c800f0f5c03384d70696001c00f801100621b343bf86110f46187c3e4804b0ede008c049814301e600cc11f84a70bda15cc321889302461a641428287035a05ac307835b015202ac02d85e08097039c033834b002200c43d184cd0996133c30887c90c3e001c26b815300ce1e3c25685730d1e19bc02583a910ce1eec0a88740809712dc26a806f0e1100c61a58011000e007c26b83d70aee166c35286910ae6037c0258007003e135c1eb85770b361a94348857300220d2c033800b01ce03d425383330ed6133c2668143000203dc1d58565006103d6019833281cf0dc400885d10961012e003801f09ae0f5c2bb859b0d4a1a442b980110696012c2e880e706e212c2073c34b003e004400384d707ae15dc2cd86a50d2215cc06fc33309ca2f2c019404b801e0ebc1d2804b0ebe0ccc2728022809717dc011804b0ec61d9c25387248023007c1f780110ba202d609d800e80230fbc00880b1828216c2008c3ef078e004400786e301be0b340bd4011803e0fbc008806702760ec437680b1028a1b52010c3b10041007e033810b016a0f1c1e583ef01de007c01080e706d1007e014810b016a0f1c1f783cb00ce007c09b80f4816b042c292851f016a0dc401486ac8217056c24584cf0215057e120813f8a8215ca085c0b506e200a408580c5027d056e1e383cb027d02d605a815b09ca0d2c1998029078e0f2c1f78137001d056e1c18140816b02d416e80b5003a0b820a9c1530f1d056604f808100e902d61f7834b016a13a419940b580ce0d2c28084cb099e02d417f81550d39055e1d487ba82ab027c040882a816b00a405a4153875e1ec20a6c01d0dd9051600f80e4828328444e5401f840a007a073c52309961484003834b09ae0f5c12185a10d561fe420780e7010203ac58d80cc82770ec40a1401f8996019c1a5801f0a0204ec19980ef0ac62e1c405413b89960d2c1a9401f803e01661308058803f0a2400f40e7808e0f1c199401f80ce132c29080070696135c1eb833307de03bc00f834913ce0da401182430142168425387e481af013c06b82d081cb13041b885d110a102d625b808900ea032c21c80e70ea5001e0fb834b00ce001c05a8033016e06ec29281af0a0102d6072813b03ee0d2c05a84e506660f2c1f7800f028204fc00889e6828312f42928950816b0394033813b000e07dc1a583d7029a02d4199850107960fbc0dd81410a3e05120a0c00f027e008c4f340b588ae129c0338149030a135c26784cb099a0dd409f85770b361a94338847702820b6c00780b502a315943f089aa827f00a409f414d8dd207fc3b540e583ee0d2c21d83c708720ccc265814d0a6e21f407380e503d5053609d84c10d3a00740a1809e82932e4c3b7413b800e07dc1eb8067038a0234111813b029209f42b7814d082a053e00e86ed0ffa0cba0a6c08d03ee001c0a482bf0bd105260e285d1059e043c0838ba515b904ee2e88148800f07dc00385d1038a04ec0a4c0bb059e1eac21e81478166032209dc007011a05f40e281f70696019c0a3850109021e3425e808d038a174409d82cf09e6043c222831502f60c020a3c067023a001c046822302fa1394019814703fa135c1eb8149065e1a94338851d111d0526033812b0e81051e37686730dd1001e08e834b00ce051c1f780930666139401984e9029205340ff8006829b1dbc3b5824b0ce5052603f802903ee133c2658075013e211a0a3c00f02832ea44f3413f80fe01d209dc9bd05260af41bb808f0a6d04de03f80bb019904ce072874a801b15742ea817509ae22e400680dd0fed04be1da86e8824f019c1da8146823f081c40c411b80ce1dba08bc081013e20d208ac4af093d044634c868f105a19bc3ff410d87de21b204dc093071d018e03181590782026c10f4099813207b207dc44d00aa03ec01d410b90fa2a2a084c4e90de104161b886070982112406d800310fa262c5f4407d8d321a3c416880d00f9028e05182768207028c0884101814609e200bc26d002d03ee082801681e3100c00b40ef87e6005a076c103002d03a6084801681c7102c00b40e184e2005a06ec26b002d035e13180168137026c00b408f8b5e023a069c5af02a101d62de8074819b170403a40cb8b7e01d2064c5c300e90316213807481830a9c03a40bf855201d205ec42900e902ee14b80748167145403a40af8a1a01d2050c49900e902762dd807481330a8403a40978b7201d2045c5c700e902262888074810b162c03a40838b1201d2040c56900e901fe2b5807480f7163403a405d85820172034c2d30df9010e1238126808308140af402f895e00ba01fc1c50a9900f60dd86a6807309a40bc4033896a053a00ec3b70039) (ReplayFast.packedGroup 6 0x4c2bb82470c1a225434f883d004600240fb84b501fd002601280530006183400489270039002635b8008804b014c1238003112a1aac4168121028606144a380d103b6003c16d80610135002602984df0242091c00188950d4a19c45c286ab105a03440ed8009070e00aa011c0030026014c1d983b50c1a006c00bc9270db9003600686e28027000c00f80130046019c02b80170edd008e009801b024e1bb400bc927002d004e001801f0026019c02b876f009e17440e2808d040e0b3c2b78017876e1e3a009c053094e000c090801b0026135c01186ed040e07f402282230e0a1d64145804b002e2342011c0dd0baa16a40718b708037000c00cc3b50285005e07680e8800702ec001401388e617b2001c06500261a2c00140138006014c011801b002e08fc07c84c10026009426f8019094e00c2012c4c1003200940078565060608fc07c8457094e00c401d81f70fae2f943f08a6b015a2fd2018c30317260142012c38316e1004e2608303047e03e445e855f011600c4007803502ba129c009889309ae06a40a685a30a62101c03b40198112018a009c23f01f2115c25388610bda224c321868d0d321a3c091816b035606b401286770c1e19bc1eb83e1002611dc2d1801905b613dc273864706f20f4403080cf014d00d60ff8042804b129c22b823f01f2218432185ed0d1a1a64347812302d619dc307866f015202ac00982d9019e016c01240318762010a011c01700a600d40188022806b0dd400080428037000c417801b006a03842af88bd0116031456385a5006e2de201ac00300a6006c00b806b01c6157445e808b0b46135c27b84e706660dd400088cb011202841d38075017a1b9200dc0170006014c03280350dda0da40a4800101fa1d041d9878f040a2d9c041801b094e01460668642803701fc00d4035806201441818b710706031c01a803b008307dc59d403b894e090426f879710c21f9c0af81230d1e15ec2bc83df00d2021a00dc041103e006c01d405180a20504007403189be037c4658374802f000c00b88bd00ca024403583b50061005e02a801680c7028441b40178dda01940018053002e12b436e84a7006b028434a87d6802f01ac00b80350766020200bc3b300f21b6c35b86dd0982005c02480e70da9005e1c180170d6e1b6c03885730d1a1a643478111105a20342ef867d0afa018a03cc38300f21b54040c6dd0982039a03cc071068215cc09f87e7024a1a3c1ef83d90a7615e40348a7e802f005c36a406380c61b5a036cbef0db9019636c8055876a000a021c07f002900c603c86d4800702ec001402781020272002c3fb06ad000e03380bf00ca000c00080050e82081403f8be50062025c04187e10216045c0138bbd0c62006c00e40318fc201ea002c005000602fc032806d005201540854005800602fc021801d0052031c2b280930c0e021403d838f12f6206c00280af0aa200c454c80ca808701940368003817e019402986ed00fe000c02186d5040a1f8403d8be5012f0264051407b8aca024c063839080a3031c467404380a6019405f86ed000601fc0fd8043107e129425680a1006600a436e849d022a15242ab81630a01000e03f80030daa159410287e101ce020c0f681f1149e29f404f8155177a18c400d899500a20c3c02380971235000e35b86db03f601ec02484a7095a00a401980030db901ee0fd80710db62c541f286dd00f613041b881bb005200140598536806300c408240bf80ce019400783b101d6017c36a83af05ba02fc10280ad03e903ae00783b1017e027c02b81bb0052036e0a080c186e2055c39040bf801e0e9419c4065805203040328055017d03064f3800e80cb00a40328093017e027c07d80c1028d02fe06c86d880cb00a403240ad817e0f32041c07f01d5019636c80ad013e0edc3af84c106e2112407780f1000e1d8c057852e809309242b980830d1e104c40681250cb217e43418065039a1952001c3710006119c1a984488007000c08c8048810b04341998be907f60e3a041c3e909ba04fa01dc0bf00750126303837101b6040c001804901ea02bc1998be909f60d4202ac09f022e0df42338083066602141f78133089a01540814083810602bc0ac40f582120704199405780ae1bb2062c55f01c2169a043c66f101a261203dc02906e2011c22980c5000603c40038333015e1bc2029c12f00f6081c029828b038a021a029c07b0dd2052c3e4813702b603d439e815104920d3c2f58053007d04de0a9876b017702ec103813682bb02842fd415b803a1ba20abc03108910546097815082a703d40a9415180f6013c37483b10f5a024c2e88607003901ee07a873d02a21daa031c07b00c5054e39e815180021ba20a6c58514d9052e09780668263052c191813080230044229413780fe07b2074c0e9007504c616482cb0366179207ac0f50691042e03f8a4e81eb1ba407a83ab0f6d03d61da837d02560074079c02702b903ae06081ec81cf04d42b282050cea2a3c0d8817313ee29f2048c08b0121037e04480a1096e20da066c78f04fa1bb41b480010e8225b42a7807f1112007a04ec09f019901de057833280db0004098404b8ef227c2022c7c90ae61a64416801f0d9a01140258111128e1bb2025c76f040e04840df811d16021e3a022c3030299007e00f806d00471d0400086ec803f))) (q (q (ReplayFast.packedGroup 5 0x1adc36a84910092129c0ce40158762015a009c003000202d2006c3b1001d000600a84c1000600340a180050026000407383748027004c0068003002a005c06c8142802f00141be8017026a03ca00bc0030286019c00b800101ed005e02986e1094e000c002875d0d7e1cb40c280490ae601f40528744802b000c006801d028500362e880050376000c0098577002a003401f80e50182135c00384e90a061054026808f0b66069c3588113101a0dd41248904802b001400a817f003a1b5200ac013003a1b7400a83a90dc9005600285d100a61b74256801503ee005c17f808d0446000c033837d0ae20e6c20a832904fa0afc4de814f06ee0f4a00bc08d037612dc08f80b702fa017200ac6b70db6000c00280530ae6012403e8b148027000c00f811b00ce1bb403380050ba2081c1db878f06e2130401f802d000e187c5d284210891004625381b4801300e400a40058022007401280050ba200240e8801305be1594018400d8ba2013c0498606800b004400e80050006004402980250012004c007800d0dc2005c12588950d561fe406c81ff0f69005e00680250026003c0048093018e00bc03d400d8012004c0078565000a000c0088053094e0034125889509a61a941d581ff0ce2008c3b3400d8026003c0048565000a031c00681e880270ec4008c02500261744156800903a208240e280d700220b7c2b280310dba22040018053000a092c44a86a5095a134c338869f0cee137c00481d108ae11dc1828199040218543194011804a0024009820900a6001400185d1038a035c12588950d3e20f42bb8383075e1b7407285030b66105406d4005804a000c00f811b001222040128003003e046c004801710a60c6c01882ff000a004408387570bc900460048025041217440e282cf137a0a541bb8010800b1f842e880670ae220ac0bd841d021e04ac00284630f4500c601285d100ce0024001837101ca00fc0a283310996181c2248be9020e295406940178762005a012c009076a0092015c9270f09009600d81c504120ecc0364023840a1f842b8802303ce0e4c08e82db1081008e1028ba703c5005e004801311ce1bb2009c143000500360298003044601044a7400986ea003400480530006005c2ca860d002602341aa810080270614009401780120034001801f0236015c0fe8053061a0edc31787fb0242019c3c783e300a5004e00180530c1a00cc12288950d5620b409080d100e6076c16d800f00c204f41c7400d86ea0034029800307660ed43068017003100362398003001209140298121075a00640378127094e15cc34c868f105a19bc1868693001900261ba800300a6) (ReplayFast.packedGroup 4 0x3400586d9002a000406a4015801620ba009c00b0286003400581430026000400e401380160062008c09f004e03242a985270a4a004a001c00305fe1a740aa80b08017081c00881c5003d000e06f800b000602d2005c0df0046005400540238006050a005c023003900060058000804b21cc00040238ada000200fc9510001006e01e8000802f174c0004015825a0002009c4850001004625e8000801304e400040058ac60002001c001124e081c2594001802a001400080030032002423980008013000400483b5090d0026000800900a60ed41d987d70dda1adc36e8011009100160098017001e001439b826100122e1c1c24017802e000400283b502fe1b52004c009002f006c00040098012005600083b50db5002600483b50001002600280090006005402980050026000437186b70dda129c0bf86d5162a131c0e584730bc5005600281bf040e04a405b4013875a000600b8001002600540074017800604ec0098015809e001405c85d10549004e00a80010026005c39b81fd0dc5004e00a800100ce1ec43ba86c30026014c00b87370092129c256802a802f004c0028058802b004c0028059002a004c002801703ee0ebc00f83b10ba204c436a8491007e041c0be8ba4803f1b740fe8730802f0ec400080150282004c00280530db6)) (q (ReplayFast.packedGroup 1 0x1c8432780090021000e005800d000202540358021001e10ac02f801300520052000c017002600040014017804a1a2a00ac0170186006a006c00b0db2) (ReplayFast.packedGroup 0 0x58003000a004c000800f16e2103c058809f00520dc40238449000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459455 : (runProg 6 (evenMask 217) (s2459455,get4 s2459455 0) p2459455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h60 h64 h76 h81 h84 h91 h120
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2459455 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1415 u20 20) u27 27),Z2369,Z3424⟩,⟨Z493,Z1556,Z2586,Z3821⟩,⟨Z780,(R (R Z1817 u67 67) u97 97),Z2804,Z3971⟩,⟨Z1124,(R u121 Z2102 121),(R u121 Z3132 121),Z4101⟩⟩,⟨⟨Z287,(R Z1499 u89 89),Z2412,Z3546⟩,⟨(R (R Z651 u69 69) u73 73),(R u91 Z1592 91),(R Z2644 u83 83),Z3874⟩,⟨Z882,(R u37 Z1879 37),(R u120 Z2887 120),Z4010⟩,⟨(R u71 Z1165 71),(R Z2220 u108 108),(R (R Z3184 u58 58) u64 64),Z4128⟩⟩,⟨⟨(R u7 Z337 7),Z1515,Z2470,Z3616⟩,⟨Z701,Z1636,(R u120 (R u84 Z2692 84) 120),Z3915⟩,⟨(R u84 Z1016 84),(R u101 Z1934 101),(R u57 Z2928 57),Z4032⟩,⟨(R u120 Z1224 120),(R u37 Z2285 37),Z3260,Z4148⟩⟩,⟨⟨Z440,Z1537,(R u121 (R u81 Z2529 81) 121),Z3745⟩,⟨(R u71 Z746 71),Z1728,Z2773,(R Z3950 u76 76)⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2980 121),Z4068⟩,⟨(R Z1335 u89 89),Z2344,Z3321,(R Z1335 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1431 84),Z2373,Z3443⟩,⟨(R u44 Z559 44),Z1568,Z2591,Z3837⟩,⟨Z798,Z1841,(R Z2830 u56 56),Z3975⟩,⟨Z1128,(R Z2142 u58 58),(R u121 Z3142 121),Z4107⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1503,Z2420,Z3563⟩,⟨Z676,(R u91 Z1598 91),Z2650,Z3878⟩,⟨(R u84 (R u81 Z891 81) 84),(R u101 Z1889 101),(R u120 Z2894 120),Z4016⟩,⟨Z1182,(R u60 (R u44 Z2231 44) 60),Z3208,Z4132⟩⟩,⟨⟨(R u71 Z362 71),Z1519,(R Z2482 u108 108),Z3635⟩,⟨(R u7 Z707 7),Z1654,(R u37 Z2716 37),Z3927⟩,⟨(R u84 (R Z1020 u83 83) 84),(R u101 Z1938 101),(R u121 Z2932 121),Z4053⟩,⟨(R u120 Z1228 120),(R u101 Z2307 101),Z3293,Z4156⟩⟩,⟨⟨Z452,Z1541,Z2545,Z3756⟩,⟨Z754,Z1752,(R u120 Z2783 120),(R Z3954 u76 76)⟩,⟨Z1087,Z2048,(R u121 Z3037 121),Z4072⟩,⟨(R Z1339 u89 89),Z2349,Z3328,(R Z1339 u89 89)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1471,Z2380,Z3469⟩,⟨Z609,Z1583,(R Z2615 u59 59),Z3860⟩,⟨(R Z805 u76 76),Z1856,(R u120 Z2837 120),Z4001⟩,⟨(R u7 Z1137 7),(R Z2166 u108 108),(R u121 Z3150 121),Z4113⟩⟩,⟨⟨(R u7 Z316 7),Z1507,Z2434,Z3570⟩,⟨Z687,Z1614,Z2676,Z3882⟩,⟨(R u81 Z897 81),(R u101 Z1901 101),(R u120 Z2907 120),Z4022⟩,⟨(R u84 Z1209 84),(R u60 (R u44 Z2239 44) 60),Z3231,Z4138⟩⟩,⟨⟨(R u71 Z367 71),Z1529,(R Z2486 u108 108),Z3663⟩,⟨(R u7 Z720 7),Z1658,(R u101 Z2742 101),(R Z3939 u76 76)⟩,⟨(R (R Z1046 u5 5) u17 17),Z1957,(R u121 Z2937 121),Z4057⟩,⟨Z1288,(R u101 Z2316 101),Z3300,Z4167⟩⟩,⟨⟨Z457,Z1545,Z2554,Z3778⟩,⟨Z768,(R (R Z1763 u66 66) u97 97),(R u120 Z2790 120),Z3961⟩,⟨Z1102,(R u120 Z2054 120),(R u121 (R u91 Z3041 91) 121),Z4078⟩,⟨(R u91 (R (R Z1391 u83 83) u89 89) 91),Z2358,Z3339,(R u91 (R (R Z1391 u83 83) u89 89) 91)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z1494 u89 89),Z2394,Z3501⟩,⟨Z628,Z1588,Z2637,Z3864⟩,⟨(R u81 (R u65 Z856 65) 81),(R Z1870 u108 108),Z2847,Z4006⟩,⟨(R u7 Z1148 7),Z2170,Z3178,Z4117⟩⟩,⟨⟨(R u71 Z330 71),Z1511,Z2463,Z3596⟩,⟨Z697,(R Z1630 u64 64),(R u84 Z2683 84),Z3897⟩,⟨(R u84 Z905 84),(R u37 Z1911 37),(R u120 Z2911 120),Z4026⟩,⟨(R u84 Z1219 84),Z2276,Z3241,Z4142⟩⟩,⟨⟨Z386,Z1533,(R u121 Z2516 121),Z3691⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1678 1) 37),Z2758,(R Z3945 u76 76)⟩,⟨(R u81 Z1054 81),(R u37 (R u7 Z1974 7) 37),(R u121 (R Z2945 u89 89) 121),Z4063⟩,⟨(R Z1312 u58 58),Z2332,(R u120 Z3310 120),(R Z1312 u58 58)⟩⟩,⟨⟨Z485,Z1551,(R Z2563 u58 58),Z3787⟩,⟨Z774,Z1791,(R u120 Z2794 120),Z3966⟩,⟨Z1112,Z2059,(R u57 Z3110 57),Z4089⟩,⟨Z1406,Z2365,Z3385,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u91 Z1421 91),Z2370,Z3434⟩,⟨(R Z519 u27 27),Z1557,Z2588,Z3830⟩,⟨Z787,Z1818,Z2806,Z3972⟩,⟨Z1125,Z2117,(R u121 Z3136 121),Z4103⟩⟩,⟨⟨Z289,Z1500,Z2414,Z3547⟩,⟨Z652,Z1594,(R Z2645 u83 83),Z3875⟩,⟨Z883,(R u37 Z1880 37),(R u120 Z2888 120),Z4011⟩,⟨(R u71 Z1169 71),(R Z2221 u108 108),Z3205,Z4129⟩⟩,⟨⟨(R u7 Z340 7),Z1516,Z2475,Z3619⟩,⟨Z702,Z1642,Z2700,Z3921⟩,⟨(R u84 (R Z1017 u83 83) 84),(R u101 Z1935 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4033⟩,⟨(R u84 Z1225 84),(R u37 Z2287 37),Z3261,Z4151⟩⟩,⟨⟨Z443,Z1538,(R u121 (R u81 Z2532 81) 121),Z3746⟩,⟨(R u71 Z748 71),Z1734,(R Z2776 u56 56),(R Z3951 u76 76)⟩,⟨Z1076,Z2011,(R u121 Z2981 121),Z4069⟩,⟨(R Z1336 u89 89),Z2345,Z3322,(R Z1336 u89 89)⟩⟩⟩,⟨⟨⟨Z61,Z1447,Z2374,Z3445⟩,⟨Z567,(R u91 Z1580 91),Z2592,Z3854⟩,⟨Z799,Z1845,(R u120 Z2833 120),Z3978⟩,⟨Z1129,Z2162,(R u121 Z3143 121),Z4108⟩⟩,⟨⟨(R u7 Z304 7),Z1504,Z2427,Z3564⟩,⟨Z678,Z1603,(R u60 Z2655 60),Z3879⟩,⟨(R u84 (R u81 Z892 81) 84),(R u101 Z1891 101),(R u120 Z2896 120),Z4018⟩,⟨Z1184,(R u60 (R u44 Z2233 44) 60),Z3209,Z4133⟩⟩,⟨⟨(R u71 Z364 71),Z1520,(R Z2483 u108 108),Z3644⟩,⟨(R u7 Z713 7),Z1655,(R u101 Z2729 101),Z3929⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u101 Z1939 101),(R u121 Z2933 121),Z4054⟩,⟨(R u57 Z1242 57),(R u101 Z2310 101),Z3294,Z4157⟩⟩,⟨⟨Z453,Z1542,Z2547,Z3757⟩,⟨Z758,Z1755,Z2784,(R Z3955 u76 76)⟩,⟨Z1088,(R u120 Z2049 120),(R u121 (R u91 Z3038 91) 121),Z4073⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2351,Z3333,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1472,Z2381,Z3488⟩,⟨Z618,(R u91 Z1584 91),(R Z2616 u59 59),Z3861⟩,⟨(R Z806 u76 76),Z1857,(R u120 Z2839 120),Z4002⟩,⟨(R u7 Z1139 7),(R Z2167 u108 108),Z3155,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1508,Z2435,Z3581⟩,⟨Z688,Z1620,(R u84 Z2677 84),Z3883⟩,⟨(R u81 Z899 81),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u120 Z2908 120),Z4023⟩,⟨Z1210,(R u60 (R u44 Z2240 44) 60),(R (R Z3232 u59 59) u64 64),Z4139⟩⟩,⟨⟨(R u71 Z368 71),Z1530,(R Z2487 u108 108),Z3665⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),(R u101 Z2746 101),(R Z3941 u76 76)⟩,⟨(R u81 Z1050 81),(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121),Z4058⟩,⟨Z1296,(R u101 Z2317 101),(R u120 Z3304 120),Z1296⟩⟩,⟨⟨Z459,Z1546,Z2557,Z3780⟩,⟨Z770,Z1765,(R u120 Z2791 120),Z3962⟩,⟨Z1104,Z2055,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),Z4079⟩,⟨(R u91 (R Z1392 u83 83) 91),Z2359,Z3352,(R u91 (R Z1392 u83 83) 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z1495 u89 89),Z2404,Z3506⟩,⟨Z635,Z1589,Z2641,Z3866⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),(R u37 Z1873 37),Z2850,Z4007⟩,⟨(R u7 Z1149 7),(R Z2217 u108 108),(R (R Z3179 u58 58) u64 64),Z4118⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1512,Z2464,Z3613⟩,⟨Z698,(R Z1632 u64 64),(R u120 Z2685 120),Z3901⟩,⟨Z908,(R u37 Z1913 37),(R u57 Z2923 57),Z4027⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u37 Z2278 37),Z3257,Z4145⟩⟩,⟨⟨(R u1 Z392 1),Z1534,(R u121 Z2519 121),Z3706⟩,⟨(R u71 Z740 71),Z1712,Z2762,(R Z3946 u76 76)⟩,⟨Z1058,(R u101 (R u71 Z1988 71) 101),(R u121 Z2977 121),Z4064⟩,⟨(R Z1314 u58 58),Z2335,(R Z3313 u124 124),(R Z1314 u58 58)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z1552,(R Z2565 u58 58),Z3810⟩,⟨Z775,Z1799,(R u120 Z2795 120),Z3968⟩,⟨Z1119,Z2086,(R u57 Z3111 57),Z4091⟩,⟨(R u60 Z1407 60),Z2366,Z3388,(R u60 Z1407 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u91 (R u84 Z1422 84) 91),Z2371,Z3439⟩,⟨(R u91 Z538 91),Z1562,Z2589,Z3833⟩,⟨Z788,(R u44 Z1820 44),Z2824,Z3973⟩,⟨Z1126,(R u44 Z2130 44),(R u121 Z3137 121),Z4105⟩⟩,⟨⟨Z293,Z1501,Z2415,Z3550⟩,⟨Z653,Z1595,Z2647,Z3876⟩,⟨Z884,(R u37 Z1885 37),(R u120 Z2889 120),Z4012⟩,⟨(R u71 Z1171 71),(R u60 (R u44 Z2226 44) 60),Z3206,Z4130⟩⟩,⟨⟨(R u7 Z342 7),Z1517,Z2476,Z3620⟩,⟨Z704,Z1646,(R u37 Z2703 37),Z3923⟩,⟨(R u84 (R Z1018 u83 83) 84),(R u101 Z1936 101),(R u121 Z2930 121),Z4050⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u37 Z2291 37),Z3262,Z4152⟩⟩,⟨⟨Z446,Z1539,Z2541,Z3752⟩,⟨(R u71 Z749 71),Z1749,(R u120 Z2780 120),(R Z3952 u76 76)⟩,⟨Z1080,(R Z2032 u56 56),(R u121 Z2982 121),Z4070⟩,⟨(R Z1337 u89 89),Z2346,Z3324,(R Z1337 u89 89)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1469,Z2375,Z3449⟩,⟨Z599,Z1581,Z2593,Z3858⟩,⟨Z800,Z1848,(R u120 Z2834 120),Z3979⟩,⟨(R u7 Z1132 7),(R Z2164 u108 108),(R u121 Z3144 121),Z4109⟩⟩,⟨⟨(R u7 Z306 7),Z1505,Z2430,Z3566⟩,⟨Z681,Z1606,(R u60 Z2661 60),Z3880⟩,⟨(R u84 (R u81 Z894 81) 84),(R u101 Z1892 101),(R u120 Z2897 120),Z4019⟩,⟨Z1196,(R u60 (R u44 Z2235 44) 60),Z3210,Z4134⟩⟩,⟨⟨(R u71 Z365 71),Z1527,(R Z2484 u108 108),Z3658⟩,⟨(R u7 Z714 7),Z1656,(R u101 Z2732 101),Z3935⟩,⟨(R u84 Z1022 84),(R u101 Z1940 101),(R u121 Z2935 121),Z4055⟩,⟨(R u57 Z1245 57),(R u101 Z2311 101),(R u120 Z3298 120),Z4160⟩⟩,⟨⟨Z454,Z1543,Z2548,Z3763⟩,⟨Z761,(R (R Z1760 u66 66) u97 97),Z2786,(R Z3958 u76 76)⟩,⟨Z1089,(R u120 Z2051 120),(R u121 Z3039 121),Z4074⟩,⟨(R u91 (R (R Z1389 u83 83) u89 89) 91),Z2354,Z3335,(R u91 (R (R Z1389 u83 83) u89 89) 91)⟩⟩⟩,⟨⟨⟨Z141,Z1475,Z2382,Z3498⟩,⟨(R Z621 u5 5),(R u91 Z1585 91),(R Z2618 u59 59),Z3862⟩,⟨(R u81 (R u65 Z843 65) 81),(R Z1865 u108 108),(R u120 Z2841 120),Z4003⟩,⟨(R u7 Z1145 7),Z2168,Z3158,Z4115⟩⟩,⟨⟨(R u71 Z320 71),Z1509,(R u44 Z2436 44),Z3589⟩,⟨Z689,(R Z1628 u64 64),(R u120 Z2679 120),Z3886⟩,⟨(R u84 Z901 84),Z1905,(R u120 Z2909 120),Z4024⟩,⟨(R u84 Z1213 84),(R u60 (R u44 Z2242 44) 60),(R (R Z3233 u59 59) u64 64),Z4140⟩⟩,⟨⟨(R u71 Z369 71),Z1531,Z2488,Z3666⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2748,(R Z3942 u76 76)⟩,⟨Z1051,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),Z4059⟩,⟨(R Z1310 u58 58),Z2325,(R u120 Z3305 120),(R Z1310 u58 58)⟩⟩,⟨⟨Z460,Z1547,Z2560,Z3783⟩,⟨Z771,Z1773,(R u120 Z2792 120),Z3964⟩,⟨Z1108,(R u120 Z2056 120),Z3105,Z4085⟩,⟨(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2361,Z3382,(R u91 (R (R Z1393 u83 83) u89 89) 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R Z1496 u89 89),Z2409,Z3525⟩,⟨(R (R Z646 u69 69) u73 73),(R u91 Z1590 91),(R Z2642 u83 83),Z3868⟩,⟨Z864,(R u37 Z1875 37),Z2858,Z4008⟩,⟨(R u71 Z1158 71),(R Z2218 u108 108),(R (R Z3180 u58 58) u64 64),Z4120⟩⟩,⟨⟨Z334,Z1513,Z2465,Z3614⟩,⟨Z699,Z1634,(R u120 (R u84 Z2686 84) 120),Z3907⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),(R u101 Z1932 101),(R u57 Z2925 57),Z4028⟩,⟨Z1222,(R u37 Z2281 37),Z3258,Z4146⟩⟩,⟨⟨(R u1 Z395 1),Z1535,(R u121 (R u81 Z2523 81) 121),Z3710⟩,⟨(R u71 Z742 71),Z1724,Z2770,(R Z3948 u76 76)⟩,⟨Z1064,(R u101 (R u71 Z1997 71) 101),(R u121 Z2978 121),Z4065⟩,⟨Z1326,Z2339,Z3317,Z1326⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z1553,(R Z2566 u58 58),Z3817⟩,⟨Z777,(R (R Z1813 u67 67) u97 97),Z2797,Z3969⟩,⟨Z1120,(R u121 Z2093 121),(R u57 Z3112 57),Z4093⟩,⟨(R u60 Z1410 60),Z2367,Z3390,(R u60 Z1410 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u91 (R u84 Z1425 84) 91),Z2372,Z3441⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z1563,Z2590,Z3835⟩,⟨Z794,(R u44 Z1829 44),(R Z2829 u56 56),Z3974⟩,⟨Z1127,(R u44 Z2132 44),(R u121 Z3138 121),Z4106⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1502,Z2418,Z3551⟩,⟨Z673,(R u91 Z1597 91),(R u60 Z2649 60),Z3877⟩,⟨(R (R Z887 u17 17) u20 20),(R u37 (R Z1888 u5 5) 37),(R u120 Z2892 120),Z4015⟩,⟨(R u71 Z1175 71),(R u60 (R u44 Z2229 44) 60),Z3207,Z4131⟩⟩,⟨⟨(R u71 Z361 71),Z1518,Z2477,Z3632⟩,⟨Z705,Z1653,(R u37 Z2710 37),Z3925⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u101 Z1937 101),(R u121 Z2931 121),Z4051⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u101 Z2304 101),(R u120 Z3292 120),Z4153⟩⟩,⟨⟨Z450,Z1540,Z2542,Z3753⟩,⟨(R u71 Z751 71),Z1750,(R u120 Z2781 120),(R Z3953 u76 76)⟩,⟨Z1083,(R Z2036 u56 56),(R u121 Z3036 121),Z4071⟩,⟨(R Z1338 u89 89),Z2348,Z3327,(R Z1338 u89 89)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1470,Z2378,Z3458⟩,⟨Z602,Z1582,Z2594,Z3859⟩,⟨Z804,Z1854,(R u120 Z2836 120),Z3999⟩,⟨(R u7 Z1135 7),(R Z2165 u108 108),(R u121 Z3149 121),Z4112⟩⟩,⟨⟨(R u7 Z315 7),Z1506,Z2432,Z3568⟩,⟨Z685,Z1608,(R u120 Z2674 120),Z3881⟩,⟨(R u81 Z895 81),(R u101 Z1895 101),(R u120 Z2906 120),Z4020⟩,⟨(R (R Z1205 u20 20) u56 56),(R u60 (R u44 Z2237 44) 60),Z3211,Z4135⟩⟩,⟨⟨(R u71 Z366 71),Z1528,Z2485,Z3661⟩,⟨(R u7 Z719 7),Z1657,(R u101 Z2734 101),Z3937⟩,⟨Z1023,(R u101 Z1941 101),(R u121 Z2936 121),Z4056⟩,⟨(R u57 Z1254 57),(R u101 Z2313 101),(R u120 Z3299 120),Z4161⟩⟩,⟨⟨Z456,Z1544,Z2551,Z3776⟩,⟨Z764,(R (R Z1761 u66 66) u97 97),Z2788,(R Z3959 u76 76)⟩,⟨Z1091,(R u120 Z2053 120),(R u121 (R u91 Z3040 91) 121),Z4077⟩,⟨(R u91 (R Z1390 u89 89) 91),Z2356,Z3336,(R u91 (R Z1390 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z1477,Z2388,Z3500⟩,⟨(R Z625 u5 5),(R u91 Z1586 91),Z2632,Z3863⟩,⟨(R u81 (R u65 Z847 65) 81),(R Z1869 u108 108),Z2843,Z4005⟩,⟨(R u7 Z1146 7),(R Z2169 u108 108),Z3166,Z4116⟩⟩,⟨⟨(R u71 Z321 71),Z1510,(R u44 Z2448 44),Z3593⟩,⟨Z690,(R Z1629 u64 64),(R u120 (R u84 Z2680 84) 120),(R Z3895 u76 76)⟩,⟨(R u84 Z903 84),(R u37 Z1910 37),(R u120 Z2910 120),Z4025⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u60 (R u44 Z2243 44) 60),(R (R Z3234 u59 59) u64 64),Z4141⟩⟩,⟨⟨(R u71 Z370 71),Z1532,(R u57 Z2490 57),Z3670⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),Z2753,(R Z3944 u76 76)⟩,⟨Z1053,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z4060⟩,⟨(R Z1311 u58 58),Z2329,Z3306,(R Z1311 u58 58)⟩⟩,⟨⟨Z462,Z1550,(R Z2562 u58 58),Z3784⟩,⟨Z772,Z1787,(R u120 Z2793 120),Z3965⟩,⟨Z1110,(R u120 Z2057 120),(R u57 Z3106 57),Z4087⟩,⟨Z1394,Z2362,Z3384,Z1394⟩⟩⟩,⟨⟨⟨Z247,(R Z1498 u89 89),Z2411,Z3534⟩,⟨(R (R Z647 u69 69) u73 73),(R u91 Z1591 91),(R Z2643 u83 83),Z3873⟩,⟨Z881,(R u37 Z1876 37),(R u120 Z2886 120),Z4009⟩,⟨(R u71 Z1163 71),(R Z2219 u108 108),(R (R Z3181 u58 58) u64 64),Z4122⟩⟩,⟨⟨(R u7 Z336 7),Z1514,Z2469,Z3615⟩,⟨Z700,Z1635,(R u84 Z2689 84),Z3909⟩,⟨(R u84 Z1011 84),(R u101 Z1933 101),(R u57 Z2927 57),Z4029⟩,⟨(R u120 Z1223 120),(R u37 Z2284 37),Z3259,Z4147⟩⟩,⟨⟨(R u1 Z396 1),Z1536,(R u121 Z2525 121),Z3742⟩,⟨(R u71 Z745 71),Z1726,Z2771,(R Z3949 u76 76)⟩,⟨(R u81 Z1067 81),(R u101 (R u71 Z1999 71) 101),(R u121 Z2979 121),Z4067⟩,⟨Z1331,Z2343,Z3319,Z1331⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z1555,(R Z2567 u58 58),Z3820⟩,⟨Z778,(R (R Z1814 u67 67) u97 97),Z2799,Z3970⟩,⟨Z1123,(R u121 Z2096 121),(R u57 Z3118 57),Z4099⟩,⟨(R u60 Z1413 60),Z2368,Z3412,(R u60 Z1413 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459455 ok2459455)
