import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (lf 7449485359) (lf 46734814781461) (lf 9445818464107209818288)) (node (node (lf 12013723795) (lf 10469425180) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 139103322218715) (lf 1139548160517701820)) (node (node (lf 51131384602653) (lf 105565599039546) (lf 51131384602653) (lf 51131384602653)) (lf 1144019871287689374) (lf 1876069) (lf 3522841)) (node (node (lf 55528357437477) (lf 16107823216) (lf 55528357437477) (lf 55528357437477)) (lf 1794253) (lf 62129722662957) (lf 3473751))) (node (node (node (lf 1237127) (lf 442375) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 12618104422856248672278) (lf 2056403)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (lf 33539064438813) (lf 69825498701915) (lf 140203773386943)) (node (node (lf 6375612447) (lf 13893107776) (lf 6375612447) (lf 6375612447)) (lf 565315) (lf 108203214782563847118798918) (lf 3522861)) (node (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 14832738501) (lf 132507057627309) (lf 3228003))) (node (node (node (lf 112161730035853) (lf 14362402902) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607913) (lf 123159866671256) (lf 16577781975)) (node (node (lf 2214797321) (lf 139649252048936) (lf 2214797321) (lf 2214797321)) (lf 12953559197) (lf 8265145767599913156766) (lf 141303419248833)) (node (node (lf 53328528793629) (lf 14362894422) (lf 53328528793629) (lf 53328528793629)) (lf 97926090784102505085681668) (lf 7047274537) (lf 3293509)) (node (lf 10994520702001000833058) (lf 53331750395977) (lf 110621361578709332567638062) (lf 3309933))) (node (node (node (lf 10805715085) (lf 105563317338136) (lf 10805715085) (lf 10805715085)) (lf 1458324) (lf 53332555816989) (lf 17114816731)) (node (node (lf 10404224882845128286226) (lf 139649520484396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576148527) (lf 123709890961569) (lf 3383707)) (node (node (lf 106113677861009) (lf 15033172040) (lf 106113677861009) (lf 106113677861009)) (lf 40136939708425) (lf 7449960491) (lf 3391821)) (node (lf 59926672416781) (lf 1080978823360118928) (lf 62129856946225) (lf 3506547)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 12544200348022960848916) (lf 974947)) (node (node (lf 15944596496403) (lf 13087506460) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 69827243663423)) (node (node (lf 85837127663781805736280084) (lf 12482895930) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362592305) (lf 13134568226422340206628) (lf 3211553)) (node (node (lf 1368103) (lf 17047347326) (lf 1368103) (lf 1368103)) (lf 1794243) (lf 59930162339885) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 12885426183) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672337) (lf 122609976533143) (lf 2023543)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 69825364451415) (lf 9445881521099197104318)) (node (node (lf 6375858207) (lf 125357211287616) (lf 6375858207) (lf 6375858207)) (lf 1614019) (lf 135255904018630) (lf 3408183)) (node (node (lf 97318121824393) (lf 138553766936676) (lf 97318121824393) (lf 97318121824393)) (lf 15906480269) (lf 8855504637150434525356) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 15435874311) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 8255152219) (lf 8389615723)) (node (node (lf 88520954912905) (lf 11543273516) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472861) (lf 53332555735073) (lf 3187075)) (node (node (lf 53330676293661) (lf 15435874371) (lf 53330676293661) (lf 53330676293661)) (lf 125358017388738) (lf 62129454227497) (lf 3293511)) (node (lf 1053937981860438178) (lf 53331750395921) (lf 132507192090799) (lf 3285391))) (node (node (node (lf 11879587985) (lf 10201194520) (lf 11879587985) (lf 11879587985)) (lf 3691405335) (lf 53332555767885) (lf 1711436586065690684)) (node (node (lf 120407194820755) (lf 1597494) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705567) (lf 9445746397716005191888) (lf 3326217)) (node (node (lf 7084274890716363292816) (lf 16912449608) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12101424440460528091144) (lf 15906726059) (lf 3178833)) (node (lf 90671650296583557193433100) (lf 5704933395) (lf 13577312605488510992432) (lf 3424633)))) (node (node (node (node (lf 4630683653) (lf 10200743943) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 119311307415701) (lf 1007699)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 105016045559979) (lf 139103053717709) (lf 14093884496544902398014)) (node (node (lf 103914654638235) (lf 126456320278586) (lf 103914654638235) (lf 103914654638235)) (lf 106115691421857) (lf 1933541) (lf 3178789)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 1679437) (lf 139104396091627) (lf 3293535))) (node (node (node (lf 92919001391241) (lf 1597575) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 9076770979996205891734) (lf 974903)) (node (node (lf 84023517438318590189256710) (lf 13892911144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115557187757) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 62129454243941) (lf 3440955)) (node (node (lf 96768366002312) (lf 139653412798566) (lf 96768366002312) (lf 96768366002312)) (lf 647239) (lf 62129856929895) (lf 3359079))) (node (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 14967087323) (lf 8523833435)) (node (node (lf 972865490711134344) (lf 13892943916) (lf 972865490711134344) (lf 972865490711134344)) (lf 9298023808194401632412) (lf 1585320401323032608) (lf 3285391)) (node (node (lf 106113677910173) (lf 16912449603) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 7584161865) (lf 3457353)) (node (lf 26941055131685) (lf 62128917192721) (lf 140203773485287) (lf 3408241))) (node (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 141304224768189)) (node (node (lf 981886983818403986) (lf 14227767350) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 9445746397715736690848) (lf 3260687)) (node (node (lf 3422871587) (lf 14362001487) (lf 3422871587) (lf 3422871587)) (lf 647245) (lf 62129722712165) (lf 3391829)) (node (lf 90673421238059478307602444) (lf 14430150867) (lf 141303419363565) (lf 3539321)))) (node (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 12819226791) (lf 972894631594852500) (lf 13651140118577370775602)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 1548349) (lf 9298167940976811278492) (lf 140204578693311)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231151776) (lf 1892455) (lf 3309863)) (node (node (lf 127004935774371) (lf 125358687682646) (lf 127004935774371) (lf 127004935774371)) (lf 7315497029) (lf 139104396091621) (lf 3408225))) (node (node (node (lf 42334217805837) (lf 1695879) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833321) (lf 119311441764505) (lf 7986798679)) (node (node (lf 711652314142883974) (lf 125355600674856) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107357) (lf 123710025162911) (lf 141304358772929)) (node (node (lf 14966579351) (lf 1695939) (lf 14966579351) (lf 14966579351)) (lf 55530236715013) (lf 7584161895) (lf 3522881)) (node (lf 58827026571307) (lf 1695943) (lf 69826572574767) (lf 3506535))) (node (node (node (lf 5435957257) (lf 92369177608216) (lf 5435957257) (lf 5435957257)) (lf 12550824099) (lf 9224371956933029675162) (lf 16980599019)) (node (node (lf 32437673631771) (lf 125355869110316) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211743) (lf 123710025179297) (lf 3416479)) (node (node (lf 106113677893785) (lf 647240) (lf 106113677893785) (lf 106113677893785)) (lf 963883583311200390) (lf 1925227) (lf 3244363)) (node (lf 33538393350181) (lf 123709085556881) (lf 9372022478413690945710) (lf 3506545))) (node (node (node (lf 3422773267) (lf 138548666662936) (lf 3422773267) (lf 3422773267)) (lf 532521) (lf 68725718556701) (lf 139104127525053)) (node (node (lf 51129505521691) (lf 15435874358) (lf 51129505521691) (lf 51129505521691)) (lf 140200551866543) (lf 6778806307) (lf 3227925)) (node (node (lf 97867944738979) (lf 15302516836) (lf 97867944738979) (lf 97867944738979)) (lf 876635) (lf 59930565189677) (lf 3539285)) (node (lf 1062952877965025450) (lf 14430134419) (lf 132507057660081) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 1531274456545771588) (lf 1153054011731607728)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (lf 34638710399019) (lf 139103053766869) (lf 1153060608667254972)) (node (node (lf 51129237020685) (lf 12482797626) (lf 51129237020685) (lf 51129237020685)) (lf 1144019321196232862) (lf 57731139264581) (lf 3195163)) (node (node (lf 55528088969221) (lf 16912449615) (lf 55528088969221) (lf 55528088969221)) (lf 1925325) (lf 68727060930637) (lf 3490135))) (node (node (node (lf 1368199) (lf 1105974) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 12618104419007622332438) (lf 2056371)) (node (node (lf 14295441557) (lf 11274731560) (lf 14295441557) (lf 14295441557)) (lf 68723570860077) (lf 53332690034719) (lf 9445881521099734106334)) (node (node (lf 6375596059) (lf 116561118134336) (lf 6375596059) (lf 6375596059)) (lf 581699) (lf 108203214782563847118798886) (lf 3178801)) (node (node (lf 2751782949) (lf 138553498501216) (lf 2751782949) (lf 2751782949)) (lf 15906480325) (lf 139104127590605) (lf 3342691))) (node (node (node (lf 647185) (lf 15033491552) (lf 647185) (lf 647185)) (lf 132503030800529) (lf 1794139) (lf 25233899624)) (node (node (lf 10330320810210796666888) (lf 11543167020) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980123837) (lf 9371954918371161129118) (lf 1157564759124345056)) (node (node (lf 53328528777241) (lf 15033983072) (lf 53328528777241) (lf 53328528777241)) (lf 97926681079912863791333380) (lf 57731273269289) (lf 3162439)) (node (lf 102816082665643) (lf 62127843418185) (lf 110621361574202983892762670) (lf 3211631))) (node (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 12617924756) (lf 68725718605909) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 12482723894) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148511) (lf 123709890896033) (lf 3211529)) (node (node (lf 123705863905425) (lf 15301640264) (lf 123705863905425) (lf 123705863905425)) (lf 57729796874311) (lf 109412288176133265261609002) (lf 3440973)) (node (lf 33538124849165) (lf 1728595) (lf 62129856913457) (lf 3252619)))) (node (node (node (node (lf 106663500726406) (lf 3441023) (lf 106663500726406) (lf 106663500726406)) (lf 11879702699) (lf 1531274456545656852) (lf 974931)) (node (node (lf 46730922074131) (lf 10469572636) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 69826438225983)) (node (node (lf 85837127663781805736280076) (lf 13893058618) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362592289) (lf 13134550210374361710628) (lf 3277089)) (node (node (lf 56627600613411) (lf 117661971955796) (lf 56627600613411) (lf 56627600613411)) (lf 1925315) (lf 68726792233005) (lf 3211615))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 9076798002144061571270) (lf 1040503)) (node (node (lf 47830433718291) (lf 13087604776) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311901) (lf 69825364418591) (lf 9445881518900173848766)) (node (node (lf 10805829787) (lf 126456722931776) (lf 10805829787) (lf 10805829787)) (lf 1630403) (lf 135255904018598) (lf 3178809)) (node (node (lf 96768366002312) (lf 139653278580836) (lf 96768366002312) (lf 96768366002312)) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 3457381))) (node (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 6376087579) (lf 8389615707)) (node (node (lf 119307280490633) (lf 13087637548) (lf 119307280490633) (lf 119307280490633)) (lf 12684992669) (lf 1585320401457348688) (lf 3195139)) (node (node (lf 53330676293649) (lf 15436636262) (lf 53330676293649) (lf 53330676293649)) (lf 125358554259650) (lf 7047258185) (lf 3342663)) (node (lf 1053944579064430763) (lf 62128917192777) (lf 140203907735783) (lf 3309935))) (node (node (node (lf 14027071633) (lf 13892780056) (lf 14027071633) (lf 14027071633)) (lf 4228309015) (lf 68725987057749) (lf 1711436586065559612)) (node (node (lf 837756402579759250) (lf 589878) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672815) (lf 8302034753247350751392) (lf 3162383)) (node (node (lf 8264866511433774596240) (lf 17046683720) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12101532526851584983048) (lf 16040943787) (lf 3342673)) (node (lf 90673421238059478307651620) (lf 6107619411) (lf 111225344864161882050265136) (lf 3449251)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201653272) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11745452199) (lf 121510330671253) (lf 1007667)) (node (node (lf 46731190509573) (lf 117658213859356) (lf 46731190509573) (lf 46731190509573)) (lf 9224227824150620029098) (lf 139103053717661) (lf 14093884496544365527102)) (node (node (lf 103914654638229) (lf 131953878499386) (lf 103914654638229) (lf 103914654638229)) (lf 141300197744829) (lf 15839568068) (lf 3162407)) (node (node (lf 88858040197222780681601030) (lf 131955623329876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436448837) (lf 132507057873069) (lf 3318163))) (node (node (node (lf 83572548509830) (lf 589831) (lf 83572548509830) (lf 83572548509830)) (lf 132503030849705) (lf 9076798002144061472918) (lf 8523800679)) (node (node (lf 87421443301523) (lf 116559507521576) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187741) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 10671579287) (lf 1597512) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 7047274597) (lf 3522875)) (node (node (lf 11812544648) (lf 138554572243056) (lf 11812544648) (lf 11812544648)) (lf 778319) (lf 69826572574827) (lf 3408231))) (node (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 1532083) (lf 14832853203) (lf 8523833403)) (node (node (lf 972865490711117960) (lf 116559775957036) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 123710025212121) (lf 3293443)) (node (node (lf 106113677910169) (lf 16913031292) (lf 106113677910169) (lf 106113677910169)) (lf 98530627489893313900199942) (lf 7584161833) (lf 3490121)) (node (lf 33538393350187) (lf 101553901283135817486237712) (lf 140203773452463) (lf 3441009))) (node (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (lf 532535) (lf 68725987057693) (lf 139105067180253)) (node (node (lf 1286173) (lf 14362001462) (lf 1286173) (lf 1286173)) (lf 140200686117051) (lf 9445746396616225063072) (lf 3293455)) (node (node (lf 87650737709102135901454371) (lf 14362992726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 745549) (lf 68727060930667) (lf 3424597)) (node (lf 103915728511147) (lf 14698586323) (lf 132507192107217) (lf 3187075)))) (node (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 16040452263) (lf 990909030104334484) (lf 2056439)) (node (node (lf 10537312403) (lf 131951865233436) (lf 10537312403) (lf 10537312403)) (lf 35738222026797) (lf 9298154428528259072156) (lf 140204310388959)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (lf 1153027620231053472) (lf 61029942616163) (lf 3326247)) (node (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 100344827939109294114897932) (lf 132507057823917) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 14227767303) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 123709622509721) (lf 7986798647)) (node (node (lf 963857191877664902) (lf 126455112319016) (lf 963857191877664902) (lf 963857191877664902)) (lf 16980091067) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 55531042086981) (lf 62129454243913) (lf 3547567)) (node (lf 32438613270563) (lf 1827023) (lf 69826438324327) (lf 3359083))) (node (node (node (lf 3288604689) (lf 94568200896536) (lf 3288604689) (lf 3288604689)) (lf 12685041813) (lf 1810525) (lf 16980599003)) (node (node (lf 32437539397651) (lf 126455380754476) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956087) (lf 123710025113761) (lf 3514795)) (node (node (lf 123705863938201) (lf 1695816) (lf 123705863938201) (lf 123705863938201)) (lf 1035941177349128326) (lf 7449976939) (lf 3260747)) (node (lf 26941055082509) (lf 132505178579089) (lf 1974385) (lf 3359091))) (node (node (node (lf 5570256915) (lf 139648178307096) (lf 5570256915) (lf 5570256915)) (lf 532505) (lf 68725718491165) (lf 1153060609606910172)) (node (node (lf 15944730714125) (lf 16107044918) (lf 15944730714125) (lf 15944730714125)) (lf 140200551866527) (lf 7181492323) (lf 3211543)) (node (node (lf 24741763391523) (lf 15435874383) (lf 24741763391523) (lf 24741763391523)) (lf 12175328519692063703106) (lf 68726792478765) (lf 3359063)) (node (lf 1062952877965025420) (lf 14698569875) (lf 1153054011731837136) (lf 3416479))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 1531274456545771540) (lf 1153054011597390000)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638576050203) (lf 139103053766813) (lf 2089087)) (node (node (lf 51131384569877) (lf 13087752250) (lf 51131384569877) (lf 51131384569877)) (lf 1581121) (lf 59930162274341) (lf 3522845)) (node (node (lf 55528357404677) (lf 16913129596) (lf 55528357404677) (lf 55528357404677)) (lf 1794255) (lf 68727060930605) (lf 3359067))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 12618104422856248573974) (lf 1728691)) (node (node (lf 14295474325) (lf 102265856147496) (lf 14295474325) (lf 14295474325)) (lf 68723570860061) (lf 69825498701911) (lf 9445881521099734106302)) (node (node (lf 4228112407) (lf 117660629778496) (lf 4228112407) (lf 4228112407)) (lf 680003) (lf 108203214755541699262988326) (lf 3211569)) (node (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 15906611405) (lf 139104127590573) (lf 3375461))) (node (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (lf 132504104607889) (lf 6376104027) (lf 2056315)) (node (node (lf 88520954929301) (lf 102266124582956) (lf 88520954929301) (lf 88520954929301)) (lf 106115557073053) (lf 9371950412022486253726) (lf 1157564759124213952)) (node (node (lf 35736342732817) (lf 15301640259) (lf 35736342732817) (lf 35736342732817)) (lf 125908377247941) (lf 7584161893) (lf 3211591)) (node (lf 102815948431523) (lf 44535388905489) (lf 132507192090855) (lf 3244399))) (node (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 1540244) (lf 51133398294557) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 12885426230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705591) (lf 141302345474209) (lf 3227913)) (node (node (lf 123708011454617) (lf 15435874376) (lf 123708011454617) (lf 123708011454617)) (lf 57729796874309) (lf 16040960235) (lf 3457357)) (node (lf 59927477723173) (lf 5839167571) (lf 62129722695761) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 119311307530389) (lf 974899)) (node (node (lf 46731190509587) (lf 10469629980) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550600218) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 85837127663780156267462668) (lf 116560715481146) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11806208975238779502624) (lf 13134568226422339960868) (lf 3359011)) (node (node (lf 56628540153895) (lf 123159530176596) (lf 56628540153895) (lf 56628540153895)) (lf 1925339) (lf 110016382146554406048989228) (lf 3244383))) (node (node (node (lf 79790579942186610048679940) (lf 1597447) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 8191327264458147414166) (lf 974951)) (node (node (lf 47832447000599) (lf 11274879016) (lf 47832447000599) (lf 47832447000599)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 1728707) (lf 130857387475110) (lf 3309881)) (node (node (lf 11812544678) (lf 131956831289446) (lf 11812544678) (lf 11812544678)) (lf 1695823) (lf 9298226494919463764140) (lf 3506533))) (node (node (node (lf 1433745) (lf 16107233392) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 6107586587) (lf 8389615675)) (node (node (lf 720660063086346376) (lf 11543314476) (lf 720660063086346376) (lf 720660063086346376)) (lf 16980091053) (lf 1585320401457348640) (lf 3227907)) (node (node (lf 87045020344130017658339344) (lf 16107044931) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1026937276964839618) (lf 7047258153) (lf 3375433)) (node (lf 1053944579064422562) (lf 53331750363153) (lf 132507192058031) (lf 3342703))) (node (node (node (lf 14027202705) (lf 116558433779736) (lf 14027202705) (lf 14027202705)) (lf 3691307031) (lf 53332555767837) (lf 14020088513050138345532)) (node (node (lf 981871590655615122) (lf 647222) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672799) (lf 9445746397716005191840) (lf 3211535)) (node (node (lf 1335331) (lf 14227767375) (lf 1335331) (lf 1335331)) (lf 12101532530700077023240) (lf 1126030764565946538) (lf 3195219)) (node (lf 90673421238059478307651596) (lf 5839151123) (lf 13577312605488242360368) (lf 3473785)))) (node (node (node (node (lf 1105927) (lf 10469212167) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 990910679573217476) (lf 811091)) (node (node (lf 10182981044251920580612) (lf 123155772080156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9224227824150620029082) (lf 139103053652125) (lf 14093884494345342271550)) (node (node (lf 121508719763613) (lf 138550948364346) (lf 121508719763613) (lf 121508719763613)) (lf 869299194305052832) (lf 1876164) (lf 3211559)) (node (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6241787981) (lf 139104127639781) (lf 3342687))) (node (node (node (lf 24740957921293) (lf 1105992) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607919) (lf 9076798001593970114710) (lf 8523800663)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472891) (lf 123710025195679) (lf 141304358904033)) (node (node (lf 12819095707) (lf 1695811) (lf 12819095707) (lf 12819095707)) (lf 42336097181701) (lf 57731273498697) (lf 3350935)) (node (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 909391) (lf 69826572574823) (lf 3424615))) (node (node (node (lf 2214731785) (lf 17046757502) (lf 2214731785) (lf 2214731785)) (lf 1466531) (lf 16846135515) (lf 8255135803)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 123710025212113) (lf 3326211)) (node (node (lf 123705863954585) (lf 17046683715) (lf 123705863954585) (lf 123705863954585)) (lf 98531217785703672605851654) (lf 62129453998121) (lf 3162443)) (node (lf 24741897609229) (lf 101553901350691461298487312) (lf 8855513644349823500462) (lf 3457393))) (node (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (lf 450601) (lf 68725718556749) (lf 141304224653501)) (node (node (lf 18143888236565) (lf 15033172022) (lf 18143888236565) (lf 18143888236565)) (lf 140200686117039) (lf 6913040483) (lf 3326223)) (node (node (lf 11476983971) (lf 15034081376) (lf 11476983971) (lf 11476983971)) (lf 745551) (lf 62129722712109) (lf 3473749)) (node (lf 103915728511117) (lf 14295916691) (lf 132507192107185) (lf 3219847)))) (node (node (node (node (lf 581639) (lf 11543085063) (lf 581639) (lf 581639)) (lf 16040583343) (lf 1761367) (lf 2023635)) (node (node (lf 14295408787) (lf 138548935098396) (lf 14295408787) (lf 14295408787)) (lf 35738222026781) (lf 1826911) (lf 140204310388927)) (node (node (lf 2214846487) (lf 12885491776) (lf 2214846487) (lf 2214846487)) (lf 1153027620096835744) (lf 57731273482311) (lf 3195179)) (node (node (lf 783718705347707014) (lf 138552827412566) (lf 783718705347707014) (lf 783718705347707014)) (lf 14832771277) (lf 139104396091597) (lf 3490145))) (node (node (node (lf 94568470151309) (lf 14228185172) (lf 94568470151309) (lf 94568470151309)) (lf 132504104607917) (lf 123709622493337) (lf 17114783975)) (node (node (lf 963857191810515078) (lf 131952670539816) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100906021037) (lf 140202699612375) (lf 141304224686273)) (node (node (lf 8191210140627843104918) (lf 14228676692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412128261) (lf 62129454243881) (lf 3178821)) (node (lf 58826892337187) (lf 1958095) (lf 69826438291503) (lf 3391851))) (node (node (node (lf 5436088337) (lf 10200989720) (lf 5436088337) (lf 5436088337)) (lf 1540274) (lf 53332555817045) (lf 16980598971)) (node (node (lf 50029725442067) (lf 131952938975276) (lf 50029725442067) (lf 50029725442067)) (lf 69823350956079) (lf 123709890961617) (lf 3522821)) (node (node (lf 106113677893777) (lf 14227767368) (lf 106113677893777) (lf 106113677893777)) (lf 8486466157489704943750) (lf 7449960547) (lf 3293515)) (node (lf 59926672416805) (lf 132506252353681) (lf 62129856946281) (lf 3391859))) (node (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 335897) (lf 105181121517887267174711324) (lf 1153060609606910140)) (node (node (lf 51129237069845) (lf 16912449590) (lf 51129237069845) (lf 51129237069845)) (lf 864796144299262110) (lf 6913024035) (lf 3227927)) (node (node (lf 55528088969251) (lf 15436734566) (lf 55528088969251) (lf 55528088969251)) (lf 1695949) (lf 68727060930661) (lf 3408215)) (node (lf 1433647) (lf 1744981) (lf 1153054011731837104) (lf 3441021))))) (node (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 1531270608053633044) (lf 1007735)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 94902964506261946789871642) (lf 123709890928845) (lf 69827243663455)) (node (node (lf 85835946946058649289785356) (lf 12482838586) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4362592317) (lf 13134568226422340206660) (lf 3178785)) (node (node (lf 10773096719422698307588) (lf 17046683727) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1925327) (lf 68726792429613) (lf 3490139))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 122610110881991) (lf 137455463973042)) (node (node (lf 954848893111279762) (lf 105564391079976) (lf 954848893111279762) (lf 954848893111279762)) (lf 35738221912093) (lf 69825498701855) (lf 9445881521099733975230)) (node (node (lf 6375596055) (lf 123158187999296) (lf 6375596055) (lf 6375596055)) (lf 811075) (lf 108203214782563847118569510) (lf 3359031)) (node (node (lf 3288670247) (lf 131956697071716) (lf 3288670247) (lf 3288670247)) (lf 14832738445) (lf 139104127393965) (lf 3391845))) (node (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (lf 7084346957107568115856) (lf 6241869907) (lf 8523849851)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472877) (lf 1843297) (lf 3162371)) (node (node (lf 53328528777233) (lf 15302418532) (lf 53328528777233) (lf 53328528777233)) (lf 116561924366530) (lf 62129454227529) (lf 3227975)) (node (lf 837765199746654370) (lf 62128917192781) (lf 140203907735787) (lf 3260783))) (node (node (node (lf 14026940553) (lf 10201137176) (lf 14026940553) (lf 14026940553)) (lf 4228309043) (lf 68725718605853) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 548918) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 123709622460577) (lf 3293449)) (node (node (lf 123708011454609) (lf 16107044936) (lf 123708011454609) (lf 123708011454609)) (lf 12101532530700077023300) (lf 16846266603) (lf 3490125)) (node (lf 59926403915789) (lf 6107603027) (lf 13577312605488510992464) (lf 3408249)))) (node (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 117112149942421) (lf 1007715)) (node (node (lf 15944596496389) (lf 13892812828) (lf 15944596496389) (lf 15944596496389)) (lf 94905178115550791936065562) (lf 139103322218653) (lf 14093884496544902529086)) (node (node (lf 85837127663781805736230924) (lf 125356808634426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691421873) (lf 15839568068) (lf 3522851)) (node (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (lf 1053962173398220994) (lf 132507057873125) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 1105987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783085) (lf 9076798002144061571222) (lf 974935)) (node (node (lf 47832447049751) (lf 11274936360) (lf 47832447049751) (lf 47832447049751)) (lf 12953559227) (lf 105785658223678075989245982) (lf 141304359002353)) (node (node (lf 12819112095) (lf 138551351017536) (lf 12819112095) (lf 12819112095)) (lf 1613893) (lf 135255433986214) (lf 3359035)) (node (node (lf 11342758024) (lf 138553901154406) (lf 11342758024) (lf 11342758024)) (lf 663631) (lf 1957999) (lf 3539301))) (node (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 104576584825608357357961242) (lf 8523833451)) (node (node (lf 972865490711134356) (lf 11543371820) (lf 972865490711134356) (lf 972865490711134356)) (lf 16980091037) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 16107724912) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1630279) (lf 57731139051561) (lf 3408201)) (node (lf 1417261) (lf 62127843385361) (lf 140203907735727) (lf 3375473))) (node (node (node (lf 7674638256168252833928) (lf 117657945423896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 68725987057741) (lf 1711436585126035516)) (node (node (lf 981886983952629915) (lf 1695798) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405487) (lf 9445746397716005126304) (lf 3244303)) (node (node (lf 2886000675) (lf 14228774996) (lf 2886000675) (lf 2886000675)) (lf 12101532530700077006856) (lf 1941613) (lf 3375445)) (node (lf 90673421238057828838834188) (lf 102157552558725185994768402) (lf 13577312604388730732592) (lf 3506553)))) (node (node (node (node (lf 73735) (lf 10470088732) (lf 73735) (lf 73735)) (lf 16040452267) (lf 990910679573217428) (lf 811059)) (node (node (lf 10268876947) (lf 125354795368476) (lf 10268876947) (lf 10268876947)) (lf 9224218816401005428890) (lf 8265136760400524181660) (lf 140204578824383)) (node (node (lf 121506572181645) (lf 139650460008506) (lf 121506572181645) (lf 121506572181645)) (lf 1153027620231151792) (lf 15839568068) (lf 3227943)) (node (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 7315529805) (lf 139104127639725) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 1105999) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766697) (lf 123709622509781) (lf 8523800631)) (node (node (lf 118208171548823) (lf 123156577386536) (lf 118208171548823) (lf 118208171548823)) (lf 12685107373) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 12819095703) (lf 1597519) (lf 12819095703) (lf 12819095703)) (lf 55531042054213) (lf 57731273498665) (lf 3506497)) (node (node (lf 32438747504683) (lf 139654889193596) (lf 32438747504683) (lf 32438747504683)) (lf 1712335) (lf 62129856897071) (lf 3457383))) (node (node (node (lf 3288473609) (lf 85772107743256) (lf 3288473609) (lf 3288473609)) (lf 1466515) (lf 14698569883) (lf 17114833147)) (node (node (lf 17044376608787) (lf 123156845821996) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956091) (lf 123710025212065) (lf 3350935)) (node (node (lf 123708011454623) (lf 17047249022) (lf 123708011454623) (lf 123708011454623)) (lf 98531217821735768159698950) (lf 7047028777) (lf 3195211)) (node (lf 59926403964965) (lf 132506252353741) (lf 9372026984762365821102) (lf 3482023))) (node (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 450585) (lf 51132995575837) (lf 141304224522429)) (node (node (lf 18143888236557) (lf 15301640246) (lf 18143888236557) (lf 18143888236557)) (lf 140200686117023) (lf 7181475939) (lf 3490065)) (node (node (lf 12013854883) (lf 15301640271) (lf 12013854883) (lf 12013854883)) (lf 876623) (lf 68726792478821) (lf 3490133)) (node (lf 846773498580123788) (lf 14698602707) (lf 132507191877809) (lf 3375485)))) (node (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 12618104422856248672326) (lf 2023603)) (node (node (lf 10537345173) (lf 139648446742556) (lf 10537345173) (lf 10537345173)) (lf 68723839311931) (lf 53332690034775) (lf 140204310257855)) (node (node (lf 4228128799) (lf 12885549120) (lf 4228128799) (lf 4228128799)) (lf 1597507) (lf 61029942616135) (lf 3457325)) (node (node (lf 1035923583015338118) (lf 125359358771296) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15906513101) (lf 139104396091565) (lf 3514795))) (node (node (node (lf 112160656195725) (lf 14362001415) (lf 112160656195725) (lf 112160656195725)) (lf 106114751733905) (lf 119311374647448) (lf 17114783959)) (node (node (lf 1253401) (lf 138549740404776) (lf 1253401) (lf 1253401)) (lf 12953559213) (lf 140202699612319) (lf 141304224555201)) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 7047274569) (lf 3195205)) (node (lf 58827831877675) (lf 1712209) (lf 110620845065368920025317422) (lf 3457387))) (node (node (node (lf 82209907429036952849055752) (lf 102264782405656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12617924756) (lf 68725987057755) (lf 17114816747)) (node (node (lf 50031738724379) (lf 138550008840236) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956063) (lf 141302345474265) (lf 3547567)) (node (node (lf 123708011454621) (lf 14362001480) (lf 123708011454621) (lf 123708011454621)) (lf 44535120453701) (lf 8255299691) (lf 3342667)) (node (lf 59927477755949) (lf 1008921229322190992) (lf 62129856946257) (lf 3424627))) (node (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (lf 1405158271735889944) (lf 123709890978005) (lf 1153060609606779068)) (node (node (lf 33537319477269) (lf 17046683702) (lf 33537319477269) (lf 33537319477269)) (lf 1144019871287689390) (lf 106993846205060452603936802) (lf 3277079)) (node (node (lf 55528357404707) (lf 16107044943) (lf 55528357404707) (lf 55528357404707)) (lf 1679555) (lf 62129722662989) (lf 3424599)) (node (lf 4228259887) (lf 51132995625029) (lf 1085498367919390896) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26e641182731055 0x23ea4ddc61f04b9 0x127c26649bd8a72 0x11c4268449f88c2) (w 0x16dc29149bf878e 0xcdc20141918322 0x241c487890d0b6f 0x270e2e3856c9383)) (q (w 0x24744e2c2bf04b9 0x1fcc39149c784e6 0x1fec3f347238dd6 0x271a4e5c7f91393) (w 0x271e35188eb0c3e 0x273600186d70da9 0x19a24e7c27311d5 0x15bc28849d18c9a))) (q (q (w 0x275603381b293a7 0x25942a08603115a 0x11641ed838e93af 0x15bc22d86011386) (w 0x19a433581b501aa 0x1cbc3fc82890516 0x1f943f386e10db2 0x193415189d70c86)) (q (w 0x1444838245049a 0x247417b82f505e6 0x20d44ad8933139e 0xb4c31e86290c3a) (w 0x271c46688eb0d52 0xb0c4dd40d58d46 0x1b86161867c836b 0x3544b481b50d45)))) (q (q (q (w 0x1b343f1875881ab 0xbf24e1c00306f6 0x24724e3c04b009a 0x35647580d504e6) (w 0x1dc24ebc5990a21 0xe8428749d98ff6 0x1ce636f873893b7 0x1b324eec7d70f55)) (q (w 0x1bb2366c0030d9e 0xc02486cb0fea 0xdc06d80d90d9f 0x9824efc10f0212) (w 0x201c39349e1810e 0x1ec640387b08e4f 0xc40d949e38f4a 0x9824f3c86713cb))) (q (q (w 0x1fec3fc49e98146 0x27b636d877693d7 0x1424f7c0310361 0x27c617b824113ca) (w 0x13324f9c175033d 0x58402849f588e6 0x1b5c37a49f782a6 0x1bd63a586d78092)) (q (w 0x98a4fcc0a304c9 0x54c18d49fb814a 0x11e420249fd8482 0x17d428849ff87ca) (w 0x27de4fb831a9403 0x27da501c7db0c31 0x219c48e824113e2 0x9d413b8273115a))))) (q (q (q (q (w 0x20d44ad85cf11d6 0x15044b240d581aa 0x27de1d183468a83 0x1442502c4790cd5) (w 0x24cc051851513ee 0x281e40387f693ef 0x282630c866b0fb6 0x1dfa505c3f10855)) (q (w 0x1fc05c477f8fd6 0x274131407f8266 0x283605182628267 0x2012507c7eb0fd1) (w 0x18941304805900e 0x1ed63f587b49423 0x1f3a099c2570265 0x27ac3e847cf900a))) (q (q (w 0x28563fd87989427 0x28662668a178ff2 0x1cdc3cec79f0f39 0x287632b867c9437) (w 0xdec37687f50ead 0xb943484a1f8092 0x288e12a825c9443 0x1e5a512c25504c5)) (q (w 0x28a63468a27900a 0x22da515c2410c05 0x17f245bc8a702ca 0x188c12e4a2d8482) (w 0x2414413800a945f 0x1ea63f587a8904f 0x18621fac3f50109 0x24f4005490587ca)))) (q (q (q (w 0x28c6129825c927b 0x1f9a519c6230d01 0x1fd438e4a3593b2 0x231c12088dc8e3b) (w 0x8dc11c892c946f 0x8dc0d54a37946e 0x285650a87709473 0x25c12f4a3b89a2)) (q (w 0xb0c12f4a3d84ae 0x290604e83f4947f 0x1bec381c7f50e05 0x290e236840a8df7) (w 0x105a522c3e5080d 0x167c33e4a4787e6 0x292e161825c9493 0x293615682a11229))) (q (q (w 0x1f44527c7fb0f4d 0x294e2f7850d14a3 0x1e9a52ac23100a1 0x1f5c38f47a79392) (w 0x1b7c382471f8ffe 0x83c09780508e0b 0x295e3cf88009393 0x29663d587d70ee9)) (q (w 0x1fba52dc2f100a1 0x1b6e3bb86430db6 0x297627a85330a15 0x1ffa0cbc1970355) (w 0x1c7c3344a5f8fae 0x1934335471f83e2 0x278e4f1852494c3 0x298e32385870cd1)))))) (q (q (q (q (q (w 0x1b64532c7e70c85 0x299e32b867a8db3 0x19ea534c2cd04b9 0x1812535c3a30742) (w 0x1442536c2390b3e 0x8cc0d845a58b4a 0x29c60e281f894df 0x29ce17a82f700a1)) (q (w 0xe3a53ac8050fed 0x29e632c8a778cb6 0x296a53dc4a50d21 0x18fc35342ef85de) (w 0x14252dc6b1096e 0x235a53ec2f905f6 0x245253fc9a30552 0xa6412e429b8536))) (q (q (w 0x2a0e3ab837a9503 0x179a50ec6b31439 0x1fac3b94a858b6a 0x180a543c7fd0ee7) (w 0x2632544c5cf0466 0x1a42545c9930d76 0xa22306c60d0c26 0x181c3494a8d8ca6)) (q (w 0x1641b346938d2a 0xf94210469586d6 0x156c2ae8506951f 0x16442ce8a769523) (w 0x1ff253bc6830cfe 0x191c3344a938fd6 0x2a5e1e885ee952b 0xdea54cc4f50a11)))) (q (q (q (w 0x142364c6c90eaa 0x1423aac0690422 0x222a54dc245046a 0x8cc0284a9d8a7e) (w 0x281e503872e953f 0x17ea550c5c50a51 0x19fa551c5c70b22 0xb0c50e4aa58586)) (q (w 0x190c4e58668943b 0x28c2553c5450afa 0x8fc18d4aa9855e 0x201c3bd4aab82c2) (w 0x19f41d08a788ef7 0x183c3344a7794ee 0x103c1a34a798a12 0x2abe13988fe955b))) (q (q (w 0x73610981750399 0x1b461bd86d10eb5 0x18123adc5a30a21 0x18b44d84ab18482) (w 0x2ad619b840a9567 0x101a55bc3371489 0x2ad255cc50b0c2a 0x151c2864abb88da)) (q (w 0x201c3ed4abd866e 0x18e420389050ede 0x141a3edc4f507ca 0x1d641bd490589ea) (w 0x2afe31888fe8eb3 0x24c2560c657155d 0x195c3118ac11496 0x2b0e1e584d09583))))) (q (q (q (q (w 0x2b1632187a71531 0x212563c20b0395 0xb0c5064ac9816a 0x1bb637680489597) (w 0x19a236fc6df0e01 0x297c3d547018afa 0x297e0a184d08f57 0x122566c7ab0a0d)) (q (w 0x142391c22d0e46 0x1492117c23b045e 0x284c2f74acf86a2 0x2b4e543840495a3) (w 0x15bc28b4ad58cda 0xcdc4824ad7865e 0x2b663088404920b 0x270a56dc46b0809))) (q (q (w 0x141a56ec4fb09fa 0xf9419b840714b2 0x2b86160826495bf 0x2b8e13086250831) (w 0x98a572c48308b1 0xdea573c253056e 0x11cc335475f8ebe 0xca575c64d15d3)) (q (w 0xc5a064c0630192 0x167433d4aed846e 0x172c2944aef8c36 0x1f8c3724af18c7a) (w 0x1cfc3fa87088dcb 0x1fac3e94709829a 0x15143214af38fd2 0xa57bc62f15eb)))) (q (q (q (w 0x190a363c7f30d8e 0x191c3484af98c5e 0x2bf60e2817895f7 0x19aa2b5c56b0391) (w 0xf2c2f74a939526 0x1fe431686d895ff 0x2c0e1f284229603 0x2c1633586110805)) (q (w 0x1fac3fd87fd0ee2 0x19ba3b8c7e90fce 0x1aa23bbc77714ae 0x1ba354c6ab0c36) (w 0x8fc52a46ab8062 0x15062a088ac94ab 0x15042ab853f1175 0x295e3158ab28a83))) (q (q (w 0x2ace29c855112c9 0x33a36cc6d90ff1 0xf9420247f9810e 0x2c2605a842e960f) (w 0x100630a84010a15 0xd32585c0f30935 0x18c4479434d8652 0x18ac55f4b0d8c5e)) (q (w 0x1bc63e486f0957f 0x2c3e1be83850935 0x10ca588c6470cd5 0x19aa216c42d0c3a) (w 0xedc27844339396 0x17443524b138776 0x1340258302962b 0x1bac3f98706962f))))))) (q (q (q (q (q (q (w 0x107a0a6c049029a 0x17f2383c4cb06be 0x6c258cc6b70b96 0x100420141b18312) (w 0x18b429c86429637 0xe741d28600963b 0x2c864e58666963f 0x19aa591c6210ad9)) (q (w 0x11443534ad395a6 0xe9c0204b2588aa 0x191c5494b278d56 0x20143f247e98fd2) (w 0x1f0a594cafb1527 0xdec2df87570fea 0xc0402782fe8eaf 0x2cc1fd808485ff))) (q (q (w 0x7160e282928603 0x13fc36a87350f45 0x201c50146d58006 0x280e2fb86a88f47) (w 0x14fc3214b2b89de 0x2cbe3b88642965b 0x1cba4e4c0691391 0x1cec399472f900e)) (q (w 0x1fb44ee850c8e67 0x13ae27589749663 0x122365c6cb0005 0x2b6433546f18de2) (w 0x16d427a85229667 0xeec1db84ea966b 0x1fe010807e89d7 0x15aa064c01f0191)))) (q (q (q (w 0xcac1ad4217842e 0x15ae1de85d886b7 0xd721acc32b06b1 0xeec260435d8656) (w 0x13161dd84c48983 0xd2a2ebc3bd0bad 0xca41a4434b8652 0x130e1dd84c28693)) (q (w 0x6720cfc023033d 0xef42ea419d8046 0x176610989f28bab 0x2e205dc0210175) (w 0x8405e40b98042 0xf7e1db83de817b 0xca1f0c3b707c1 0xca41a34033803e))) (q (q (w 0x27ce12a8a68868f 0x2c23aac3bd0ea9 0xebc1ea40b18032 0xd4e00e835287ab) (w 0xd5a1aac01d06a9 0x5c0164357803a 0x5e00b802e805b 0x12b2017c3210681)) (q (w 0xecc25743418766 0x12be1da85c2895b 0xd0a2dfc3b50b7d 0xebc1e943438642) (w 0x17061da85c087a7 0xfba27fc32709fd 0x6c0ca43ef864a 0x64e00d8192832b))))) (q (q (q (q (w 0x2a8a2e1c5331531 0xca45564a998d5e 0x2ab61f98ae49547 0x29da0c8c63b0321) (w 0xc9c56e4a778652 0x1d5e1da875695bb 0xa4efc2a113bd 0x1b7400940038da6)) (q (w 0x1b4e37780488027 0x12236ec6eb0091 0x1bdc02f40498de6 0x1bae386817280bf) (w 0xdea0b9c70f02e5 0x1d841cd437b8eba 0x1bce3b3839a8ddf 0xe6a37bc7650735))) (q (q (w 0x1db41f7439b8ec6 0x1c363c3844e87df 0x13fa227c785089d 0x1ef42b144ff8f42) (w 0x1d763df85628e1f 0x18622b1c7bb0ac5 0x1f7c30c47618fba 0x18663f086188ec7)) (q (w 0x113a375c8070dd5 0x201c2b1444f900e 0x1d463eb87508ac7 0x1f523b2c7d70f6d) (w 0x1f5c37b47678fae 0x1d763eb875c8def 0x1e0a3a9c79f0ea5 0x1e7c02f476d8f3e)))) (q (q (q (w 0x1bce3cf86f280bf 0x1bba386c79f0e19 0x1fec38746ef8ff6 0x1d863fd87608e1f) (w 0x1c823b1c7eb0ec5 0x1cec00947218e76 0x5ce39d81728027 0x1c4a39dc7f30e85)) (q (w 0x1fcc36e47138fe6 0x1cfe3fa873e8dbb 0x2a0a365c7f50d95 0x1fd41f747438fea) (w 0x1d1e3f1874687df 0x1bf237cc7e30df1 0x1f8c38b46fd8fc6 0x13fe3f184fe8e2f))) (q (q (w 0x1d223c1c7c90f8d 0x1e4c3c847498f26 0x1b9e3c986e68f0b 0xa3a0c7930e81) (w 0x1e4c02440038f26 0xdee3c9837a8093 0x1c6a374c7350dd1 0xca4005471b8e6a)) (q (w 0xdfe1bf800a8653 0x2a196c32d0015 0xc7c005438b8716 0xcae195800a863f) (w 0x2a1c4c3890015 0x24dc0054735905a 0x1e4649c800a8f0f 0x2a3c9c9330015)))))) (q (q (q (q (q (w 0x22ac005479f9196 0x1ede4ab800a8f43 0x2a3ddc9470015 0x252c00547bd9112) (w 0x1f1e4a0800a8f7f 0x2a3e4c91b0015 0x219400547d591d2 0x1f764a9800a8faf)) (q (w 0x2a3efc9430015 0x1c1c7400b929e 0x26004838e800f 0xd4a1c7c831071d) (w 0xc8c1aa43538646 0xd5e191835686ab 0xd521a9c3b106a5 0xec41ab43558762))) (q (q (w 0x1e4641c879086af 0xd621adc3b906b5 0xee41ae43598772 0x176601185d886bb) (w 0xcaa18fc82f063d 0x5439a432b804a 0x1cd641b8786802b 0x2ab21c7c839071d)) (q (w 0x20d43c947878cb6 0x1e7e40f879e8f27 0x1eda3d0c81b0f41 0x211c3dd47b790aa) (w 0x1ef640b87bc8f77 0x1f1a3dfc84b0f7d 0x20f449e47c79082 0x1f2641587c88fc3)))) (q (q (q (w 0x1f5a3eac8230fa9 0x21443ee47d79026 0x1f7e42187de8fbb 0x27c2005c84d0015) (w 0x1c3e447e385ea 0x1fce194841a8fd7 0x1d623fac0070fc1 0x19a4233847b0c92)) (q (w 0x19041ad44678cde 0xc52217c42d085e 0x188420b47fb846e 0x22bc45486ce900f) (w 0x18f42e885289027 0xd41e6805e902f 0x926025824880bf 0x145428883a3068d))) (q (q (w 0x17ba415c897103f 0x1bd41ab482d844e 0x88c2f746f58762 0x1b3e0db86ce905f) (w 0x1d5a418c49d0999 0x243fa4835837e 0x2400387bc8feb 0x240038826906f)) (q (w 0x2400387d6907b 0x38c37d80b09083 0xf1c50f407780ee 0x95c04d825e8df7) (w 0x211e12a87dc9087 0x992426c5811579 0x243f54851810e 0x169c2cb87eb9242))))) (q (q (q (q (w 0x19fc32d868310ab 0x22263118a6890cb 0x1eea455c62304c5 0x13f437548cb800e) (w 0xfdc31344fd8376 0x12842538a1e8dd7 0x246e2cf868291d3 0x2a92499c65b0cfd)) (q (w 0xcdc55c49378d66 0x13d429249398a9e 0x18ec0c68537127b 0x1b4c3a383549283) (w 0x18cc2da868e9287 0x252e31a8a7a928f 0x1d0a1a7c34f06cd 0xf04474494f8b66))) (q (q (w 0xf2c5294953879a 0x175a4abc2230b02 0x14be294852f0436 0x251a2ebc94b11e5) (w 0x194c4a549f18ca6 0x20e041862694a7 0x29ee048846d0809 0x1f52541c79d0fb1)) (q (w 0x2ab64778009000e 0x252a55ec1810a11 0x142a572c65305ae 0x293c3a74b378f5e) (w 0xf4c36487689673 0xb7416f86d29677 0x1c004800a967b 0x2d0606d828e967f)))) (q (q (q (w 0x14425a1c2cf0cfd 0xba434846758cea 0x16cc2b885e8968b 0xf9c22e8404968f) (w 0x15c427b85089693 0x16d4319868c9697 0x2d3e3cb84cc969b 0x2d4600480070f41)) (q (w 0x179a5a9c57f0eb1 0x95c3d04b5595ae 0x2d6612b826296af 0x1a3a5a8c8b116a1) (w 0x194c1738b5b8b72 0x17a41e3894e96bb 0x129c5a2494f8bde 0xc9c3d14b458ca6))) (q (q (w 0xecc3464b5f864a 0x4843484b61876a 0x1284227411f823e 0x1012090c3e708ba) (w 0x26d25b1c3e7088a 0x24b25b2c6b30d7a 0x2d965b289310d5e 0x2d9e1928321080d)) (q (w 0x113a5b4cb630681 0xf9c06f846516c6 0x4060808404889f 0x247a5b5c55d0d19) (w 0x102a5b6c9870d66 0xecc26743998732 0xcb43134b6f875e 0xb34167887e96e3)))))))) (q (q (q (q (q (q (q (w 0xe541c9840a96e7 0xebc1da85ec96eb 0x2de625184cc96ef 0x2dee16182cf1109) (w 0x239a5bec45d0999 0x1f5a5bfcb5f049a 0xf443764b818136 0x13424a7c5ef129e)) (q (w 0x196c4204b83828e 0x1422420c86b0cb2 0xbac3764b8582fa 0x21944634b8785da) (w 0x2e263178a8e90cb 0x232a5c5c1890a45 0x269c4bc859d0012 0x2cfe4c08b3e9197))) (q (q (w 0x2cfa5c6c5990b46 0x24a259fc59f0b4e 0x16744964b8f8a22 0x2e344654b918fd6) (w 0x196432d87ea9197 0x2e562cc867a9727 0x1f723fac96f0fe9 0x2e5e4c28009000e)) (q (w 0x21e2423c257108d 0x16c42904b9984fa 0x164432d8b509737 0xb0c55286830b3a) (w 0x25144228a1e973b 0x13e45c24b9f92ee 0xebc1da85e6970b 0x2e8e31888ea9743)))) (q (q (q (w 0x2e9619283210805 0x132a5d3c2570fa9 0x199a5d4c3af0766 0x1f7a5d5c4750b06) (w 0x21fa5d6c8950136 0x1a3a5d7c2c1057e 0x9540054bb18b66 0x1eda5dac2571767)) (q (w 0xdec3e04bb784aa 0xb94347437b8b1a 0x1f0612a87d68b1b 0x276419f81831571) (w 0x9544134ab9949e 0x2eee12e8bb984ae 0x1d0c5c38b5b143d 0x2ef619b895896b7))) (q (q (w 0x2efe3ac84f90d99 0x2f062e3865f0d45 0x25625e1c4f70a0d 0xa945024bc586ce) (w 0xfa43b04bc78c9a 0x13e43b04bc984a2 0x26c3f04bcb849e 0x16fc3c1878e979b)) (q (w 0x49c26647838682 0x9d442e411d823a 0xc7411d8a72979f 0x13dc55e4bd18632) (w 0x2f56197851497a7 0x2f5e3fe87730805 0x2f664f589d30cd1 0x2f6e3fe87730815))))) (q (q (q (q (w 0x2f762a6855712c5 0x189a5efc0df0241 0x1e8a1fdc3fb04ae 0x28a4265455d8aba) (w 0x2f4615f8bd09453 0xf9c2318bd70cd5 0x141c30a840297c3 0x2f962c38abc97c7)) (q (w 0x2f9e11e82bf0639 0x24423c8bdb178d 0x18d4252868c97b7 0x27743ff866897d3) (w 0x2fb62d7852097d7 0x17a25ddc2991775 0x1f3c2f34bef9426 0xb0444147cf8d1a))) (q (q (w 0x2b9e0518ae697e3 0x2fce017873f0dc5 0x2f25e9c57917a5 0xd2420a40818102) (w 0x2fde09680b897eb 0x2fe612982b704b9 0x71254fc243153d 0xa7c5dd41c584b2)) (q (w 0x238c32688fc97f7 0x954194851697fb 0x20f25ffc26304ae 0x9541944c018922) (w 0x98457182571807 0x2fb65f686a2980b 0xd22603ca6b0691 0x17ba604c4170742)))) (q (q (q (w 0x992541c4d11506 0x29dc2874c0b8586 0x120c6004a778b32 0x1a0c32c8c019216) (w 0x5245414c0d8cfa 0x209a541c46d0796 0xff44e04c0f813a 0x4c426249c187ca)) (q (w 0x141c52c84029823 0x304e1fe881e94b3 0x101420f89d90ef9 0x27644e04c1587ca) (w 0x306611f831c982f 0x6942924c1b82ba 0x1d443b2850b06d6 0x6963be8781149e))) (q (q (w 0x167460089331079 0x24ce4858c0d0b22 0x300632d84830cfd 0x692606c0a3082d) (w 0x15aa0d2c53509ea 0x84630285fb0422 0x1a3237dc3d10df5 0x120c20b4c1d8ca2)) (q (w 0x308630a8520983f 0x141a611c651143d 0xfc420a4a5194a2 0x2d4e2b88b52984b) (w 0x1484613c7b10e99 0xf9420f4c2986ce 0x308e3278c229857 0x303250aca150805)))))) (q (q (q (q (q (w 0xe841a64c0d87e2 0x30b61e584ce869b 0x145428885a3068d 0x2b8e0518ae2985f) (w 0x183c618cb210c85 0x28c6024c338c12 0x2cd62988b34986b 0x30de3338a170995)) (q (w 0x30e63ce87070805 0x2a1250bca170cdd 0x19aa542c3cb0a76 0x16cc50f4a199432) (w 0x19243344c3b8b72 0xcbc20d4c3d8ae6 0xb7416f8a1e987f 0x2e2e2d78b8a9883))) (q (q (w 0x19ba621c60f0ccd 0x183c2834ad195a2 0x2fb624e8bec988b 0x100a3b2c7650ee9) (w 0x31263d98c4793b2 0x6b2625c8510809 0x2ce41b34c4d8312 0x289c2664b398a0e)) (q (w 0x1340194a278d22 0x23142c3890e989f 0x19242bd866898a3 0x315611c85fc98a7) (w 0x18f4351813b0d49 0x31143344c578b96 0x316e0ac831c98b3 0x16602b80590bdd)))) (q (q (q (w 0x6b262ec15100a1 0x57462e4c5f8482 0x12542ce868098bb 0x1e9e3d3850898c3) (w 0x1b1e363873d005d 0x318e23084a10995 0x132a5dfc4f7177d 0x18542834c658796)) (q (w 0x19a2634c40718cf 0x199a635c6490aee 0xa841454c6d95b2 0x198431f86ea98df) (w 0x285650a84ca8dd7 0x2ba241bc88f106d 0x11cc50c4c718c8e 0x6b403281ae98e7))) (q (q (w 0x934172827098eb 0x31e612b87c898ef 0x18cc59a417782ee 0x2a3c135894a98f7) (w 0x18d4252877b100a 0x13d4298850898fb 0xaa453145318afa 0x320612a87d498ff)) (q (w 0x32164218c8384ba 0x1012643c881059e 0x1dde04884790eee 0x1d82644c2e514a5) (w 0x161454a4c8b8496 0x323e3268ad4991b 0x14c62be8beb0a61 0x13425f5c09d04c1))))) (q (q (q (q (w 0x285e0a18473142e 0x324612b809b04c1 0x1f22640c2571901 0x31e412e4c9384aa) (w 0x302420c4c799446 0x32563d5866e9813 0x105c197845b0a0e 0x27ac5824c978832)) (q (w 0x2fe442d4b0593b2 0xd6421386a29933 0x2f8a64dcaf10b96 0x19b43fe87730f52) (w 0x285e1e58a16993b 0x186264fc76d0f59 0x328e2118ca18eda 0x1452652c6470d19))) (q (q (w 0xcc0d74ca7868e 0xccc19c89c29953 0x32b613685249957 0x992657c3cd06dd) (w 0x13d45674cb1814a 0xf342674acf8a6a 0xf340a584d09967 0x32a663a8ca88297)) (q (w 0x106a639c2ab18e5 0x14d449e4cb58692 0x32de12b825c927b 0x2e9e4f98ba714d1) (w 0x27c265cc1990a55 0x24455d4a7594ea 0x50c2368a3b1977 0x288c42187c89477)))) (q (q (q (w 0xc641188c5c9087 0xb1c5764c5d862e 0x32f6312842a95db 0x125616484950d05) (w 0x27c21acc02506b1 0x19f24f8c7b51016 0x27ac3334cbf8b2a 0x330e19b84069983)) (q (w 0x1dec3d88c210845 0x34229dc53b06a2 0x12c0188c21817a 0x331e3d5866c998b) (w 0x1442664c5970cf9 0x311c3a74ccb8b1e 0x14943b28406988f 0x13d41f28351066e))) (q (q (w 0x1d961618a76880f 0x2e6a53bc479191d 0x27343a5875f06a6 0x15b23a5c3e707d2) (w 0x2e6e30d8215043a 0xd721adc02506b5 0x94c5dc435d804a 0x20f6485883c9773)) (q (w 0x2cfa5c6c5951719 0x27c5c04b3f8b2e 0x2f360528bcc9703 0x1bd2647c5990a1d) (w 0x194409046f5803a 0x31de31b8c768243 0x13f2482c5351209 0x1af45ce44fd849e))))))) (q (q (q (q (q (q (w 0x2f7e32a8bde973b 0x2eea5f0c64b17c1 0xa945754bbb8546 0x204e40c881295d7) (w 0x1b1a02fc14700bd 0xecc47446c78642 0x113e32a844e91d3 0x30ea37dc3af0df5)) (q (w 0xecc4a94c3b876a 0x32ae1908caa92a7 0x326a2aac55512ad 0x2d845ad49578c7a) (w 0x1da42da83d296b7 0x1d1c1aa83930dba 0x1334265805d0da6 0x2a3c09283b50032))) (q (q (w 0x1e74383894b0412 0x1ff43b984031002 0xf9431a84a5083e 0x1fdc4028be90ef6) (w 0x49623586470cd6 0x198c32f86611079 0x15560c085548e0f 0x332547c63716b5)) (q (w 0x164c5cb4b5b8062 0x96457e45a18b42 0x2bf658784ea84b3 0x2c3e15c825313f5) (w 0x2ab2584c3f91611 0x27ac6364c9b8b22 0xcdc64e4c6d93b2 0x9145394c9d8b0e)))) (q (q (q (w 0x228a666c31d0632 0x94c1314ccf84fa 0x334e02487ca99a3 0x335634882090d19) (w 0x23da66bca0f0c85 0x60438f4cd98a22 0x11ac205471f8b0e 0x337619b8c6899b7)) (q (w 0x171c3004cdf8a96 0x11ac6184ce18b1e 0x33964e58a6299c7 0x339e301839f0bf9) (w 0x1552674c0a515c1 0x4cc6414555866e 0x120c2488aac9907 0x33b6303866899d7))) (q (q (w 0x19fa519ca3304c5 0x23d2677c67d074a 0x165c00445d78bae 0x191c4a54cf18b4e) (w 0x9660cc825899e7 0x99267ac8090d1d 0x9cc4514cf7813e 0x306c1778c5c99f3)) (q (w 0x152c4ad4c1b8566 0x2cb6596895a98bb 0x28c267dc15f09dd 0x9cc4904cfd8576) (w 0x34065278a6499ff 0x207a67fccff11dd 0x9cc4774d038146 0x341451589209a0b))))) (q (q (q (q (w 0x28ae4c083b7077a 0x19041728a5312e5 0x2cb44be852911de 0x1fdc3fe8805141e) (w 0x2aa44858bbb152a 0x26144c489750c56 0xef435e86b70d82 0x33fc468856f0772)) (q (w 0x28ae45889811456 0x25d4052846b12dd 0x20dc49086c104ca 0x19a414c82a5053e) (w 0x2fe4485864d0cce 0x15bc1c2838706fa 0x18c44774b2d93d6 0x1f9c62e86429a0f))) (q (q (w 0xe1459f85a1165a 0x2604515859b12f2 0xedc1de86031a0e 0x260451588b10472) (w 0xee41de85288b43 0xd444f189049457 0x59458949e389ea 0x2cb613a88ee9627)) (q (w 0xcdc4ad45a18b42 0x2b163168ac4967f 0x282a62ec09f15c1 0x298c4684a0b8872) (w 0x1e42684c299057e 0x342668481331446 0x25f2685c2bb04bd 0x2cb44584d0d8a52)))) (q (q (q (w 0x23bc13989210482 0xedc2d089810bfe 0x104c28945a1877a 0xd440d2841e8bff) (w 0x100c5438666834b 0x1e42458c3370afa 0x3fc080498184ae 0x2cb60ac83148203)) (q (w 0x3fe08280ff0999 0x19a2082c18d1669 0xbcc356418d8b0a 0x20f41dd83bd0e0e) (w 0xe161c3838506fa 0x1ab64e285ab0a21 0x2ffa383c2cb19ed 0x15444ad483d814a))) (q (q (w 0x2ffe1a8841e966b 0x25f202ac05506dd 0x32443c84d0f963a 0x344e12982609a23) (w 0xee41de85391a19 0x2f644044d0d8b42 0xdf430f86ac97b3 0x19942d085db070e)) (q (w 0x242a1becd051242 0x9bc47743879552 0x201429d8527128e 0xd4458e87e50f62) (w 0x16d429c862b0c8e 0x190a137c95b0b42 0x19a229dc5a1166a 0x187c288856f1502)))))) (q (q (q (q (q (w 0x191c1dc83bd0a52 0x1ab468489788d5b 0x25f429d87e713d6 0x18ac682892104de) (w 0x14ee21c8c3484df 0x20e429d827710d5 0x9be137897311de 0x59427746ad92de)) (q (w 0x23ba540c3b70776 0x2cd643588ef84ee 0x34562be854519c5 0x344268bc62b0c8e) (w 0xdf46864d119446 0x1ff4507864306fb 0x242c62e888f178e 0x343668289211552))) (q (q (w 0x25cc4ad83e51161 0x2c4c540843b08b6 0x34344bc8d1712ea 0x341449086ad166a) (w 0x1ab631586470b42 0x2b840438b3f18d1 0x199c4b78479111e 0x276452789eb1a12)) (q (w 0x18ac32386430fce 0x24842d085450afa 0x1482540c9791a0a 0x1014061861506c2) (w 0x223c04884790816 0x3414490813f02be 0x1a1433286ad0d86 0x1b7c3f287b10bb6)))) (q (q (q (w 0x190c3f389d90fe2 0x21ac137896f0aa2 0x2b862d085b50c56 0x2c4459fc2991a21) (w 0x131c2758afd08b6 0x1a1433286ad0d86 0x14a2275c5a10bb6 0x2b844be8afd8c82)) (q (w 0xeec1de842d0152 0x1f9c4f584eb0772 0x168431585510c86 0x2c1c4b94ae184de) (w 0x223c048847915c2 0x341449084eb02be 0x1a1433286ad0d86 0x1f9c4f589d90bb6))) (q (q (w 0x9bc4b785510c86 0x13ae2d0862b10d6 0xa6412e8a231301 0xef457e49739622) (w 0x5bc0e043b98772 0x148c0ff828303a6 0x15cc27d85e90ac6 0x1e2c38e8743187a)) (q (w 0x251c5a681290682 0x118c1dc897d0b6a 0x13ac21f841d12e6 0x20144f587671756) (w 0x1f943f387ed0f62 0xeb44ad85510c86 0x131c3158647126a 0x1a1433286ad0d86))))) (q (q (q (q (w 0x9bc4b785a10bb6 0x18ac36c8bc68383 0x242c62e888f06fa 0x24840e08a811552) (w 0x10f461a41d39a0a 0x1b0c41c81d312de 0x176c34286650d5a 0x33ea0e0c1c10b42)) (q (w 0x116c23589750d72 0x341449083b70776 0x19aa0e9c1c11312 0x2f1c44781d3167e) (w 0x18f451541d38c9a 0xe1a137c1c11312 0x190c3f389eb03a6 0x18a431e897d0a72))) (q (q (w 0x26242d08d051242 0x9bc68742838382 0x1ff4507826f8b42 0x2484141838503a6) (w 0x74e0e089891a0a 0x23bc435843d1625 0x262468289210d72 0x7060e9896f0382)) (q (w 0x74c4b782991961 0x2344162883c8507 0x19a44bc856f0b0a 0x20e43268283154e) (w 0x25bc2d08d051242 0xa0e3f389eb03a6 0x24844478aeb070d 0x27ac0e089751a0a)))) (q (q (q (w 0x32c44b741c18fce 0x248448582b303a6 0x70414181c11a0a 0x1e420e0cd0704de) (w 0x2cd41618a23147a 0x2e0a0e0c1c1130a 0x16cc3ae41d387a2 0x7060e08cfe84df)) (q (w 0x133a141c2bd0d01 0x2af2159c4cd072a 0x142215ec5810a92 0x182415e42c58a92) (w 0xdf64ee8506857b 0x1421c2cc070829 0x7043f140518382 0xbbe0e082ee870f))) (q (q (w 0x29ca1cac1c11535 0x70453e43ad8382 0xee60e089c8876f 0x8ba004c1c10011) (w 0x704003422f8382 0xeee0e08a9e800f 0x33321dec1c117a1 0x70467843d18382)) (q (w 0x16860e0876489d7 0x306a356c1c114a9 0x181c57441c18382 0x1d763ca84ac8e3b) (w 0x18ee31d863911e5 0x10c23b2c4910fd5 0x2e42010c021004a 0x1e4a012c92d0b22))))))))) (q (q (q (q (q (q (q (q (w 0x2419447918012 0x1f8e1a2838f000e 0x20e600380090fbd 0x20f600380090f8d) (w 0x258a435c3f90c4d 0x259a447c5510a8a 0x223e44789a70a96 0x189a41cc4911071)) (q (w 0x165428b48d18cbe 0x242e5eb8b1091df 0x248643d863710b9 0x1cf249ac60b0b6d) (w 0x19a24adc3550e76 0xd64578496f97de 0x1b603685fc92e7 0x243dd49758bf6))) (q (q (w 0xc40284979800e 0x25f606780d3016e 0x1a8a4c0c0070fad 0x1424c2c661097a) (w 0x2c524c4c16102a6 0x198400449c98cbe 0x244c04a2b8cbe 0xb252ac4911303)) (q (w 0x10c21b5c36b0d2a 0x30e2063c1ab018e 0x202440689d90eda 0x494459443187ca) (w 0xa641324a73916a 0x2a0632e867c94fb 0x2ad254dc347191d 0xcdc52789d91636)))) (q (q (q (w 0x1f944028ae4953f 0x2a6e1d08a9a95c3 0x6400e8b03107d 0x250e1d8894295d3) (w 0x32ca57ec4a51855 0xae41324b13828e 0x99404b8b70962b 0x21f258dc2bb0cba)) (q (w 0x31ca59ac8a515d6 0x25c3e44b3f8292 0x2dc62a68642969b 0x2e0e00c801d0849) (w 0xc9449f84a5083d 0xf042654b918646 0x16ec3b08cf49757 0x1fa432144fb89f6))) (q (q (w 0x40608084cc8fd3 0x1fba3f9c32d0fe5 0x14cc36c4bd18f3a 0x1b2c38a819297af) (w 0x301e3e185c097df 0x2df260dc6d90cd5 0xefc2684b7d8942 0x13d429b8be49873)) (q (w 0xacc24f8a1e8a6f 0x1d962418764893f 0x1fb25e8cbd10c85 0xcdc52e4c3d8ea2) (w 0xb6c16b88e298e7 0x333619b88cc9967 0xdf2678c33f0a15 0x1e4a1bec7750c1e))))) (q (q (q (q (w 0x2c522cbc597000e 0x94c6854b15813e 0x33ee13a88e499eb 0x33445fd4cff84f2) (w 0x33fc67c4bfb8532 0x33e60438cf499a3 0x2c6a682c81f1251 0x3f42014b1b84a6)) (q (w 0x20e6241883881fb 0x33c265ec61f1979 0x25c3ea41838306 0xfe405a842e99e3) (w 0x34262c887f49a0f 0x100a076c13501d9 0x308c3474d0d8ede 0x311c1b34d0f9876))) (q (q (w 0x344624187e2988f 0x345e12b82550f75 0x346646f829f1189 0x1d5c3e683c90dad) (w 0xa5a1e4c6fb0b7e 0x24aa076c29301da 0x1294632429794ba 0x346e0518a1094bb)) (q (w 0x94c5118cf11a15 0x275c47d4cf18576 0x342a68ec2271a17 0xc3439b879d1586) (w 0x321c15381491a3a 0x134411089528e6f 0x1e74347830d1522 0x1fbc4028739149e)))) (q (q (q (w 0x190c3f287f10fce 0x1cdc47b854b066e 0x238c3298a2711d6 0x11b41538cf11966) (w 0x239c4108c870292 0x2e9c461473791ca 0x1cde4788737174f 0x342e1da83b30d25)) (q (w 0x89c5618a1b0619 0x18664f686189437 0x190a68ec2730e6d 0x75c6334d1f8a96) (w 0x293c54f8a8d0806 0x1f943f3872f13b2 0x24a419b854b0c86 0x2404172824d185e))) (q (q (w 0xa645bd82bb08da 0x1f220ebc91d18f2 0x34865118c2f947a 0x348416681d7118d) (w 0x1f820ebc7371a3a 0x348e5118d1d947a 0x75c692c2731245 0x28f43c941d78e6e)) (q (w 0x16041e5882c8e6f 0x288c3de482d8a8e 0x349e1328097013e 0x13441b288511485) (w 0x1dcc507879d0c86 0x31c447587fd1002 0x152c36d8aba9a53 0x5241558d288db7)))))) (q (q (q (q (q (w 0x23f42358cf71102 0x75c690827311ca 0x288c51e87dc9a53 0x34b651e87d49a57) (w 0x1ef2697c32b1979 0x23f2698ca23147a 0x207c47b4d3384e6 0x23ac321854b1a6b)) (q (w 0x11ac58887fd141e 0x34de1398d330532 0x190c48e854b1a09 0x11ac58887fd141e) (w 0xa640eb8d37125e 0x9cc47841d79a52 0x75c694c9231a0b 0x30961a48c2483af))) (q (q (w 0x23ec4eb8d1f11ed 0x202c3ce8a0f185a 0x238c0a48ae5101a 0x23ac67884a5190e) (w 0x208c29d4ae591e6 0x2d4601453b95ca 0x34c067801f13d2 0x4c42614ae58146)) (q (w 0x160028d068987 0x187c12a80210651 0x2b94261800513d2 0xfc420c84170906) (w 0x9cc29d40218146 0x95469744c383ae 0x1264228800513d2 0x2b941d08265022a)))) (q (q (q (w 0x10e41f88419082e 0x152c66c41158146 0x283c54a8af90ade 0x175c404880b13d6) (w 0x22045fd8b151966 0x23ac32384a5167e 0x9cc05188fd11e6 0x130e0eb84c3022a)) (q (w 0x133a29dc3f3183d 0x3e45d5405580aa 0x6dc0df849f143e 0x2a3458980d901be) (w 0x2034399879d18de 0x24742528a53101e 0x246448f8439124a 0x247224fc6531052))) (q (q (w 0x37c0db8a1f0782 0x51c6378a8d0996 0x289c399879d0282 0x247c529880f101a) (w 0x129432988291232 0x116c24887eb0ab2 0x8429d8417124a 0x231c172824d093e)) (q (w 0x2dec67a82cd1202 0xa640518a1111ca 0x860eb84c31a42 0x2be42b7854b171d) (w 0x202c4f58a0f152a 0x344c480449f9012 0x247424f8cf305ca 0x249469082990146))))) (q (q (q (q (w 0x2394010892f022a 0x23d2010c1d70986 0x28f43ef411584e6 0x45608a892683af) (w 0x25c13040218042 0x1ecc656449f84ae 0x14d427a87611946 0x9543ef44c386a2)) (q (w 0x175e130853b84ae 0x1eda529c75306d9 0x24c23dbca23147a 0x227a010c021155e) (w 0x2abe1558bfb013e 0x2b9632884a10d21 0x1214589c5911301 0x2cfe630867f0cfa))) (q (q (w 0x38e1f383e901c5 0x2a6e5ca8a9b191d 0x1daa0f0c1e1020d 0x81429146e98dd2) (w 0xb3c5118b80971f 0x2eae139885c9703 0x1e7a5fdc27b0042 0x26c0054c0384ae)) (q (w 0x28ee1e58a3a983f 0x2172630c09b0fb9 0xc145fd4ca384f6 0x21442054bfb8d0a) (w 0x276466cc299195b 0x95c1fe80a69a0f 0x326442f4d1384ba 0x32cc5fc88c29933)))) (q (q (q (w 0x33f447e4d2f85b6 0x28c442f4d379966 0xfa40724d3985ae 0x1bb43818405089a) (w 0xb5c0878109006a 0xc1c18582df05ba 0x94c4f088691022 0x1ff43b988030e0a)) (q (w 0xae442b84790cd6 0xb5c42f8d2f1a72 0x2822072c3070c8e 0x1e450f834116d6) (w 0x1b343ca83e901ba 0xe401a8b3d0dae 0x43c0848b07006e 0x1ff440287050ee6))) (q (q (w 0x5b433587f71006 0x25c44087d508f2 0x2fec2638087013e 0x208432382df05ba) (w 0x98416d88e711da 0x32cc12983070616 0xb6c69b8d2f01ca 0x37629a840680f3)) (q (w 0x2ffa072c29910a1 0xc9c290410987ca 0xaac502416d8646 0xb7e1548c8c85bb) (w 0x15b2183c53312c5 0xcec201430b8416 0x2a4c58e440788ee 0x2784522444d928e))))))) (q (q (q (q (q (q (w 0x27861828cd0928f 0x161c3fe87a91209 0x9cc4794a0598fe 0x1c1c16e888096d7) (w 0x28143f388c313d6 0x191c47b853f0c86 0x322c4a34a0584e6 0x270a4a3c9d907ca)) (q (w 0x5fc0c28589089e 0x29a413088c3010e 0x251c5b5843b197a 0x31cc48285bb093a) (w 0x2764527868f0d22 0x1f9c3298bc9100a 0x13d419b88e30fca 0x33c4643853f0c86))) (q (q (w 0x208447688e711ee 0x2814699827317f6 0x23ea502c9cf06b6 0x304c5024c8b84e6) (w 0x323613988f8940b 0x281603c8bab140a 0x2202633cc670811 0xb7616e88c30e0e)) (q (w 0x2efa16fc64705be 0x100c049808d08ee 0xf9452289470952 0x3f4145494793b2) (w 0x141c63486170c2a 0x47c0a286f481fb 0x17842ef830d06ce 0x1cbc19b894701fa)))) (q (q (q (w 0x293c4ec87f10e72 0xa743f787530fce 0x194c348868f16ba 0x154432187e5100a) (w 0x33c464388e31a6a 0x1f9c4f582df1a66 0x208428c85510c86 0x273c1fe88e711da)) (q (w 0x191c63f82dc828b 0x10bc22b80f085bb 0x2c240aa80b7027a 0x2dac1dd843b0c82) (w 0x12744a3856f0bfa 0x1a3c34880fd0b5e 0x238c0798653053a 0x1aec6788c8705fe))) (q (q (w 0x293c4f582dd1a66 0x1f9c397880513b2 0x152c19b86430fca 0xc144dc8bfb0d0a) (w 0x322c47388ed1042 0x23dc4e789e1028a 0x2eac13983fd103e 0x102a03cc079140a)) (q (w 0x3c63fe877317aa 0x6140148013166d 0x9ec03c4013806e 0xc8419385068053) (w 0x4f60b7819481fb 0x165a0a2cc611139 0x1e4214ec8cd09d6 0x307c13242dd800e))))) (q (q (q (q (w 0x15bc2fd42df9446 0x3464383888285ff 0x25c3ee429f853e 0x11dc01c810c88af) (w 0x165e2a888ea89d7 0x33d2204c6150811 0xafc13245e19702 0x251e1618a228f23)) (q (w 0x26124dcc63d1391 0x122441c49858c7e 0x27260b08b5a9073 0x1c72502c2c11909) (w 0xadc538471d8556 0x2b3e31c8ace94e3 0x4224a1c01d1285 0x1adc1e841098c72))) (q (q (w 0x37631c80dc87a3 0x2bf2082c6330209 0x14d44f146358c6a 0xc9e1938bbe93c7) (w 0x13ea14fc2ab053d 0xed41e444fb8c66 0x4e19c80128793 0x343a261c6390985)) (q (w 0x182c3a54afd9a16 0x168635e85a08e97 0xa7a4f1c63913c5 0x193c27d429f8552) (w 0x4e047801289f7 0x1e7a047c3e50e95 0x15fc633474b9446 0xf9c3864b098676)))) (q (q (q (w 0xa631580288e1b 0x2cde481865316fd 0x2d6e00e801b0a49 0x1f5a183c53f060d) (w 0x18946044b6b813a 0x2dfe051862584c2 0x326a5c0c59d1081 0x201466a4bbf8b3a)) (q (w 0xa0e32e828297ab 0x99412e82551799 0x2fee09987dc979b 0x2b4a60fc06707c1) (w 0x1d7a630c46307ce 0x11622bdc58b0af6 0x246a03fc43500fe 0xb3c658491b859a))) (q (q (w 0x129c3068c6e98cf 0x1a02306c65301b2 0x1e264dc65d0576 0x2e0434140798c56) (w 0x32f651e800a9703 0x334667b8cfd1105 0x101203cc0791a09 0xa6a07cc0f901ea)) (q (w 0x2a3214dcd190552 0x142a127c24f0376 0x191c4c14cf7864e 0x118c3864b6196c2) (w 0x20fc50f470d8c96 0xd2c1d5483f927e 0xec461589708697 0x30ae28b8978927f)))))) (q (q (q (q (q (w 0x13f241fc971107d 0x125a0bdc17b0316 0x296c31f8cef164a 0x296e1f384048317) (w 0x22e22aac55512d1 0x62c33f4b258a22 0x29ac2d1850e8317 0x29ae2a889588a1f)) (q (w 0x90c0d980670c05 0x12fe25f86a69a17 0x269a687c12f05f9 0x232e5c688cb0b22) (w 0x1fe1fb84bd00fd 0xa7646685a70539 0x29222d3c09113fd 0x8c0d74a498d5e))) (q (q (w 0x2f2c1a1401f803e 0x6be64082608047 0x15bc2be851111b1 0x238c5878880971b) (w 0xc8c19284229797 0xed466985c09a33 0xf0c1e78afc99a7 0xd4429f85249a5f)) (q (w 0x10cc58e4d358c5e 0xa5e14b89288867 0x19ac337864d18a1 0x34de32189cb18a3) (w 0x314e6358c5311b1 0x24bc46382a31201 0x161c53c429b8536 0x24042c389d094f3)))) (q (q (q (w 0x31ae494892f118e 0x2f9269cc4731835 0x7fc611454f8a9e 0x16b20ffc68d0d26) (w 0x19fa69dc381071a 0xe342d44d3d8cba 0x80c3474d3f8702 0x2602173c2e70512)) (q (w 0x2c3c42b4d418b46 0x29562418a549a87 0x190a540c2b51501 0x48c3484d4595e6) (w 0x19fa6a3c2e90516 0x27ac5994d4994aa 0x15dc3334b3393b2 0xab433746498c92))) (q (q (w 0x2b343334d4b8b0a 0x353e15c88849a9b 0xd62421c2b91085 0x194c2c64427884e) (w 0xca419684148b1b 0xe3e1c78009000e 0x2fda42ac855118d 0x2faa062c0c500fa)) (q (w 0x28c0674bf784ae 0x331e2c38cc69aa3 0x58418e454f8a9e 0x35561ca831a9aa7) (w 0x2a3406c80db0d9d 0xbba367c6530516 0x355e18e831702c2 0x352a663ccc70a6d))))) (q (q (q (q (w 0x6fc1374d5988e6 0x30cc284426f8ca6 0x234631e88d09ab7 0x141a1a1c0110685) (w 0x29e26aec57d0a8e 0x29e64f58a4f0302 0x191c5888bd50fed 0x357e013836e97ab)) (q (w 0x281e1458a070cd1 0x18323dfc2570f7d 0x9ec03c42e985d2 0x31662c38c589ac3) (w 0x2ca43214d638552 0x359668f89649653 0x308602580651841 0x9726b3ca2f1549))) (q (q (w 0x35523dfca230f7e 0x355636084d90976 0xf741d68a030635 0x23e2501c6c109e2) (w 0x30e45444d6984ee 0x2aac18d8051027e 0x9041c386b713fa 0x13440a386d693fb)) (q (w 0x12842df83c90f9a 0x2bec173868f037e 0x26c4172860d151a 0x212413a88bb13fa) (w 0x9344bd89491096 0x18c423985db0c9a 0x1e743fb88050e5e 0xa6447c8aeb1002)))) (q (q (q (w 0xafc46d82af1222 0xb0444c8d6910ea 0x18363df82c3135e 0x298c3fe8a0f1ac9) (w 0xf1437b49fd8c62 0x1b3436b87ff066a 0x162c3e287cd1622 0x1d5c2df847b0072)) (q (w 0x31bc17381bf01b6 0x19343478a8d049e 0x15042b78a2c866b 0x283c3fb86430cd2) (w 0x16bc19a87310e5e 0x2bec34784a90956 0x19344bd89491092 0x9345ec89650bb6))) (q (q (w 0xb9431886c10c9a 0x18344d089fd134a 0xb0c4d782bf11b6 0xabc48882c11132) (w 0xcd647c87bf0532 0xeb435083dd0c05 0x280c25d83950636 0x18344d086c102ca)) (q (w 0xf164258d6910ea 0x212c1c382751175 0xe1e36081650636 0x11ee2698a010d51) (w 0x269423d8d551655 0xc3c1208541193a 0x10f44c88479070e 0xcd44d88965078a)))))))) (q (q (q (q (q (q (q (w 0x226414c88f91096 0x193415f88db0582 0xabc48882c3135e 0x35a443a81650f7e) (w 0xcd630689a10d82 0x1e0a1c3c4b71405 0x2bec34781bf01be 0x2a346a382e718de)) (q (w 0xf16326872f100a 0x19ac4c8845b1819 0xb941e287f7178e 0x266c21d83871362) (w 0x26840b28631066a 0x176c6b488750c1a 0xb0444c82991096 0x23e412682bf11b6))) (q (q (w 0x244416189af0c9a 0x190a19ac7bf055e 0x283c47c86311566 0x193414c86690ffa) (w 0x26b42c282af1222 0x236c16189af066a 0x63219ac7bf057e 0x194c510418d8546)) (q (w 0xf162c2882e870f 0x117e325845f0ccd 0x299a23dc2571481 0x323449544a98d5e) (w 0xf942db4335866a 0x16de21c84168957 0x914177460d87e2 0x12562ce84948cd3)))) (q (q (q (w 0x19a618c86690639 0xbba3c1c64b18c1 0x1efe18e83190476 0x7fe61d81ff0bd1) (w 0x3322424c46b14c1 0x19340c6484b858e 0xc6411f82ee90eb 0x190a44cc2b51aae)) (q (w 0x11e460d48bb8aa2 0x1fe31f807e91b7 0x208c13a801f1035 0x2adc51a8d1e803f) (w 0x118e2318a5a9037 0x100a411c5910dc1 0x11ac458837d86fa 0x14641ad48b1866e))) (q (q (w 0x15ae28c856a86b7 0xcd21aec51906b9 0x14a419a45cb8b96 0x14ae29583348a53) (w 0x67a296c52d0669 0x14642ea419f8a32 0x176628c85d88bab 0xcd2320c6410669)) (q (w 0x171419a463d8c7a 0x17462e883348b8b 0xcd22e9c5d30669 0x66419a45cd8b9a) (w 0x66e0cd83348333 0x150247ccaf10669 0x205c19a45418a32 0x244658c8334902f))))) (q (q (q (q (w 0xcd2495cc570669 0x1464108452f8a5e 0x25264ab83348423 0xcd212cc2590669) (w 0x26e419a495792e6 0x25ce28c8a5692cb 0xcd24bdccb90669 0x146414b49919542)) (q (w 0xcd64688334852f 0x22c430886151a99 0x11ac2a383370afa 0x173c17a86a88a33) (w 0x22c6161831c8a8f 0x131c21e8839071d 0x20e615d8d3c871f 0xe241c5838f1ac1))) (q (q (w 0x18ac342802106fe 0x7c182827b0fae 0x129c08f84cc8043 0xe3e6428880823f) (w 0x1b3a468c1990a59 0x7c02846cf8542 0xbbe00f82ee80a3 0x1d521cac01f0729)) (q (w 0x7c1d64755803e 0xede00f83b6875b 0x10ba1dcc01f0771 0x7c1bf442f803e) (w 0xcb600f832c86ff 0xe221c5c01f0715 0x7c1944389803e 0x8be00f822e8653)))) (q (q (q (w 0xeea4cdc01f1809 0x7c1de43bb803e 0x268600f8c34877b 0xf424a4c01f1291) (w 0x7c35643d1803e 0x70600f81c08d5b 0x26224bec01f12f9 0x7c58d4989803e)) (q (w 0x1fce00f87f2934b 0x19a24d6c01f1aad 0x7c3df4669803e 0x7e00f88988f7f) (w 0x22661f886410c4d 0x1efc4d68153045d 0x2c0c64f89048f7f 0x18324d7c3510c72))) (q (q (w 0xad44d649b18146 0xedc10782fc856b 0x1a8c2fe89750276 0x93c36749b98d4a) (w 0x10a621480d093fb 0x280632c85c50ad9 0x12fe1d684bf00a1 0x268a3efc1330fbd)) (q (w 0x1f7c0534a039816 0x280c0eb8bad01e6 0x32dc4d182c3128e 0x75e08a89a30586) (w 0xe523efc5cb0d45 0xcd43f1415382a6 0x11e464e46eb8dd6 0x268e12a89e88fc7)))))) (q (q (q (q (q (w 0x280e31e85cb0d49 0x347a510c2090b81 0x1b643374a3599ca 0x2dc453c87e69483) (w 0x296e12989e894af 0x29fc44a8c5d124d 0x235c0eb8665055a 0x29fe33781d6924f)) (q (w 0xeb2544c2af1359 0x2a861e8831702c2 0x19340c689cb1175 0x102c5438a7e831b) (w 0x21c4938961066e 0x263404f889508f2 0x235c2c385d70146 0x340c4cf41d783ae))) (q (q (w 0x23d20ebc5d703ae 0x75e0eb887104ee 0x181c30787a70c85 0x21c612a82608baf) (w 0x12fa44ac19918bd 0xafc18b44bf8cc2 0xa9460d48d7846e 0x45429d89c491eb)) (q (w 0x1adc550411583ae 0x1efa29dc23d03af 0x11bc26842b18562 0xed4290446f8782) (w 0x107c30a87bf8762 0x1d34493c77b0f62 0xebc015854306da 0x30a2015c3b30762)))) (q (q (q (w 0xebc27a8535066e 0x2ea24b0c3b50762 0x35145d0498d88d6 0x30f41b3499f8aa2) (w 0x1c39a49cb8c86 0x1afc08a4a7f8012 0x57e0af81148d7f 0x45235cc6b90229)) (q (w 0x1aec08a46b18d62 0x122624481148d77 0x45221ec43d0229 0x1b0408a44df89be) (w 0x134e26981148d83 0x452247c48f0229 0x122c08a415b82b6 0x1ad635a81148917))) (q (q (w 0x452246c48d0229 0xf5c08a4487890e 0x12de25b811487af 0x452259c4b30229) (w 0x12ec08a44b5896a 0x12e625c81148977 0x45226ac4d50229 0x136c08a44d789ae)) (q (w 0xf761ee811489b7 0x4521ecc3d90229 0x137408a44e789ce 0x138e271811489bb) (w 0x45221dc43b0229 0x136408a4437886e 0x5960b2811489b3 0x452270c4e10229))))) (q (q (q (q (w 0x139408a447f88fe 0x1206240811489cb 0x452258c4b10229 0x55408a415782ae) (w 0x59e0b3811482ab 0x4520b1c1630229 0x13a408a44f389e6 0x13b6276811489d3)) (q (w 0x452277c4ef0229 0x131c260411589e2 0xf7e26383de8983 0x126224bc4c7092d) (w 0x131c0b54499898e 0x1106263844082d7 0x1b0a278c4c70d89 0x1adc2a344c7898e))) (q (q (w 0xa7e332829e8a8f 0x16321c3c637070d 0x18e45ff458d8c6e 0x1b1600d8bee8d87) (w 0x351a543c29b18d5 0x194c1734aa18ca6 0x281e3268a0685cf 0x7fa4fec2a113f9)) (q (w 0x116c5d441ff9742 0x122433f4ab38f3a 0x2c6625b86a295e3 0x169611385a5119d) (w 0x187c12b838b0a5d 0x1684161825d128e 0x194c67e89088a5f 0xebc31585510f9e)))) (q (q (q (w 0x25fc2b783b3076a 0x2e7c4ac89d70a22 0x11c1b88375008a 0x22ba58dc3770086) (w 0xc7412088ed04ea 0x21a413b88ec9657 0x2cae59581651743 0x242468f8a930b19)) (q (w 0x18ac1da825311da 0x24264ac8b1b04ba 0x247c58dc27311d9 0x24245d6c2c31753) (w 0x2f664cf897e9213 0x190a5f7c56f1536 0xcdc4e54c05987a 0x30361d883af0a96))) (q (q (w 0x261c32b8bef0cf9 0x25b46068b9f1212 0xdc41ba804512b2 0x2fbe1bb8043008e) (w 0x16942a88d4516ed 0x2fbc3578b6d12fe 0x10c4b68c0d173e 0xdd41b88047008a)) (q (w 0x24244c3895906ee 0x1fbc55986808b4b 0x15444cf86430ade 0x256435786b112fe) (w 0x267e48489870cae 0x120c53f859117b1 0x33bc33e867f0ade 0x195c4ac85a5133e))))))) (q (q (q (q (q (q (w 0x23b22d2c909130e 0x2eb42d289098c62 0x267e25b883e8b4b 0x18e41d983b1124d) (w 0xe1430e86a2924f 0x122427485990be6 0x2db624686829567 0x2dde276806b09d1)) (q (w 0x4540698487183d 0x2e840b280a309da 0x2c6c48f84371743 0x29fc12a8334975b) (w 0x274243847f0e6a 0xcd61978419082a 0x23b220ccba11751 0x1dec056c425015a))) (q (q (w 0x190c4348ba18fca 0x29ac3178419087a 0xec44bf8bad12e2 0x1db405644198766) (w 0x23e44c38b61101a 0x18bc2d283b30762 0x6cc120891e815b 0x22bc1b6802704f6)) (q (w 0x14fc493802b0e9a 0x18bc1d883af015a 0x21a44ac83590057 0x106421b843d12e2) (w 0xf8c19a8986815b 0x1d4c20f8b6106ce 0x1f943f7877b100a 0x16941d983b1075e)))) (q (q (q (w 0x2b42a583359a3e 0xf5c24384e8924f 0x2c4414c8b2a975b 0x202458d89eb123e) (w 0x29fc5e0898716c2 0x16944c1845b08fe 0x309420c80ad175a 0x10c493883f0c82)) (q (w 0xdd41b88047008a 0x2b420c8bad06ee 0x29fa493c95912ee 0x20fc5e085cb130a) (w 0x18a4315862f130e 0x11c0228043124e 0x2eb41bb837506e2 0x347a314c419015a))) (q (q (w 0x18b43df87b10fca 0x25643dfc53309ea 0x1062314c9770c52 0x144241fc6291996) (w 0x9f445781b30bf2 0x105c05180c910d2 0xfcc23f84ed09d2 0x2eb4314883f14fe)) (q (w 0xd9a056c419015a 0x14fc293832f184e 0x6240cc85150c5a 0x28c04e8ca90e6a) (w 0xed41d883af1336 0x25c401588688833 0xae21b843d084e 0x261a20cc0ad0832))))) (q (q (q (q (w 0x10c315862f133e 0xdd41b88047008a 0x2684434442786ee 0xac20c88af04fa) (w 0xd9a015c959015a 0x1fb43a9876716aa 0xec41d786430fde 0x25642138419876a)) (q (w 0x2b4015897f14d6 0x283c68f89588057 0xebc2be85e70fa6 0x260c0158977076a) (w 0x18a605684270b4a 0x25dc4ac87bf0669 0x25c405684270056 0x25645d08d1e866b))) (q (q (w 0x25c419a843d10d2 0xac4bb83b30762 0x233a19ac0ad084e 0x2cac14c82bf14c6) (w 0x202458d89eb123e 0xcd425b898716c2 0x16944c1862912fe 0x2b4213802b12ee)) (q (w 0x180c0d4852c815b 0x109e2a58958866b 0xae0158977015a 0xebc2be85450bcd) (w 0x2b62d28983076a 0x1cd2314c3f10dd5 0x1cd612b86eb84aa 0x1f3c2c288cf138a)))) (q (q (q (w 0x25fc323862b14d6 0x2ea435c86c1130e 0xecc1da83af0056 0x982015c5a51306) (w 0x304434849f0dd6 0x22341b48b6f014a 0x203423987530f3a 0xebc3238ca51452)) (q (w 0x260c1d983b50762 0xac4ac832f0b4a 0x25fc31489568183 0x272c4ac85510a7e) (w 0x256406089870e6a 0x3061d883af065e 0xf8c1f8841f12e1 0x11cc44680a50836))) (q (q (w 0x1dec3ce84cb08b6 0xebc32187e50fde 0x260c01583b30762 0x30428a402b8b4a) (w 0x15146a280ac8183 0x25642a5802a86d3 0x2f12015c0c112ee 0xebc32187ef0ea6)) (q (w 0x109c015832f0762 0x2b2015c0c112ee 0x16944c1857d14a2 0xae484802a815b) (w 0x30dc50a8ad7173d 0x306303860b126a 0x302213c27511d9 0x11402183b3075e)))))) (q (q (q (q (q (w 0xddc1ba8371008e 0x26343cc89d908d6 0xac4b685a51306 0x25fc35b8ba88183) (w 0x3045b088bb130e 0x1e5c3cd8805141e 0x260c015896d131a 0x154420c40c18b4a)) (q (w 0x261c014891e8833 0xac4b686b50d82 0x18a420c897e8c53 0x1140218c0d173e) (w 0xddc1ba8371008e 0x2424060802b12da 0xac40f40c192b2 0x1bae25d86a88c53))) (q (q (w 0x1e644ec8cd91609 0xac4b6846b131a 0x2ce239ac5a51306 0x172c2a5833705fe) (w 0x1824315898712b2 0xac4b683b1075e 0xbfe31489770182 0x25dc0158c0d12d9)) (q (w 0xbfe4ac82ff0c52 0x12dc4c28bc114fd 0x18bc49f40c18182 0xac4b683b312e2) (w 0xf5c2e580c08767 0xecc32082ff0e6a 0xec41b3874d0ef6 0x152c015896d066e)))) (q (q (q (w 0xebc314897712b2 0x261c3158b608183 0xd9c3a688050182 0xebc4ac854b066e) (w 0xac4b685a50762 0x2b2060c62912ee 0x15141b48609177a 0x18a44bb80c112fe)) (q (w 0x1ee2056c02b12da 0x6cc293802714a6 0x25fc62f82410312 0xed41d883af0832) (w 0x18b44b08b9f0a7e 0x114015896d015a 0x10c023837106ea 0x109c457895906ee))) (q (q (w 0x29f4337402b9752 0x2f1c55488e28087 0x220432187e713d6 0x11e3168045940a) (w 0x11c056c53f11d5 0x1acc32b818a808f 0x281402388fd0586 0x31b2023c3fd11e6)) (q (w 0x1614060c66f01ca 0xc5a0c5c9eb08d6 0x67a17fc6b70482 0x21c24e88710a8e) (w 0x317c2358ad31432 0xabc14c866517fa 0x1adc120831b027e 0x2312023c04707ca))))) (q (q (q (q (w 0x10cc3f3864d0316 0xabc02388fb163a 0x11e2358299057e 0x11631689bd0089) (w 0x116022804705fd 0x238c5fe80ad11e9 0x1141798a051102 0x11623586650c5a)) (q (w 0x189a023c23f13cd 0x207c34e8697081e 0x95443886030a2a 0x259c0cf80670d6e) (w 0x14e41838c750366 0xeb411f82f50a7e 0x23ac13b8046815b 0x1d4c3f78b1c808f))) (q (q (w 0x34e20c5c3cb06de 0x26cc489889b0c9a 0x1a7468580470316 0x103c51584f30c4e) (w 0xe8c19784130822 0xc4c1608515103e 0x21c451185110532 0x18c033894704aa)) (q (w 0x31d40d9819f004e 0x8fc17a82f30c5a 0x82013c0ad075a 0x11e3f580070012) (w 0x24033c3290a29 0x62e32d8659000e 0x62a17fc2e50899 0x13c124418b8eb6)))) (q (q (q (w 0xc4e35f8b6c8493 0x13121b4c3d709e5 0xf6427784f30876 0xac4ef43718096) (w 0xdde0158adc86eb 0x1b4a1d7c02b08cd 0xac3ac43b18056 0xed601586dc8767)) (q (w 0x1bb2024c02b0091 0xac37843d98056 0x106601586d6881f 0x1d0a213c02b0ebd) (w 0xac36844338056 0x169601586c888cf 0x287a1bdc02b06f5 0xac5c346298056))) (q (q (w 0x1b260158b3c8d2f 0x32aa368c02b129d 0xac39146d38056 0x23e015808e8daf) (w 0xc9a0a6c02b0299 0xac61143278056 0x1bb60158c408dbb 0x270a378c02b19ed)) (q (w 0xac2bd47238056 0x1cd60158b3a8af7 0x2d4a367c02b0d9d 0xac4fe47438056) (w 0x1d3636683b08057 0x2ab23acc32f1889 0x5a243c48708fe 0x195c49b401797e6)))))))))) (q (q (q (q (q (q (w 0x1d7e31e87de8eb7 0x331a3a4c7490f95 0x10f440f47bf8c9a 0x1f7e24087f48f9f) (w 0x20fe240848d008d 0x142434c3bb0c05 0x288c3f0488d842a 0x233e1618994915f)) (q (w 0xf22476c3dd0229 0x140469b84d10a66 0xba454680df037e 0x1e74126828b0b1a) (w 0x265c55f872f100a 0xbd43fb880111e2 0x19342398aeb03fa 0x2244169813f1312))) (q (q (w 0x316c18b831d121a 0x73c41d893b135a 0x23d63178d1e83fb 0x24264ca82c31a45) (w 0x19fc67785910fbd 0x1f7e4c98a8b0cfa 0x2e5248fc59d1a11 0x2a4c34649278316)) (q (w 0x55c0b380508d1b 0x24fe67e8994926f 0x21b24a7c0c90639 0x1934553495784ee) (w 0x248c15f8cb692b3 0xafc51187e11a0a 0x22324b0cd051246 0x9d4478488d825e)))) (q (q (q (w 0x7e24b6c8b312cf 0x25c60fd8061111a 0x18124abc95711e1 0x22ca4bbc3ad07ba) (w 0x9dc478497f84fa 0x261669189569307 0xc5c18c81570d59 0x36c06f8722930f)) (q (w 0x267e1ce83e0931b 0xeb435681670639 0x21c1ba49bd85ee 0x233c491437584c2) (w 0x1f9c4f5827310ea 0x2a40d88270919f 0xb4c188830f01a2 0x18c446786428153))) (q (q (w 0x15144b088d311e2 0x6c64c28993131e 0x12bc01787410f95 0x23c45548d248e83) (w 0x2be20d8c1b1121a 0x13d469a87b10fca 0xeb2467c98f0a66 0x34e40b2831b13de)) (q (w 0xb0448688910c9a 0x24240eb8a890532 0x9dc491886d0482 0x14cc31681b104e6) (w 0x26160c488f1131e 0x270e0c283390a15 0x9d44598985119d 0xa8c48648cf91e2))))) (q (q (q (q (w 0x21b44848a89146a 0x3584491824104ee 0x9d445988cf132e 0x6c44b088d311e2) (w 0x28d2467c62d131e 0xe7408a4985855a 0xa8c4e8439d89da 0x247c18987f49397)) (q (w 0xc4e3ef86590cb6 0x7f469c82c11121 0xa8c4c785330c5a 0x2434326896111a6) (w 0x255c48482411512 0x341449182751166 0x265a0fec1b111e2 0x1f7e24e84b71652))) (q (q (w 0x1f7c276845b1a6d 0xa8c4c785330c5a 0xc6c16988d3121a 0x2a240fe843b02ca) (w 0x22cc12089571212 0x23c4682892304ea 0x6c44b088cf1316 0x4bc0b541fd92ba)) (q (w 0x22c45e683170fbf 0x452467c9950586 0xc4a4c5c1570972 0xe4c39a43138bb6) (w 0x180c2e583028e6b 0x134025806b127e 0xb0c46788b1062e 0x6c40fe89950482)))) (q (q (q (w 0x1ae48489228097 0x12c4bf48cf9a0a 0xb0c18988cf10da 0x6c44ca8d051246) (w 0x18c451a895c8097 0x10a41ac43138546 0xeb418880311292 0x159c5e0881712ca)) (q (w 0x75c4888ce70b5a 0xc4c4cb863d0b96 0x90454488f1121a 0x12c4c1886d0cca) (w 0x234c4c781b103fa 0x1baa025c96d12c2 0x34a20d8c395061e 0x2a6a025c81f0096))) (q (q (w 0x12cc3af41fd8316 0x904013831a8627 0x10a62428b42804f 0x982375c4890cf5) (w 0x205e24f80a3176e 0x244640b8c13132d 0x301a49fc43d1811 0x23419349498866)) (q (w 0x2f8a4b0c5070126 0x1c8a4b6c9d9149e 0x24c200897f82fe 0x100c20583e707d2) (w 0x227a4e8c9d9149e 0x277e470864d0fc6 0x26ac2a58abf0c85 0x277c48b49e79222)))))) (q (q (q (q (q (w 0xa6415782c1057e 0x21c23c840a922f 0x265c3838791113e 0x214466e49df902e) (w 0x277c470858713df 0x26ac2a58337122e 0x245e40b89971222 0x227c3838c5911c1)) (q (w 0x24c4557877108f2 0x26ac2a58337122e 0x276440b89971222 0x245e3f389eb149e) (w 0x27342328477084d 0x13e4007808d0806 0x33742868bc30c2a 0x27362a583370a0e))) (q (q (w 0x116c23686bb0cf5 0x16242bc89b513a2 0x227c4e6856f0b02 0x1edc16682cf11c2) (w 0x293c48b89b71582 0x152c4f387e713b2 0x26ac4aa8853066e 0x1ede40b89971222)) (q (w 0x205e2c4857912fd 0x1c8a429c19b14dd 0x1edc4b5491187d2 0x2a442ef8cd28f6f) (w 0x1a541b38127040e 0x2c0c5678521120a 0x1ec452787530212 0x1f943f387ef0ef6)))) (q (q (q (w 0x177e1a884f5066e 0x21ea48bc6c117cd 0x1ede47f87b704ee 0x23fe4b9853f1a71) (w 0x306a4aac09d1969 0xcec391496b8a96 0x199c30785070306 0x60a324c649170a)) (q (w 0x60e049833f0812 0x6042c087a716e1 0x1026316853d09ea 0xd1a29ec25710d5) (w 0x1b04516434787ae 0x21ae50288808f4f 0x225a4b9c4670f1d 0x2741bf497f8a22))) (q (q (w 0x1b040b2831a932f 0x26d602e84ca9357 0x26de0df81b70c51 0x277e43c8c5d125d) (w 0x22ca4f3ca3d0f75 0x21c43e449fd93f2 0x24bc5548914940b 0x33d46058900942b)) (q (w 0x1f5c4a388609433 0x1ac4364a1f8146 0x33cc50a8a19143e 0x2424436406b9912) (w 0x242450f8c0a9213 0x287c5024a198cca 0x2cd2502ca191246 0x2c4250ccaa918ba))))) (q (w 0x9543ee87f308b6 0x28c13282610532 0x2bac6748856943f 0x218443c8aa910be) (w 0xa1f943e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,999917878961709203),(3,128657491853459),(4,128657491853475),(5,131952268165232),(9,257522057164194992526507319301),(10,10872832007),(11,207996898847158481117142654980),(15,77380587377135107976724633),(16,1139499775965519937),(17,567644824232700796430320122344783795740676),(18,9335119974268373172288),(19,633902378027477207315125633127),(20,8523522113),(21,427415755685924351888863206407067406483460),(22,9740061028098951421956),(23,11953868503918762827780),(25,10201727113),(33,1711449230650736732),(34,631407756941902849554841772086),(35,9335106463470297022591),(36,1823983139865886726),(37,17181605972),(40,11678236816),(42,7140220300586809600402774810984465),(44,13577312604388730216457),(47,1062181872851422762905601449992),(51,15369257106),(53,63473598344997955714762734391632781336),(54,9445818464107209826449),(59,27204003916433218269806615),(60,116556755902488),(63,77078245363381793638105240),(64,117659757953175),(65,1126035158719455379),(71,32702359268957250212457692545293912996525304233988),(84,421986028052827891150912988506511146147890),(86,9408708777334656540775),(88,10256777031044749778962),(92,86871620378770),(93,117658348617879),(94,117658348609682),(96,15386295994058892083285),(98,10805764245),(99,40878142403238244656550305591467384981),(100,10805747849),(106,9445881521099398430792),(110,31133566489239492302782484),(113,10404346509172259651611),(114,499733),(118,619035913036677177452637946002),(120,1715997358284251156),(124,12544168821173013159963),(126,1603340847951945795),(127,12986944728736519659541),(128,7140250009032021575734879205171229),(130,108203546837467422882455593),(132,12618036868861838139465),(138,9445732883617782431840),(142,1585320401322631191),(143,945892580172179116144766713887),(144,15237582615369187237914),(146,4686035998007800537148),(153,14295728275),(158,10847144907794861588519),(162,1134996176539451420),(165,12986944727637813633041),(166,158470228893074475671022075910),(169,1085473624947957913),(170,88521357598816),(171,106113677910112),(173,88521223381088),(175,106113677893728),(177,88520954880096),(178,106113677860960),(179,106113677795424),(181,5940563246247708852321),(182,13208400242012188368963),(185,130869835760325128897200163),(187,105565130121280),(189,15237474508084322050083),(193,7221379649562506696173298448048133),(197,16980599013),(198,4612217505310724022317),(200,108203030288100962167349295),(201,10846928735012546469922),(202,10847144907794660253730),(203,792729753027371144),(204,92919941062758),(205,96218610196582),(206,95668787273890),(207,95668720124007),(210,2393579379407835223375901385850921),(215,1212470),(216,633902378027517739713114284128),(218,16980566209),(224,1153027620029669533),(226,9224227824150619988131),(230,128655344099495),(233,12987016787981905403921),(235,9408924951217557602457),(240,5760474216501333891119185895047188),(254,1153060609002873044),(255,285879952189643879282485629734479129802061866678222854),(264,77380624486822979906961511),(267,131403183644834),(279,106114751766686),(292,1080961228892078239),(295,94905362591999278646140963),(300,842268249416818790),(311,1052287420956796606389116428333),(321,1139540462862295213),(331,107602810525747365972279332),(333,1135012671697289277),(334,1139541012482949164),(335,837753651719577661),(344,1153027620029702297),(345,1585320401457225760),(346,9445872482560438042777),(350,13134617770966043172905),(354,107598567396306946577735716),(366,128657491853384),(367,131954013085808),(371,945881095376874730880709836847),(372,945881095376780154737839562781),(375,106115691405456),(383,4686022496006084976695),(384,66195256380948201331654803),(387,15301681255),(389,9224444023324234096815),(393,77380661420846271743967328),(399,10872832067),(403,30529029805961730265759748),(404,13221773458),(405,13355991186),(406,14161297554),(410,633898146676333518827360952422),(416,12913153249393756520478),(417,11953940561512800755733),(419,1085484072456200288),(420,15302492357),(421,71335036063469213077577868),(422,125359158362309),(423,12101960385859286540356),(425,179226167279687),(426,179227241021511),(427,179227241136199),(428,1753287),(429,1630311),(430,14362927207),(436,77380144776890474221011040),(437,6653284013773255429744325292130308),(440,5192925798573748384256781867688032),(442,3166948114524056930935260409038867753552969734),(443,31133492715769044853112836),(445,277331515939669833294700625964),(446,304565894498710824090092585028),(447,13758644370),(450,633901773896604304574244364498),(451,1720444882952609847),(452,14698168466),(453,15771910290),(455,12616908828),(458,132504104607902),(460,12544276913065118244884),(461,126941195970631135958433804),(462,9445732883617581105248),(470,140200686117008),(471,119697676230353639034028061),(472,1783450743219552262),(473,1783483732595408962),(474,1751925545827958790),(475,140200551866512),(476,12819243169),(477,132503030800542),(478,1153061705292816544),(482,111225787599528249327460393),(484,18445188629502782599727253331441336326),(488,1148550409084174496),(489,12396716465226405969936),(490,12396716473473078755344),(491,132505178579040),(492,1765436344710070278),(494,132505178087520),(495,114912656490593),(496,131955422757008),(503,14499546213186808733714),(506,7859114700806403817619),(509,137455464046739),(512,107598235323379625314517013),(515,12544240880419607257117),(516,508963389520060457),(519,1805968741356404742),(524,1841997538375368710),(531,1837526928123854914),(532,1153060609606770845),(534,999917878962077846),(535,999917878962176150),(536,948297736983371661381382873161),(537,1769972933713297474),(539,119311441764448),(541,119311441272928),(542,119311307055200),(544,119311239938145),(550,572024230469492798),(551,124834135071054884078067732),(555,1134996176808091772),(559,1711436585126076507),(561,1531292598890307604),(563,1806001730732261442),(567,12987070831176427577376),(573,117108324352147),(575,121510733455456),(576,139103053766752),(579,1053963823134539830),(580,139103053717600),(581,121510330343520),(582,139103053652064),(583,139103053258848),(586,9445872508949925208221),(587,8154442781860312612961),(588,9298154428527721807969),(591,1253523),(596,1148557009375559900),(597,12544240884268233564233),(598,12913288357382577635358),(599,13503584176538450182190),(600,122610245099616),(601,140202699612256),(602,122610244640864),(603,140202699579488),(604,122609976205408),(605,140202699120736),(607,77380661402819776862339216),(608,1004422578033639521),(609,302088503152122024918421790770),(610,1144036915530088606),(611,1157564759124344929),(617,122610379333728),(618,122610379268192),(619,122610378874976),(620,122610110439520),(621,122609573568608),(622,121510599204960),(623,141302077005920),(624,121510598811744),(625,121510061940832),(626,141302076547168),(627,119311038685280),(628,9445732885817342951520),(629,703175634828831635082536239124),(630,9445732885817342558304),(631,9445732885816805687392),(632,1157564759123951713),(633,9445723876418527690848),(637,4685954936512707018802),(638,124825391170226766032961571),(639,14647192232167689969698),(647,1153060609606852813),(652,4612194980717128228937),(660,135255903748198),(661,135255903486054),(662,130855172620390),(663,9372085526057547472998),(664,37783433377474536360345636),(667,13134644787066249257001),(669,9408924951217557577881),(670,137455464013971),(672,11275149415),(675,1148550411030372527),(679,2535603288355037357259617449910313),(682,623959260669658789606316154921),(686,124826092412250233525387314),(689,124826092376219787239112746),(693,1144045712696524903),(701,15053106174029839482925),(710,1720444884026351671),(715,7584161846),(720,139104396026049),(722,1751958535203815490),(723,12544348967910376710169),(731,8117535783464169840788),(735,13503521126143666995246),(736,13503584177088541573166),(737,1603340847884836900),(738,132507192090726),(741,140203907735654),(742,132507191599206),(744,140203773485158),(745,140203772993638),(746,1080995317913337959),(747,554002134774620196),(748,11476983911),(751,62642425177159505764209240885101666310),(752,139100771557400),(767,1062975420973621397),(774,990910129816936596),(780,12581228962302216781874),(786,125358822826132),(788,262470491963644309505084358662),(794,12618144956902162473030),(797,14362271847),(798,17114783846),(800,16577650790),(804,34714633589413412906289726707159777054411808980998),(820,9445818439364976795808),(826,141304224587965),(838,13909417055807807012958),(841,1720444884026638398),(842,12101532526851584983057),(843,14462819345579271913478),(852,1153061708313116862),(853,62870636635070971071570060),(854,106114751733918),(856,141304359002208),(858,141304358903904),(860,141304358510688),(861,141304224686176),(863,141304224292960),(864,141303418986592),(865,12618036868861838114889),(866,163424407381515613989675089924),(867,207996898847158477818741964804),(868,14610393299268996825094),(869,14499438098204019703812),(870,14647012050793696116740),(871,3501389870579092290673567386909221339546042372),(872,4103509998749566693001990584835884055947100166),(873,262473817026188621641226010630),(874,2150187987981889525463080228667396),(875,158471136067117589551607054342),(876,25569443944),(877,35667038357830347981561876),(878,314473947251642101741538902022),(879,3547417),(880,1153060609606910145),(882,3252489),(883,3318025),(884,2760969),(885,9445872513899808071776),(886,2576128490155725788161253572739078),(887,126034501605920164077404172),(888,59152755433118627688743013153593409540),(889,129661279064764051601522700),(890,3763523139640452431888),(891,128452353245149422426816524),(892,3252501),(893,2292174757820739162940200003551238),(894,3252503),(896,14020088513050473963580),(897,3219739),(898,3547421),(899,11611119769),(900,98227584175565337524371472),(902,15827869416879370706970),(903,126035018195834416413818922),(905,3186983),(907,3252519),(909,3350823),(910,14020088511400132485149),(911,309521885785355860172880551948),(912,3547437),(913,262470491963644302907209203716),(915,3383607),(919,3383611),(921,3547451),(922,277330608654923733675119493136),(923,103364965900360),(924,3547457),(925,3187015),(927,3219781),(928,20937592543552549369948128208811835396),(929,14610330273066020192322),(931,3252551),(932,3006791),(933,103365636931628),(934,163421989087109479419942584324),(936,3481929),(937,3514697),(938,131403519107230),(939,277332120402588647808542720046),(940,13134969057235006455909),(941,140204712886465),(942,15053110669932885622814),(943,9445881521099398430822),(944,15385134061506068627506),(945,15532708014095745040434),(946,9335106465120168443968),(947,3481969),(950,3514711),(952,13909408032113662918716),(953,3449173),(955,37782916742528135302717465),(957,3383639),(959,3449175),(961,562999986905120788),(962,3318111),(963,1139532766214004890),(968,12953428116),(969,10872832072),(974,3514721),(975,94568872820780),(976,92369849565224),(977,15237560108916392214578),(979,8892402629994643529824),(980,3449189),(981,3121509),(984,3383655),(986,3449191),(987,2080894),(989,125355198398564),(990,89070912028700),(991,309516143387856812470385877033),(992,98416492429336),(995,117658617004118),(996,105563989098560),(999,125908645257312),(1002,10872832054),(1003,89070643593240),(1005,302088503152122026567353647124),(1006,138549337931900),(1007,7047381401469164060769),(1008,116559105376340),(1009,2535603289261842370909834196656157),(1012,4686036009553813536828),(1013,1053962173263904832),(1017,990909026882715794),(1018,1053962173800874068),(1020,972865490711134229),(1021,7121298999746791547040),(1026,3383679),(1027,1130524467246309524),(1033,415961757322706005379592093700),(1035,2211032737889233837254991509766148),(1037,4353886512792279261204),(1039,1876180),(1041,9445872513900143796417),(1043,102265454215226),(1045,116558702346268),(1046,111225344823623436009480237),(1047,111225344855152482161369129),(1048,1585389670891225120),(1050,18611443541021799205431631442608496683),(1051,1053962173263609884),(1052,140754468700347),(1054,1053962173935091798),(1055,9335106465118758625376),(1056,1139548708125474840),(1057,105565666910272),(1059,16912900220),(1060,14020088499304699232315),(1061,9445872513899740799149),(1062,107598567364772951415431204),(1064,1540117),(1065,1085463728806232166),(1066,9335119974268372779052),(1074,77380587498735047969079340),(1076,9445818464105330450590),(1077,12952453148),(1080,1335444),(1082,1711436585461309485),(1092,16980598957),(1094,105014837387408),(1095,16107995241),(1098,1085473624411103334),(1100,1126018118638256230),(1109,16845865108),(1111,116560850206804),(1112,1153060605781213344),(1115,6198831172425498492968),(1117,206716105793609),(1125,1139541012483276900),(1127,116558501216340),(1128,1071965574308061286),(1131,1153027620231028905),(1133,37783433399993083179270173),(1140,2576128492272046993798200480104454),(1142,77380144785897670455730272),(1143,139103993372868),(1146,206714964729929),(1148,140203907399782),(1151,628911323390305614888427814941),(1154,13134568225872584286281),(1156,954869232196812824),(1157,38388006873160804150575164),(1160,2150158272886884602024854072377348),(1163,1085473624679514208),(1165,1153060609002799277),(1167,9335137999113988767828),(1168,139648178249752),(1171,1153060609002873052),(1173,9445881521099397914726),(1177,77380587593322185016950842),(1178,12544321954009664102473),(1179,106114550341728),(1180,881516070392483148200608563220),(1182,108203214751036998446268454),(1183,8412674679791175237728),(1184,13208332683067693391913),(1185,3763460089245669244944),(1187,16980123811),(1188,311994743918519654298616873006),(1189,14093884496543493054526),(1191,9445602263833278324873),(1193,2576128492272047016320048250077190),(1194,8412706206641659936915),(1195,14228324436),(1196,4612217505312603078715),(1197,178677485207623),(1200,484580037182980158207806243416839551098886),(1202,1153061708111528038),(1203,14227767337),(1205,37783433399991434381697084),(1206,126034501659974905484714052),(1207,309521886228302930912586727472),(1208,8707723493685641715873),(1209,1580821749363736642),(1210,1153054011731837073),(1211,633902378027508732513993752672),(1212,1053967671761666148),(1213,1108016361559580774),(1214,65289927142860925175013524),(1215,129752841879580),(1216,1053962173263577112),(1217,14227767321),(1218,38388006990263189951062045),(1219,9445602264933595422816),(1220,106114550341785),(1221,77379222417164391754752096),(1222,2150123604822501335320604474130436),(1224,1108018015256494182),(1227,117111747002517),(1229,14497259668),(1231,131956228104336),(1232,14497259673),(1233,14295523481),(1234,1139545958205636761),(1237,8892199942721503436896),(1238,9445602263834016743577),(1239,32644797613785568709779478),(1240,120960709206169),(1242,12986944728738600067089),(1243,1825605051164074658084741137432582),(1244,633902378359595188228473061568),(1245,2023612),(1246,77380661164113603113328736),(1247,12987016787980898795549),(1248,102767107220261205470519354),(1249,107598235323386771469082629),(1250,12953469101),(1251,105565935583377),(1252,7121204404911619604625),(1253,1711436585125765165),(1254,7221379650771432484256134839115782),(1255,589889),(1256,4649849670899222099299240603531206616561197062),(1257,1876077),(1258,114910777647249),(1259,16980517093),(1260,3416405),(1261,129757741818061),(1262,3481957),(1263,1134993426082168856),(1264,1376321),(1265,32644797613785568709779494),(1266,96768365895825),(1267,1026924080006373476),(1268,14295646361),(1269,3416445),(1270,3514709),(1271,881516073602320216863957229641),(1272,13245334264205453803579),(1273,16979959971),(1274,12987070831177568092189),(1275,125904350257224),(1276,14295728281),(1277,117110606282909),(1278,846769099190730792),(1279,12544348967910376710164),(1280,9335137998565373460582),(1281,9445881521099398168678),(1282,1139490975711232024),(1283,37782916638933249178353690),(1284,309521886412716319656584380466),(1285,9076798001594171441305),(1286,117110606282905),(1287,3449209),(1288,1728660),(1289,3121521),(1290,138546787123258),(1291,309519165960682791220285775897),(1292,114855074063291081911181352),(1293,2292152473388247490218667104641056),(1294,140204713017537),(1295,940910600042495301332704428056),(1296,13503584177088541573183),(1297,1540259),(1298,12617801876),(1299,314473646569853338256736239648),(1303,2056380),(1304,1540283),(1305,1139540462862303380),(1307,797230050293841964),(1308,869289847181066376),(1309,34155881083312061513179161),(1310,12617719955),(1311,139101174382740),(1312,4612217502564025598012),(1313,12544222866020157857812),(1314,1531271707766587412),(1315,990912329042010260),(1316,9408979025752724308141),(1317,16980123826),(1318,1135009364772757533),(1319,3416421),(1322,9335106465120168116248),(1323,37783285762988447774384169),(1324,267426484283635825972804730948),(1325,14295720089),(1326,106390158108042179981795401),(1327,12986944727638283100185),(1328,1711436584052031547),(1329,14020097521898190503981),(1330,27918254184),(1331,1153061709319864540),(1332,16980000941),(1334,9445872508950126370985),(1336,1062952328209211555),(1337,529902416081260367648156778536),(1338,14056991003448674074683),(1339,309517653954790484401874771988),(1340,126035128849273409461657641),(1341,12544222866021097381913),(1344,1153060608667033787),(1345,2292179711696774761222180664901661),(1346,111225861386506744732852297),(1347,114857251049329201851498560),(1348,1153027620029726873),(1350,94905362591999278646181930),(1351,4259615216634763967248433248561690547450937350),(1354,1711437685778645052),(1355,111225344855152483302244369),(1356,1148557009375551696),(1358,85768954241052),(1359,126034354072506568654004260),(1360,945881095376874730880709836831),(1361,116012168552597),(1362,1153060609606779073),(1363,4612235522460697272380),(1364,1581243),(1365,9445602264932320223377),(1366,128657491853366),(1368,9445818463005819019433),(1369,42540468506039465743406384600403583072),(1370,12544240884268099248148),(1371,12544240881519320178708),(1372,126034354072502717410082821),(1373,102762421346442267177754644),(1374,107598382910851810972770345),(1376,16980598910),(1377,12987016787981905764384),(1378,486445941273698340),(1379,1053944579265757355),(1380,64987511238522682488291475),(1381,1139527816666562713),(1382,14056905430107817787460),(1383,13208332683068834390054),(1384,309519165960714326864380264496),(1385,37783433282889047305846804),(1386,309521886043754412736338427924),(1388,1531291499445788692),(1389,12544348973407935283220),(1391,267426484283635823224025587732),(1392,13909417042061830922299),(1393,118761551593625),(1394,14093884494344469831742),(1395,117110539133081),(1396,1540348728224423943),(1397,1711436584387567645),(1398,9445872482560639344809),(1399,9445872512250876231885),(1400,9445872513898264363104),(1401,3088753),(1402,206716105793637),(1403,206715770150999),(1404,25233784919),(1405,14093884498194169839678),(1406,4259615215970149929737662445656066197924478982),(1407,111225344855152483302449200),(1408,25569329255),(1409,12618104419007823659030),(1411,1531274456680013844),(1412,7221379652282700511306904238661652),(1413,9298154428528259072029),(1414,1753207),(1415,14295720093),(1416,1711437685778513980),(1417,76473450488741795449733144),(1418,12550643865),(1419,139650796044433),(1420,77380661420849021799030880),(1422,25233858663),(1423,9445818464106203160752),(1424,1697925787183579228),(1425,1071986469458567338),(1426,129753647185960),(1427,4482927558662444386088048768786577),(1430,7121298999746992775321),(1431,37783285762983501649969212),(1432,13909331477518141128740),(1433,15385147558010426982420),(1435,1860088909209190467),(1436,267426484283635819374929559620),(1439,633901773896662833773254213656),(1440,777463219122592087540249108499),(1441,1153060609606779037),(1442,14093884494344469569567),(1443,111225861386506195044180016),(1444,1531277205727518740),(1445,13134590746069945851940),(1446,864780199165861952),(1447,1855536379099578400),(1448,1053962173263708200),(1451,98417566302248),(1452,12617678995),(1453,13208400238713586335751),(1454,14093884494345543311407),(1455,1860053724232704050),(1457,1531276106215890964),(1458,1157564200911765568),(1459,186922681524244),(1460,866660789736636187310775582740),(1461,959355791273533464),(1464,206716105695273),(1465,139100904849436),(1466,1531270607986597908),(1467,9445732885817342435424),(1468,12986944727639021322271),(1469,139100905013276),(1470,12987079838376621940768),(1471,125358822826137),(1472,633901773933556339514939736088),(1473,1540295950055694343),(1476,1540282755446382614),(1477,108207679151342560238952546),(1478,774687862968655916),(1479,886400735498763035597200678959),(1480,12618536786564498595907),(1481,1139548708125802560),(1482,9445872513900143747292),(1483,1135035763589218428),(1484,138548666662953),(1485,1112518866104737967),(1486,9335137989766461849640),(1489,974920),(1490,186923151433795),(1491,16978985004),(1493,10201079832),(1494,77380144785897674012991584),(1495,106115556016156),(1496,115457101795695841719967806),(1497,131953409015920),(1498,16107593840),(1500,1466426),(1501,102262970490925),(1503,1139543212782469174),(1505,13134568228071808999492),(1507,1711436583582261277),(1508,126035018231857714397929491),(1509,117101881114652),(1510,12617752660),(1511,10200883224),(1512,23690395752),(1513,13134563722822712401961),(1514,38388006990259342935556143),(1515,209464884781157),(1517,4612068861783069401113),(1518,15301681193),(1519,124826276785104381853261853),(1520,562999986905186364),(1522,107599010100150317097525289),(1523,1153054008711422112),(1524,14093884496544365551703),(1525,14295646355),(1526,487326889899282490291595814244302061297734),(1528,869298644414054428),(1530,8412706208291128754380),(1531,1745043),(1532,1532077),(1533,1135024216703516796),(1534,138550948356150),(1535,103367511472574634396368969),(1536,1153060607526346940),(1537,98417834737708),(1538,22079783016),(1540,1026939476592181396),(1541,16980123796),(1543,959368986084155450),(1544,1144036915530088609),(1546,35666780080896418228256788),(1547,126038929247842817083613242),(1548,9445602263832808652945),(1549,4612235522460093218876),(1550,14093884494345342271579),(1552,65289890262878628365877393),(1556,2393596711475411674342545016012868),(1557,8707917164964172300388),(1558,12987016787982039982112),(1559,864794493421035584),(1560,4612235522460361752668),(1561,563009334029344860),(1564,1585381974309830688),(1565,2576145827663652890332513010057222),(1567,990909030103941189),(1569,1711436585126092892),(1571,257519336601526065335468867652),(1572,1616842849465811012),(1573,1531327233573691474),(1574,11812544551),(1575,11745296521),(1576,114856365416451480232886332),(1577,14020552411300689174588),(1578,9445818464107209531561),(1581,9445602263833278390425),(1582,12953297049),(1583,132504104542374),(1585,12987079838376621899805),(1586,12987016787982040137801),(1587,16980287645),(1588,881516070650823149021578166292),(1590,15385147566806989971476),(1591,777463219196379063835288641562),(1592,14020097521897922068509),(1593,13134545706773861965860),(1595,11437553315291882373142),(1596,12886442048),(1597,13208440776058035019814),(1598,124826276897697671206838327),(1599,14020097521898190544941),(1600,1466422),(1601,14295728182),(1603,16978984988),(1604,14093884482798926389303),(1605,16107044929),(1607,139104396026052),(1608,1286291),(1609,105565129949248),(1610,1607853793696514108),(1611,35893476559417857741561012497716887612),(1612,83566776385560),(1613,139104060407995),(1614,2535603289261842402441629530554413),(1616,12655015938597054988338),(1617,10201079862),(1618,14093884498194169970782),(1619,15369666764),(1620,11342758040),(1622,1531327233573691460),(1623,99135754568056224505536520),(1624,14295728285),(1625,102263104741439),(1629,102762421346442267177754649),(1630,1080967275534819440),(1631,9445872513899741094076),(1632,1878069772278399068),(1633,12544240880419607224340),(1634,65289890226849831346913425),(1637,16175161573),(1638,774674666949746732),(1639,11274731545),(1640,1139514070085877788),(1641,311994743918519630106273644550),(1642,14093884496544902397999),(1643,28253798504),(1645,12544348973407935168532),(1647,107606942218116409842016276),(1648,77380661380310577234706608),(1649,37783433399995283477897301),(1651,1153054011731583152),(1653,1139539363417989174),(1654,1711436585864364092),(1655,1153060609606656188),(1656,139100771524662),(1657,14093884498192760496190),(1658,16980074644),(1660,16980074517),(1661,12885426217),(1662,2072763),(1663,1572905),(1664,23958831208),(1667,1878051627853185085),(1670,1855533629716447300),(1671,864796144299262113),(1672,9335106469518751998149),(1673,846762502054387797),(1674,37783433399998032055640149),(1675,15302287460),(1676,1540295949585768470),(1677,14295916697),(1678,954866485968445524),(1679,206716105695305),(1680,105565733986368),(1681,116560850264148),(1683,12617719836),(1684,14228652116),(1685,138551082819708),(1686,103364965900342),(1687,4259615215970149929739173861203024712002945030),(1688,103364563247132),(1689,16912449601),(1692,37783433399993083984576541),(1693,1135037413527871660),(1695,1080994217999425708),(1696,76473302901284455144685592),(1697,959369535167889432),(1700,633901773896631322321838342168),(1701,14020088508101261893661),(1703,864795044853841948),(1704,972894628239057046),(1705,9445602263833278357649),(1708,14020088508101597437981),(1709,107599010118166365076160548),(1710,107599010140682713744089156),(1711,12101681162682389569604),(1712,14228119617),(1713,940942028866989159238418833453),(1715,1153060607593291964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x317414c8c711121 0x21b449189951a46 0x20244f58a05143e 0x1ae139827700d6) (w 0x9dc5f5849f10d9 0x2972035c06b04ae 0xaa502c55117a2 0x51c39984050126)) (q (w 0x31f4513880f0ede 0x2404329824d1912 0xb3415d846d118e 0xa64092892f16f6) (w 0x20a448c88611a42 0xd0a015c3e5094a 0x100c26585030726 0x178442f4343880a))) (q (q (w 0x28522f0ccd110ae 0x2292399c6470ca6 0x203e329873319fa 0x11ac45e85a1117d) (w 0x347c21885511172 0x222a50fc643115a 0xd8c236886718b6 0x22c409f84cf099a)) (q (w 0x14bc44782410d7a 0x277c44e4a278586 0xd0a4efc46b08da 0x10c61f2843112b6) (w 0x277c0158a27143d 0x18d413487610862 0x1f943b686431712 0x2024406876f0f2e)))) (q (q (q (w 0x1294342894b18fa 0x18c4139827504ee 0x10741ac806b07ca 0x33f460b87988863) (w 0x1af4458813f099a 0x33e44e0495b8482 0x190c3f389d9080a 0x1784236895b111e)) (q (w 0xac161880f0a5e 0x9d413b84a50d0a 0x1ac1f2863104e6 0x10c4329841d06b2) (w 0x10c613984310e66 0x133402e83930db9 0x27643ce84030996 0x11b432187e70fde))) (q (q (w 0x2bc2f085bd0a3e 0x2e2431a8c890d26 0x201463e8b911706 0x10c4252841d0ef6) (w 0x9dc01582c307ca 0x3052057c63104e6 0x178428f846d10a2 0xb0c2528c890d26)) (q (w 0x133402e87348727 0x178423684030996 0x13ec3b086530ca2 0x2e2431a82690a3a) (w 0x2024406876d1722 0x190c58e853f0726 0x2bc3b787970fca 0xf9421884a5083a))))) (q (q (q (q (w 0x9cc13b802b0586 0x1fdc50c402b8c62 0x229c45f864718fa 0x9dc13a827310b2) (w 0x9a428e876080bb 0x20343b68b890c6a 0x1294318894b1012 0x9cc39983e50862)) (q (w 0x33cc4b440af8056 0x1f943bd88050212 0x129431880af0c86 0x22e2015c02b0862) (w 0x2be45388bd0b42 0x9a615d82c31201 0x11f2015c02b00d5 0x1ae26584cf028e))) (q (q (w 0xacc26584710299 0xace2d98c3b0df6 0x9721c9c9b50999 0x28f441344319772) (w 0x9a442f8901128e 0x6641c4447d99fa 0xb9416d847c89f7 0x14aa28ec2770056)) (q (w 0x90426342138426 0x5320e0c1c1062a 0x2b6c1c984cd01fe 0x3fe235876f0f2e) (w 0x132a118c2311311 0x1dec3ce842506c6 0x11ac587804a8a5f 0x16f418c892e8b7b)))) (q (q (q (w 0x147401582db05a6 0x16f62528c2d027e 0xb6c2de8aa91109 0xc6448045bd8056) (w 0xb9416d82d30b7a 0x1294616813f0056 0x18d65f889008b7b 0x18d631a82af1a9d)) (q (w 0x190c3f7879d0b79 0x18d43188551140a 0x16f601582e505b6 0xb6c349caa91259) (w 0x147426385bd0056 0xb942de89130d0a 0x1a1428e84c70056 0x1b7613b88788b7b))) (q (q (w 0xa540738395165a 0x24bc48a889d04a6 0x18c45f48ca50c8a 0x18d428e82d3094a) (w 0x39e01582e505b6 0x229443e8b0f1165 0x1cd61208314852b 0x24040258b0f1109)) (q (w 0x4fc14a873509e2 0x2e242128363099e 0x283c321827504d6 0x2034405876d0f3a) (w 0xb4c25286850c62 0xb9416d86350a3a 0x240214ac5bd0056 0xac17282db1086)))))) (q (q (q (q (q (w 0xd8e01582db110a 0x147413a805d1165 0x49463e80fe89e3 0x2044436887907ca) (w 0xbb416d84a504ee 0x56428e802b05d6 0x18d416984f10e6a 0x39c34482e505b6)) (q (w 0xd8c01585bd052a 0xb9416d86351962 0x2aa444140e78056 0xac172836301ce) (w 0x94c607826481cf 0xb9407fca2304ba 0x28c448642958056 0xa5601582e5052a))) (q (q (w 0x1fdc400826b0a5d 0x191c2398c711a72 0x129431882af125e 0x39c28e802b05b6) (w 0x127c41343638532 0x244c13b889510be 0x23fc13a8a05114a 0x240448a864708e6)) (q (w 0x1a14318829906c6 0x147401582e505b6 0x4fc5a7436381ce 0x1745c487350ef6) (w 0x11b450289b304d6 0x24bc48a82af052a 0xb6c16984a50c62 0x39c28e802b05ca)))) (q (q (q (w 0x1dbc3cb810089e3 0x12941f2812518fa 0xa52080c4730c8e 0x39c278810106c6) (w 0x2044573882481cf 0x1da41da881d1076 0x1794156839707a6 0x1fdc3218b110cce)) (q (w 0x2c82092c6470fca 0x147c1e98643072e 0xfac4a187690566 0x10842128ca5076a) (w 0x1dec4028b5f1706 0x12941c984cb024a 0x16fa092c4730c8e 0x177428f83550e92))) (q (q (w 0x329433386430ab6 0x20144f58a0f084a 0x1e5c3cc879b0ef6 0x12943238473024a) (w 0x265415780fe824b 0x18c4092892f122a 0xbac17682e505b6 0x9ac13380e70a3a)) (q (w 0x285207fc2770056 0xb9416d80ff0202 0x21b207fc51d0056 0x241a080c85f1a86) (w 0x94c5064125962a 0x18d409288831122 0x49413b8100824b 0x39c01582e505b6))))) (q (q (q (q (w 0x5640e0410181fe 0x4964978915113a 0xe4c26687090685 0x2764323846b0ec2) (w 0x70409288788383 0x1dec3cb87e50c86 0x9ac02e8b890efa 0x4041f2827704ce)) (q (w 0x18c407380ff0c6a 0xb6c16984a50d0a 0x147401582ed05ca 0x21c45fb87bc8057) (w 0x127c3de405d8146 0x206c44b40e790e2 0x21c448888b103e 0x39e318805d01ce))) (q (q (w 0xb0c51e89470f79 0x40613b885681ff 0x4d41ca40e781ce 0x27c18c831d0232) (w 0x49621f84ec8233 0x1a9c1db821d1a1d 0x44c0b441c18d46 0x58c0aa80508227)) (q (w 0xa562b2852a84cf 0x13021a1c4791665 0x93c367435588a2 0xe5e59384f286c7) (w 0xede58e8af31059 0xa3204cc09907e9 0xa2a143c2870c26 0x18a21f5c6170c1e)))) (q (q (q (w 0x13ca210c0df01b2 0x1bc0698397022e 0x13ba037c1630062 0x21d208bc4b30902) (w 0x24dc18d439794ea 0x9341b144258d82 0xe121b1c037006a 0xe16241865b07e6)) (q (w 0x1f7a278c4811549 0x32443a5451f962e 0x532297c87f175e 0x2df466a8393023e) (w 0x64a0a6c4a10ca2 0x156e2908525040e 0x1adc2a3893709dd 0xc5c0ab83948b7b))) (q (q (w 0x19fa2eec6c10632 0x11d41cc45e58316 0x11d613b88c28733 0xc6a309c9d311b1) (w 0x231c51b816512ee 0x230c13a82731142 0x1ad423a885b0ade 0xdea367c8e111ba)) (q (w 0x118c1cc8cdb199a 0x1cd636788c90e13 0x2a2414c88491189 0x231c51b86b703ae) (w 0x1ff413a82731142 0x238436787350ee6 0x237423a885b1186 0x1cd62a588cc8d9f))))))) (q (q (q (q (q (q (w 0x230c1398c5d118d 0x1cd639a88d88e93 0x2f1c3a5ca311189 0x19ac14c874910fe) (w 0x11ac32387730ffa 0x11d442d88c90e12 0xe641bd466b8d9e 0x1ff460d87730a96)) (q (w 0x2ebc3c18bc708f2 0xc7446688c50532 0x19ac36081651512 0x9cc45088c7146e) (w 0x230c31888c904ea 0x191c46e847510b6 0x15dc309437b8d9e 0x127c3cf437b86f6))) (q (q (w 0xdee5c6837a8733 0x31744628bc710fd 0x9d445045779552 0x1b0408c46139186) (w 0xf74037411982b6 0xc6c42d83ad0876 0x9042a3893704ee 0x1ad425b86131186)) (q (w 0x19ae13988c680df 0x230a037c8c300de 0x29dc462466b8cd6 0xc741798299175e) (w 0xf9435a837b0636 0x19ac120806f11aa 0x9dc42d406f8c26 0x19ac03786cf82ca)))) (q (q (q (w 0x1b3c461406f9186 0x233419884328d9f 0x102c2b083410f16 0x1dcc1f28a8d1542) (w 0x16341c38ad50e5e 0x1fdc3fe8809049a 0x1e0c1a188c508f2 0xa641578baf152a)) (q (w 0x1b3c18d831d05a6 0x18c446482410d82 0x191c309837b1186 0x231a309c06f11c2) (w 0x1bc47086131ac2 0x14bc335406f87fa 0x1f9c45d88cc8a5f 0x230c318852f0686))) (q (q (w 0x1d2a037c06f11ba 0x1bc14c852f054a 0x1cd4078857680df 0x9dc139885b118e) (w 0x11ac63687e70c86 0x230c318837b00de 0x9844388c0280df 0x1f9a037c06f010e)) (q (w 0x3c62a58643153e 0x266a1a1c2551805 0x346c20b437b887a 0x230a297c0a3087a) (w 0x13d4257457784e6 0x1a0a257c5071786 0x157c2ae46138d7e 0x1be03788de8abb))))) (q (q (q (q (w 0x19ae1f88437082d 0x297a1bdc0a306f5 0x21c41cc46cf88e6 0xe6623a885b0146) (w 0x231c161834304b9 0xe64469806f0aee 0x7e118801e80df 0x1a8c35282f70981)) (q (w 0x95412b87f28463 0x248c1648bcc8687 0x11d635f804a8733 0xe62260c659197d) (w 0x1af4025439998ce 0x21ec015886e8aef 0x1cd61148a968e13 0x21843a4c27711c9))) (q (q (w 0x21823b0c0a30e97 0xac492860d04ee 0x1da668f891c8c1b 0x2d9435d860d11c9) (w 0xd0c313460d925a 0x17ba1a1c9310c7a 0x74406f891d1a5e 0x2a8454682e718de)) (q (w 0x183c27a834305ca 0x293c3b3850d0a0e 0x1f9c3f6872f100a 0x106c19786430fca) (w 0x2394318824d1422 0x1d8430685810a8a 0x20a414c806f04d2 0x19dc1cc88851232)))) (q (q (q (w 0x95c1c543438ce2 0xd0c33a89288c1b 0x1b603683de8687 0x16240f3898d0219) (w 0x31cc482818502fe 0x1de43ba870513ba 0x100a086c3370816 0x2632338c3e708ca)) (q (w 0xa843298c6f049e 0x17f41ca89b88ceb 0x19de495863d0b96 0x27423b0c63f11e5) (w 0x27642a58337174a 0x10ca3b6c5890af2 0x170466987c30946 0x24f4290820711d2))) (q (q (w 0x205a3bac4f516b6 0x42c087844b00e2 0xd7c285818503ce 0x152c3168b5b0eea) (w 0x42e2c4857909ea 0xc34094868b19a5 0x24f4285820703ba 0x42c191832102da)) (q (w 0x52415384d1099a 0x1fc43828739076e 0x1ec45ad87e7149e 0x52c2bc84f50fca) (w 0x152c32187ef0f3a 0x124c519410b8c5a 0x221c49d82cf014a 0x15bc4ec810b174a)))))) (q (q (q (q (q (w 0x190c3f3858712a2 0x240a087c62d0a96 0x326c18687b705ae 0x43c22d84c90952) (w 0x142c1b381dd03ca 0xc8c190894d12a2 0x1fc439c83b709ea 0x1fbc3a987e7149e)) (q (w 0x15bc316854b0c86 0x1b9c38c410f8b0e 0x42a0b6c55b06d6 0x10cc64381e788c2) (w 0x23f408785890af2 0x13d4283858704e6 0x152c32187e7149e 0x8140c942d78c5a))) (q (q (w 0x1a2c1e6806a840b 0x8142918a210dda 0x11b40f384670f12 0x1c543e18c870216) (w 0xc3413988fd05ae 0x1e743f88739076e 0x1f943d88b5b0fde 0x7940ee817f0302)) (q (w 0x16242bc85870a16 0x1f9c5278507021e 0x13d42a5862d0c86 0x43e1048b8e8217) (w 0x9cc0eecc8711f9 0x2202104c14903cb 0x117420142d784e6 0x161c104810a8647)))) (q (q (q (w 0x190c3f38a4f0a0e 0x42e27a854b0c5a 0x124211812717fd 0x156c362871907da) (w 0xd44290820716b6 0x7642e142098c5a 0x314c4a441d983be 0x161c63f82a908be)) (q (w 0x1d720efc1cf0a02 0xd7c2ad43ed8832 0xb6609482d9099e 0xf34222c445099d) (w 0x1b242e0414b8296 0x5c449e43cd8f8a 0x1124223835f0f46 0x128c16c84cd099e))) (q (q (w 0x1e743f287b109ea 0x18b42a586430fde 0x24f40b8855a85b3 0x133c223835f0f46) (w 0x1a2c34482db099a 0xf3438b82d919a6 0x13d43f287b116b6 0x1fbc3ce814b06f2)) (q (w 0x5c6316854b0c86 0x134216cc4a11839 0x2f2c47842db888a 0x27ac2c389cb04e6) (w 0x190c08583370fce 0x7960f2862d0a96 0x2884267835f0a41 0xd431486ed0252))))) (q (q (q (q (w 0x1f0c102816f03d2 0x15e40f384330e2a 0x293c39083b70b86 0x2d6c3f7879d0fce) (w 0x9e408583330642 0x1ce4186810f04e6 0x79415381490fe2 0x13d432187e50f62)) (q (w 0x238a0b7c54b0c5a 0x79e47e885d19e2 0x14820f4c27b05aa 0x7b41b084270ac2) (w 0xec401a805f0296 0x1c5c38d83af03d2 0x5bc282817f0326 0x1e743f389eb0e42))) (q (q (w 0xccc1908b5b0fde 0x43c13982790216 0x5243f88739061a 0x1f943d881e5054e) (w 0x152c31684f50c86 0x4a434583ec806b 0xd840b884cf00be 0x24f4567852306be)) (q (w 0xedc186810f006a 0x1ec45ad87ef0f3a 0x9e408584f50fca 0x152c32187f10e72) (w 0x79415381490c5a 0x1d42ae8432806b 0x1b14083871500e6 0x17e0bf81db0326)))) (q (q (q (w 0x79a039c3090069 0x10cc3e185c105d2 0x17c06b86c480eb 0x1d42bc85c302fe) (w 0x20143d8872f127a 0xce452787050fca 0x9cc153814904f2 0x77c3f881e504f6)) (q (w 0xc8419980350442 0x190c3f389eb0216 0x17e1db862d0a96 0x157c2b0828d03cd) (w 0x48c4a4827b04e6 0x17c1af84cf094e 0x1f9439783b703be 0x1fbc3ce87e713d6))) (q (q (w 0x52408583330642 0x1cc01a8221054e 0x18b42a5864303ca 0x2540f085c280bf) (w 0x1be40c9800102fe 0x621983b30e2a 0x170c0e8828703cd 0x11cc09180010af2)) (q (w 0x148c1af84d1099e 0x1cbc27a805f0a42 0x293c38287e50f62 0xc843f7879d0fce) (w 0x42c19c8333066e 0x884153814904f2 0x1cc13d8273006a 0x152c32187f103ca)))))))) (q (q (q (q (q (q (q (w 0x11845bc40018c5a 0x190c3f7879d0002 0x7940a4862d0a96 0x15e40bf85c28003) (w 0x11841af86290ab6 0x1f9c52784cd099e 0xccc19087ef0f3a 0x1ec45ad83b10e2e)) (q (w 0x152c31686430fca 0x16ec256405f89ea 0x5fc0c98acf0a46 0x1e5431485790b86) (w 0x2d6c1d887170832 0x1ce27a854b0c5a 0xde416d835f0ee9 0x9cc000805f00e6))) (q (q (w 0x9e401a8221044a 0xc8419981e50292 0x1ec4527879d0216 0x190c3f287e70fde) (w 0x6316854b076e 0x24fa01ac54b1385 0x2b0202fc3f10146 0x1bac32c865b008e)) (q (w 0x12409386c280e7 0x82438c83251a32 0x14841038b5b0ab6 0x60413983510c5a) (w 0x2b3c2a584f502fe 0x1d4602869480eb 0x1d61a8862d0a96 0x9ec1ea86e906d5)))) (q (q (q (w 0xd9c34a8b1d0b12 0x293c3a987e50a0e 0x152c3d987b90f62 0x2561a8800109ea) (w 0x1d44139827b02d9 0x5fc04a80750f02 0x13d4316854b0302 0x3404285407586a2)) (q (w 0x13d4316854b00ea 0x1d4680803480eb 0x1d627a862d0a96 0x215a04ac7470e85) (w 0x222a07fc27701fe 0xcec047410b831a 0x1ba047c4f5066e 0x84c0e34123858e))) (q (q (w 0x1afc18c414b842e 0x9720b6c2c302ca 0x21aa0b7c2c31902 0x192c324417181fe) (w 0x312429041938cce 0x1ba0efc35107ca 0x2fb408441e1847a 0x18e41a8877b0f62)) (q (w 0x33541c983d883cb 0x9341728a8c83cf 0x118c4b98b6883d3 0x59435c831a840b) (w 0x22ec5798afe840f 0x2f5c53142098aa2 0x16142f442138c56 0x89615687768443))))) (q (q (q (q (w 0x154c6a58a130441 0x339c4ea83de847b 0x1c19542798c06 0x34440fe428d8012) (w 0x45216acc8f124e 0x288c65e430988a2 0xa52190c2c3061b 0x1ec1f742958c82)) (q (w 0x10643d1814701c6 0x1f0c3e684ff0e06 0x1d5c2df846f0f8a 0x2b9434782e7037e) (w 0x93c144828b1542 0x154439788050f3a 0x306c3fb88010a7e 0xa8c315864d1622))) (q (q (w 0x1ee01582e5049a 0x11e444b82c10231 0x1c2c0a740e388b6 0x1a343214119881e) (w 0x17bc10085e6829f 0xc96554885e8403 0xab453c435f90c2 0xdae2cd806e86c3)) (q (w 0x1ba166c2cd00dd 0x27cc03743799236 0xede35d8b94875f 0xf362c8859d008d) (w 0x26021eac6570a79 0x29221f6c481091a 0x299a15bc2b70cc6 0x9cc43043ef8d76)))) (q (q (q (w 0x1aa41d683f190ba 0x12cc35d83dd0be6 0x109e2ce85911302 0x12cc21385bd07e1) (w 0xfbc2ce85911302 0x1aa417b83f087df 0x25d426a830b00a2 0x16442e38a990bfa)) (q (w 0x1aec32b83ef07da 0xfb442088228617 0x2eac43086bb091a 0x2a941618b8087df) (w 0x2eac43083ef084f 0x13041f643ef8d76 0x1afc1f844458bca 0x11266058860888f))) (q (q (w 0x111c43082c31acd 0xb941268c6e8897 0x5fc23e898d0ca6 0x1564425806f030a) (w 0xfb4584884110ae 0x112c22d848d091e 0x20444318449010e 0x21cc1f788770a8a)) (q (w 0x2eac43082c3088a 0x27643f2872f088e 0x2132224c7e7149e 0x112a22fc5451a02) (w 0x117c433444b9756 0x1124321445f8c56 0x21b4425806f08be 0x123424483ed1082)))))) (q (q (q (q (q (w 0x1514315885d0896 0x111443983ef10ee 0x111c5d588610586 0xfbe4de898687db) (w 0x21ec1f88bcf10b2 0xfc2222c44707da 0x20ba222c4450586 0x328420f44478b02)) (q (w 0x11261648b3e883f 0xb1e163884b1a91 0x2b9457e82290da1 0x20143b38b5d168a) (w 0x151432187e50fda 0x204443182298b02 0x21041c88921088a 0x217c32b887b05ca))) (q (q (w 0x2224037885d0cba 0x1252225c18b10e6 0x210422588770d7a 0x293c3b68bc288bf) (w 0x190c19b87e713a2 0x218c23688670a96 0x21cc49084451022 0x195c42083910316)) (q (w 0x2224037845f10ae 0x21b452a84268723 0xe4632c86bd0722 0xe461c8844b10ed) (w 0x109e4a38b6b1815 0x904458851f062d 0x2174222827510b2 0xa0434286bd0586)))) (q (q (q (w 0x7a40ea850c8503 0x1f9c3978a4f0dde 0x11a419d83c70fca 0x16042a282290c86) (w 0xa020eac2e50c6e 0xa061c886bd0892 0x293c37781e30a19 0x11a419d83c70fce)) (q (w 0x151411481d50c86 0x75617286370b02 0x21b40ea828110ed 0x11144088863084e) (w 0x21c3c841d590ba 0x27641f188671986 0x18dc2a286430fce 0xcdc1a7842a83c7))) (q (q (w 0x78c43688670882 0x2b9424e85b30df6 0xe1c5ae8b450d1e 0x1f943f788050ea6) (w 0xa0443b85450c86 0x18dc408886310da 0x194c22286850e12 0x754037885d05ca)) (q (w 0x109c43641d5884e 0x25402c41e3866e 0xd9c1b783570dea 0x1a3c25385b903c6) (w 0x151428e88630d22 0x1d9c3f787530796 0x1f944028ae50fda 0x217431b84451176))))) (q (q (q (q (w 0xce402b802c80b3 0x1b941ab836706da 0x179c2f687430e8e 0x1ac016836c83c7) (w 0x1d14371878906ae 0xcdc19c843308ce 0x2541ab406b8666 0x1a1c03583670a0e)) (q (w 0x164307864f03c6 0x1474332886315ca 0x1f9440283cb0a8a 0x1e743a987e7149e) (w 0x22ec3f687670fde 0x166222885d0c6e 0x1a2c03580550565 0x1561e581e30b66))) (q (q (w 0x132c42b845d0731 0xbac02a84a118c6 0x2044431805905da 0x151428e83050cca) (w 0x1fbc3ce87530796 0x18dc45d87ed0ece 0x219c13a844510ba 0x116c141405590ba)) (q (w 0x1c94116805b09a2 0x16042bf806f0866 0x17b40c8856f0ae2 0x16d427a8a8505b2) (w 0x1e743b38055020a 0x1fbc3f687b1100a 0x219c1e588bb0fca 0x217431b830510c6)))) (q (q (q (w 0xfba02ac545088a 0xfec3e040598d72 0x1ae229805b8c4e 0x25635981d510f5) (w 0x1f5a0c8c27510b1 0x21ec11883d5128e 0x19f42b2844503aa 0xe441618cef1302)) (q (w 0x33f4439885f012a 0x21dc02a885e83c7 0x2a9443d86bd012a 0x1aa02ac3910eb6) (w 0xfdc02d406b8722 0x1d6c222885d0e12 0x350202dc39100d6 0x1a0402a88730b2a))) (q (q (w 0x15602d82c30722 0x189c1318aa311dd 0x78c4c082c30722 0x1c2429e87c100b6) (w 0x165450e8391088a 0x217402d81e31302 0x2563e0862680d7 0x78c03585a313b5)) (q (w 0x145a02ac05b00aa 0x16e5118a3d0652 0x27e2035cb590f91 0x245c03741e38586) (w 0x1ba116c1650453 0x1f40694231857e 0x28c335407d81a2 0xa06256839281a7))))))) (q (q (q (q (q (q (w 0x2ec2141c40f0f1a 0x14e40a742b38c9e 0x38216cc62b0b6a 0x3d403886cd0046) (w 0xec439f87030022 0xc8c6328393099a 0x1e7408f81e71692 0x1fbc402812113b2)) (q (w 0x190c2dc87e50fce 0x19441b9862b029e 0x1ba011c3e70942 0x25c3c8407183ee) (w 0x7e00f82b481c3 0x31ea090c1c300dd 0x2fe4037414f93e2 0x79e16082de8387))) (q (q (w 0x13b20fbc0b5019d 0xb7e08a82b5933e 0x27c24f8bb304c1 0x7e60fc806e85db) (w 0x21dc0f3827b1259 0x322c49641e785da 0xce61f0811485db 0xa940378a691365)) (q (w 0xd3e0f3889b0542 0x79c44d88db1365 0x166161805883cf 0x10621abc21d0ba9) (w 0xf243e684d1028e 0x2a842c685610b7e 0x2f7c3ce81e905ce 0x1fdc400872f100a)))) (q (q (q (w 0xd3a0a3c46d049a 0x79a1a7c913176a 0x26cc326881f111e 0x18c44c989130642) (w 0x79e1a782ed11f6 0x79c190c27710ed 0x10ec27641e791f6 0x98412b800a869f)) (q (w 0x3240cb400b90e2 0x79c0518320832f 0x1ba005c8fb0016 0x9ec34941e794e2) (w 0xabc17643218016 0xc8443b800b061a 0xbb63238c308017 0xc862a58337165d))) (q (q (w 0x2c621b3c9c500dd 0x185455e436d8c7e 0xdce4ec8a4f080a 0x1dc414c885119b5) (w 0xf563f389d908d6 0x1ba15fc2bf0619 0x8ec03742cb8596 0x8e611c806e8477)) (q (w 0x1ba186c59f00dd 0x73c16843e18b26 0x7ee0fd806e85a3 0x71a0e5c1cf0395) (w 0x73c0e441c7839e 0x91e0e782468393 0x1ba01ec1cf0079 0x73c2d44237846e))))) (q (q (q (q (w 0xfee0e785ac87df 0x102220c1cf0b55 0x7cc0374041839e 0x7d60fa806e83e7) (w 0x1ba01dc03b00dd 0x29b403744499472 0x117e534806e8897 0x85a230c1cf158d)) (q (w 0x8bc0374217839e 0x118e3fd806e845f 0x1ba233cbe700dd 0x2bb403743bd877a) (w 0x7160e2806e88df 0x1ba24ac79100dd 0x73c54344a38e0e 0xa6e0e7829a894f))) (q (q (w 0x34ea264c1cf18a1 0x315403744cd839e 0x96612c806e899f 0x1ba268c8d700dd) (w 0xac403744ff8a76 0x9260e782488563 0xd0a282c97100dd 0x73c69f4343839e)) (q (w 0x52e0e7814a8a17 0x1ba0e7c2b700dd 0x38403742b7858e 0x1be15f806e81c3) (w 0xafe1d183a50829 0x13d419b81e51a19 0x28c5b541e587ca 0xe8e13d87d6858f)))) (q (q (q (w 0x188c22f4517800e 0x1ae512806a8a3b 0x127c13082550f25 0x23e19f808e8a3f) (w 0x2392290cc8106cd 0x23420245239946 0x12043f5440587d2 0x168c2468a668a77)) (q (w 0xd36209834c8aa7 0x23413f80030e59 0x145a001c0910126 0x54c4d644138012) (w 0x91417745178632 0x145e1578517135a 0x3722aec65b1549 0xab43f140dd989a))) (q (q (w 0xbbc0b386688abf 0x2eb460884f28b27 0xd261a4838107ae 0x10521c0c4190af5) (w 0x250442243498692 0x147433e401d803a 0x230220ac30d059a 0x1eac162451d94e6)) (q (w 0x28c2162c57d0e02 0x99a2cac8830c6a 0xffc336459b843a 0x13d42c385070f46) (w 0x293c3f2862d0a66 0x4021ffc7e713d6 0x9d443e8241040e 0x167e13e887c840f)))))) (q (q (q (q (q (w 0x190a103c2071101 0x2b4013889707fe 0x9d412682a310fa 0x59c440864d0452) (w 0x81c17983ad1106 0x1ae40b8889d0c5a 0x2aa40858882804f 0x226c0b8889d0c5a)) (q (w 0x1ae40b283bd004e 0x25fa013c8810202 0x167a056c56f0b0e 0x5c444e8277008a) (w 0x225a022c89f004e 0x3042b7857d00b6 0x2c58e87e713d6 0x22742358baf09fe))) (q (q (w 0x215c44f802702e2 0x27ac060405b808a 0x11ac58e87e70183 0x227c0138171113a) (w 0xf440a981d68203 0x227c08081d79136 0x306a080c04510ae 0xa6431a864d153a)) (q (w 0x75a103c3050c5a 0x16c10381010b0a 0x9c235804510ae 0x9e0b8889d113e) (w 0x1166988d1304c9 0x5c444e80ad0461 0x95c1304045808a 0x2b613b888080b7)))) (q (q (q (w 0x2c0454a410190ae 0x1140808d310532 0x2a740b8889d004e 0x11616b8884804f) (w 0x3fc4424027804e 0x224a07fc88104e6 0x310a080c64101ce 0x27ac5278be50b0e)) (q (w 0x2594330883682e3 0x9d444041d79406 0xa8c07087bc840f 0x1f1438b813c85af) (w 0x158403b85bf18ee 0x5342c68b4505ce 0x20143ce81e90516 0x1fdc40087270e5e))) (q (q (w 0x93417282d71092 0x18ac3238305102a 0x2b442b888101ce 0x225407f889d08d6) (w 0x226c013820710fa 0x7da03bc3050b2a 0x10ec44a87bd012e 0x2b442b807702ca)) (q (w 0x9c44080e71126 0x1de103887d1136 0x180c0eb89d50759 0x227c2e586b719ce) (w 0x81c43e824100ee 0x1de02280271136 0x151452789d913dd 0x1ae40b283bc81cf))))) (q (q (q (q (w 0x127c4bd87bc827b 0x163443e88570b5e 0x220413a810104ee 0x22ec4454027804e) (w 0x18ac013880b141e 0x12fc24d402780ee 0x215c085813c8203 0x18c41398277110a)) (q (w 0x2274013889f1102 0x20aa013c07701fe 0x1dc1fe86311a2a 0x9c07f889d0c9a) (w 0xabc69840279102 0x2b442b80271106 0x1ac43754027808a 0x6140bf86c6808b))) (q (q (w 0x272a03bc5090a0e 0x18b42c385330db2 0x2b402e885681ff 0x295a013c0271122) (w 0x164c2ee405d8a9a 0x172c35440ad8d82 0x4f60b388ec8217 0x64a0a6c2a514c1)) (q (w 0x9a0c9c57d08f2 0x57c01341d798ba 0x64e202819282bf 0x9a0fbc48b004d) (w 0x48c18e40a18142 0x1f46624207846e 0x56c01342d78062 0x2e4c42a867c82b7)))) (q (q (q (w 0xef6432848d0902 0x1eda1e8c07d1841 0x177c32143138626 0x154447c800a87ff) (w 0x9a245c8ad0a82 0x126e043809f1576 0x11b425fc76d1399 0x276416682cf004e)) (q (w 0x22ec45644ff949e 0x1ff450788a30c62 0x9c23c800b1a96 0xf5c0804551917e) (w 0x454276854707ba 0x1ae431f84b70876 0xc6c2fb81b08203 0x151e35c83dd075a))) (q (q (w 0x122c45687e31649 0x6c42e585f506ba 0x6c635c82990636 0x1ed4581826d0a4d) (w 0xe021aec6310efe 0x19b40db80df01b2 0x1cc43fe82890516 0x2c7c27743818c9a)) (q (w 0xd7424e8b510b5e 0xddc1a881090886 0x122c45c88f919c2 0x22b41ac83370662) (w 0x27fc20284030126 0xe043b9877f0ec6 0xb4c1d6830f00a6 0x11e414c88191152))))))))) (q (q (q (q (q (q (q (q (w 0x93431886b90c9a 0x6c42a388b507ca 0xff42a888a30202 0x193416080270462) (w 0xb0c45f82af114a 0x6c61ca89aa8203 0x18ac187c18d1159 0x18ac187800a86bb)) (q (w 0x24c5838340861f 0x1f143e586cd0f0a 0x306c28d8a088703 0x1bca28dc62b07ca) (w 0x10cc1df833d0b16 0x1e343c581150d9a 0x146c45a83410876 0x176c36083810b7e))) (q (q (w 0x127406f80db061e 0xd8c145824f037e 0x7a41c38aa105ce 0x22a412682e50b1a) (w 0x2004315864d1032 0x1dcc3fb88050e5e 0x228c23c8b110ffa 0xa6445b81010f6e)) (q (w 0x229416080270462 0x229c16188bf055e 0xd64245410190b2 0x18bc69c851d061f) (w 0xcf632683fd083a 0x1bf40db80df0505 0x2c4144828b0dfe 0x2c6126826b023a)))) (q (q (q (w 0x1c643c282810091 0x6dc06f80d9032a 0xa2414582710376 0x24c2754049849a) (w 0xe4c4098629023b 0x11e440c88a90e1a 0x47421941958f3a 0x12b43c6878b0d9a)) (q (w 0x4428186d4823b 0xf9c5f08b631412 0xa140df8195023a 0x193440c88a90376) (w 0x101440187051002 0x11e442487fd0ee6 0x2c35b810a8023 0x12b43c7840f03a6))) (q (q (w 0x158a085c685093a 0x18a40f683d30bc6 0x2dd43b5857b06ca 0x3dc20c86151486) (w 0x132c1c980f901ea 0xa3c06f810b13ea 0xb4c17082e30022 0x93469c80b10092)) (q (w 0x22a434288a30c62 0x1cbc393864d1032 0x1e7440187210fee 0x1ff43b984051002) (w 0x51a008c4791092 0x212440c88a906ba 0x443db88a30c56 0x34e2008c8a7067a))))) (q (q (q (q (w 0x404008862d0a82 0xb0401382310532 0x22fc15788a50c9a 0x22e2008c8a70586) (w 0xcbc45683370a2a 0x9c452801117b6 0xb0c16082af117e 0x229a008c9e1114e)) (q (w 0x12601382c113c2 0xc3c3db807b1145 0x22d43178c1b12d6 0x10f421c8473115a) (w 0x2c632688191152 0x216407ac2771145 0x22cc14c80b101ef 0x229411880490022))) (q (q (w 0x229c16188bf055e 0x23e43db404993c2 0x22cc4d080f68163 0x228a008c0490022) (w 0x2d5c12e40498c62 0xe7c1f740f98022 0x288c07c410189de 0x27ec01340f98022)) (q (w 0x29605280268217 0x14aa08ec27710b1 0x51e2e6861f0336 0x656240848d1079) (w 0x195c35182730ec1 0x13542fd426b8d76 0x164425485910d76 0x16741eb85fa84e3)))) (q (q (q (w 0x195c1b68271107a 0x652140c4b30d76 0x91427786010b22 0x24941d6816707ba) (w 0xdb414086a904d6 0x24a2135c6bb0cae 0x24644148269021a 0x171c13842818532)) (q (w 0xc2c13b852284e3 0x14443fc82808507 0x116c3af8559082a 0x4dc533848f004e) (w 0x354022804b05fa 0xa445cd8d0f0506 0x164433e86a30ada 0x195c35d85c70d52))) (q (q (w 0x1d2142c27304e2 0x144447b8075866e 0x9ac2c8875f082a 0x171c32b86bb04e2) (w 0x12c06a828511ca 0x164432b8271008a 0x4f41d642858d76 0x1aec13886a9050a)) (q (w 0x137454c413d8b8e 0x1aec2c88a67027a 0xedc2a9853a827b 0x9c609e86570d76) (w 0xa16240848d0fd5 0xa464d7826d13c5 0x1804492856f123a 0x7041dc863f0d3a)))))) (q (q (q (q (q (w 0x9c4494828509de 0x1aec3af813d11ca 0x1a7430142718cae 0x1aec27781c10772) (w 0x9cc55642e38cae 0xb8c240830f891a 0x104a138c13d04e2 0x5a408883990f0e)) (q (w 0x10f4277859d025e 0x12c5788489008a 0x4f432b86bb04e2 0xaec0e480ec8223) (w 0x2432b8253039e 0x123c24689c7000e 0x11140b184ef022e 0x13435d813d04f6))) (q (q (w 0x58c14140ed8222 0x444076828509de 0xc2a076c6bb027a 0x2394277826704ee) (w 0x173c35d813d050a 0xaec4aa80ea8223 0x99c13d830a8393 0x1aec35481110b9e)) (q (w 0x10420a41cf81da 0x9d45a882430d56 0x123c2468aad0826 0x4f40e784ef022e) (w 0x3b435d86a90222 0x13bc08b830e839f 0x104a08bc6bb027a 0x99c0958aef08b2)))) (q (q (q (w 0x73c028811709c2 0x1aa430e85cf0222 0x195c35d80ed0d4e 0x2d0c0e440ed827a) (w 0x17cc354813515e2 0x494022878707e6 0x195c26e8b9509ce 0xf5c09e84130d76)) (q (w 0x4f4209807f01da 0x3b41ad84dd07ae 0x1d2432b86bb0ebe 0x17cc533407f8616) (w 0x1d44bc41118d52 0x14d419b8b3880eb 0x9cc494411789ea 0x15bc1a8811711ee))) (q (q (w 0x1d7c34e8a6704d6 0x45e35d8657172a 0x45c35185f30951 0x10f406a81110096) (w 0x3b41df84dd00fe 0x12a203fc6570d76 0x23e2076c07f09a6 0x10f416e891f00ea)) (q (w 0x1c41e84130656 0x167418680250012 0x12cc2698b9501da 0x1aec2ed807f096e) (w 0x70203fc13d0cae 0x12c1df80ed822e 0x13a42768b770222 0x12cc240838501aa))))) (q (q (q (q (w 0x195c35d8273155a 0x16742cc807f027a 0xefc076811081ab 0x13b45bb8923123a) (w 0x1fac2598ab309d2 0x1aec2ce80d5050a 0x35603f813d0cae 0x3b606a84810951)) (q (w 0x30aa088c0d50951 0x65416e853f03ca 0xca4196807f0856 0x1fd400480070656) (w 0x4f407680d5008a 0x116c32b86bb0ebe 0x144403a407f8222 0xb7435d87f5082a))) (q (q (w 0x44403f863f032a 0x1143f586bb0ebe 0x4f4076865701aa 0x1aec34d85fa80eb) (w 0x1fe03a84d501aa 0x14fc0f2851112f1 0x1143fa84b7107a 0x35403f82dd08b6)) (q (w 0x3b403a86bb0cae 0x35435d8677027a 0x11606a84a90cae 0x354022848d0951) (w 0x2d4203aca1d008b 0x164556807f84ea 0x1674022813d0902 0x195c0228aa500ea)))) (q (q (q (w 0x90403f40458d76 0x1aec161831d177e 0x2efa02cc1650b3a 0x1edc02c83ed04ee) (w 0x188c33d4059808a 0x292c31186e080eb 0x108202cc0590d76 0x1fe1448c6f036e)) (q (w 0x1b8206ac1650639 0x164076c5910cb2 0x358449440598d76 0x2dc3a483ec8223) (w 0x19ec26e80b7885a 0x1441a889250972 0x1aec2d785c91852 0x13d432c85910c56))) (q (q (w 0xefc02287b7066e 0xd44623411787ba 0x135405b892507ca 0x19ec1df845b09ba) (w 0x1aec08b85fd0776 0x1143db86590b22 0x10ec4be40b7866e 0x77c492411784ce)) (q (w 0x21c0488445022e 0xa641348b7b021a 0x16bc33d867d08b6 0x112c30285fb0466) (w 0x156431586bb016e 0x246427a86590b22 0x1143db83371052 0x49667f88a6816f))))))) (q (q (q (q (q (q (w 0x1cc02287b71ac2 0x2dc35d85910706 0xc1c1ad8d61123a 0x16441c180730222) (w 0x12c02287b70d76 0x1aec1c1859100e6 0x16741eb8210816f 0x16435d80b7008e)) (q (w 0x205a05bc0450f6e 0xa5c283813d830a 0x20a448c84f50a66 0x2de4eb80b6832b) (w 0x25ec468864106b1 0x91c15d81c70383 0x17f44ba820b03e6 0x1aec05b85c51402))) (q (q (w 0x293c25f41c980b2 0x72433e41cf93b2 0x1d220e4c6bb0cb2 0xf41a541df80b2) (w 0x91a0f2c3d70486 0x17ea0f9c26706e2 0x2dc0f281f30b9a 0x1a0c167841507ae)) (q (w 0x1aec6b081df088a 0x275c0e48047107e 0x181402287b700b2 0x1aec0e4804707ae) (w 0x72602287b700b2 0x4b4062866b0175 0x1cc1eb8604818b 0x1edc02c83cd0392)))) (q (q (q (w 0x1d22096c6bb008a 0x10f41f681df84f6 0x122403983d709e6 0x1641e686bb0392) (w 0x201a0f2c0450f6e 0x1bac244843d0146 0x1641e686bb0392 0x44a0f9c0450f6e)) (q (w 0x44e27488070262 0x10441d5803d03e9 0x7d60cc8178807b 0xca41bc8461048e) (w 0x4ac01e841b07ea 0xe0c03a8169009e 0x44c16780690d06 0x79403481f3018a))) (q (q (w 0xf5c310865d025a 0x122403986eb0d06 0x16405b83cd0392 0xf602287b70d76) (w 0x13e21e807919f5 0xcdc0d24059817e 0xf941ac891d0a5a 0x44403c804b124a)) (q (w 0x28c52340738c56 0x13a424e84b100e6 0x8cc106801100b2 0x1edc49380bf04ce) (w 0x19ec2fc85f5008a 0xf432d86bb0902 0x1e1c6b0874880b3 0xfb40b4812b0262))))) (q (q (q (q (w 0xf432d842900b2 0x1a402287b70d76 0xf4240865b0cfe 0x9f400840598d76) (w 0x17e427784b50776 0x196c33f80590cf6 0x1a635d803d0902 0x44034804f0889)) (q (w 0x13cc27784b50776 0x16433d867f0bf2 0x1aec01e84810cb6 0x1c8a027c0450f6e) (w 0x7bc02cc1bb037e 0x100c049808d0206 0x1c844f68a45080e 0xcdc28687af0f5a))) (q (q (w 0x33fc008406987ca 0xf4240865b0cfe 0x152c03440738d76 0x249448e88291232) (w 0x10a401384150886 0x9a414c867b0ade 0xf4240865b0cfe 0x4ac07540698d76)) (q (w 0x10ec002845909da 0xa03ac4b107ee 0x26bc4f18adf04da 0x13ec0d6400389ea) (w 0x127c48e854b0006 0x1d4492806902fe 0x246441480730342 0x249c08880790096)))) (q (q (q (w 0x105402780450f6e 0x15bc21480271072 0x196c35d84810cf6 0xd22001c445007a) (w 0xc1f9843d01a6 0x12044938045088a 0xe0ef86bb007a 0xf432d86bb09e1)) (q (w 0x12c41a740038006 0x1161578318807b 0x1c2027c27711d5 0x1a62248237039a) (w 0x2b2039cbd30e45 0x12140134075855e 0x7ac01c89b680f3 0x86429640ad83e2))) (q (q (w 0x8d418b80b78b9a 0x34e2518026818b 0x17ea075c3370fb5 0x9445a0406d80da) (w 0xec431486cd037e 0x8c411b80708207 0x19d42b0868e80e3 0xcc439788050512)) (q (w 0x2b4c12680930fee 0x243c01384c91216 0xabc11682c101c6 0x26a43238845128a) (w 0x354089c2990006 0x904360898f0c56 0x9dc47b412b8222 0x21cc0958962825b)))))) (q (q (q (q (q (w 0x263c1f282d3025a 0x1174011412b91ee 0x4c631888f68047 0x5a612086c101a9) (w 0x1eda0d2c8bb12c5 0x1ad43db41bb896e 0x73616780268393 0x32ba0f2c2b9004d)) (q (w 0x1afc2ae405780ae 0x82e35887b683e7 0x2a106c4b30f6d 0x20404142118006) (w 0x3fc4714081817a 0xffa041c8fd11ee 0x20a4494891d060e 0x16044e640bd924a))) (q (q (w 0x24bc27f821116f6 0x276452789eb14c6 0x246441486430fce 0x8d614c854b1246) (w 0x18ac23c83211239 0xb2c11a891c8487 0xa64121862b004e 0x164450042359246)) (q (w 0x7ce24081f28487 0x34a2123c3b90a09 0x15dc69442519212 0x9b63158af484d7) (w 0x1a3a137c57504dd 0x3400b42718c8e 0x5e11889f8801b 0x111a141c3e70645)))) (q (q (q (w 0xff41a142978a92 0x8f6111823c8573 0x38a167c3050e65 0xa841b140e388d6) (w 0x8165b3820485c7 0x2b203fc2a100fd 0xa8408640ad8542 0xc2e33187b6821b)) (q (w 0x1eda187c63f0f6d 0x19843db43238cbe 0xcb631e87b68657 0x1eda19ec6b30f6d) (w 0x1adc3db43418d5e 0xd2635087b68687 0x1eda1a5c5cb0f6d 0x173c3db434f8b8e))) (q (q (w 0xd8e34c87b686bb 0x1eda1b2c69f0f6d 0x174c3db42f385e6 0xdc625e87b686db) (w 0x1eda17ac2f50f6d 0xbec3db42f785ee 0xbe617c87b685f7 0x1eda1bcc5d10f6d)) (q (w 0x12ec3db43858d72 0xe7e35487b68733 0x1eda1d5c6a50f6d 0x1a8c3db43ad8d4e) (w 0xede34284c48763 0xc0a1dcc6850ad5 0x1a1426343038d0a 0x27e04f8026879b))))) (q (q (q (q (w 0x9a04dc09b004d 0xb2401342c18582 0xf4e24980268593 0x9a0acc159004d) (w 0xec013415d82ba 0x5460a880268077 0x3ba013c2cb004d 0x3cc01f40ef81e6)) (q (w 0x1060798040807f 0x1262053c0f3014d 0x3cc24b42cb81e6 0x5ae079816a87db) (w 0xeaa079c0f305a1 0xd5c1d642d186ba 0xb941cb43578762 0xfce04d87c8872f))) (q (q (w 0xfd62d7849d0761 0x105a0bbc17704c1 0x28621e80a103ee 0x183c380829901cd) (w 0x152c52789eb0a0e 0x33b20fbc3370afa 0x27b43fe8cc301ca 0x182c6ae87ad0f52)) (q (w 0x7dc3f386430c12 0x24a42be854b066e 0x7de31888e481cb 0x1d6420d43f78c86) (w 0x10c14c845b154e 0x21840518d211422 0x293c2be81f703be 0x24a41fb87e713d6)))) (q (q (q (w 0x24b4001892e8087 0x11b4164868287ef 0x28bc677440f88b6 0x22aa208c6bd0586) (w 0x1b842078ab5010e 0x347c3f389d90586 0x31a40438c0a881f 0x2764527840f0ade)) (q (w 0x152c3158d1f0fce 0x10444bc82dd066e 0x1af40fe80030096 0x17142c8806c881f) (w 0x1af4001840f0706 0x142420383268707 0x15bc20084050306 0x1b840c0845b00f2))) (q (q (w 0x27645278415154a 0x1af45ee8b710fce 0x20cc4b1865b0886 0x10060978302864f) (w 0x22c451f8317028e 0x90435e82c319ea 0x103e0ac831c828f 0x21c19381471159)) (q (w 0x25741c186bd03fa 0x214c18143278c56 0xc5c064812f19fa 0xb0c208c8b1028e) (w 0xdca209c6bd0482 0x2a94370845b0ade 0x2dc43f386bd082a 0xc9c20988ad17ba)))))))) (q (q (q (q (q (q (w 0x7f44b1895d0c56 0xc9e1c1865b0d7a 0x2a921b9c27511ed 0x196c35e841380f2) (w 0x3c40c08414883b 0x12c1b9862b0d7a 0x12c20e846d0d7a 0xe0c35e81fd0006)) (q (w 0x273405740f1864e 0x1b840a3856f1032 0x2e9435e85db060a 0x190c3f389d9149e) (w 0x21c001846d0c56 0x104e32d86bd0826 0x104c0a3854b015d 0xe0c2ed8305010e))) (q (q (w 0x1af402580f1064e 0x22e41208410815f 0xb0c55280790db6 0xc9c1c1865b03fa) (w 0x2bc35e804b01e2 0x1b2057c0030c56 0xb542cc850f0b8a 0x1bda078c0030316)) (q (w 0x162423880390666 0x1e7461c8ab0828f 0x50c13e87ef16a2 0xb744bc81d51a3e) (w 0x116c24883d31596 0x188c30d86591266 0x3c43708a810d06 0x2bc16180030c56)))) (q (q (q (w 0x51c3ab40f18d7a 0xb9c57281bf12a6 0xb942c6838703d2 0x22641258bb90542) (w 0x19cc675802b0f8e 0xc7c00a87ed07a6 0x347c3f288050e5e 0x100418b41fd8c56)) (q (w 0x2d4412080c51162 0x20e43f982c704fa 0xa34003800903fa 0x1674465859105ba) (w 0x105400185db01e2 0x300435e80af0586 0x2be35e80af0586 0x31600380e90601))) (q (q (w 0x1802074c14b0485 0x14a2078c59d07b6 0x11442c8814b851a 0x1440788aa50dc2) (w 0xec417b82f5072a 0xcb4560834b0756 0x52a057c6bd015e 0x3c6196832b0646)) (q (w 0x21720fec2750239 0x1332121c1fd199e 0xc0978467103e 0x333a125c5dd0d82) (w 0x7f442e42d583fa 0x5c43f38b7083fb 0x278409241718a9a 0x3060608a64824b))))) (q (q (q (q (w 0x2c2a180c62b0fd1 0x45422881391aa2 0x155c180432782ca 0xe7c1c1c8eb0667) (w 0x17d42fc832709a6 0xe9422d89ab0362 0x23f411682ad0d82 0xe0c17b43db8006)) (q (w 0x2b21c1c00311fa 0x14c0d181a7024e 0x1441bb85250846 0xbd4198810906a2) (w 0x24c18084030626 0x110c22a855707ca 0x2c344798b07080a 0x10ec4788b0b11d6))) (q (q (w 0x239c41083a5087a 0x1fdc3d8877b11c6 0x1ff43b988030e42 0x1b0428b8bfd0cda) (w 0xab41ed83830ade 0x21ac00188fd045a 0x116c121812504ea 0x23ac19982f480a7)) (q (w 0xc47e83dd00a2 0x2ab42b28602815b 0x14c056811508a2 0xe540b286c1074a) (w 0x8b415683db0706 0x9d4435800311fa 0x14e092845b0486 0xc9c21e824b1615)))) (q (q (q (w 0x4418e83950bf2 0x1b041d2800303ae 0x90c092805302ca 0x1f9c3238cc080a7) (w 0x2b60148643125e 0xc02084c35d073d 0xf7401941278a7e 0x329a0d1c6030366)) (q (w 0x9cc3f541a788fe 0x69c180caad0497 0x14c1d28241034f 0xcb40a543278b1e) (w 0x52e0e480f10626 0xa341ac8453085d 0x207c04c83288627 0x14a430f85150346))) (q (q (w 0x14409b81350626 0x138c1ee84dd0636 0x66c30181a709aa 0x218204cc1ad0332) (w 0x11fc6948029093e 0x77c28a8329000e 0x6b40cc80990d82 0x14c2c7814b064e)) (q (w 0x92c2434099874a 0x8d461741a788fe 0x4446b08861125e 0x8a211ac1df034e) (w 0x66411a8229926e 0xfec11c81ad0336 0x14c04c8003074a 0x21a20a5c3a50296)))))) (q (q (q (q (w 0xec41d584d50276 0x152c0604235865a 0x4446b0892f123a 0x18ac22d843d1a52) (w 0xcd2088c1df07e2 0x4e425c80d106b2 0xfc41338111022a 0x90411983bb03be)) (q (w 0x14b2119c0030c06 0x2d402883590336 0xe2c04b80cf0166 0x2ce0e081df07e2) (w 0xe2c1608bf71615 0x13740e080b3063a 0x8cc2fc84e307ba 0xe942b78003046a))) (q (q (w 0x159c1c6809900a6 0xc403e40998296 0xfc40e080b30716 0x1b0426f84e503be) (w 0x1f6029814b0132 0x2660aa84e310d1 0x5e2059c1df07e1 0x25c0d4838b04aa)) (q (w 0x45409c80cf01a2 0x5e4042838a81a3 0x33209cc1a90196 0x187c30e8139013e) (w 0xe7c1d88137026a 0x134c21e81111616 0xc30183bb01a2 0x163c1c683a50ade)))) (q (q (w 0x14c04c85690ace 0x27a4585809e81a3 0x34a209cc25504c2 0x9cc041414b815a) (w 0x34a4183814b017a 0x2c2c13281e50c76 0xe2c04b8bf7000a 0x34426a84dd0272)) (w 0x1f42b7845b0006 0x163c1f083a5071a 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3800484196077745479725),(1,16980516960),(2,5192893617573594264051793282670688),(3,128657491853459),(4,128657491853475),(5,1966192),(6,25390246441303525526994953),(8,12684951592),(9,257522057164194992526507319301),(10,10872832007),(11,117110941622316),(14,13208895634119619584007),(15,9445872482560437985433),(16,1139499775965519937),(17,314470925970250369627488534534),(18,9335119974268373172288),(19,12683935772),(20,8523522113),(21,69825498636343),(22,9740061028098951421956),(23,11953868503918762827780),(25,10201727113),(26,13134536697924534247429),(29,79724055724060),(30,77379370009135226016702560),(31,112159850864669),(32,112159648751645),(33,68916630895769118743265344),(34,1153027620231143584),(35,9335106463470297022591),(36,11275264040),(37,17181605972),(39,589849),(40,11678236816),(41,1085497817156616288),(42,1139545958608207896),(43,99135754568056224505798673),(44,1825605051164074658084740332044292),(45,1212563),(46,4612217498712781725737),(47,1026938926835900512),(51,15369257106),(52,579414275993167908674080931884),(53,105565733945408),(54,9445818464107209785441),(55,1080970023709573164),(56,869288197913411628),(57,3969674219586419081429885069909895429832622084),(58,132504104689760),(59,484580037182980160625620989160150578380806),(60,139103053766684),(61,172884213611752027290684201769957994110982),(62,8892402630546277843040),(63,3501383071578177821898116451357111458084290566),(64,1126035161135431831),(71,487303126885849986572636982142785829486598),(74,9224480037822031609880),(76,633898146676392049679061426272),(77,10000424988),(79,10268876828),(80,959382179619274780),(82,14295408668),(83,954846693886672925),(84,421986028052827891150912988506511146147890),(86,623979812925177639608408309845),(87,139104395731046),(88,132504439734374),(89,1573016),(91,1085476374666666086),(92,86871620378770),(93,117658348617879),(94,564565342529600030750462877760),(96,4612217502564025598037),(98,70729687520766035332595859),(99,40878142403238244656550305591467384981),(100,10805747849),(105,10268016668),(106,9445602263833278357600),(110,435805974744816765428115775508),(112,106113140940844),(113,596756014828403658285399122005),(114,68915855830770248959205440),(115,126037453179562944553984073),(116,626472017708697810499091087405),(117,302088503152122026567689191444),(118,1153060609002922177),(119,981886983952621597),(120,1130534362044940390),(121,9298023808194400591901),(122,11274616857),(123,11275534376),(124,1376296),(126,1603340847951945795),(127,563006585048621101),(128,42540164230276493528256497064033910829),(129,1924905698787624871766354893517496589961598047575550771204),(130,108203546837467422882455593),(132,9445818455308029517950),(133,117110606282780),(134,1182079708640664092088310837836760895400869894),(135,108203214755541699262930991),(136,623990696725987959672518049888),(137,180358438584145928801232421614224716335175367249084471),(138,9445732883617782431840),(139,7932883670949271076960),(140,237703832053155936910694285318),(142,92369177731112),(143,945892580172179116144766713887),(144,102816082649132),(145,139101174472748),(146,1573032),(147,4686036001306670866492),(149,4888625279218082562566307594371159),(150,15301640217),(152,15301795940),(153,14295728275),(158,269901457261869364899290955782),(162,1134996176539451420),(163,1052279562348547183656856559645),(165,623985859952392980230996557916),(166,1711436584052023325),(167,38387564200851425773183014),(168,106113677910044),(169,1085473624947957913),(170,88521357598816),(171,106113677910112),(172,106113677860892),(173,88520954478620),(174,106113677795356),(175,106113677393948),(177,88520954880096),(178,106113677860960),(179,106113677795424),(180,8892199941621522047072),(181,5940563244048148340765),(182,1139516821348753504),(183,16980123702),(184,4612217498714929209385),(185,130869835760325128897200163),(187,105564324659264),(189,15237474508084322050083),(193,7221379649562506696173298448048133),(197,16980599013),(198,4612217505310724022317),(200,92369177731096),(201,34714633882059073250336965025149487242120704270342),(202,59155270677218497577164840661764382738),(203,6494042136800224616597),(204,92919941062758),(206,95668787273890),(207,95668720124007),(209,77380144857933274865139808),(210,1693478812136644708),(211,8634071639125399175264),(215,1212470),(216,8892199942720295477344),(218,16980566209),(221,122609975935072),(225,1531948),(226,9224227824150619906092),(227,837765199679471661),(228,141303418437728),(229,1053944579064422445),(230,16980090908),(231,8458014896419112340029594753277958),(233,12987016787981905403921),(234,626472015937436548214215368728),(235,12953264156),(236,13134545706772251156525),(238,8321941532),(239,1572889),(240,132504104607788),(241,139102516682905),(242,12685107228),(243,1062952328209129516),(244,11585127268431583174698),(249,139102919336032),(250,801734203503042662),(251,12885876800),(252,1062952877965000748),(253,1062952877964754988),(254,11275534360),(255,285879952189643879282485629734479129802061866678222854),(256,13577312604388730732591),(258,56494725384531687110654893154246049812),(259,9445872482559229952044),(260,4353940567533485105200),(261,141304223744096),(262,122610244370528),(264,16979460192),(265,4686036001307274739757),(267,131403116462125),(272,111225787599531549472981037),(274,37782916742528134296084505),(276,1085473624746098732),(278,1085473623336812588),(279,106114751643692),(280,12953559084),(283,106114751733804),(284,132503030800428),(285,106114751537196),(286,37783101322564359634100253),(289,1376408),(291,1062954528037675052),(292,1080961228623568941),(295,94905362591999278646140963),(296,116556554731544),(300,842266049990410284),(307,95668317397088),(308,139100905013306),(309,139104395886676),(310,206716709773413),(311,128453054316014660380745773),(312,14093884498194169970750),(316,9445818464103182966881),(320,23112537186615797842005521510178337812917912838164),(321,1531277205727518788),(322,9335106465118758371392),(323,11584834534455803985946),(326,128657491853511),(328,32644797613785568709779511),(330,1067482318732836966),(331,13577312600538829135913),(333,1135012671696379949),(334,1139541012482949164),(335,837753651719577661),(344,1153027620029538348),(345,14093884494345543704638),(346,633897843854618839655090618464),(347,633901773896536735732130480152),(348,77682818922113507938271277),(350,13134617770966043172905),(351,1067471873238515917),(352,12953559068),(354,309521886228262393015429308452),(355,117108861214744),(356,139101174472732),(357,9298154428527721324573),(358,16980090924),(359,138551418151035),(360,77380476935391134193410174),(362,11275534361),(363,7969957303082254803089),(364,572024230469492830),(365,1585320401255923744),(366,128657491853384),(367,77380107892409523036618848),(369,52174774864004437486456014873999548422),(371,945881095376874730880709836847),(372,945881095376780154737839562781),(374,4686036009554082070620),(375,106115691405456),(377,106115691405438),(378,106115691307134),(379,106115691176062),(380,105015911243902),(381,105015911112830),(383,4686022496006084976695),(384,128657491853504),(385,860289795087384703),(387,15301681255),(388,77379406902623926412902496),(389,16845856894),(390,139104396091436),(391,16577650814),(399,10872832067),(400,37783285749472702767898684),(401,16846250110),(402,106113073102872),(404,13221773458),(405,16846119038),(406,16576921702),(412,633897843854618836906311549024),(414,141304224292990),(416,141304224686206),(417,141303418986622),(419,1085484072456200288),(420,131406606360702),(421,132507191197798),(422,125359158239381),(423,132507192090750),(425,179226167279687),(426,1004424227301081185),(427,633900867054719691905198702695),(428,1753287),(429,1630311),(430,132507191599230),(431,83567179153432),(432,126035128849273408454991901),(433,138003676127358),(434,135804652871806),(435,12953468972),(436,77380144776890474221011040),(437,132507057823788),(438,131403384602726),(440,122610245099646),(441,15301640233),(442,3166948114524056930935260409038867753552969734),(444,131407411134566),(445,14295441504),(446,304565894498710824090092585028),(447,13758644370),(448,33526985063645551238525936203596511567564326977542),(450,141300197212256),(451,1720444882952609847),(452,14698168466),(453,15771910290),(455,12616908828),(456,1139548707387277336),(457,1585320401457348625),(458,132504104607902),(459,38388006967746290386395181),(460,122606217838688),(461,126941195970631135958433804),(462,9445732883617581105248),(463,1153052361390276734),(465,89070643593281),(469,9445859000902036734078),(470,9445859000900962992254),(471,16979877932),(472,9445859000902036996222),(473,1783483732595408962),(474,1751925545827958790),(475,1004422578033639551),(476,1076488965479981159),(477,132503030800542),(478,77380587372632053205434412),(482,111225787599528249327460393),(484,18445188629502782599727253331441336326),(486,1157563658806485089),(488,65289890262878628365869192),(489,139103053717532),(490,1697925785505669188),(491,132505178579040),(492,1765436344710070278),(494,132505178087520),(495,114912656490593),(501,11585001168741595570202),(502,8154442781860312129565),(503,8855504637150434525229),(504,12886147096),(505,864780198896730140),(506,9445859000894519894111),(507,864759305693036608),(509,9298226494919463764013),(511,2555875795345253617333169390428166),(514,1531274456545337363),(515,12544240880419607257117),(516,508963389520060457),(519,9445602263833278357532),(522,140754468872236),(524,1841997538375368710),(527,302093036513296643282344394802),(530,8892199942721503608928),(531,1139527816666349592),(534,999917878962077846),(535,999917878962176150),(536,1540154),(537,1769972933713297474),(539,119311441764448),(541,119311441272928),(542,119311307055200),(544,9298240007368015970349),(546,139098422247448),(548,869287647956238380),(550,572024230469492798),(551,124834135071054884078067732),(555,1134996176808091772),(559,16980000812),(561,7121298999746523037740),(563,1153054008711315500),(567,9445872482560639311916),(570,1139527266910077012),(573,117108324352147),(574,139092516356120),(575,121510733455456),(579,1053963823134539830),(580,139103053717600),(582,139103053652064),(586,12953223212),(589,102764340042021911298482249),(591,1253523),(595,114857251049329201850613805),(597,12544240884268233564233),(599,7424243366329741547411545810042926),(604,122609976205408),(608,1153060608600219836),(609,302088503152122024918421790770),(612,114856365416425639494778925),(615,9445818464107209498668),(616,1153027620230996012),(617,122610379333728),(618,122610379268192),(619,122610378874976),(620,122610110439520),(621,122609573568608),(622,121510599204960),(623,141302077005920),(630,9445732885817342558304),(631,9445732885816805687392),(633,9445723876418527690848),(638,124825391170226766032961571),(645,1080994217999425581),(651,1153054008711536793),(652,4612194980717128228937),(655,10268868680),(656,12952453164),(657,12886147126),(660,135255903748198),(661,135255903486054),(663,120960574496864),(664,37783433377474536360345636),(667,13134644787066249257001),(670,137455464013971),(679,2535603288355037357259617449910313),(682,623959260669658789606316154921),(685,59488916131983744046680402108340305954),(687,309521885896220992542704246813),(710,1720444884026351671),(715,7584161846),(717,1076465325107781728),(720,139104396026049),(722,1751958535203815490),(723,12544348967910376710169),(731,8117535783464169840788),(735,13503521126143666995246),(747,554002134774620196),(748,11476983911),(752,1139514063710289944),(767,1062975420973621397),(774,15772049570),(777,9335115471768325161056),(780,12581228962302216781874),(786,125358822826132),(788,262470491963644309505084358662),(794,103908144267292),(797,14362271847),(800,16577650790),(824,1531273906789842973),(826,3501389877225516240667385718849260093448437764),(843,14462819345579271913478),(853,62870636635070971071570060),(854,106114751733918),(863,141304224292960),(864,141303418986592),(869,14499438098204019703812),(871,12987070831176628543513),(872,4103509998749566693001990584835884055947100166),(873,262473817026188621641226010630),(875,158471136067117589551607054342),(877,35667038357830347981561876),(878,138548666662967),(879,3547417),(880,1153060609606910145),(882,3252489),(888,59152755433118627688743013153593409540),(891,128452353245149422426816524),(898,3547421),(903,126035018195834416413818922),(905,3186983),(910,14020088511400132485149),(911,309521885785355860172880551948),(912,3547437),(913,262470491963644302907209203716),(915,3383607),(919,3383611),(922,111225344855152483302219793),(923,103364965900360),(925,3187015),(928,20937592543552549369948128208811835396),(933,12886147136),(934,163421989087109479419942584324),(937,3514697),(938,131403519107230),(939,277332120402588647808542720046),(946,9335106465120168443968),(947,3481969),(948,1693459020927246400),(953,3449173),(957,3383639),(969,10872832072),(974,3514721),(976,92369849565224),(979,8892402629994643529824),(980,3449189),(984,3383655),(989,125355198398564),(991,309516143387856812470385877033),(999,125908645257312),(1002,10872832054),(1003,89070643593240),(1006,138549337931900),(1008,116559105376340),(1017,990909026882715794),(1026,3383679),(1039,1876180),(1043,102265454215226),(1046,111225344823623436009480237),(1048,1585389670891225120),(1050,18611443541021799205431631442608496683),(1052,140754468700347),(1059,16912900220),(1064,1540117),(1077,12952453148),(1080,1335444),(1082,1711436585461309485),(1094,105014837387408),(1095,16107995241),(1098,1085473624411103334),(1100,1126018118638256230),(1111,116560850206804),(1112,1153060605781213344),(1117,206716105793609),(1127,116558501216340),(1140,2576128492272046993798200480104454),(1142,77380144785897670455730272),(1146,206714964729929),(1154,13134568225872584286281),(1160,2150158272886884602024854072377348),(1178,12544321954009664102473),(1179,106114550341728),(1180,881516070392483148200608563220),(1187,16980123811),(1191,9445602263833278324873),(1195,14228324436),(1196,4612217505312603078715),(1200,484580037182980158207806243416839551098886),(1203,14227767337),(1205,37783433399991434381697084),(1206,126034501659974905484714052),(1207,309521886228302930912586727472),(1213,1108016361559580774),(1214,65289927142860925175013524),(1216,1053962173263577112),(1217,14227767321),(1218,38388006990263189951062045),(1219,9445602264933595422816),(1220,106114550341785),(1221,77379222417164391754752096),(1222,2150123604822501335320604474130436),(1224,1108018015256494182),(1227,117111747002517),(1233,14295523481),(1234,1139545958205636761),(1237,8892199942721503436896),(1240,120960709206169),(1245,2023612),(1247,12987016787980898795549),(1251,105565935583377),(1252,7121204404911619604625),(1254,7221379650771432484256134839115782),(1255,589889),(1258,114910777647249),(1260,3416405),(1264,1376321),(1266,96768365895825),(1267,1026924080006373476),(1268,14295646361),(1269,3416445),(1270,3514709),(1275,125904350257224),(1276,14295728281),(1278,846769099190730792),(1283,37782916638933249178353690),(1285,9076798001594171441305),(1286,117110606282905),(1287,3449209),(1288,1728660),(1291,309519165960682791220285775897),(1293,2292152473388247490218667104641056),(1297,1540259),(1307,797230050293841964),(1309,34155881083312061513179161),(1310,12617719955),(1311,139101174382740),(1312,4612217502564025598012),(1313,12544222866020157857812),(1317,16980123826),(1318,1135009364772757533),(1319,3416421),(1324,267426484283635825972804730948),(1325,14295720089),(1329,14020097521898190503981),(1341,12544222866021097381913),(1345,2292179711696774761222180664901661),(1346,111225861386506744732852297),(1351,4259615216634763967248433248561690547450937350),(1354,1711437685778645052),(1360,945881095376874730880709836831),(1362,1153060609606779073),(1363,4612235522460697272380),(1364,1581243),(1365,9445602264932320223377),(1366,128657491853366),(1368,9445818463005819019433),(1370,12544240884268099248148),(1371,12544240881519320178708),(1372,126034354072502717410082821),(1373,102762421346442267177754644),(1376,16980598910),(1377,12987016787981905764384),(1378,486445941273698340),(1380,64987511238522682488291475),(1382,14056905430107817787460),(1383,13208332683068834390054),(1384,309519165960714326864380264496),(1388,1531291499445788692),(1392,13909417042061830922299),(1393,118761551593625),(1396,1540348728224423943),(1397,1711436584387567645),(1403,206715770150999),(1404,25233784919),(1405,14093884498194169839678),(1413,9298154428528259072029),(1414,1753207),(1417,76473450488741795449733144),(1422,25233858663),(1425,1071986469458567338),(1432,13909331477518141128740),(1435,1860088909209190467),(1442,14093884494344469569567),(1443,111225861386506195044180016),(1444,1531277205727518740),(1445,13134590746069945851940),(1446,864780199165861952),(1448,1053962173263708200),(1453,13208400238713586335751),(1454,14093884494345543311407),(1464,206716105695273),(1465,139100904849436),(1467,9445732885817342435424),(1469,139100905013276),(1471,125358822826137),(1477,108207679151342560238952546),(1483,1135035763589218428),(1484,138548666662953),(1485,1112518866104737967),(1486,9335137989766461849640),(1489,974920),(1490,186923151433795),(1491,16978985004),(1493,10201079832),(1495,106115556016156),(1500,1466426),(1501,102262970490925),(1505,13134568228071808999492),(1507,1711436583582261277),(1508,126035018231857714397929491),(1511,10200883224),(1514,38388006990259342935556143),(1519,124826276785104381853261853),(1525,14295646355),(1530,8412706208291128754380),(1533,1135024216703516796),(1534,138550948356150),(1536,1153060607526346940),(1540,1026939476592181396),(1541,16980123796),(1543,959368986084155450),(1548,9445602263832808652945),(1549,4612235522460093218876),(1558,12987016787982039982112),(1561,563009334029344860),(1565,2576145827663652890332513010057222),(1567,990909030103941189),(1573,1531327233573691474),(1575,11745296521),(1583,132504104542374),(1585,12987079838376621899805),(1588,881516070650823149021578166292),(1592,14020097521897922068509),(1593,13134545706773861965860),(1595,11437553315291882373142),(1596,12886442048),(1600,1466422),(1601,14295728182),(1603,16978984988),(1609,105565129949248),(1610,1607853793696514108),(1611,35893476559417857741561012497716887612),(1612,83566776385560),(1614,2535603289261842402441629530554413),(1620,11342758040),(1622,1531327233573691460),(1625,102263104741439),(1629,102762421346442267177754649),(1633,12544240880419607224340),(1637,16175161573),(1643,28253798504),(1647,107606942218116409842016276),(1649,37783433399995283477897301),(1651,1153054011731583152),(1654,1711436585864364092),(1655,1153060609606656188),(1656,139100771524662),(1662,2072763),(1663,1572905),(1664,23958831208),(1667,1878051627853185085),(1671,864796144299262113),(1674,37783433399998032055640149),(1675,15302287460),(1678,954866485968445524),(1679,206716105695305),(1680,105565733986368),(1681,116560850264148),(1683,12617719836),(1684,14228652116),(1685,138551082819708),(1686,103364965900342),(1689,16912449601),(1692,37783433399993083984576541),(1701,14020088508101261893661),(1705,9445602263833278357649),(1708,14020088508101597437981),(1709,107599010118166365076160548),(1711,12101681162682389569604),(1712,14228119617),(1713,940942028866989159238418833453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc1838b7f0295 0xc00281c909be 0x163c03e856f08b6 0xb045bf8b0a800b) (w 0x5a430184dd0107 0xc00286c10482 0x14c2c7838d074a 0xbdc17a8050800b)) (q (w 0x20c21e8b0a81a3 0x20e00181690582 0x290409ccd33125d 0x90436081a28337) (w 0x14c00281a98166 0x57c160831c800b 0x121c13b89808383 0x6a4029423388fe))) (q (q (w 0x6a404c80528353 0x23cc06e88f68133 0x52c05e8273139e 0x18ec694881f060e) (w 0x33c216847f010e 0x1440cf81370012 0x13541ee84dd0432 0x15bc22d8603035a)) (q (w 0xe94002835b0132 0x1f40d480530006 0x4ec3e781148013 0x8e41dd85f907f6) (w 0x14c00281a90012 0x2604c8003074a 0xa448e853f0159 0x116c31981a71a52)))) (q (q (q (w 0xc02014c3a50ade 0x24014839f08a2 0xc1d2800500fa 0x2661bd881e8013) (w 0x6a4004822d07f6 0x2600183a5000a 0x2436080290391 0x16002807d0006)) (q (w 0x2604c8233103d 0x4441a583071481 0x2c345858451022a 0x99408b8299004e) (w 0x69c09c856f08b6 0xfec11480b304ce 0x86c2f885f30012 0xc1d28565035a))) (q (q (w 0xa600285f500a6 0x27c06583091615 0x2cc0d382670052 0x86c00483fb0452) (w 0x17d42f981ad0366 0x14c00285f10aca 0x23f2002c3a50006 0x9d445f400984ea)) (q (w 0x135c08489368053 0x116c52040538d82 0x6ec18783b080fb 0x12c19b8a588133) (w 0x2e2056c6090c16 0x10d421d839f026e 0xa340dd830f0856 0xbd40294007800e))))) (q (q (q (q (w 0xc8c0034053926e 0x2eaa003c6210656 0x2445f40b984f6 0x2672065c003017b) (w 0x2654217889501d6 0x2b8c04b84530712 0x194c043834d0106 0x245406783d7049a)) (q (w 0xbdc1788137022a 0x23f44b485010276 0x32c120831b0006 0x17f2041c1650d82) (w 0x32e1ee8051043a 0x1436081650636 0xedc1a440dd872a 0x1408a860108a2))) (q (q (w 0xe5418d80dd01d7 0x181206ec1650d82 0x4261ca86c1000a 0x90418d80050196) (w 0x26a404181650d82 0x20c06e40cb8006 0x2654255899c81bb 0x2764065843d0876)) (q (w 0xc4d4896908b6 0x1b0426e8ab08197 0x26a406e8111800a 0x357c05440dd8006) (w 0x93419b83bf0153 0x20c48a89950212 0xc6c0b4851700be 0x18c40b286c10482)))) (q (q (q (w 0x1ca44b4854b11fa 0xc4d481110e9e 0x144a041c0cb01ba 0x4dc06785ff068e) (w 0x344177821d0606 0x2ac41ee84dd0f4e 0x14120831b0106 0x98a041c1650d82)) (q (w 0x82065c25303ca 0x42a010ca230266 0x10e460440cf84a6 0x23dc57088f481bb) (w 0x9cc4e788e311e6 0x28444d88417087a 0xc1413d83f10146 0x3a447d41099ac2))) (q (q (w 0x32cc47b8a1b0002 0x27a430f8255139e 0x12442418149008e 0x9cc084845b0912) (w 0xa64182827b07e2 0x840e682cd0576 0x2fea010cd331ac2 0x48414940479446)) (q (w 0xd2c1a183aa81d3 0x14a404c83588213 0x144422083790646 0xd2c1d5410b865a) (w 0x188c166867e8223 0x48613988f6822f 0x71c10b82150755 0x95412986230c3e)))))) (q (q (q (q (q (w 0x69e1a7856c8297 0x2fc12b82550745 0x51e1e081468353 0x71e47e82a311c5) (w 0x4220f2c63111f9 0xcb41a580d101e2 0x594360811481e3 0xc2c17c80e88213)) (q (w 0x1b61a7806c81d3 0xfb210bc3411071 0x8fc06842298a16 0x8d605282648467) (w 0x3c211cc1671831 0xd2c3018ce707ba 0x33e15680ce8497 0x6c2074c25301d1))) (q (q (w 0xa361a1839f0732 0x1804149c34909dd 0x1aac02083a9074e 0x9141ee82751172) (w 0x8b41a180d111ee 0xbc6090892902ca 0x904180c3731171 0x48449489ab0613)) (q (w 0xbc412281c08627 0x24a41a1831301a2 0xbdc1ca42f18242 0xb040ac8319063a) (w 0x279445c43138686 0x34447b824504ea 0x4b443981211252 0xd74418839e848b)))) (q (q (q (w 0x11cc18d813f1312 0xc4c57588010f3a 0x24a41a18517121e 0x4b443982f10242) (w 0x4844948309048a 0x4841848928827f 0xc1c44a89e6848b 0xab413a8c1b1172)) (q (w 0x24a409688730262 0x4fc23986470242 0x12540cb87ba85e3 0x484494898901c2) (w 0x65c13a88b8832f 0x26ac18a815905e2 0x21cc0908929048a 0x258a0cbc8f7025a))) (q (q (w 0x243c23988f700f6 0x65c11882af0582 0x251442282451356 0x4b443981211252) (w 0x2d44e44197827e 0xbbc44a87bb012e 0x1ec69c890f060e 0x251442282ad12c6)) (q (w 0x26640cb86470262 0x4b443988f70056 0x11cc09f81211252 0x15bc0f3890e80f7) (w 0xc1c69c82ed054a 0x1ec07087bb112a 0x4b4439813108e6 0x24a4120813f0c8e))))) (q (q (q (q (w 0x4b443981d70242 0x21ca03dc1211252 0x484494812d03ae 0x1ee03d8300816b) (w 0x16fa075c0eb09e5 0x9c455081bf0702 0x7a412782e70d22 0xc1c39788050ee6)) (q (w 0x1fdc3fe83e707d2 0x38c5e381131836 0x21144b1805f131e 0x191c2ed8131128a) (w 0xa8c0cb82d3027e 0x90436080d5045a 0xdcc45c88f7049a 0x21cc03d8075121e))) (q (q (w 0x17e0908929025a 0x356051843d0c49 0x22e402f89990256 0x1ec0cb813f06e6) (w 0x21cc0eb812d10e6 0x17e0908929025a 0x283c098888f0c85 0xabc48788750ffa)) (q (w 0x994118805f134e 0x288a03dc1211252 0x24a44f58d4b0462 0x1eec02f89a70242) (w 0x28c4c78479012e 0x2d4096887300f6 0x1ec3f381a480f7 0x17e02f89a70262)))) (q (q (q (w 0x26a40908a4b1251 0x354a02fcd1700be 0x1ee17b80d1072a 0xeaa05ac6bd0829) (w 0x63c27e40e385e6 0xc6417b822e8227 0xe141254121863a 0xb42096c2410257)) (q (w 0x142098c30b05f2 0x247209fc21d05f6 0x696694819781ca 0x13e42d28711030d) (w 0x14342838bc3001e 0x3e19b854b19be 0x1f9c52789eb1ac5 0x2940138262830f))) (q (q (w 0x111443c41a98352 0x13b42cd83ac848b 0x82c56081bb0132 0xa8e16683bc8497) (w 0x18bc168c57d0181 0xcdc1be8c9c85df 0x11e417742f18b0e 0xbe600889f885df)) (q (w 0x2ca17dc34b099d 0x2a180c0271a4e 0x1f9a183c1c9032e 0x152c32183211a0e) (w 0x24740fb8309866e 0x17c694830108f2 0xc0406a80b28603 0x24bc10582a28603))))))) (q (q (q (q (q (q (w 0x293c4e642a38602 0x66a180c7e713b2 0x13b4098845b0536 0xc3c0dd843b12fa) (w 0x161c332812503ee 0x24b402f854b0546 0x56c694891d01ca 0xa440584131813e)) (q (w 0x161c098892506b2 0x24b4472805f0546 0x4c6694891d01ca 0xab42af861105e1) (w 0x152c098815b88f2 0x34a4151805f123a 0x26409f83ac8263 0x4fe0dd830f0616))) (q (q (w 0x4c669483070261 0x87468789c70671 0x92c04c83ad091a 0x2b0418781bb0876) (w 0xbf20cdc0030416 0xcb41d5852b0432 0x2d3412d81f48497 0x1440e58031019a)) (q (w 0x92c1b6837904ce 0xc61968d210102 0xde414281010cf5 0xc40aa83990762) (w 0x66c4928291065a 0x34a44728d210576 0xa8c2c0820b1582 0x4c449780030016)))) (q (q (q (w 0xc648e805f024a 0xc2040c54507fd 0x2902018c74b01aa 0xab411284790c16) (w 0x11e419089ce819b 0x4e458680d30556 0x15142be8a408203 0x2e40808d288263)) (q (w 0x11e405683208203 0x15f44e780d30556 0x23b20aacd290a8a 0x15bc17d416382c6) (w 0x152c190862d015a 0xa7c0698479139e 0x5540058163027e 0x2b621d81bb1a52))) (q (q (w 0x9cc41089cd11d5 0x1ff43b987a901fa 0x34c15584790cde 0x72400585450afa) (w 0x4e40808d29015a 0x2e402f81250062 0xd2c30140ad8062 0xcdc0c386428173)) (q (w 0x2b3467641018a96 0x152c19b81010c12 0x4064e782a90b0e 0x34a409c805f0062) (w 0x9cc01840ad815a 0x5560568ba7027f 0x25820c3ccf10335 0x293c55b8671080e))))) (q (q (q (q (w 0x66e19b83e513b2 0x1dec57481dd11d6 0x18bc57b87e50fce 0x34a4332827311e6) (w 0x15140aa80310b02 0x2b4001800b00be 0x554139818682ab 0xc413d80ad088a)) (q (w 0x4fc42e40ad81aa 0xc6018827b015a 0xf42056c4890a5d 0xbcc022406580ca) (w 0x58c0dd80ea808b 0xe1417b80d107ba 0x594090413f82ca 0x644090c231070a))) (q (q (w 0xde41d541558062 0xc20b1c32d0646 0xe5409f418783ae 0x2a9c005413f85ee) (w 0xc7432682f7072a 0x4415688a50632 0x21640b281d7008a 0xc41c2805f04ea)) (q (w 0xa601481550c62 0xa442e81210061 0x12c0ad88ea8243 0x26345034155887a) (w 0x13dc27c80370072 0x88c162871f0c2e 0x75c0aa813f11f6 0x238c5fe882111ce)))) (q (q (q (w 0xe1416982f3038e 0x15342c380290062 0x4fe02f81210302 0x58a0e3c2c10631) (w 0x2ff402584870a62 0x55402282ef09e6 0xab40b2838511e6 0xefc2d7839f0376)) (q (w 0xd843e883c50bd2 0x15342c383850446 0x17dc08441638302 0x26ac0d8828d0732) (w 0x58c1c288fb02aa 0x17c2a6813f030e 0x228c01881210052 0x23f4014885d0052))) (q (q (w 0x42613e80298052 0x3d2090c5330255 0x8e2014c0290212 0x34401483850462) (w 0x103431341098062 0x4fe1c284d08257 0x55617b86ad0381 0x2aac21d82b51315)) (q (w 0x58e0b2831b0482 0x61e1c2815f038d 0xc6418b81570ea9 0xe140aa802882af) (w 0x10f416b41558062 0x2c3423c80c08363 0x59c0d841c78a8a 0x217c0c688668363)))))) (q (q (q (q (q (w 0x2c340e3804b0362 0x9dc5fe41b18b0e 0xa6458681b1154e 0xea402041b18472) (w 0x252020c6ad0d56 0x9341a8841f07c6 0x217c43788670c9a 0x98204ac4f510ba)) (q (w 0x25413b8c810256 0x10405d843f08f6 0x4b41ee860101d6 0x3bc08481b10016) (w 0xd241b18b0d02aa 0x12740dd820d06ca 0x1ab4179805f070a 0x3440b3802905ee))) (q (q (w 0x1c1d840418062 0x1ffc3b385e70b5e 0x45422d83bf0cde 0x1e1878b77073a) (w 0x219a04ac1b100bd 0x10dc02580cd02b6 0x151404a80070876 0x59c1798029070a)) (q (w 0x161c020803101a2 0x55408482ad00be 0x18b403e84ee800f 0x2c096812107ba) (w 0x4242c382ad000e 0x1ab40b3804102aa 0xc41c282f701a2 0x335a003c05f0052)))) (q (q (q (w 0x8844b787d30c0e 0x1ab41cc839f0b5e 0xc41c2831b043e 0x15f42a280070052) (w 0x217a020c2ad00be 0x2565fe807d84ee 0x6ec5868aa70c9a 0x25205dc165055a)) (q (w 0x18b41568aa701fe 0x24dc05d839f06da 0x2aa4268804102ca 0xc41c2805f030e) (w 0xeaa020c0070052 0xafc5fa40958c42 0x130c02583e30177 0x219c126864d02b6))) (q (q (w 0x17c437885d10be 0x2ec30e8094819b 0x9dc475815b0096 0x136c300813f019a) (w 0x14c1cf81bb09b2 0x26ac18d835d02be 0x4b40908aa9084a 0x17c020800b0482)) (q (w 0x1c0148031070a 0x9dc4f28244800f 0x34417b86ad11fa 0x1060188029000e) (w 0x104018813f0051 0xb8408c837480a7 0x13e4397870500fe 0x29643b7877909ee))))) (q (q (q (q (w 0x1914277845b0806 0xefc1e783c30c46 0x1f4419685eb075a 0xf940cd83370102) (w 0x25a416f843d132a 0x2fc3188951109e 0xe7c2d785810a8a 0x26740228915049a)) (q (w 0x2c08d839902c6 0xc6c10f82410d5a 0xe1418281651556 0x14c36e818711fa) (w 0xa400388fd0082 0xfba003c05f0062 0xa633e8cef0aca 0x55c1cf84d70cfd))) (q (q (w 0x10656083850632 0x19426989bb0761 0xb5422240458132 0xc7411d8029008a) (w 0x1040688167154a 0xc5608031070a 0x1c01882c3000e 0x8e40688040808b)) (q (w 0x1c02282c3070a 0xbe442c40078062 0x10619681108063 0x33bc33e82290cfd) (w 0x19f46008024808b 0x196184891c80a7 0x1fe0fb892f08d6 0x28c130849f1925)))) (q (q (q (w 0x1fe430807f1a52 0x1ae052802700d5 0x17c00381df00fd 0x20623580c080ff) (w 0x21743fe871d01a5 0x11ac18489350ee6 0x25669489cf04e6 0x9cc05980a3035d)) (q (w 0x1fc003805f012a 0x254699807e812b 0x26624f87dc812b 0xf2c61683f50bcd) (w 0x1fc13d80948177 0x25619d896c80ff 0x2184060c2cd1a41 0x2ac1a940cd80fe))) (q (q (w 0x77c06640ab8ab6 0x25b4234800e819b 0x276419b8283149e 0x2e9c13980cc801f) (w 0x27c06e407f80fe 0xa644ac8634819b 0x17c49781f71a42 0x4260808d2881d7)) (q (w 0x1fb43b3882d12d1 0x151408481e50c86 0x18c410489ce8213 0x18bc10488ea8223) (w 0x27c50880cd11e6 0x3ac11381090222 0x1c03f805f0b02 0x24bc02181a481d7)))))))) (q (q (q (q (q (q (q (w 0x148a021c05f0a8a 0x10e075804304e6 0x129c3fe8a0f0ed1 0x1fc0fb809f0196) (w 0x2c2065c74b00be 0x273c066800106b2 0x27c0808d291422 0x1fc021800b0196)) (q (w 0x32a021c05f000e 0x10e05980431a66 0x10c058c1cd1a4d 0x296c07940438166) (w 0x14cc56240cb93f2 0x600089ce819b 0x2e467389c707bd 0xec44d2813b0776))) (q (q (w 0xcb41a5804112f6 0x656083410002 0x273c09c854b02b5 0x49403f80430002) (w 0x2c32075c05f000e 0x30cc5208c970872 0x273c09c854b08e6 0x3ac69480a31422)) (q (w 0x1fc02182a70002 0x3ae02f8007024a 0x407585870271 0x1c02f807f024a) (w 0x16da000c00b0166 0x2b0c5088b0d08b6 0x283c3ce80a31176 0x2a0c3e987d91a52)))) (q (q (q (w 0x52413988eb105a 0x2cc11385450b02 0x1fc003805f0002 0x11cc52040018086) (w 0x29ea075c587055a 0x9dc055408f811e 0x1cf4061873b0e26 0x1dc017800d0112)) (q (w 0x141c4df8735011e 0x2764527879d0ece 0x5fc0c287b10dbe 0x1fc43f387ef0fda) (w 0x50c58e80cd0fca 0x18b427a85450b02 0x7bc07d828e801b 0xe41e0839a805f))) (q (q (w 0x7b402b81028073 0x3ec06c810f02fe 0x1641478289005e 0x27b455d80930072) (w 0xf9c1f4872f0e42 0x1ebc3d687a90c22 0x13d44828a590f4a 0x1862017c33708da)) (q (w 0xe61f386710caa 0x65439181130f49 0x24c0468039027a 0xbc2c485790502) (w 0xcdc27a854b049a 0x11b40e7874f0f66 0xa6448c805f1052 0x1c69088e504d2))))) (q (q (q (q (w 0x7dc48e804300fe 0x19e40d340578002 0x98420d814b0eca 0x2b0427a8507065e) (w 0x7dc2a58d010682 0x1d9203bc0a31422 0x15bc33d849100da 0x15c694805300ee)) (q (w 0x17c03f8ac10682 0x2c0038001123a 0x114410b89c680a7 0x17f467383df004a) (w 0xec409d83bb0172 0x14c020832d0696 0x3ac4978ac10682 0x152c021807f03ee))) (q (q (w 0x1c000891d00be 0x9605981250016 0x10605181770359 0x18a404480d7020d) (w 0x21840a182db0da6 0x87c0ec81db0082 0x17bc1008d290b62 0x141c48287350bce)) (q (w 0x293c3ce8767028e 0x1fbc3f6817f0e0a 0x2c7406687f10fce 0x152c48c882909ea) (w 0x24741e5805f0b02 0x116c61f84ae8083 0x127420c84cb0f9a 0xae405d83b10282)))) (q (q (q (w 0x16bc0518d211422 0x1cd42f382011a52 0x1e743b38ac1139a 0x1fb449789d9149e) (w 0x22ec07587e70fde 0x152c48c882903ee 0x2cc19683cb0b02 0x448e80250082)) (q (w 0x17c092807f0086 0x8cc2074001800e 0x56419e82c90632 0x4cc1c583ee804b) (w 0xb0c4a383a5008a 0xcf456086e1154a 0x19fa020c001000e 0xb2418c404387a6))) (q (q (w 0x11cc3df4053867a 0x15e47e88e30542 0xab42398c950a6d 0x44693406d8b0e) (w 0x63c0b987ae80ef 0x4f4391805918e6 0x15e4086808d0126 0x1ecc3a7802f0b12)) (q (w 0x11b419b81cf0072 0xa84316853309ea 0x161c066402f849a 0xc5c0a983188073) (w 0x104012407b80f6 0x4161833d00f6 0x1dc0f18044804b 0xcf403d8ac1000e)))))) (q (q (q (q (q (w 0x9601280010586 0x21aa020c1e30001 0x104022807784ea 0x2b04161807b004a) (w 0x960008007067a 0xb2a020c0eb12d1 0x282c1b88ae30742 0x1c18784391362)) (q (w 0x14cc075809880ff 0x28c438805f0c5a 0x23f448a802f0096 0x104075884f12a2) (w 0x1c1a183130a2e 0x18b402f8533004a 0x75c00040418002 0x944b480eb0113))) (q (q (w 0x1c02f862d0a66 0x265403f899c811b 0x62456781d701d6 0x24142f7821f035a) (w 0x1fb43d88a4f0ece 0x22ec1e587e50fce 0x1040058581011a 0x94000835b000e)) (q (w 0x106316805f0a66 0x22fc00880eb1a4d 0x17c299862d0082 0x15a020c025000e) (w 0xd0c189851704ea 0x60420480391366 0x400380250082 0x26c1c5402580be)))) (q (q (q (w 0xe43068a3e8073 0x5740684039928e 0xb0c4dd80548083 0x18c0cf81aa80af) (w 0x22c418b80d105ea 0xcf416189470482 0x2f3a03fc05701ea 0x1fe03f808d84fa)) (q (w 0x2d6c07e8ac30019 0x1fbc3d88a4f0f3a 0x50c32187e50fce 0x2c01c8045084e) (w 0x2a9422d856f09ea 0x1fc1f7862d0a66 0x1b8402f8007004a 0x4161833d19de))) (q (q (w 0x1fe012808d1582 0x10618b80410639 0x54418c408f8582 0x23c11f86ad01a2) (w 0x26607b808f8582 0x18b429980eb10f1 0x9e2055c3430132 0x2e61208c5f1716)) (q (w 0x3ac47e82770155 0x18b429983430132 0x265407389688133 0x2c743f38265014a) (w 0x21b2055c2c10b02 0x9dc1608081046a 0x1c000862d0177 0x2ac435805f0a66))))) (q (q (q (q (w 0x1fc04c800b0b02 0x1c02f8001004a 0x18a409482868157 0x24542d881d1131a) (w 0x179c2f78201149a 0x2aa461682db0e6a 0x1cbc3ce8767028e 0x1f943f787ed02fe)) (q (w 0x2c7406683cb0026 0x21e44a88143001a 0x160429984f5109e 0x26400580ab01d6) (w 0x1fc0128001000e 0x36316805f0a66 0x3403b806d1731 0x1c02f802500fe))) (q (q (w 0x544029400d8002 0xc2c071401381a2 0x226412a838a804b 0xd5429e8039008a) (w 0xfbc1d583b105ee 0xb0c05783a50052 0xcf456086e1154a 0x341968001000e)) (q (w 0x180c4ea80f08073 0xd0c1a5824119ce 0x2ec36e4053801a 0x1604044886b0c62) (w 0x23c1a1800b111e 0x402f8039000e 0x14e029800080db 0x190c3f381cf12d1)))) (q (q (q (w 0x7944a8884f08da 0x28c423826080ef 0x20203bc077119e 0x190a03fc5191746) (w 0x257a044c8f10c62 0x284406e8b0d1176 0x2be403f80890146 0x1dc6ac87fd141e)) (q (w 0x14c005888f0b02 0x1b402f8039000e 0x22613b88fc80ef 0x22ec433409990f2) (w 0x23aa055c63104ee 0x283c055885d142e 0x2641568d590ffa 0x1604036800700ee))) (q (q (w 0x17c01c80530016 0x1b603d885880a7 0x441a188a304ee 0x27f4024808080ef) (w 0x161c03b888f0022 0x17c0298039117e 0x14c07b80070002 0x405780090023)) (q (w 0x356a01cc00b001a 0x11cc26487fd0f52 0x9413a886b055a 0xcb400083430696) (w 0x442a68181001a 0x1c01c805f0b0e 0x11cc619854e804b 0x161c0c085d7055a))))))) (q (q (q (q (q (q (w 0x9400540398a9a 0x10e5608042804b 0x1c56082c30089 0x11601285db0002) (w 0x226412a819d0529 0xec417b82f506aa 0xa455283ef0756 0x2b0437082c319de)) (q (w 0x341968001000e 0x942ed80110342 0x413e80548053 0x126008800d065a) (w 0x75c02485551329 0x1c012801100be 0xcf402140498002 0xb04024827511fa))) (q (q (w 0x112021c0110002 0x440048001067a 0xcf401440438086 0x10c13a88fd0002) (w 0x2043a040298022 0x2d2c2868203006e 0x1ea40f581f1057a 0x200c3fe83c70e42)) (q (w 0x356401c8ad1047a 0x16040c082ad08e6 0x9d443582230a92 0x3400880250052) (w 0x36000800700be 0x10411d8013045d 0x342008c33d175e 0xcf4103846f02c2)))) (q (q (q (w 0x9622883568027 0x4c014ca3d0f41 0x187c22f40138462 0xebc009803780aa) (w 0x4c13b8ba68027 0xada009c00d0002 0x419e800d03c6 0x28f41c440399582)) (q (w 0xfb413a83af10ba 0x2a9400380110072 0x419e823119de 0x9f400680131582) (w 0x1b6c4b440118026 0x21c02f80d303ca 0x8c424a8047132a 0x1c00680110002))) (q (q (w 0x8c451181448027 0x440068001092a 0x1c42b480688073 0x344123806100c6) (w 0x8c4268831d05e6 0x28ec4b44043846e 0xe402183431366 0x11c4ca801310f2)) (q (w 0x8c4003805f117e 0x4e00680110002 0x21e401cc2311a55 0x340088001008b) (w 0x118a008c01304fa 0x4e459890d05e6 0x126239854d0325 0x2ebc1a181e10081))))) (q (q (q (q (w 0x14e05284948083 0x21aa030c1d710da 0x15f403080810c62 0x17c020888f0016) (w 0x1c008800d0002 0x18e03788768083 0x8c41a1804300d9 0x23c46408a0c80db)) (q (w 0x2434074898880df 0x8c45dc8a0d0026 0x1c62be807e8027 0x1bc15286310261) (w 0x11cc11880710026 0x1c6318885c8027 0x1c409882a506bd 0x1b4447800b0026))) (q (q (w 0x3402f8001060a 0x44003804108e6 0x1b61a1807a8027 0x199c3fe87731895) (w 0x1de04086070c16 0x15f403b827500dd 0x11cc118806d00c6 0x78418b40638a9a)) (q (w 0x1b617982310686 0x12443682c704c5 0x94c0e2806d10ee 0x53442f830b05e6) (w 0x1f9c4ec8a4f13d6 0x218c408807116e2 0x104239801300c6 0x8c402f8011000e)))) (q (q (q (w 0x22ba003c001001a 0x9dc64040118136 0x34118825d0027 0xe3a000c0070002) (w 0x252003c8fd0592 0x19d2006c4690b12 0x1340b540418ac2 0xc5c67e812f0606)) (q (w 0x2c41f840499162 0x1360008021125e 0x1e4589406383ae 0xe445528cef0dc2) (w 0xb0403188790d7a 0x288c1f9404d809a 0x1b613b838e80c7 0x8449781cd009a))) (q (q (w 0x9dc003406f8002 0x2472003c04d00de 0x41fe804d9ac2 0x216444a87d680df) (w 0xb0404f809b00da 0x152c03782c104ca 0x11ac67181710a66 0x191c02f85870c56)) (q (w 0x2472036c001000e 0x283c68f806f939e 0x17c14c8a630ffa 0x8d4038c0010c56) (w 0x1e03680071a52 0xb0403680a50021 0x1c1608265000e 0x347c0e787e6800f)))))) (q (q (q (q (q (w 0x20a448e801188da 0x1c315805f1232 0x1b600083fd1ac2 0x213c4a8801112d1) (w 0x18ac02f82c30023 0xbc16e40778002 0xe2c1c4837f0faa 0x28f44138015063e)) (q (w 0x1af4057801f128e 0x18ac02f80770022 0x1640f440158002 0x9d4452401f8542) (w 0x2d6c006872f003e 0x101427a87e50f62 0x14cc32187e713b2 0x17c23680010c56))) (q (q (w 0x238c0bd8072803f 0x2d2419f801f1146 0x293c59b80871486 0x1f943d88b5b001a) (w 0x1f9c4ec840509ea 0x431585330c86 0x145c605805f08da 0x5400886bd015e)) (q (w 0x1c000862b00be 0x15c43c401180da 0x1bda008c06d0022 0x20cc17183c90676) (w 0x16340db85610eae 0x241c5ef82e503d2 0x47c39787ff0b0e 0x20043ce87f7100a)))) (q (q (q (w 0x31c43fe8773174a 0x25ac109806d055e 0x18ac156805f0c8e 0x23ac003846d0002) (w 0x11b4315864712d6 0x402f8007055a 0x7e44a8736802b 0x5c40368015115a)) (q (w 0x84c236864712d6 0x4415680010c56 0x25ac433805f000e 0x17c0088647055a) (w 0x1c23680010c56 0x18ac36d88ea8023 0x17c00382770122 0x1632008c0110002))) (q (q (w 0x93417281e90082 0x246427a803511ca 0x1f94402872f1052 0x1fb40a387e7149e) (w 0x17c000862b1a3e 0x12841738834802b 0xe1c12681e90b1a 0x20140a3801511ca)) (q (w 0x347c3f287ed0e5e 0x348414c8269123a 0x17c48c892f07e2 0x401080070c56) (w 0x251c1638264802b 0x3744ce402f8586 0x28c47e8a110056 0x540178879006b))))) (q (q (q (q (w 0x56008800104a2 0x52018c0311165 0x401088e504ee 0xb0c35e80488083) (w 0x23f400080bf0482 0x54003804104ee 0x12c35e89948093 0x16635e80ec80af)) (q (w 0x1645ce849116a1 0x9f445f8b9d0906 0x54024804100ae 0x199406540158022) (w 0x25ac13d891c8083 0x4239862b0c8e 0xc2024c05f055a 0x1041f8403180ba))) (q (q (w 0x2020cd290092 0x12602f82ad0426 0x284443380dd12bd 0x47c1da872a80b3) (w 0x208413f8bd50726 0xb1c02c802b094a 0x25ac4ae8049112a 0x2014239862b0c8e)) (q (w 0x31c4400879d0fee 0xc1402f82ad0002 0x25ac02781a10082 0x4239862b0c8e) (w 0xc2020c05f055a 0x17c15680010c56 0x9f445640318082 0x11cc4b580410062)))) (q (q (q (w 0x4400a8647055a 0x4315805f000e 0x31c13040078016 0x24142b78b9b1646) (w 0x4610c8215043a 0x1eb439387530151 0x211c02880110f4a 0xefc1ee8b970972)) (q (w 0xf4279836909da 0x26ac0b481650876 0x245447e824d0482 0xcdc2a586c10a2e) (w 0x20c1ad800312d2 0x26741f284c28023 0x245447e824d0022 0xc4b486c10a2e))) (q (q (w 0x25c1fc8ac88023 0x12e442387dd01de 0x5621d803d09da 0x314042861d1321) (w 0xf5c22b88470fba 0x4ec09b813509de 0x541ac80b70606 0xb044d58011112a)) (q (w 0x17c0b480830482 0x245432981650c56 0x400186c10a2e 0x841fb8245017a) (w 0x4600080070006 0x91400880d500ad 0x1c000802107ee 0x4400180888023))))))))) (q (q (q (q (q (q (q (w 0x349a001c00b000e 0x1f9c4f58a950532 0x24742a5855f0c86 0x17c2c383fd1ac2) (w 0xc000862b0c8e 0x94c07980a08023 0x28c4f48a1104ca 0x199400380111a52)) (q (w 0x2cc432140118006 0x441f84015866e 0xe0407f85be8023 0xb9c0df80db01be) (w 0x9340f4828b1542 0x20cc48388eb049e 0x191c00384790642 0x2cdc3fe87730e5e))) (q (q (w 0x1fdc4028afb04e2 0x17c00182ad14c6 0x12a018c0010c56 0xb4c018803d81aa) (w 0x9040e080751356 0xc600880070d82 0x18ac02f89850005 0x70401888670002)) (q (w 0x1c00886c10482 0xc845b888ac8063 0x1ff4507862b08f2 0xc00082ad14c6) (w 0x1b040eb803d00be 0x7f401880070022 0xc60ef80118062 0xf636082410381)))) (q (q (q (w 0x1c01880bf05aa 0x152c47540078022 0x1ff4507864304ee 0x18ac00382ad152a) (w 0xc2c380010022 0xc0a001c00b00be 0x5b418e8249041e 0x33f435f82c302ca)) (q (w 0x6e40de874c800f 0x17c27b826e8023 0xb2018c0030002 0x1c8c1b786e50116) (w 0x337c0bf81850766 0x54011800d066e 0x1d4c3f38a4f13b2 0x16cc14b87350fde))) (q (q (w 0x347c3f687670bce 0xf2c02f85810c56 0xc00085db111e 0x4010891c802b) (w 0x28f44a38792805b 0x12601680418586 0x97430f827700a9 0x12401680518586)) (q (w 0x44387404992d2 0xcfc61d817f0e46 0xfa4634811f0a12 0x24423686110c2a) (w 0x27643f2880514f6 0x1cd43f7879d001a 0x3f401187ed0ece 0x18ac32187e7149e))))) (q (q (q (q (w 0x223c02f85810002 0x217443580030bb6 0x20cc16189471a5a 0x23c409987d4801b) (w 0x34008c9470586 0x364b48049005a 0x263439183eb1791 0x113c634833f0676)) (q (w 0x27645278031049e 0x1fb432982a10e5e 0x24447187e50fce 0x441698cfd04da) (w 0x91441088e7190e 0xb0c35f8041130e 0x4315805f0b02 0x3400185db111e))) (q (q (w 0x22b44b4802d0092 0x176c00380008063 0x68400689690006 0x912003c02d0062) (w 0x34018800704fa 0xba447481fe800f 0x2dec134814718c6 0x844148919125e)) (q (w 0x1e743f288050e5e 0x16cc10087350fde 0x347c3f687670bce 0xf2c02f85810c56) (w 0x42ed888f000e 0x40108c790006 0xb61808642801b 0x2dec01680ad1a51)))) (q (q (q (w 0x2cc41489191a42 0x840068581125e 0xc2ed888f000e 0x36000862b00be) (w 0xb0c05f802f1a45 0x1f9c00682c301ce 0x431580071a3e 0xc602f80030b02)) (q (w 0x213c00a8035119d 0x1f9c52780fd0062 0x18ac02f85811a3e 0xc00085db111e) (w 0xb40eb4015800e 0xd406a8994806b 0x54018884f12a2 0x223c315805f0b02))) (q (q (w 0x1c00180010bb6 0x9dc0084015801a 0xb0c07382510023 0x43158d1f0fce) (w 0x17c0018581000e 0xc4008802e8063 0x347c3f382c301ce 0x160400380010c56)) (q (w 0x264006805f0006 0x9940388007802a 0x134000400d8146 0x34a46b080e48023) (w 0x5600380030002 0xa64067400d801a 0x9ec0c68aa71202 0x1bc00a800d07e2)))))) (q (q (q (q (q (w 0x191c001862b00be 0x17a006c001000e 0x191c3158003154e 0x349a00ac001000e) (w 0x1c00a8299055a 0xbe0278866802b 0x2aa44864015802a 0x2a9c3f3829901ce)) (q (w 0x17c2c0818d0c86 0xc2ed888f0c56 0x5400080070c8e 0x2943f9400d801a) (w 0xa6415681331446 0x341768aa708b6 0x223c315805f0b02 0x1c32380030bb6))) (q (q (w 0x22340fc40038002 0x1af4237820702c2 0xc07e800e800f 0x3602f854b149e) (w 0x1a007c0c1125d 0x3c4b48123061a 0x5600180b4800f 0x2c00380b312d2)) (q (w 0x1252003c003146e 0xc02f800f0936 0xec01984488063 0x5140fd81f902ea) (w 0x32ec11884950ade 0x2cc00a8879001a 0x347c3f389d90062 0xc02f8a37000e)))) (q (q (q (w 0x1e00580010c56 0x1c45f80b5114d 0x2c0008d610006 0x1c1358994800f) (w 0xc2400840078016 0x11ac000862b00be 0x79c483400d800e 0x338c60d856f054a)) (q (w 0x75c00f87930a66 0x18ac02f823101c2 0x78423580010c8e 0xf5468f40118006) (w 0x17c0088015866e 0x1c000800b0c56 0x9dc4334011801a 0x46008802e803f))) (q (q (w 0x276455a80870929 0x17c0088d1f0fce 0x1c23580010c56 0x22b2006c003001a) (w 0x4315805f002a 0x79a006c00d000e 0xa94176890d0ade 0x11cc4ae896b0a96)) (q (w 0x2fc07080610fc2 0x1c323862b00be 0x3469481e10002 0x11a008c00b0006) (w 0xfc034402f8462 0x2744cb80c90716 0xf423382391446 0x1b04118849500ea))))) (q (q (q (q (w 0x354059800b0006 0x229a019c0f70063 0xc40058003045a 0xc601889e10066) (w 0x70c51182a5181d 0x2a9c14c8495014a 0x4315864700be 0xc601880b30006)) (q (w 0x1224019c11708bd 0x2cc001802f0d7e 0x1afc103402f8062 0xbe06a802e8063) (w 0x33fc0018017011a 0x11e4032402f805e 0x2d1c1158696806b 0x17c39186cb0566))) (q (q (w 0x24c55c403b8002 0xc0cb800e807f 0xbc69480011ac2 0xd41fb40418166) (w 0x18ac6b0805f0082 0xd60178d290002 0x15fc378817d0075 0xcdc01684050ce2)) (q (w 0x15340c180010c56 0xc4014402d80be 0xe41188165075e 0x11e416840298006) (w 0x18ac02f80290063 0xc116800b111e 0x1cda014c001006a 0x244201cc969075e)))) (q (q (q (w 0x214449c8cc302fa 0x11dc309884f12a2 0x15c4656845b08ca 0x293c073803f0ade) (w 0xcdc32187e713b2 0x8c4315805f0072 0xc116800b111e 0xc40148001006a)) (q (w 0xc116800b111e 0xd4000862b00be 0x1344123831c8053 0xca018c2370462) (w 0xa7401840338d7e 0x25a445686bf03e6 0x116c01988fc8063 0x91413b80350006))) (q (q (w 0x84447e40338052 0xcdc019840a8073 0x9b43f389d90122 0x402f82770072) (w 0xc0188029048a 0xc244754031806a 0x4315805f04ee 0x219a019c03108f2)) (q (w 0x18ac02f80330612 0xc423c80010052 0x11d4014c029011a 0x260a018c035005e) (w 0x2432019c02f0052 0x2a9c22682a504b2 0x191c315805f0006 0x118c3f082d30002))))))) (q (q (q (q (q (q (w 0xcc436816501c2 0x12c11886c11326 0x265445980350006 0xc6014802f0062) (w 0xc4017802912cd 0xc613b81dc8053 0x17c0c4814f0331 0x288c3eb40338002)) (q (w 0x21ac13b84950136 0x349c0148003004e 0xd60148003004e 0xd4013806304c9) (w 0x40178d610006 0xc06940278052 0x9d400a88ea8053 0x9c000862b00be))) (q (q (w 0x343158d14802b 0x191c1fe802700be 0x21e2006c0150002 0x21ba00ac00d0052) (w 0x41402a802f8c82 0x402f885d0056 0x21ac4724035804e 0x545b985e08073)) (q (w 0xbc0ea403b8006 0x194c172844d0052 0xac00a805f0076 0x9c1fe8d610072) (w 0x3c1f840158002 0xff46b08003002a 0x2200ac00d0002 0xb43c94009801a)))) (q (q (q (w 0x48c1d78a3d0faa 0x1f9440280030012 0x2e943f68767149e 0x1f9c4ec801508da) (w 0x17c01385450c86 0x2092004c0010c56 0x31dc32083af134a 0x213c5748821003a)) (q (w 0xc00480190036 0x1ec43bd8727001a 0x17c2a286430fca 0x21e2004c0010c56) (w 0x3467f8009006a 0x151432187e50f62 0x26000862b00be 0x584446803302f1))) (q (q (w 0x245418e845705a6 0x8c424a84d1108e 0xf3445f82b1046e 0x9c000800d0006) (w 0x48c218401d8bb6 0xb60018009003a 0x2d1c368857f0865 0x2d745a286d707b2)) (q (w 0x35840018023005a 0x1d9c3f2880507fa 0x1f9c4ec8ba50fda 0x1e7400a846d03a6) (w 0x9c2a286430fde 0x24000862b00be 0x208463b847c802b 0x7400a80190036))))) (q (q (q (q (w 0x1f9439383fd1ac2 0x18ac02f85450c86 0xc00780090002 0x3400083fd1ac2) (w 0x21e401b83f08013 0x2600680030012 0x34044401584fa 0x3401840198012)) (q (w 0x1b5c5a3401b8012 0x35840018a8f05d6 0x543f6876707fa 0x20140118c3b0d1e) (w 0x17c2a286430fca 0x2e9c01380010c56 0x74c56c89bf023e 0x6c23681430122))) (q (q (w 0x1f9440280030032 0x1fbc3ce87e713b2 0x17c01385450c86 0x5600480010c56) (w 0x344a88cfd166d 0x17c2a286430fca 0x208200cc0010c56 0x2400c801504ee)) (q (w 0xc05a800a8013 0x3402240158012 0x34003827d0006 0x541fe8009004e) (w 0x2467f8006802b 0x341fe8015004e 0x1c0018060800f 0x2fc00389568013)))) (q (q (q (w 0x2fc04640098012 0x240018052801b 0x5601483f08013 0x1c694800300d5) (w 0x34a400181a90012 0x2400a8009000e 0x99400982c68013 0x255c009ca2304ba)) (q (w 0x2cc00380030462 0x540018016802b 0xa644b5891c802f 0x17c00789f90c8e) (w 0x116c000862b0006 0x239401589251362 0x540138001002e 0x176c13a8010801f))) (q (q (w 0x12c0008027079a 0xebc68e4011800e 0x34a400182310022 0x23c40078015000e) (w 0x23aa001c007001e 0x9cc323862b12d6 0x84239805f0556 0xc0008009004e)) (q (w 0xe13b886a8003 0x22546408beb0fa9 0x1e00582771146 0x13a004c2310025) (w 0x242c282ad142e 0x190c13b8596801f 0xab454a87fd141e 0x4631580090b0a)))))) (q (q (q (q (q (w 0x428a83450215 0x4400783850012 0x3400385db0006 0x332c000400383be) (w 0xe0018088800f 0x664163805b0fad 0x3642e81911952 0x28c24f887100cd)) (q (w 0xc006800f8002 0x361b580008007 0x2008c9f70001 0x207c00040138a2a) (w 0x5e2d08000802b 0x200cc18b0001 0x4cc19440018982 0x4c05982c3128e))) (q (q (w 0xe00a800f0006 0x6e12b809b04bd 0x81200ec21b0771 0x160c4ec80910b4e) (w 0xbb409487e70ae6 0x18cc22682d9163a 0xc23c85390c8e 0xc1c680248043)) (q (w 0x180c00282928047 0xe1406883dd1562 0x1d9c54240058482 0x4428f40258ffe) (w 0x52008c8eb003e 0x9e1608265014a 0x95c2ec8c5f0f41 0x784511836703f2)))) (q (q (q (w 0x360018231001a 0x3415681270005 0x9c23980110016 0x95c00480a68053) (w 0x260138367092a 0x246a585850049 0x4401384730052 0x268c19440098006)) (q (w 0x4e24f8013002a 0x75c04680098012 0xa613a8520804b 0x9401482ad1a71) (w 0x191c00880090a86 0x90a004c0030c66 0x46004800b007a 0xb4c17284631149))) (q (q (w 0xb043238aa9089a 0xe5c21840258006 0xc0af82c1004a 0x349c004886b0022) (w 0x7400140118582 0x1c62f82410346 0x2400586c101f2 0x191c17f807c800f)) (q (w 0x320a00ec0031552 0x238c478818d0462 0x23ac42e8aa90042 0x440048633003a) (w 0x2340098003000e 0x241bd8014800f 0x5c36e4007800e 0x23f2004c0070016))))) (q (q (q (q (w 0x1c00488fb002e 0x14436e40098026 0x241a00ec0070023 0x5bc47e40219552) (w 0x7600e8025800e 0x2aa416782ff1229 0x194c17f40298006 0x2fc182802908fa)) (q (w 0x2400380250006 0x183c69c4007803a 0x2aa40478bbb0172 0xc00383430c5a) (w 0x190c3f287b10486 0x18b4006801f0a7e 0x992004c0030016 0xc44002400d929e))) (q (q (w 0xd0c12081b3001a 0x146278424800b 0x90c002c2410366 0x9d4003800b0012) (w 0x288c55488268013 0x3262005c2c10036 0x2e00586cf1ab2 0x1e740058aeb004d)) (q (w 0x1f9c3f783cb13d6 0x10a005c0ab003e 0x36456802110ea 0x47200dc2770649) (w 0x3400d818d0086 0xe1458e87e713d6 0x9d4001862d0016 0x23ea004c0070012)))) (q (q (w 0xe14021818d000a 0x238c5fe82a51a72 0x1c43588a31552 0x23ac29f86650c5a) (w 0xe04680030012 0x6d401140058022 0x2a940008cef155a 0x6419e82c3002e)) (q (w 0x1c001800511fa 0x5400780b30026 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h66 h82 h90 h91 h100 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1139 7),Z2126,Z2909⟩,⟨⟨(R u65 Z427 65),(R Z3963 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,Z2358,(R Z3209 u122 122)⟩,⟨⟨Z668,Z4050,Z668,Z668⟩,(R Z1602 u91 91),Z2541,Z3439⟩,⟨⟨Z877,Z4125,Z877,Z877⟩,(R u101 Z1891 101),Z2766,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3905 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,(R Z2193 u44 44),(R u121 Z2940 121)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,Z1508,Z2385,Z3257⟩,⟨⟨(R u7 Z714 7),Z4069,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2615,Z3534⟩,⟨⟨Z970,Z4148,Z970,Z970⟩,(R u101 Z1936 101),Z2795,Z3769⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3924,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1226,(R (R Z2275 u100 100) u124 124),(R u121 Z3039 121)⟩,⟨⟨(R u28 Z563 28),Z3998,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u90 Z1538 90),Z2430,Z3310⟩,⟨⟨Z762,Z4088,Z762,Z762⟩,Z1734,(R u60 Z2656 60),Z3639⟩,⟨(R Z1044 u5 5),Z2022,Z2830,Z3816⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3945,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z2333,(R u121 Z3143 121)⟩,⟨⟨(R Z620 u5 5),Z4016,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1564,Z2474,Z3341⟩,⟨⟨Z801,(R Z4107 u100 100),Z801,Z801⟩,Z1822,(R u37 Z2716 37),Z3672⟩,⟨Z1092,(R Z2060 u100 100),Z2863,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1149 7),(R Z2142 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z441,Z3967,Z441,Z441⟩,Z1469,Z2367,Z3226⟩,⟨⟨Z675,Z4054,Z675,Z675⟩,(R u28 Z1611 28),(R Z2563 u58 58),Z3470⟩,⟨⟨Z917,Z4131,Z917,Z917⟩,(R u101 Z1898 101),Z2772,Z3746⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,Z1198,Z2214,Z2999⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,Z1515,Z2394,Z3261⟩,⟨⟨(R u7 Z725 7),Z4073,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u116 116),Z3574⟩,⟨⟨Z1002,Z4156,Z1002,Z1002⟩,(R u101 Z1941 101),Z2802,Z3778⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3929,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1231,(R u37 Z2284 37),(R u57 Z3110 57)⟩,⟨⟨Z583,Z4003,Z583,Z583⟩,Z1542,Z2450,Z3318⟩,⟨⟨Z774,Z4093,Z774,Z774⟩,(R (R Z1761 u66 66) u100 100),Z2660,Z3649⟩,⟨(R Z1072 u69 69),Z2026,Z2836,Z3823⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3949,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1344 28),Z2340,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z638,(R Z4037 u91 91),Z638,Z638⟩,Z1569,Z2482,Z3359⟩,⟨⟨Z805,(R Z4112 u100 100),Z805,Z805⟩,(R Z1840 u44 44),(R u101 Z2736 101),Z3689⟩,⟨Z1097,(R u57 Z2074 57),(R Z2881 u64 64),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1165 71),Z2158,(R u57 Z2924 57)⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,Z1475,Z2372,(R Z3234 u64 64)⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,Z1635,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3488⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,Z1905,Z2781,Z3755⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,Z1213,Z2220,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z515,Z3989,Z515,Z515⟩,Z1528,Z2409,Z3293⟩,⟨⟨(R u71 Z740 71),Z4078,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1723,Z2648,Z3593⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z4161,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u37 (R u7 Z1971 7) 37),Z2807,Z3784⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨⟨(R Z597 u92 92),Z4007,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1550,(R (R Z2461 u44 44) u64 64),Z3324⟩,⟨⟨Z787,Z4099,Z787,Z787⟩,Z1773,(R u60 Z2664 60),Z3656⟩,⟨Z1077,Z2031,Z2843,Z3827⟩⟩,⟨⟨⟨(R u1 Z392 1),Z3953,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1367,Z2344,Z3188⟩,⟨⟨(R Z650 u69 69),(R Z4041 u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1582,Z2486,Z3386⟩,⟨⟨(R u1 Z825 1),Z4116,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1873 37),Z2754,Z3708⟩,⟨Z1102,(R u121 Z2093 121),Z2887,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R Z2167 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,Z1500,Z2379,Z3253⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,(R Z1655 u92 92),Z2594,Z3505⟩,⟨⟨Z947,Z4141,Z947,Z947⟩,(R u37 Z1911 37),Z2790,Z3759⟩⟩,⟨⟨⟨Z267,Z3920,Z267,Z267⟩,Z1221,Z2253,(R u57 Z3013 57)⟩,⟨⟨(R Z540 u91 91),Z3993,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u90 Z1532 90),Z2415,Z3300⟩,⟨⟨(R u71 Z749 71),Z4084,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1728,(R u60 Z2652 60),Z3619⟩,⟨Z1027,(R u101 (R u71 Z1997 71) 101),Z2815,Z3791⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3940,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1279 121),Z2325,(R u121 Z3136 121)⟩,⟨⟨Z602,Z4011,Z602,Z602⟩,Z1559,Z2468,Z3331⟩,⟨⟨Z796,(R Z4103 u100 100),Z796,Z796⟩,(R Z1813 u100 100),Z2700,Z3665⟩,⟨Z1087,Z2052,Z2858,Z3831⟩⟩,⟨⟨⟨(R u1 Z404 1),Z3958,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u60 (R u28 Z1412 28) 60),Z2348,Z3204⟩,⟨⟨Z656,(R Z4045 u91 91),Z656,Z656⟩,Z1594,(R u57 Z2497 57),Z3415⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4121,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,(R u37 Z1885 37),Z2760,Z3715⟩,⟨(R Z1124 u82 82),(R u121 Z2106 121),Z2901,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1145 7),(R (R Z2138 u44 44) u58 58),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z428 65),Z3964,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1449,Z2361,(R Z3210 u122 122)⟩,⟨⟨Z670,Z4051,Z670,Z670⟩,(R Z1605 u91 91),Z2544,Z3443⟩,⟨⟨Z880,Z4128,Z880,Z880⟩,(R u101 Z1892 101),Z2767,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3906 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,(R Z2194 u44 44),(R u121 Z2941 121)⟩,⟨⟨(R u90 Z482 90),(R Z3982 u91 91),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1509,Z2386,Z3258⟩,⟨⟨(R u7 Z720 7),Z4070,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2616,Z3545⟩,⟨⟨(R u28 Z972 28),Z4151,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u101 Z1937 101),Z2796,Z3774⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3926,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1227,Z2276,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64)⟩,⟨⟨(R Z568 u44 44),(R Z4000 u91 91),(R Z568 u44 44),(R Z568 u44 44)⟩,(R u90 Z1539 90),Z2432,(R Z3311 u124 124)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1735,Z2657,Z3642⟩,⟨Z1051,Z2023,Z2832,Z3820⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2335,(R u121 Z3144 121)⟩,⟨⟨(R Z621 u5 5),(R Z4034 u91 91),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1565,Z2476,Z3352⟩,⟨⟨Z802,(R Z4108 u100 100),Z802,Z802⟩,Z1824,Z2722,Z3674⟩,⟨Z1093,Z2064,Z2866,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3883,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1158 71),(R (R Z2143 u44 44) u58 58),(R u57 Z2921 57)⟩,⟨⟨Z444,(R Z3968 u100 100),Z444,Z444⟩,Z1470,Z2368,Z3231⟩,⟨⟨Z676,Z4055,Z676,Z676⟩,(R u28 Z1612 28),(R Z2565 u58 58),Z3472⟩,⟨⟨Z921,Z4132,Z921,Z921⟩,(R u101 Z1899 101),Z2773,Z3752⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,Z1201,Z2217,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z497,Z3986,Z497,Z497⟩,Z1516,Z2401,Z3262⟩,⟨⟨(R u71 Z733 71),Z4074,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u116 116),Z3581⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z4157,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z1957,Z2803,Z3780⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3930,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,(R u37 Z2291 37),(R u57 Z3111 57)⟩,⟨⟨Z587,Z4004,Z587,Z587⟩,(R u90 Z1543 90),(R (R Z2456 u44 44) u64 64),Z3319⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,(R (R Z1762 u66 66) u100 100),(R u60 Z2661 60),Z3651⟩,⟨(R Z1073 u69 69),Z2028,Z2837,Z3824⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3950,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1347 28),Z2341,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),(R (R Z4038 u91 91) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1571,Z2483,Z3382⟩,⟨⟨Z806,(R Z4113 u100 100),Z806,Z806⟩,(R Z1842 u44 44),(R u101 Z2742 101),Z3696⟩,⟨Z1098,(R u57 Z2076 57),Z2882,Z3861⟩⟩⟩,⟨⟨⟨⟨Z61,Z3896,Z61,Z61⟩,(R u71 Z1167 71),Z2161,(R u57 Z2925 57)⟩,⟨⟨Z458,Z3972,Z458,Z458⟩,Z1495,Z2374,(R Z3235 u64 64)⟩,⟨⟨Z690,Z4061,Z690,Z690⟩,Z1636,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3498⟩,⟨⟨Z938,Z4136,Z938,Z938⟩,(R u37 Z1906 37),Z2783,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z3915 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1215,Z2221,(R u57 Z3010 57)⟩,⟨⟨Z520,Z3990,Z520,Z520⟩,Z1529,Z2411,Z3294⟩,⟨⟨(R u71 Z742 71),(R Z4080 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1724,(R u60 Z2649 60),Z3596⟩,⟨⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z4163,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u37 (R u7 Z1973 7) 37),Z2808,Z3786⟩⟩,⟨⟨⟨Z334,Z3937,Z334,Z334⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨⟨(R Z598 u92 92),Z4008,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1553,Z2462,Z3325⟩,⟨⟨Z790,Z4100,Z790,Z790⟩,Z1787,(R u60 Z2665 60),Z3658⟩,⟨Z1078,Z2034,Z2850,Z3828⟩⟩,⟨⟨⟨(R u1 Z395 1),Z3954,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u60 (R u28 Z1401 28) 60),Z2345,Z3192⟩,⟨⟨Z652,(R Z4042 u91 91),Z652,Z652⟩,Z1583,Z2487,Z3388⟩,⟨⟨Z833,Z4117,Z833,Z833⟩,(R u37 Z1875 37),Z2755,Z3710⟩,⟨Z1104,(R u121 Z2096 121),Z2888,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u90 Z472 90),Z3976,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1502,Z2380,Z3254⟩,⟨⟨Z705,Z4066,Z705,Z705⟩,(R Z1657 u92 92),Z2595,Z3506⟩,⟨⟨Z950,Z4142,Z950,Z950⟩,Z1931,Z2792,Z3760⟩⟩,⟨⟨⟨Z287,Z3921,Z287,Z287⟩,Z1222,Z2256,(R u57 Z3014 57)⟩,⟨⟨(R Z544 u91 91),Z3994,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u90 Z1533 90),Z2418,Z3304⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1729,Z2653,Z3620⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),Z2817,Z3801⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3941,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 Z1320 90),Z2329,(R u121 Z3137 121)⟩,⟨⟨Z605,Z4012,Z605,Z605⟩,Z1560,Z2470,Z3337⟩,⟨⟨Z797,(R Z4104 u100 100),Z797,Z797⟩,(R Z1814 u100 100),(R u37 Z2703 37),Z3666⟩,⟨Z1088,Z2053,Z2859,Z3833⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3959,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u60 (R u28 Z1413 28) 60),Z2349,(R Z3205 u122 122)⟩,⟨⟨Z657,(R Z4046 u91 91),Z657,Z657⟩,Z1595,(R u57 Z2499 57),Z3424⟩,⟨⟨Z865,Z4122,Z865,Z865⟩,(R u37 (R Z1888 u5 5) 37),Z2762,Z3716⟩,⟨(R Z1128 u82 82),(R u121 Z2109 121),(R Z2906 u116 116),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1146 7),(R (R Z2140 u44 44) u58 58),(R Z2911 u116 116)⟩,⟨⟨Z436,Z3965,Z436,Z436⟩,Z1461,Z2365,Z3211⟩,⟨⟨Z671,Z4052,Z671,Z671⟩,Z1606,Z2560,Z3458⟩,⟨⟨Z883,Z4129,Z883,Z883⟩,(R u101 Z1895 101),Z2768,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R Z2195 u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u90 Z485 90),Z3983,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1510,Z2388,Z3259⟩,⟨⟨(R u7 Z722 7),Z4071,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2618,Z3546⟩,⟨⟨Z973,Z4153,Z973,Z973⟩,(R u101 Z1939 101),Z2797,Z3775⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3927,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1228,(R u37 Z2278 37),Z3105⟩,⟨⟨Z573,Z4001,Z573,Z573⟩,Z1540,Z2434,(R Z3313 u124 124)⟩,⟨⟨Z772,Z4091,Z772,Z772⟩,Z1755,(R u60 Z2658 60),Z3644⟩,⟨Z1054,Z2024,Z2833,Z3821⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z2336,Z3158⟩,⟨⟨(R Z625 u5 5),(R Z4035 u91 91),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1566,Z2477,Z3353⟩,⟨⟨Z803,(R Z4109 u100 100),Z803,Z803⟩,Z1830,(R u101 Z2729 101),Z3675⟩,⟨Z1094,(R u57 Z2067 57),Z2871,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1161 71),Z2147,(R u57 Z2922 57)⟩,⟨⟨Z447,Z3969,Z447,Z447⟩,Z1471,Z2369,(R Z3232 u64 64)⟩,⟨⟨Z677,Z4056,Z677,Z677⟩,(R Z1630 u64 64),(R Z2567 u58 58),Z3477⟩,⟨⟨Z926,Z4133,Z926,Z926⟩,(R u101 Z1901 101),Z2776,Z3753⟩⟩,⟨⟨⟨Z162,Z3912,Z162,Z162⟩,Z1203,Z2218,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z503,(R Z3987 u100 100),Z503,Z503⟩,Z1520,Z2404,Z3263⟩,⟨⟨(R u71 Z736 71),Z4075,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2643 u113 113) u116 116),Z3586⟩,⟨⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z4158,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,Z1958,Z2804,Z3782⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3932,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),(R u37 Z2294 37),(R u57 Z3112 57)⟩,⟨⟨(R Z593 u92 92),(R Z4005 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u90 Z1544 90),(R (R Z2458 u44 44) u64 64),Z3321⟩,⟨⟨Z779,Z4095,Z779,Z779⟩,(R Z1763 u66 66),(R u60 Z2662 60),Z3652⟩,⟨(R Z1075 u69 69),Z2029,Z2839,Z3825⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3951,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1349 28),Z2342,(R Z3183 u58 58)⟩,⟨⟨(R Z647 u69 69),(R Z4039 u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1572,Z2484,Z3384⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,(R Z1843 u44 44),(R Z2748 u113 113),Z3699⟩,⟨Z1100,(R u57 Z2080 57),(R Z2884 u64 64),Z3862⟩⟩⟩,⟨⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R u71 Z1169 71),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z464 u26 26),Z3973,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1496,Z2375,(R Z3236 u64 64)⟩,⟨⟨Z694,Z4063,Z694,Z694⟩,(R Z1653 u92 92),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3500⟩,⟨⟨Z940,Z4138,Z940,Z940⟩,(R u37 Z1907 37),Z2784,Z3757⟩⟩,⟨⟨⟨Z261,(R Z3916 u100 100),Z261,Z261⟩,Z1217,Z2222,(R u57 Z3011 57)⟩,⟨⟨Z523,Z3991,Z523,Z523⟩,Z1530,Z2412,Z3298⟩,⟨⟨(R u71 Z745 71),Z4082,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1725,Z2650,Z3613⟩,⟨⟨Z1023,Z4164,Z1023,Z1023⟩,(R u37 (R u7 Z1974 7) 37),Z2811,Z3787⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3938,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,Z1556,Z2463,Z3327⟩,⟨⟨Z791,Z4101,Z791,Z791⟩,Z1788,Z2666,Z3661⟩,⟨Z1082,Z2035,Z2855,Z3829⟩⟩,⟨⟨⟨(R u1 Z396 1),Z3955,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u60 (R u28 Z1403 28) 60),Z2346,Z3199⟩,⟨⟨Z653,(R Z4043 u91 91),Z653,Z653⟩,Z1588,(R u57 Z2490 57),Z3390⟩,⟨⟨(R u65 Z849 65),Z4119,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1879 37),Z2757,Z3712⟩,⟨Z1116,(R u121 Z2100 121),Z2889,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u90 Z476 90),Z3978,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1503,Z2382,Z3255⟩,⟨⟨(R u7 Z710 7),(R Z4067 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1658 u92 92),Z2597,Z3519⟩,⟨⟨(R Z964 u91 91),Z4145,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u101 Z1933 101),Z2793,Z3762⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3922,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1223,Z2262,(R u121 Z3036 121)⟩,⟨⟨(R Z545 u91 91),Z3995,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1535,Z2420,Z3305⟩,⟨⟨Z754,Z4086,Z754,Z754⟩,Z1730,Z2654,Z3632⟩,⟨Z1030,(R u101 (R u71 Z2000 71) 101),Z2824,Z3803⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3943 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z2330,(R u121 Z3138 121)⟩,⟨⟨Z606,Z4013,Z606,Z606⟩,Z1562,Z2472,Z3338⟩,⟨⟨Z798,(R Z4105 u100 100),Z798,Z798⟩,Z1817,(R u37 Z2712 37),Z3668⟩,⟨Z1089,Z2057,Z2860,Z3835⟩⟩,⟨⟨⟨(R u65 Z415 65),Z3960,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 (R u28 Z1414 28) 60),Z2354,(R Z3206 u122 122)⟩,⟨⟨Z659,(R Z4048 u91 91),Z659,Z659⟩,(R Z1600 u91 91),(R u57 Z2503 57),Z3425⟩,⟨⟨Z868,Z4123,Z868,Z868⟩,(R u101 Z1889 101),Z2764,Z3718⟩,⟨Z1129,Z2117,(R Z2907 u116 116),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R u57 Z2919 57)⟩,⟨⟨Z440,Z3966,Z440,Z440⟩,Z1468,Z2366,Z3225⟩,⟨⟨Z673,(R Z4053 u100 100),Z673,Z673⟩,(R u28 Z1607 28),(R Z2562 u58 58),Z3469⟩,⟨⟨(R Z885 u26 26),Z4130,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u101 Z1896 101),Z2771,Z3739⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,Z1197,Z2201,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z488 u66 66),Z3984,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1514,Z2392,Z3260⟩,⟨⟨(R u7 Z723 7),Z4072,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2619,Z3572⟩,⟨⟨(R u28 Z975 28),Z4154,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u101 Z1940 101),Z2799,Z3776⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3928,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1229,(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨⟨Z574,Z4002,Z574,Z574⟩,Z1541,Z2435,Z3317⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,(R (R Z1760 u66 66) u100 100),Z2659,Z3645⟩,⟨(R Z1070 u69 69),Z2025,Z2834,Z3822⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z3948 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1342 28),Z2339,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z628,(R Z4036 u91 91),Z628,Z628⟩,Z1568,Z2479,Z3357⟩,⟨⟨Z804,(R Z4110 u100 100),Z804,Z804⟩,(R Z1839 u44 44),(R u101 Z2734 101),Z3677⟩,⟨Z1095,(R u57 Z2070 57),(R Z2880 u64 64),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),Z2152,(R u57 Z2923 57)⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,Z1472,Z2371,(R Z3233 u64 64)⟩,⟨⟨Z678,Z4059,Z678,Z678⟩,Z1634,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3486⟩,⟨⟨Z932,Z4134,Z932,Z932⟩,(R u101 (R Z1904 u69 69) 101),Z2780,Z3754⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,Z1210,Z2219,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R u90 Z1527 90),Z2408,Z3292⟩,⟨⟨(R u71 Z739 71),Z4077,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1712,(R (R Z2644 u113 113) u116 116),Z3589⟩,⟨⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4160,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u37 (R u7 Z1962 7) 37),Z2806,Z3783⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),Z2299,(R u57 Z3116 57)⟩,⟨⟨(R Z595 u92 92),Z4006,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u90 Z1545 90),(R (R Z2460 u44 44) u64 64),Z3322⟩,⟨⟨Z783,Z4096,Z783,Z783⟩,Z1765,Z2663,Z3653⟩,⟨Z1076,Z2030,Z2841,Z3826⟩⟩,⟨⟨⟨Z386,Z3952,Z386,Z386⟩,Z1358,Z2343,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z649 u69 69),(R Z4040 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1581,Z2485,Z3385⟩,⟨⟨(R u1 Z823 1),Z4115,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1844 u44 44),Z2753,Z3707⟩,⟨Z1101,Z2086,(R Z2885 u64 64),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u90 Z469 90),Z3974,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1498,Z2377,Z3252⟩,⟨⟨Z696,Z4064,Z696,Z696⟩,(R Z1654 u92 92),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3501⟩,⟨⟨Z944,Z4139,Z944,Z944⟩,(R u37 Z1908 37),Z2788,Z3758⟩⟩,⟨⟨⟨Z264,Z3919,Z264,Z264⟩,Z1219,Z2250,(R u57 Z3012 57)⟩,⟨⟨Z526,Z3992,Z526,Z526⟩,(R u90 Z1531 90),Z2414,Z3299⟩,⟨⟨(R u71 Z748 71),Z4083,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1726,Z2651,Z3618⟩,⟨⟨Z1025,Z4167,Z1025,Z1025⟩,(R u101 (R u71 Z1988 71) 101),Z2813,Z3789⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨⟨Z600,Z4010,Z600,Z600⟩,Z1557,Z2465,Z3328⟩,⟨⟨Z794,Z4102,Z794,Z794⟩,Z1791,(R u60 Z2667 60),Z3663⟩,⟨Z1083,Z2051,Z2856,Z3830⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3956,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 (R u28 Z1404 28) 60),Z2347,Z3200⟩,⟨⟨Z654,(R Z4044 u91 91),Z654,Z654⟩,Z1589,(R u57 Z2493 57),Z3397⟩,⟨⟨(R u65 Z851 65),Z4120,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 Z1880 37),Z2758,Z3713⟩,⟨(R Z1123 u82 82),(R u121 Z2102 121),Z2895,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R Z2191 u44 44),(R u121 Z2938 121)⟩,⟨⟨(R u90 Z478 90),Z3979,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1504,Z2383,Z3256⟩,⟨⟨(R u7 Z713 7),Z4068,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1659,Z2600,Z3531⟩,⟨⟨(R Z969 u91 91),Z4147,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u101 Z1934 101),Z2794,Z3763⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3923,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1225,(R (R Z2273 u100 100) u124 124),(R u121 Z3037 121)⟩,⟨⟨Z546,Z3997,Z546,Z546⟩,(R u90 Z1537 90),Z2424,Z3306⟩,⟨⟨Z758,Z4087,Z758,Z758⟩,Z1732,(R u60 Z2655 60),Z3633⟩,⟨Z1032,Z2011,Z2829,Z3806⟩⟩,⟨⟨⟨Z360,Z3944,Z360,Z360⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2332,(R u121 Z3142 121)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,Z1563,Z2473,Z3339⟩,⟨⟨Z800,(R Z4106 u100 100),Z800,Z800⟩,Z1819,(R u37 Z2714 37),Z3670⟩,⟨Z1091,(R Z2059 u100 100),Z2862,Z3837⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3961,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 (R Z1415 u26 26) 28),Z2356,(R Z3207 u122 122)⟩,⟨⟨Z664,(R Z4049 u91 91),Z664,Z664⟩,(R Z1601 u91 91),Z2511,Z3427⟩,⟨⟨Z871,Z4124,Z871,Z871⟩,(R u101 Z1890 101),Z2765,Z3719⟩,⟨(R u7 Z1137 7),Z2122,(R Z2908 u116 116),Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
