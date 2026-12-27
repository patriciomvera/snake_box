import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1954953 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 2072769) (lf 136904835899593) (lf 123155772080156)) (node (lf 117108257235091) (lf 44535120453701) (lf 2097401) (lf 139650862661696)) (node (lf 53330676293663) (lf 102762974708232082422267924) (lf 3490079) (lf 17047683198)) (node (lf 128104447402121) (lf 106389051217826615441096736) (lf 3375473) (lf 128104447402121))) (node (node (lf 13221666949) (lf 69823216672799) (lf 130307497500845) (lf 125355600674856)) (node (lf 47832446984211) (lf 1794253) (lf 14093884496544902529086) (lf 116561655005256)) (node (lf 8265006124671490523280) (lf 118211594469526) (lf 3440961) (lf 8265006124671490523280)) (node (lf 62126769446959) (lf 15772475619) (lf 3408255) (lf 62126769446959))) (node (node (lf 40134926082057) (lf 565315) (lf 13577312605488242360368) (lf 15033794656)) (node (lf 84628054252200188107210760) (lf 778319) (lf 141303956250817) (lf 125358553464916)) (node (lf 11342749829) (lf 16846135515) (lf 3178833) (lf 11342749829)) (node (lf 12550856883) (lf 108203214782563847118798918) (lf 14228185172) (lf 12550856883))) (node (node (lf 1187857) (lf 117111478853765) (lf 2056419) (lf 131953610063926)) (node (lf 14832378013) (lf 1728595) (lf 3211535) (lf 16644833376)) (node (lf 100617059377319) (lf 9298167940976811278492) (lf 3440993) (lf 100617059377319)) (node (lf 100617260679318) (lf 62129454243913) (lf 109961363914776) (lf 100617260679318)))) (node (node (node (lf 1597573) (lf 1135012671697289372) (lf 136905372803241) (lf 16644276252)) (node (lf 117108525703317) (lf 99135754527523827993837576) (lf 8523833403) (lf 14228676692)) (node (lf 35736342732817) (lf 120960574963908) (lf 3457321) (lf 35736342732817)) (node (lf 1044931881915957384) (lf 12986944727638820388896) (lf 3482023) (lf 1044931881915957384))) (node (node (lf 319495) (lf 140200551833759) (lf 62129856929839) (lf 16912810024)) (node (lf 100615985504407) (lf 1925339) (lf 141304358985951) (lf 131954818023496)) (node (lf 15235080355) (lf 48934106603545) (lf 3547567) (lf 15235080355)) (node (lf 132503030849705) (lf 1876069) (lf 3539327) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 1630403) (lf 958563) (lf 2064556)) (node (lf 720660063086346376) (lf 1827023) (lf 3195139) (lf 16913170516)) (node (lf 15369281669) (lf 1810525) (lf 3424597) (lf 15369281669)) (node (lf 1351829) (lf 108203214782563847118569510) (lf 16107044871) (lf 1351829))) (node (node (lf 14027071633) (lf 7822338331541218279556) (lf 1859763) (lf 16912957498)) (node (lf 10805829783) (lf 6107619411) (lf 3227927) (lf 131956697071716)) (node (lf 6715398561535624495238) (lf 69825498701911) (lf 3539297) (lf 6715398561535624495238)) (node (lf 35737953558553) (lf 62129454227497) (lf 126454038577176) (lf 35737953558553)))) (node (node (node (lf 1597587) (lf 69823350956087) (lf 7449960491) (lf 100066832859176)) (node (lf 14295408773) (lf 128106595147913) (lf 16846250171) (lf 15436636262)) (node (lf 53330676293657) (lf 120960574849172) (lf 3424567) (lf 53330676293657)) (node (lf 7449468967) (lf 141302345375905) (lf 3424627) (lf 7449468967))) (node (node (lf 1368199) (lf 11806208975238511067168) (lf 69826438324271) (lf 12886310976)) (node (lf 118209782210711) (lf 7315529805) (lf 141304359002361) (lf 14362001487)) (node (lf 55528088969251) (lf 53332287332425) (lf 3408201) (lf 55528088969251)) (node (lf 3959873587) (lf 107598678058756990325784612) (lf 1409159) (lf 3959873587))) (node (node (lf 1207006482650996740) (lf 46734412161093) (lf 974899) (lf 12214362166)) (node (lf 87971199090824) (lf 62128917192781) (lf 3350935) (lf 126458199326806)) (node (lf 56627600613411) (lf 53332555702301) (lf 3359063) (lf 56627600613411)) (node (lf 31339772698647) (lf 1071984270166999206) (lf 2064519) (lf 31339772698647))) (node (node (lf 10403111059) (lf 56630687899719) (lf 8523800679) (lf 116561118134336)) (node (lf 12819095707) (lf 14698602707) (lf 3424537) (lf 131956831289446)) (node (lf 31338833174565) (lf 69825364418591) (lf 3457381) (lf 31338833174565)) (node (lf 67624193450011) (lf 136904835916005) (lf 139648178307096) (lf 67624193450011)))) (node (node (node (lf 10000343173) (lf 69823216705591) (lf 62129722662989) (lf 11274936360)) (node (lf 47830433718291) (lf 1044949476249747592) (lf 17249050845) (lf 2064451)) (node (lf 88521223381137) (lf 103367511405016791359471638) (lf 3359035) (lf 88521223381137)) (node (lf 16040583343) (lf 7181492323) (lf 3219847) (lf 16040583343))) (node (node (lf 40134925950981) (lf 11806208975238511067168) (lf 62129856946257) (lf 1409103)) (node (lf 1253401) (lf 15906480325) (lf 141304224751857) (lf 17046683727)) (node (lf 11611185315) (lf 6241869907) (lf 3162443) (lf 11611185315)) (node (lf 1499315) (lf 1062977070778040484) (lf 1597575) (lf 1499315))) (node (node (lf 1302663) (lf 55531042086981) (lf 811091) (lf 117659958689846)) (node (lf 10404368998033204142098) (lf 62128917192721) (lf 3547567) (lf 139652339056726)) (node (lf 56628540137507) (lf 123709890928845) (lf 3490135) (lf 56628540137507)) (node (lf 93696104703966975552176150) (lf 1908841) (lf 92369177608216) (lf 93696104703966975552176150))) (node (node (lf 15944596496389) (lf 7896134315035445444742) (lf 7986798647) (lf 126456722931776)) (node (lf 1318945) (lf 51132995510293) (lf 3244315) (lf 16644964464)) (node (lf 89464347826477860678582308) (lf 9371954918371161129118) (lf 3457383) (lf 89464347826477860678582308)) (node (lf 1532077) (lf 136904835915945) (lf 105563585773596) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 1417373) (lf 136904835899561) (lf 125354795368476)) (node (lf 14295408787) (lf 48933703852103) (lf 2040040) (lf 13422362691)) (node (lf 18143888220177) (lf 102762974726246480931749908) (lf 3260711) (lf 17047715966)) (node (lf 128104447385737) (lf 12986944728738600517664) (lf 3408241) (lf 128104447385737))) (node (node (lf 13221798021) (lf 105015911309487) (lf 1957999) (lf 126455112319016)) (node (lf 84022336846697872777953286) (lf 1925325) (lf 14093884496544902398014) (lf 117661166649416)) (node (lf 1335331) (lf 122060220711062) (lf 3473729) (lf 1335331)) (node (lf 35737416572945) (lf 15504007331) (lf 3441023) (lf 35737416572945))) (node (node (lf 92919001325701) (lf 581699) (lf 13577312604388730732592) (lf 15436447846)) (node (lf 84628054252200188107194376) (lf 909391) (lf 141303956119745) (lf 126458065109076)) (node (lf 15369314469) (lf 14967070931) (lf 3211601) (lf 15369314469)) (node (lf 12282388643) (lf 108203214782563847118798886) (lf 14362001415) (lf 12282388643))) (node (node (lf 5435957257) (lf 125907571875973) (lf 2056403) (lf 16644489270)) (node (lf 1302559) (lf 5839167571) (lf 3244303) (lf 16913268832)) (node (lf 127005875314855) (lf 1826911) (lf 3473761) (lf 127005875314855)) (node (lf 104465886920854) (lf 62129454243881) (lf 116558433779736) (lf 104465886920854)))) (node (node (node (lf 1204359) (lf 1564735) (lf 132506789159081) (lf 16912711708)) (node (lf 10268876933) (lf 99135754527527676485877768) (lf 16980598971) (lf 14362001475)) (node (lf 53330676293661) (lf 120960574963860) (lf 3326251) (lf 53330676293661)) (node (lf 1044931881915941000) (lf 141302345490653) (lf 3506545) (lf 1044931881915941000))) (node (node (lf 581639) (lf 7084410014100092207262) (lf 69826572574823) (lf 139649252048936)) (node (lf 118208171548823) (lf 1053962173398220994) (lf 141304358985919) (lf 16644636744)) (node (lf 15235113123) (lf 53332287348809) (lf 3211591) (lf 15235113123)) (node (lf 97318390276241) (lf 59930162274341) (lf 11274616839) (lf 97318390276241))) (node (node (lf 110512261243017) (lf 1728707) (lf 958547) (lf 17047060606)) (node (lf 87971199107220) (lf 1958095) (lf 3219847) (lf 139652204838996)) (node (lf 8412490009117514285188) (lf 53332555817045) (lf 3473749) (lf 8412490009117514285188)) (node (lf 11946721428) (lf 128108608643271) (lf 16107233392) (lf 11946721428))) (node (node (lf 14027202705) (lf 8412634141899923931268) (lf 1728691) (lf 139650460008506)) (node (lf 12819112095) (lf 14430150867) (lf 3326231) (lf 16644866148)) (node (lf 8486285992611741450374) (lf 53332690001951) (lf 3375461) (lf 8486285992611741450374)) (node (lf 31339772715033) (lf 57731139051561) (lf 131951596797976) (lf 31339772715033)))) (node (node (node (lf 1597603) (lf 69823350956079) (lf 16040960235) (lf 11274838056)) (node (lf 7822122132367603810436) (lf 128106595131529) (lf 16846119099) (lf 16107044931)) (node (lf 53330676293649) (lf 1761367) (lf 3473719) (lf 53330676293649)) (node (lf 12819226795) (lf 6913040483) (lf 3252619) (lf 12819226795))) (node (node (lf 1630343) (lf 1441187619047669808) (lf 140203773485287) (lf 1409091)) (node (lf 6715326495144419672198) (lf 7315497029) (lf 141304358969585) (lf 15033172047)) (node (lf 55528088969221) (lf 53332287332377) (lf 3424585) (lf 55528088969221)) (node (lf 3691405347) (lf 107598678076773038304034852) (lf 12214255623) (lf 3691405347))) (node (node (lf 9961593105864873607174) (lf 55530505183301) (lf 1007715) (lf 13087719478)) (node (lf 32437673631771) (lf 62128917192777) (lf 3449251) (lf 131955757547606)) (node (lf 30239724216359) (lf 51132995575837) (lf 3408215) (lf 30239724216359)) (node (lf 93694038668630720082395158) (lf 1044962122311188646) (lf 17046683655) (lf 93694038668630720082395158))) (node (node (lf 7748434236364146507923) (lf 98530627489893313900199942) (lf 8523800663) (lf 117660629778496)) (node (lf 12819095703) (lf 14430134419) (lf 3473689) (lf 16644882534)) (node (lf 22542605918217) (lf 123710025195735) (lf 3506533) (lf 22542605918217)) (node (lf 11585104751532957909034) (lf 128108608659657) (lf 92369446043676) (lf 11585104751532957909034)))) (node (node (node (lf 11074084997) (lf 69823216705583) (lf 130307900350637) (lf 116559507521576)) (node (lf 30238650343447) (lf 1044949476249731208) (lf 2089087) (lf 2064579)) (node (lf 123705863905425) (lf 103367511432038939215052822) (lf 3522875) (lf 123705863905425)) (node (lf 1450033) (lf 15504023779) (lf 3416479) (lf 1450033))) (node (node (lf 22541666230281) (lf 1441187618644951072) (lf 62129856946225) (lf 1695916)) (node (lf 84626873552489231146975240) (lf 13758931085) (lf 141304224751841) (lf 17047347326)) (node (lf 15369281699) (lf 6376087579) (lf 3195211) (lf 15369281699)) (node (lf 1532083) (lf 1044961022799544484) (lf 13422878792) (lf 1532083))) (node (node (lf 1433735) (lf 55531042021381) (lf 811059) (lf 123157516910646)) (node (lf 1286173) (lf 101553310987325458780586000) (lf 3383707) (lf 125359358771296)) (node (lf 56628540203047) (lf 139103322218709) (lf 3539287) (lf 56628540203047)) (node (lf 93696104730989123407757334) (lf 62129454243941) (lf 11543969816) (lf 93696104730989123407757334))) (node (node (lf 46731190542357) (lf 8486430125394151096454) (lf 7986667575) (lf 131954281152576)) (node (lf 18144022470681) (lf 102762974726248130400632900) (lf 3277083) (lf 16913399920)) (node (lf 89464347826474012186542088) (lf 1843297) (lf 3506535) (lf 89464347826474012186542088)) (node (lf 1532061) (lf 128108608430249) (lf 109961632350236) (lf 1532061))))) (node (node (node (node (lf 1204357) (lf 2072749) (lf 128108474212521) (lf 126454307012636)) (node (lf 86321931657349) (lf 44535120437257) (lf 8523833451) (lf 13423370312)) (node (lf 35736342732825) (lf 102762974726248130400518164) (lf 3375401) (lf 35736342732825)) (node (lf 792726454291169416) (lf 12986944728738600452128) (lf 3441009) (lf 792726454291169416))) (node (node (lf 73735) (lf 140200551866551) (lf 62129856929895) (lf 131952670539816)) (node (lf 84023517438318590189256710) (lf 1794243) (lf 14093884496544365527102) (lf 123158724870216)) (node (lf 2886000675) (lf 53332287348821) (lf 3506497) (lf 2886000675)) (node (lf 62126769446953) (lf 15772442787) (lf 3473791) (lf 62126769446953))) (node (node (lf 110511187370117) (lf 811075) (lf 974965) (lf 16107536496)) (node (lf 88520954912905) (lf 1712335) (lf 9482770506746634698944) (lf 131955623329876)) (node (lf 11611185285) (lf 16846151899) (lf 3375445) (lf 11611185285)) (node (lf 12282388627) (lf 108202919607636519910162470) (lf 14362402902) (lf 12282388627))) (node (node (lf 10805715081) (lf 125908377247941) (lf 2056371) (lf 16912924726)) (node (lf 6375596055) (lf 6107603027) (lf 3326223) (lf 139653010145376)) (node (lf 127005875298467) (lf 53332690034775) (lf 3490145) (lf 127005875298467)) (node (lf 855784546461073558) (lf 57731273269289) (lf 117657945423896) (lf 855784546461073558)))) (node (node (node (lf 1335431) (lf 35738356244535) (lf 136904835670185) (lf 139648446742556)) (node (lf 14295441557) (lf 99135754527527676485861384) (lf 17114816747) (lf 14362894422)) (node (lf 35736342700049) (lf 117112082825364) (lf 3359031) (lf 35736342700049)) (node (lf 1342130966160039970) (lf 141302345490593) (lf 3359091) (lf 1342130966160039970))) (node (node (lf 1122439) (lf 9371810785588751483038) (lf 62129856897071) (lf 12215222326)) (node (lf 118209782161559) (lf 5436448837) (lf 141304358756543) (lf 16913072200)) (node (lf 8338730055520019054755) (lf 53332287348761) (lf 3227975) (lf 8338730055520019054755)) (node (lf 132503030800529) (lf 107598678076773038304280644) (lf 11275395112) (lf 132503030800529))) (node (node (lf 7379382255801213173892) (lf 1859779) (lf 1007735) (lf 102266795671606)) (node (lf 84122707067016) (lf 1712209) (lf 3227907) (lf 123159664394326)) (node (lf 1368103) (lf 53332555767885) (lf 3490133) (lf 1368103)) (node (lf 1499191) (lf 128108608413863) (lf 2031751) (lf 1499191))) (node (node (lf 1812127763) (lf 8412670172895966150788) (lf 137454121795762) (lf 13087801408)) (node (lf 14966595743) (lf 14698586323) (lf 3375385) (lf 16913301604)) (node (lf 8486322024707295297670) (lf 69825498701855) (lf 3391845) (lf 8486322024707295297670)) (node (lf 35737953443865) (lf 62129453998121) (lf 16644243480) (lf 35737953443865)))) (node (node (node (lf 873787397950718084) (lf 34638576148527) (lf 1941613) (lf 13087604776)) (node (lf 1237015) (lf 936859236700815496) (lf 9372081034554964132026) (lf 16107724912)) (node (lf 88521357631641) (lf 103367511432038939215151174) (lf 3506487) (lf 88521357631641)) (node (lf 12819226791) (lf 7181475939) (lf 3449251) (lf 12819226791))) (node (node (lf 1122313) (lf 1441187619047669792) (lf 9372026984762365821102) (lf 1597612)) (node (lf 7895918115861830975622) (lf 14027432133) (lf 141304358969569) (lf 2064463)) (node (lf 11342749859) (lf 48933972287513) (lf 3457353) (lf 11342749859)) (node (lf 3691405331) (lf 128108474179749) (lf 12214919222) (lf 3691405331))) (node (node (lf 1302673) (lf 55531042054213) (lf 1007699) (lf 109963377180726)) (node (lf 32437539397651) (lf 53331750363153) (lf 3482023) (lf 16644751446)) (node (lf 56628003282983) (lf 123709890978005) (lf 3424599) (lf 56628003282983)) (node (lf 93696104730989123407855654) (lf 1071984270166769830) (lf 17046757502) (lf 93696104730989123407855654))) (node (node (lf 1220629) (lf 98531217821735768159698950) (lf 8523800631) (lf 123158187999296)) (node (lf 14966579351) (lf 1744981) (lf 3490073) (lf 16913317990)) (node (lf 26940786663433) (lf 123710025162911) (lf 3359079) (lf 26940786663433)) (node (lf 11585104751532957909018) (lf 136905372803303) (lf 11544002588) (lf 11585104751532957909018)))) (node (node (node (lf 13221568645) (lf 69823216705567) (lf 132507057823917) (lf 117659019165736)) (node (lf 47830836387863) (lf 12175328519692063703106) (lf 69827243663455) (lf 17046683715)) (node (lf 8265006124671624773784) (lf 122060220809414) (lf 3375425) (lf 8265006124671624773784)) (node (lf 35737416622121) (lf 15772459235) (lf 3359103) (lf 35737416622121))) (node (node (lf 40133852274697) (lf 17248559295) (lf 13577312605488510992464) (lf 14228488276)) (node (lf 84628054252200188107210772) (lf 663631) (lf 141304224751809) (lf 117661971955796)) (node (lf 11611218085) (lf 14967087323) (lf 3244363) (lf 11611218085)) (node (lf 1466531) (lf 1062975421309026468) (lf 1695879) (lf 1466531))) (node (node (lf 1433759) (lf 117111747322053) (lf 679987) (lf 125356540198966)) (node (lf 10478164982626875818004) (lf 101553901283135817486237712) (lf 3244301) (lf 126458870415456)) (node (lf 88859811084653856798556166) (lf 123709890928797) (lf 3375457) (lf 88859811084653856798556166)) (node (lf 104465887019174) (lf 57731273498697) (lf 102264782405656) (lf 104465887019174))) (node (node (lf 46731190509573) (lf 8486466157489704943750) (lf 17181909224) (lf 16644571200)) (node (lf 35736342749213) (lf 102762089264516544363790356) (lf 3391773) (lf 139654083887216)) (node (lf 89464347826477860678582280) (lf 53332690018385) (lf 3539303) (lf 89464347826477860678582280)) (node (lf 2072763) (lf 136905372803301) (lf 116558702215196) (lf 2072763))))) (node (node (node (node (lf 1335429) (lf 2072733) (lf 136905372803273) (lf 131951865233436)) (node (lf 10537345173) (lf 99135754527527676485877828) (lf 8523833435) (lf 14227767363)) (node (lf 53328528777241) (lf 117112149942421) (lf 3424553) (lf 53328528777241)) (node (lf 1044928033423917192) (lf 12986944728738332016672) (lf 3457393) (lf 1044928033423917192))) (node (node (lf 188423) (lf 140200551833775) (lf 69826572574827) (lf 16644374568)) (node (lf 100615582834835) (lf 1925315) (lf 14093884494345342271550) (lf 125357748158536)) (node (lf 11208532131) (lf 48934106603593) (lf 3522881) (lf 11208532131)) (node (lf 62126769446929) (lf 8634112179769926238370) (lf 3506559) (lf 62126769446929))) (node (node (lf 92919001391241) (lf 1614019) (lf 1007733) (lf 2031788)) (node (lf 720660063086346376) (lf 1695943) (lf 3187075) (lf 16644735060)) (node (lf 15369347237) (lf 9224371956933029675162) (lf 3391829) (lf 15369347237)) (node (lf 1466533) (lf 108203214755541699262988326) (lf 15436144742) (lf 1466533))) (node (node (lf 14026940553) (lf 125908377182341) (lf 1859795) (lf 139650191573046)) (node (lf 86441664369572614550798358) (lf 5704933395) (lf 3211543) (lf 126459138850916)) (node (lf 127005875364007) (lf 69825498701915) (lf 3514795) (lf 127005875364007)) (node (lf 35737953558569) (lf 62129454227529) (lf 123155503644696) (lf 35737953558569)))) (node (node (node (lf 1335443) (lf 69823350956091) (lf 8855486620552901755048) (lf 11544100904)) (node (lf 14295474325) (lf 128106595147973) (lf 17114816731) (lf 15033172035)) (node (lf 53328528744465) (lf 990909030104334484) (lf 3408183) (lf 53328528744465)) (node (lf 8707655931444491223180) (lf 141302345474209) (lf 3391859) (lf 8707655931444491223180))) (node (node (lf 1237127) (lf 1581121) (lf 69826572574767) (lf 12483657786)) (node (lf 118209782145171) (lf 6241787981) (lf 1148555359906676926) (lf 139651399532616)) (node (lf 1351717) (lf 48934106505241) (lf 3342663) (lf 1351717)) (node (lf 1466419) (lf 107598678076773038304280612) (lf 1409031) (lf 1466419))) (node (node (lf 7379454313395251101828) (lf 1613893) (lf 974931) (lf 105565330604086)) (node (lf 87971199107208) (lf 62127843418185) (lf 3252619) (lf 125358687682646)) (node (lf 30239321546787) (lf 53332555767837) (lf 3539285) (lf 30239321546787)) (node (lf 31339772796967) (lf 1071984270166999238) (lf 2064391) (lf 31339772796967))) (node (node (lf 10134659219) (lf 1630279) (lf 7852564565) (lf 109964048269376)) (node (lf 10671579287) (lf 14295916691) (lf 3408153) (lf 139653278580836)) (node (lf 1384489) (lf 69825364451415) (lf 3424613) (lf 1384489)) (node (lf 34638576115739) (lf 132506789404901) (lf 16912678936) (lf 34638576115739)))) (node (node (node (lf 1089541) (lf 34638576148511) (lf 62129722712165) (lf 109962437656616)) (node (lf 30238247673875) (lf 1044945627757707400) (lf 17249050875) (lf 2031811)) (node (lf 123705863954585) (lf 103367511432038939215151126) (lf 3522871) (lf 123705863954585)) (node (lf 16040452263) (lf 6778806307) (lf 3187075) (lf 16040452263))) (node (node (lf 22541666164741) (lf 1441187619047604256) (lf 1974385) (lf 13423181896)) (node (lf 7896026205551422750854) (lf 14832738501) (lf 141304358969537) (lf 2064591)) (node (lf 125905424130211) (lf 53332287234073) (lf 3490121) (lf 125905424130211)) (node (lf 3959840787) (lf 1062977070778040516) (lf 12886007872) (lf 3959840787))) (node (node (lf 1433745) (lf 55530236715013) (lf 1007667) (lf 116560447045686)) (node (lf 50031738724379) (lf 62127843385361) (lf 3514795) (lf 16913186902)) (node (lf 56628540153895) (lf 139103053766869) (lf 3473751) (lf 56628540153895)) (node (lf 93696104730989123407855638) (lf 1071983720075411622) (lf 85772107743256) (lf 93696104730989123407855638))) (node (node (lf 46731190509587) (lf 127008023060679) (lf 7986798679) (lf 125357211287616)) (node (lf 14966841503) (lf 46734814781461) (lf 3522841) (lf 139653412798566)) (node (lf 89462576903014139050622984) (lf 140202699612375) (lf 3424615) (lf 89462576903014139050622984)) (node (lf 12819325099) (lf 136904835915977) (lf 100066027552796) (lf 12819325099)))) (node (node (node (lf 13221601413) (lf 69823216672815) (lf 139104127590573) (lf 123156577386536)) (node (lf 47832447000599) (lf 1679555) (lf 14093884496544902529118) (lf 17047249022)) (node (lf 8265006124671624773776) (lf 122060220809366) (lf 3408193) (lf 8265006124671624773776)) (node (lf 62125695688745) (lf 15369789603) (lf 3383707) (lf 62125695688745))) (node (node (lf 40134926016521) (lf 17248559265) (lf 13577312605488510992432) (lf 14362706006)) (node (lf 84628054252196339615170568) (lf 647239) (lf 141303956250849) (lf 123159530176596)) (node (lf 95119098552453) (lf 14832853203) (lf 3342667) (lf 95119098552453)) (node (lf 1466515) (lf 1892455) (lf 14227767303) (lf 1466515))) (node (node (lf 927837191354318982) (lf 125908377215173) (lf 111830139851395718072385586) (lf 126456051843126)) (node (lf 10478164982626875768844) (lf 8855446076609906966672) (lf 3162383) (lf 131956428636256)) (node (lf 100616656707747) (lf 139103053717661) (lf 3408225) (lf 100616656707747)) (node (lf 104465887019158) (lf 57731273498665) (lf 105563317338136) (lf 104465887019158))) (node (node (lf 10268876947) (lf 1646665) (lf 17181909224) (lf 16913006656)) (node (lf 35736342749209) (lf 102762974726248130400632852) (lf 3522845) (lf 2064632)) (node (lf 89464347826477860678565896) (lf 12986944728738600517712) (lf 3285391) (lf 89464347826477860678565896)) (node (lf 1581229) (lf 132506789388457) (lf 117658213859356) (lf 1581229))))))
set_option maxRecDepth 524288 in
private def p1954953 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ca0b5c03102d505a6018816882db00c40b642c985920de2135c24704d50b2e1658434874f09341d3427d849209f213cc24904f109ee124827a80e300bc03844d188560e4c1e144c984ee0f3a000c4c900011336294851a88f7167c28c429d81b2000426684f8831b063414e84d10a150dd605881de867f0dc41b7874a847f08fc17d40ab81560dd419142f784ee0c8a11fc45905ee0ec2118c2e305fd061e0ef81dd0152061a114c33f067a0c72113c46b03c1060e113822900bd047622782fe822f0b8c18c40f98036031a076c095063d038e04a8363063d02862698554809b0c8419182f106f1005e07680e904621abc00b80a10dca045c2f8832f066a0132050c3310656013636587270db1005e2ea8231009a03ac07480ed00ca028400b80e3009e006c11f847b0db20c7c077c46b0395038e05080170e0203ac074848303020fe40f180c58dee11e433340a38db211ec33340a18d020804381404d80ca0064062804c802f08c407480ed00ca03e401a85d5002e1b9408b85f1009a006400d81cb035e11ac0dc81bb0cce19ac0f4820d063e1b6404f87b70e9e030200bc22f06f6005c08e82070e05005e11886af01d203b4071806501f2175405c80c5022a1834077862b009e005c00d801d0ba61a7435c87c503961b2c0d7846b037206ec1a7831f0cce19ac36c81e7041a08d428e85250b3e159c286856503aa075c1c481530142028c16a805281df031438085d50d3e010c241818301dd08c61188700847f1cac333423184621a0411f848089b7136c3db42318f16192c3e586670c561aec2f880e901da03e42418291080e0c8c37e86d9034a08c40fc866a8f9f08bc3e646bb845e1e4402e85d50d76046c3e6c4830902101c26247cb81d203ac39547c981821ddc11d47c789761202145c2d50515160e0f081df032a160a3e2c1cb08d60c323e1c56107111f06206804b052d1efe21284ca846307a410681b104621c443db47bd88aa0bfa3ddc09b012e1c222c6c2550b191ee60af87488f6f027c23d81d68f6b09c41e347b3897e120227bc3370f3513c62ca84f089b3136427b44e189c2014a3d8c2710f5f0e4c1e047ad8a42144411e450987ee11f226ac4d50a111eae02985410b2e137a3d4c70b02fd141e2ca85068efb01ec3be47a78416077a3d2c73f07111e8e25c870c8f4305fc11c870b8e16141a3cfc2d302220a3411c879d8e1614ca3cdc2d307111e6605781e08a7b14f414e4797820a08d23cac73b0f051e4e284858909e51e46102864a8f1f081c306458d87260eb22bfc39305c611dc180857f0a8a167c2c6478d815a0c823c5c40d09051e2612a83e707651e1e199811101791e161a787838662095417e4781815a077a3bec1070ef91dfe19a877d8082030a3bdc15f03b908560a9821503a913d62b384f48ef307840ee8095041602f411887778e1613c23bac1b903c1046e08b811a8ee70fb4169828a8ee302b40f0476f873609dc1f983d2860b0fdc182423d88f2055c0ea4209847a07dc104471b88ae114438d45518b3e15421b9c37305e20c7229cc211046506a60d4805e898f131c29c829c8edb10ac1b4844c894f069c16c844287f709f41fd8278860b09dc3af846707a5048623a821108560f8c182411d823a015409044a585c60c5a226c4a7089a12923b5c48903e51da62288457094515262ca8548872303a41c8476788ea08640eb443d885610f229dc53b05390d7e1af853f85d60c2a275c4eb053a1346268853e8ecb0da42514225844a077a3b1c40708f91d860c481270315061e0b0805e826f04dc0c3441f828e107c1dc44fd8b3613f23afc27706410e461c8811e8ebb057c0e181e08eb700543acc24704920a5a2b8c5710b12152a2c1c0eb00bd13fe26c84fe8adb160c15ac59b0ad909b614c8297056a09b2269c4d30ac11cee1c485478e76151a077c0ef03951d5e20084828d131a2400a457f85c611bc22f456f8b2a15ba281c57f0a051c6e38d82328eab167411b47538e6a15723a8c0950ea20762282c70f0a091d4605e874f8a1a167c276474d885a10943a5c053053a13842cc853a8e9307740f080f30169136e26d850c8e8f093c186474586ba0c2a3a1c3fd08fd1d061f8847e8e7f149439ec5670ac90ed61da830c8e77166c2af473985d60c8238dc4a10b3b1c6c2ce45778b2a15da28bc4d90a2d1cde1a7810b07051cd62cf859c8e6707b411c473189320c2a26dc4db0e5f147411a472d8aee16542d1472b8372077a24bc48b08d90f2e1e5849708d903be0df81bd002901c6077807101651ca6082823a8e4f0bac18f47258b4614462ca85108e4706e40b181dd07a60f541d0819908691c8618b871f8b4616542aa471d85da11b238dc59f0a391c66175831c81030204177830a8237046c02f47178a5e139602984d109c915361fe854c883b10740a383b88a9b10741dc44d789ae153238ac56b0aeb167c2ba4713840a18da388c51d0e1f167c286470d881211fa385c5950a411c2600080530992166427044dd81be0374028c05101aa1374267c001099b133c26647078b1215c2293c4d90a4d1c162cd85468457015402b822a8997000414e84cd0b2614f2153c2a70029028e27084e30996133c26484e90002053c051430582ae079c1e1845b03a90bf617e844b0609056e0ad842d07850d4616883510711) (q (ReplayFast.packedGroup 6 0x13ee16182c1093d086e244821b076710bc2504191872a0ecc12c853480a30144269862882bb108c1e840d9891211d410681b1046a1474387847b0e6a0de40ea876b03ea024c25184a1012e026c0c88125067603640ae850309f5134e102860e82f3106429e411d840e17ca049c20f0d11014608e80930d9217bc33486ff00a21bec2e2867f02f2120217cc4ef01bd05e60f681790d5a12cc25f87030dc6083c08882350a4213c426980de82f3101c24140518cca19a436484810bde1d8c38184b7096a19fc37181ed034a044411d82f90d5a01443ab86ec80a319fc028807b01bf182c101864880a306940f6811104761484283833309e20fa434e803b006e149439e851f09fa06e434c85cf0ef205340bc81310c92080c305834f01ba0d4402880de8ec71d8c0d285c68ecf1ab43b2c2d30f291d8e2f785c50cfe07b410782330c2a148437a84f10a0e172c3568041066a0fb434e409381261d3a1cac417072a0eba3acc427082e10fa10ec21d09451d3e10286468e4f11cc36a409381261ae235dc20f0f2d1ae6102863c816302c419046b384de108c1e744c7898e1502277c07b069e134c27787050f05024e04984808d3f122410785da8d3b06e40bf817d025e05340e581e100ea025405f40b583ba0784079806f01691a6e08881050c011a5e0f681a502220be411c40938972024c10286448127024c31746918e7a0e0a317c2050c5d024e08e80930d2115b62b6843e816302c4164831c8b171cf42c54695866601ec1a782fe8d2312f428440938ba6024c316468f83be07840ca816a8d1b12242ed468587360fc41dc465387e2120a049c1ed034a12ec34281b90906194c097866703960444199820700ea19b43bc852109e21e1c04a81df032a05ac00780070125194e1ec81b903da069425884bb0ca6082c10781dd0dca0534088817909aa148c11d4653837207b40d284b10976194c28e85210e6a13c42838179029a078404a868d0d121b943c3807b0f1d1a3636e878700f6081c302468989120802342c1a50976199c088866d05f2172c389466d83da08ea333c2050c810be6292873d0a4214cc27881ed05f1194e0f682328c5b081431642cb879e0f4c0cb82ca8c6b09dc1cd876f079e065c16581690826049c1dc4631893e1c7c18a4415882a108c21f46158912083c119859d0401175e1698331040e175c1a7810b0f4a08da2edc4730ec9174e10285da8b970fdc241420188e210ac250411d823a08042e3c67f0b8b07fc32445c180f6182a2d6c36706da1d2a087c03b021e030a2cdc04107da05fa285c1eb018602f401d850a840304741008509840a18c2182c4bd0c61047608e86470b76047608e86690c9208340d885ef0d92166c18282030c16041403d87970a3a148438784f1047a1dfc37a85090d59167e02081a507da1e7a182c20d036217bc35a86990b36080c305810500f61e5c28e851f0a421c3c38284f10f6e08f43bf86d70dea1ab41fb83048b2f0b443a5411d840a081c317859b0b2e176c25884bb0bea18f42d6811c8b2f166c2ed820d036217d431e81050f2e01ec2d6851d0b2e1c3c2cf42f982220be22dec46706390be6199804107da0b4c3bf828d05f20e222dac107069e0ccc2da84d2823b08340d881050f2e147428f85210a4a1c3c38284f10e7a04722ddc2050dfd0c162dd8333060a1b8a2ddc277018602f401a80370076025414b85b70ebe093c0ea82e1088a0c0208ec07b018602f401b803b0b760d3c1c482fd057a09042db811d03a916ee34786b30dca16dc2c845b980820cdc3b945b782a616da08ec44502390a7619d829c8b6f053c28545b585a613c43e145b1857e1c5c13a45ad8c8e192431785db036208343cb83350666147431b86410e1e12ec2cfc23d08fa0fdc3214305896a0c14381459b83ce07a42ec459987e20e6c1dd83b9057209a22cbc597041a18ba2cbc2350a4213c406180410c6d165625c859387ea11f2182c47506f2075404a814d0609164623a81d4886710cc1e7458f873a11b200ac5cb002916262e885888b0f17342c3457f8b6a15fa2bcc5b70af1159e2e086888acb17142b345598b8e15922aac5d50ab114ee2d685548a6f16c429d43fb8b7614da163c2c707f50aae2de82aa849300cc124427d858e09f213cc2c704f109ee163827a84eb0afc13a4273857e09ca13ac24304e909ce1218272855716e4155401380260aaa004c0090555004600882aa802b1a5400a45898d3600522c3c697002915fe32980148af319b400a45678d1a00522b2c6910029156634f80148aab185400a453b8c6a005229bc68500290a9615280148493092400a424b8496005214fc29f0029091e1238014849b093400a44e98b2613a2296c5930a5914d62cc853a8003166400040538b2e014a22fc59508bd14ce2ca853289bf166c26f40e78ace039a294c5670ab1146e2b385368a3316242c3450d8b1215e2280c5890a69117e2c8845e89bf163c22f40e78a02039a029c4df00a5138e27180528a17009c3dd44f988de15fa269c3310ef909b63ac826c886b11bc3c4415b88f2056a1fdc24907f50e46034839086f306c43b3415d8052057216ec2bd05b909d6015827484e700ac13942db857a0b6a052c02701490b7e25f876284d3091c134404f805a013a162c2c505bd02d601780b4816f00bc05b40b3805e) (ReplayFast.packedGroup 6 0x1ee608881ed0f7105ae0e1816503c100660658019019d001e003816a8f33070c12445b5838a1e621bfc5b506fd18c6011824a8a7309c4239832b06d214e422984590c611ee6020833701851dfe245849304410eb622c83ac87df02a406740e981a203a406643b387de0eca22dc23d02ae116c1e1455b88ae1eda2abc59d0205117607a80b283b311e404f832f04e2155c18c845d08b207643bf83c68aaf11e42ad85570a2e14340ec845b078d1ec60d984e089b304442ed80c109b216a23d7c4a30ea60e0a3d5c2eb0e321ce42b880f506161ea619e82c888fb12fc23e47a5811e1d12282c17d0a0a076a3cfc52104651e56259847e8e1b12cc386478f8806120a3c4c3f909051d0e25f874289df08440f384ef0856069438d40a181420dfa2a5c36b06ca1d2a1b7c50d0a950ba6174836f08e610ac13886308f0f0f8c21684408ecf10bc213874a8ecb08d43bb80c0887b0b4c1f0843c8ec71024241475180ea1dca146c763051909461288286842710ac109815504021cb41e44733815a1e34191846b095a077a050c0a106291c861fa84828e2f0f6c238842b0f5d13461ed84d08e0f11cc21587b08cdb04440d2866c86a702343e2431b86a60c6a348c2d3070d15c6190831d01ea01bc05945158a2a144429485a30ae118be39f838686eb0c8c190804d08d603dc1ba43b783ba078410580950e421132134c68504d20eda2dac54705f5167e171831482f3105c0bc459b85d60c222cbc2d90b2d162e19681030a3a154439a8571862e11542ed4269804609a20b9c3dd072605ca2b1c73f0471154e16983ed0881151619883888a03044439941738aa6155c15a85010a1a0ec41448173078d14e61e0857b0aee14a42d18315093f115424f452b89ae145227ac57105f513be0d282110f5a14e2276c4b90e850b9e1a782d30662042c1734439837a1ee2083c10701790e0611e871104710d4e294857a8673100c23f42e78712162c22142cd8962120211dc499090108c619b859e844f14042b1422583da06942cd41a98c5e19a2090c1cb0f8a06fc0de812083231ea411d415188d60c2a090c267048d026e28c852280a312d4240403b835a06a2000c48100a218a420686ad08061bb412a83f90dea0cd401d86fb000201ec1ec84c3096a19fc38181050c9211bc1c986b50d32173c0fc8669041e024c24485a90b42149c2668705056a08dc18082fd075a06840d3845d06720d4c20b81f501a61d2a028c03b0df600041ec8481098612d433f870300a21ab41fb84010dea1bb40f68105034a0e4c21581210cca11bc23880510d5a01ec04d8191012a02ec39480350726147428f85230aea0ad428c83c1088209bc1668151049e0a52090c47102ae0844090419183721cac0f0820b029a048611c83c30a1a148a04dc4710856069427684f10e1e15d42908121078608e4332814d041606e40ee405183da1de427885210e5100ee3d98001800200ec37d84090c5207b433f84c1090100ee00080510dda100c01d405180021b8c1a78107066601ec3b286ad081a00ee3c4862880031b8c1a78107066601ec04d86ed000218a4204840d0ece1bea000c3d90dc600ec332809b0dda11bc27786ad080e1bec1fb86f5020e0ccc1a7807b00021a542a4856107060d8c2a784d9017a02541c480c30a961c1c2a2857502de0bd405c85d1032211c423b87030dae0c7c235822500a10646166803507260544127829504de09f41e3831f029a089a0a8c39307620eb40b98439078500061c9846f06661ad434c85cf05c2113c17282e705c61b5c118857b0ae600041d883ad026604c420c8417099500061c9846f04b609640a882730a560004098819082a30f1c1e081510f7d08c627a873d017a038c1c1409b81361b8a01dc6e3069e041c03d878700761bb404dc3fd0802100c37d86ad0b6a18a201dc07b0dc6041c1a7878706660f6435a85cf08de0e0431484ef0d5a101c1fb86fb0dea0e4c23c815700761a5411882e108ba1b5c3a8815708f20e4c190831f04de0d8c1e386910af500ee0ab84790a8a153c2ba84d902b60f1c05e803b013e026c38b827287031e1c19985d1081210341fc86fb0d5a09ec16987830a9e152426c8561017a0e0404a809f06c60c8c36b4787866607ac3c386288f1307b42e347878812103420186fb0d5a1d94376477f8a1a144a3bec30b004209aa03cc03700f2030a384c457094102760e181c5048d026604e80990e1106ce0d981b50001127e2398369093d05de0dc80c10186025403a81e10ee605340978176832f0f4c1e78169832e05a23bcc1ed00f604143bf47738372072a3b1c5010a951ca60d287288c9f07ac0f6864e84630ca411840fb81a603ec06e474d888610fc16c82d10e99107603a830087670e6c20e41b7836e0b9c26f42158362085210bc1b10136085a10fc535043e0ecc3a545b7836208f2218c431094115fe0df857e872f0e5c3b1439583aa16dc0eb417f806e04cc0bf4217842e075a0c8c3950322106429a476f8f560b6a110c6b70026002400885888207044411a403b8076040c061421f8442087c270476382620eba31ac03b021a030a2e2c10b046910a600084cf09c210a429e434b86960e0a012c027004a0302157c2bd05861102156c2af055a0bf2281c205040e17d21f9c24b049a11b210ec3f30c69039624480e50439))) (q (ReplayFast.packedGroup 6 0xe0e36b869f0cd108fe12a82b50e0a08fc3c1410182020e0a346c3830aba1cd434f81a9018f07e4323401b80aa03ac063801b009d129603f808b0b0d052e101864681f308140fe81a9041e03e404a863f06d21a3438f84a481f307f410287730eea1cac0b38165045a052c07580f8902f1c0c31ec6d706d21a7c2d38529094a18f2030c06100bd09a61f882688b3b17142ce869e902b04642c14813826a05042c34811839605043ed480f890612041fa84c4901b058c0dc83a3026a064a1afc08f06bd1af636584730d791fce00787f29017183423985fe87e7020c04883f28e4f1c9c38048098e06201e23a8664900b1bf423986d2900711c437a480185d60224068830d003a1f6a3ffc70308e61b5a0c1c7dd0306061a09bc15f026d1ff602b811e8ff71fec19283310d451fee35e832b0d410126024805e8aa706942a9438d889e111412a833105f50316062847108ea197a051c0a308ea11cc32c41818f1202b43c58483090209ec3c6832308d60e343b88181019d1fae1fc840d04f50f363b883cd0f19164e25f859287cb1fac23884730da10f5e2f884710bd10b1e1eb82c707a10d561aa83e48f33123c13283ba838b07143cc43e586b20f94004801104921c62133c59b04cb099c13287f985561fde0088013048d1fd61cf846c8fe705941514033805e00cc19047eb8dee11dc36c44b5896212d437147e78d9612c4364462f822218bc11a463b88ee1b5a059c2eb01660c8222ec45d0639058631d8160884318ec21043e58c760f921bac63b06e900ee31d803a801318ec00440118c760042009c63b0025060e31d8182830f18ec0c345838c76160a026c63b0099046e31d811a8e4718ec391405f8c76017a0c4c0bd01c61a42010c30900420c2a033c06700d606223d8c3f907ee185a3cac26f0e71135626a817a8f2716541fb86a88f0f1b5c29f86c88eff07040f046b78de61024378451586d2145231dc6b7040a18ea04dc09b047116360d381a1082e10642c6476784e20c521dac1a504650486046848302420ed409d81490e9b0bbc125409b81361102394c3fd09051b9e10685c48b7b16f41eb46db82ae074a10cc1b1043115b60a6877089931b9c39486da82c303cc0b0805e88a30fdc26443af8ada0eba0edc45703a9074e0ed845103a502fe020833502fa1e4c05f429b82ca077214ac29b052a0fdc13e4707886e0a2c1f386208843106c210467b8a721bd233ac6750cf619bc34085390cf1108621080128b23187c30b861d0b22188a145c28b07d20fb4353428b8dd20fac354403f807e0a2a2c8c6250a7218aa10cc2190b2115b6215856c8aff06f42bf463587b2120a2d8c4c50901082624080510392022c043807f03721f7410481f9092a05941d1819381e607740968193045912561f982a7054a1252104c53702ca0e8c0ee8209025911fe3f2847e8b5b04e40a285888b171da411e40b385d61c642b880f50fb60014059415d829a057210fc475043d0c5e192831681b307a406c44fb88e6162a118c1ed0461087e27d821e855f0abc3a6456f88de15ba214c2c308510e560f58394842711c4109458b86d2162a18cc4770631095e12082568b2f11cc3f3454b85861d9a15ec2bd0b2d11e6160854a88b711e422d4099804e026219fc2c1067d0e060f383808b1b0b042d642e9890e0ba22c1c7dd0b05005e03280168873003421c419f833e1e1a1edc3db0e0d07660f581d88ae70f742c6456b81721faa219c3f50f2900ae01585b087430e84219451b89221dfa163c033058d09f6019827c84f700cc13d403783d202fc31a80370f61135e1c9846f05c609c41938255078e0dbe1b7830086330c9c13882e308de0e4c1ee8255076215ac2b985510a36135c18c82890602025401a807501991fc61fe86fc8fdf022c0a081ca816f03a405b474780ea1d1a00bc017023d041e04f832d020d1fb61fe86ee8e931e44381447d881211f20ecc15703b10f961aa8359002507661f281d88e531a9c29c86ce868707b439440f781ee0d0c16442a38fba1d22134c39b079e0b2c151841304d109e6019827882c307040b0822303b90a3614682fa8fd71fac240453987c210ac29c47eb8fae1f643b1850903d21fac31684c48fd712ec3eb4439801e10e23f4c24f077503c6078822c85ab0b5408983888f6b0f741c987b484af094c12b84ca8fcf0da42ed8455062903ce0f080f303b91f9600080de8fc700bc01881e28fc3174c2f7458d88de16323ecc48109621f642f740ef85de03bc3efc1350282092a3edc30d06160adc13547d989061e2c3ec81b90fb61f76017803103c11f6e3ee877307f212c424d827b0fb61b24000860b04060eda3edc08301221f6c2c447dd893604f41db47db8ef610e425687188fb312dc25887d78cca07a433f456f87ba0e4c12a85490ade1e0c1d887d580ea04bc0e5413f827e062a3bdc1c30ef51f4e101863c8fa3080c31f47cb841e1f160fe81a88f87081c2fb47bf83f606a23b6c6fb09621bf23b0c2070c0d15ee36484b90d890c5e1718316876f1924258864a862f11dc1b48317085605341db4317885611cc3dd83170aee02542d181df04161db2260c57b098212f437d457b8cf612e433f449f86160c240418246875f0e4c1ed83ae82db1d840b6431786d210ac3dd857b0aee14a42d1849f062d1eee1c983db0785) (q (ReplayFast.packedGroup 6 0xa40e9401f803e09aa02cc6270cfa079c331405587a60f3c0938168809f06ec24b404d884605341ea4039807205d40d981d4808b096c1d840358e1e1cd42c5402d8422083c3264017800e00ec00b40198fb6008c1864017800e00b42ea81b9011a072c380812104761f34149864a800f00b402c80070906120420487910989001e01686cb00b21b940228035000e194c02686ef08de120c407824907b20fd41fb82070db21bf4357860d05c60b4c12a834f0519001e016805900b600b437286cb00b2011424180850d1a1b6419280070c1a0d3c340810b002e18ac37b86350d5e017c04a872b01961dd400c8075029a065402784d700aa1bbc11683fd03fa16c2042c29104f5001e24186f7010e081c3b980070f9a16c409786d90d5e0ff418c86ee808b00b437286810d96016402286530dde11bc0268483101e09241fa83f7040e1b6437e86af0c1a0b8c169825502160d3c39d82fa809b1b9419283310db21abc13b868c808b00b437286cb00b2013404286d9064a00b402c80450d5e016e3c887cc808b00b4365862b0dca1a0402c804d008a01d404286d90c1a0d3c085848109061bdc31a805f012a1cac02d80cf0ffa05340fe84d70fda1312042c0ad0d1a1cac067827b0ffa07f43e64045805a1b94306834f0d02042c02c848109061bdc31a8773019a0344022812f012a0e4436c82e300be1abc20082950dde093c237839309e9013601680590dca1a040438207009a07ec10180cd0f9a19ac04a87fb102d017e13881170aa205cc2ae86ef0f361fc4241404d815a01140678085023201342c140598e0200b607c802d0f161e24241827b0902102434684c5040a19042048130807706e409681ad005d00b633e81b901f200ec0168043008e04b402c824902c6061c3ba80f302c2029c02f880d033104b60258043005a02340e5813502861d343ed405981f200ec02381b900b201fc05380698b06032a02cc0f90076012c13d868d0dc2012c0238043005a06e43fd86d50de60e1c2c3815f02c100ee0dc80f9035a00bc01d86e1037206b40a5802f811a03340e587ef005e04d43ef8247061900ee03480f9035a00c4096827d00b200ec37086d50de61bac36381b9062e1be201dc0590372102c01d826d0282062a096c0ad008a1a343ae81e480d31b8407c827b0d1a00c40d681b9026e01a426486d50de604b435083170d5104b629c86f880d306e40a181cb011601a40af877b073e064c0fb812c826f06b40dc81370076204c0c541ad80fe029c066403b807606b4054858307dd04de37983ff07b21bac36a83690d5604dc131807500fe0a5c04a80a9063600ec0f142978eea1d740a684d70acd098e07480cd00760254053831b03c705340c2812f0632165a09bc08b028203a4066803b012a0cac0c240698aca0fec40e855880b7033c3bf87fd03c501660258405026e0a6414b82630eb6027405380cf00d2160a018c02f0062016402d87e30efe08b21c3c6ab0d8e207c0d441318c12190a07cc0f90dc6199c07cc0c90372120c3ee848101f2203c262843707fa101c13d868d026202340e582930c910d2e0dc872b03ba0254195c14d06350a4e0fc814502721f6c17784948263120426087fb03720a4c36b836902621b2437a86ed0d5a0d3c2ff856f0ac104c62f985fd0c0a180c2fd881902e604c2149c7fb0372021c0fd8203035218f404a834a81f3032424084830372081c25c823b03fa03e426085f90ce20d3c14983f708020e1c33c8677062e19ca149c66f06560cc41698653049219dc339846f04aa0da4171837e8477081c0dc87dd0906023411d81fd03960c44185802305de092c09380f303ba08b43fe805701a20a4c02740f98192120425c8207090606e40fe81a90912083c07c83f708020e1c20e83690bb616a42d385270e7a164408582370bfe186c0d2857a8bff0c9439b45918bfa18144108606883b17fc30e4387890602b4346872b05221ff406740f9819207f40d4820f0912120425c82070b22194c12487fb10360da42ed85a10b4e1c1439e83870ff6081c2fe86030bf60b8c23780f904aa10722c8c20f091209ec34685910ff617fc1b485db0b4e14a439e8131070f042c39b83870af60b4c35041318bfa206409845ff841e1b4436985ff012606940858754865709ec33a868d0ce50c6e3da832b04e20c6a410c3170c0520560d286148d1b02b41ba46098c7e18dc29c8644869720540654249837202b4032837502d601fc0f2c08b0491052e0e286d506d21b1c0a5860902160d3c192868c838b06e4056806502d6129208ac09502d503de0fc8648808b02b41ba8065019a011413d40c98e9e1bfa003c0ad000e0dd403280cd008b01140e24065815a033406580650b0501761b3834a809b11ac0e2878c800f02b413d878d009a0c8c235805d00aa045407b80c903ca001c027436f85c609541b783da8ffb03ac3fe822c903f1a7c13885a70a5204c240ec5390029132626486e88b2f04d40a08566893b1cd42a886ad0dae09c42cb445388a612741e1417388de05ca27ac4f50761206e102863e82e709540b948198c0a09c42fd4049805a0122163c1630eea029c05681b901e607743ee81cb03fa04d40a0822d033309340cc82c68e3f07e411a810b0be9167e07e810909c504c61b4859e80ef0d3c3828785047e01dc03e8131099d) (ReplayFast.packedGroup 6 0x7f43324025804a049a0a4c10d09c1050e38787350432057425041418a06037a09dc20f023b06a407cc1fd01ed03c62f781ed0ec618a2031c7890de9009624d822f002e018c07880f90bde04740d4802501bd04b60fd860a823b126c117806301ed03e62f7822f03da18a43b184c508fd01760dc87dd0396052409d8495015e16d4179805d0e5503c603186fe81cf07e40d4406380c6199a039c2070c01018e08e8333022208140fe874f035212241078503069e00940f6860f0ec61e2c3c486450c6e190c3cd8753040100961a7807b041e044419980250f2d0176039819501e1014e2b58610804b0174292873d02220ccc029802480bb148429284f10e7a018c061405386da03e43d7855f0e0a04b2012c3330712017428e851f0a421cd438284f10666009407380c305fa04b4156824100a5016e0d9839480a70a1402d8052825b111c3de405385ba150c2a0853500a61214218411d802e174a08cc20f03fa1772080c4270a79016e250805b0945019e1a682d10711016e1b6854a805f0e741dc4017802e1c0c3c88017802e1b8c00b8666805706fc03f81ca802f009c00b80a50dfd005e0158027002e1d3c3c487a300ce016c046802f08d61cc4240402f811a04b401782ef01eb072c0a1881080b7012c20687c10532097402d40ed80ce0bac3c587190e721e3c07a82c905420d5c035c77d0b3500ae035802b004e0296240848308121312035c6ff005700ac35c40678fd6120a015c02b0a11016e162805700d605b4033402b8e9e009c0158331040a1e2c31b402b814a0844013874f0a0603b43d1821106261e2c241805b03fa08141ec836706da06a431b834f0216191431985af005503b602d820501d903e61b6810081cf0b0c160844c814b005c3164027804e1b8c0138666811313a40524027804e022433f40e38a7e0c3412f827b0e320c8407a87a88113009c284405f81c6128a013c0e70c52039c00b8027006b079c332402781ce0324013801701121994108805f01f2147436b81a306d200d207cc2110dae182c2ce871f0351017e00b866504220bac07c851d00be068a07cc5c50c15038607b81a88113032407380170cca02240fd81a90406084407c880f0c85022601380c901ce0bac01980890a7e1f3409080e11001039e26980c9002e039c08c81e70cb207f40d4802d040e1a7c2fb85a90216149c11b81a503690466073801703fa06a40168207040a18fc2ce85f481f3055c0c580ed86d218fa073c0c9004e034e0468481093214fa02fc70f006a038c36d40398ebe09dc0a04027804e19fc28480278192005c0138611007218a430d834f021608442d5861302ea189402f836306ce0db41b4861d09060f640fe81a90362122401586170f621d5c31186210d1211bc1c985a10b4a137c28682e10e2e09bc18e402b891206c4108833105a6078c2ae85690ac211ec39a85270a661dac10084a1043608dc20881a7043e00ac128405f8c3605d4312834f021608442d5861900b60c9419886170906172c3ab83d90c4618842158393089a16a42d385a50a4e1cf428683850e2e1eec139852f0b8a056c16c81d109ca039c06987c480b70d3c085805f0f5d00e60138629023a009e064816900b6009c36481e7042202e41a786990b9e068c1df803906c60db41b481730dae1f340c386ad04f61bb4198831d08de09540b082e10a560bea01cc21103ce00d42ae873706621f3435640278d7206b41b4836d05820d8c0f38211069e05d408c848307b2009c34985c90da61bc432987930dd20cc423780390a3a147c3878705047e03b43ea8782807311bc19881e7021608e407c819d09c613840158038804f042c10881e7069e069411c85250e7a078c08581e70422069411c85250e7a148c28c851d0e6a11ec387836909060f641b68367058202e40ed865307ee1a9c341875903fa009c0d4837d036212241bc81f50886035420c84eb0149076e1028642804f009c1b6836706a20e2416c82bd043e054c0ed41e386621e6a08cc1e70422055c0fe81a9023217120d6c1e70422171428e873500be128a02dc1690192005c32b805b06ce0db4332834f0216120425c8661034a07f40d4802d091219442d982370a3a149439a873d0d12128410d865f084e172c15e85450ca9016e00b866500b60d3c08581ad0cbe16543298661090619741fb846f0caa0cc416982550f5e11541bf41ad835a06d60ba8660835b042c0d2842b0eaa11320b4c1690333140c305417382e606b422b823c82d31f4c1038169019206641b487d1034606d41b6836303ce08441df80b90d32173c0c381fb0dda1f340d4846f0726058413d81b10912143c18e82e109bd06d621b85b0835b10ac1f1820102e61cb422d4199840e05a406481990347203c37a419983ce08440ab87bf0317122410c87250945061e39486fa82eb12e424041738a22168c289850d02ae0f8c229820082d3005c2fb8017040e199203bc07f011614ea01cc3eb00ee0954287853100720a220b0c39307be055c189823d0db606d404a80a50646139c13781b3078e1c54022c1330089052e39a870f029503b60d7846b01da075a0a5c27705ee050604a81d303ae053422b876909420d8c21185bc80c7018c1c44137834a158c34841278cce1b8a08cc711043103e60d181090471017e24487c480b707f40164027804e)))) (q (q (ReplayFast.packedGroup 6 0x113c22281a50f8e1b74016c5010a3e1c1434a8502805300a4403803680531bfc016802900ef1e24314402d803600a401681a9041e01da016c01b005200b403bc1ed086e04ca016c1fb003600a42e581b90416077c04a81dd029a00b40fc85f4805b07b40d2807b0d5a0fb405f4029900600da00dc01b02b211d424d8029018a198c3e387890b96196c30881fd0caa069401680eb0f8500a600d874f02b2046424d801b08e611c40fe81a9041e03cc0d28084803704640ac847508e2126c00d87270de6198c056877502c6189c06380aa8037056423a8665023205642398471093608bc03b811902b211c421b849b0052006a08cc15909360f5c2f6816102b217b424d85ef0f8e179c08c815d02b503ce10286430f12183a042c7c7045e00c40dc820701e6059c056878109060dd412487fd0109059e36886cd01d6059a0b0c7890bb105760d285d681d70d3c08582370e7e078a067c0c50f12184203bc0cf0f1201dc30e40cf87ca188c0c080a4815710dc00d8727038a1bca00dc22f015605bc00d40ab83720f943c080ad0ee206542408483045a131407580ab010b021406740c78052031a079c80b0c0a0196056816b0906019407983cc805305bc014801b8036172c356401b845e006c407415b87ae17b42e585e080c3096420c806082b300dc012874e829f051c0e3829282970cb426c41498386064a09dc20f0b390116237804481ff070c3f940538c9e014a07ec1c30535022613f8706803f0aec00f4063837215fa023c047030900e622c8302806f1bfc012c0370f1e0092014c1f90c85009601487c7004900a601c8028806b03fc0a440298df600a407b8037006a018c0d480930b52149c35d80de805303dc0d486fb0052018c01b4029806e1bb43c580930b4a14342d0842b091200dc01a802508de0e4c3dd81b700521ab424480930bde16942868717057e16a428b8527041e046c32486d7040606043058615046a19940d080fd06f202242cf412d8a2e1eda08dc2010e5a0f6a08bc645102a190a084c77901cb1ddc35d406d834a046a01bc0250f8e00dc01cc7b3004900de24d8035021218a403680e50266199437d81a505ea08cc29085070a6600dc37683f1073600e436b821d0d5a09a419a83ed00820894137812f0fd20a2201cc035046614742a8870f0652027c3db81170d661c6a01bc1a5006a08cc29085070a3a1cd423d870f0d32173c1f4817f006e00e40d484890362085c10c837903ea128c0a78097053900e609680378a4614640d283e90eb21484283803502fe13c428e870f0d6a1a642e7810500f61de43568039083200dc22b848703ae075429e8097029e133a01bc52109e2147439a870f0d6a1a642e780350942128c217836302961b5c194809f0f6e0dc401b40398a42141c1f4817f08de148c28c84f10a3e0ad428e87350e1e1ad434c8397087e108c217850b06521b5c01c846708a104ce37d81a50ca6172c356828b066a010408dc79f021b13c4283869c81cb1bec0d2820b041e08440d4866503761cac0ee86530b9602540a681fb0d5a0a2c2e080be80db01b42f740cb8d0a10541e8406d804a1bec35a86990b9e18a408483bf0936194c2e580cb0dda0a2c09d801b0cca03e40d481b10912069401a82330a3a147c291870f08f61cd415a85190eb2086410a837903e607d425084a3029e039419d806d021a10640c6410d886a110c09982d7059e10a201ec10d007a1f22084c629006a1bec37a8815023900d601a874f0dfe00d601287c7006a1f94241405983da18a201ac0c900b21e2401a4061875a0c0a01ac02500c200d202cc0c900b2018409d8109004a1f1c3c586ac821300943e386f5004a1f1c23e86fb0212122408e41098856009424183d90f1e1f1c10085a90b4216942d184cd056a143408486ed0d6a199423783930ae61eec0ad80f9082e10640e781590cd2117c3b582e503190166030822f00b2009401ac7c7006a18a2054c483090212fc20740618fc201840ae802501520324065c5cb0f8e1ab2054c1610de5012608d80cb01a202a402441678b961a8a03bc1b9015a01940b5807682bb00940ae822f0936059c37986ff058e07f440684a482cf1e240b0c7c70de90576012849b0192006e3e386f5045e09fc3e3815d02c2192407c814502721624053872b0eea006c0b3822c82c31f1c104415d84121dca079c08b00fe092a030c0c90fc2009424087c7097e01840c0878b0f1e1bec37686d70d5a11bc18c8327025e1d441b74061804a1f8424183d9090212fc3e383bf037204ec03086fb0c521bb43ab86ad04f603cc24480e081e7069421580250f8e1ad434c85cf040216842d385a50e0a14a42868519088203cc36b80650ee21e3403a814d05c20f0c1e482810506112418040f3834a0c9c13880f306e2084c0ae4109848609141e040f385c60c9c3b34061804a120c1ec8481097e1f1c1df81b906f60ea4237840f04fe173c34c86b50df618a40d286490406182c0b0806109a215b436b4061834a10ac24d822f00620584268814d02e205540ee80f3075e105c20c81090d1211340d4833f04460182084c5a90b4a149c28c8237088203f4084876e82c310ac2be85750aee149c2c085a3046e10fc22087590402042420c82db090e131a0aec27108560f841748441087e0f0415882d707321d2a0abc211005a) (q (ReplayFast.packedGroup 6 0x148c3d081370136094c1d5851906da0d9c253854a80cb1f1c00b405f8d42006c354405d8da61b7c09d8760809b005c00381fd03521f1c269820703da081432085f5027618fa01ec2eb0916070424b839b04f601ac1ad805e804f1f2c00b401f8262190200bc6ff093608bc00b80a5002e1b8c356801f000e02e424d8629004e03dc0d4820f007a202401286c90f5609bc13d808f0df60ecc324403d841e1ab40f686e30222126c11782350a4213c43dc807500b9009e00381ed002e1b8c07b804c802f007c3c7806f0d92007c003849b0c5207b400b88090cca084401382eb0e861bec27786f507361d0403287a50352182c01d803c80cb06ec03240278cca18a435682790dae076437a83f10736164c013401780de1b24356801f000e1d0c37d807b0352070403b801704f60e6c0328740802f0bac1b9801706b2088428d858e802f005c02f40778d5a01dc36b407b834a07b4107881504661bd429085230a0e14640294077865e1d0c37d83ed008206940f681fb021a182c290834280df006c3d986fa80db0bac01987390e3202c4057833d068a166c0108247013a1fd2035c2eb0066070413d80e30e721c64058806f067a124c2cd802108da0e7c123404980921a94024832d0d4501a61cc83c080cb0bac2368491002e0e2c1aa405f85d60dcc2c7826680b70f841f1861680af11d40a14053834a0e6c1f8804107da08940be812f029a032a01ec1050e5d00d611781e900a500a6127859a803f00a400380b9006a007c059827b00ee001c05c8029006a007c059827b0cca08bc3eb849b101200f44074055866e010427885330f721d1c144403d800e084417587b30f4a1bec30581a5020a08e428e864901ce00ee39a870f0912017c1bc401f85d6126c11781b900d2120c24087b30f4a1bec3058105007618a407a87890fd6024404186f50e3216242158363071604d43bd815f0b36082c00f826b089a0ae42d48527046e066c32480f900f6063a01dc48307b21ab40b78041015206940f68105037217440c88343025e14843b984f101f201d404880830176045424a40358d5a1bb4003822f0dae00d4314803b0cca1f5c0ab809f007a13ec371403d88fa1e2437d86f504e21c5c08d857d08ae04b201dc0350c521b5c356803b007a1b8a026c1a90706083c2ab403d8ec61bec3c4867a807700d431486d70d5a1bb401480070172126c117806b0f121bd413887170aee168c04980e0806b1ab400386d7065e126c3ff81ed008200ec3328211013e00d4371804d0a2a156a01ac6ad0dae076437a809f04220cbc24d87ff0b9e1a6435a86ed0b261bec0d2804107d607b4282815304661d9401e851d0a4200d4387850702fe016a01dc6ed0052019437186ad0dae126c3ff80df000e04441f5804103da0cbc02b820b046a13ec28e8095093a00ec02a405786d2001c08881b907d601040f6832f0e560d2c0ee80950076053402b80c080cb1ab400386d7065e1bb41f58029008207b40b780a90b261bec0d2810d0a4217441a1860b000e07b40b780b9090601941ec808500d902ae010849e811f06942dc879d0a01021610787be80f704ac0a4406b80d61e242c9862480d706e401880a90f6610e400a80ef01e900560488083002901a6025880f04f501963d980a90c0e03fc047835d0e8a1dcc18882ef0c6100ee00381ed017204bc01d87730c86024404180ff0a6d015e26a84f280ab06e439581e10416053411a870b02f5012e175871901620a8419e806a80930cdc19786cc8053012c02480290d92001c05c86ed0c521ab407882f90dc50136108809f0295012e025847109061e24361801b0d6d012e01286c880931ecc014402d813e1c3c016804d03a500ee00381050ee607e403a81a901ca030a014c6c900361bea011c023048d009e16583cf00aa104c342401788c6124424982650611001e06487e1000e126c117803b004e01240148016809302343e385d10c5203bc3c7830b009203441c784808093012c02187da804f1f8401d8007093608bc0b78049004e028c06988088093023424d87b30f8e174433286fb09de1bd432985cb0902192402b846b06160c343ed838f0091015e0a781ca80930074068403b80ca1ae4364400780ca012402b80070d8e00ec313400780ae0124032849b045e001c01d86290f8e08ea003c49b0c361b243c487c70d8611c400340578092019424d85e30bda17643c585e10bde1e8c3e385eb0f12179c07685e90a721792024c0c90fc205bc032849b045e012402b87c7004e08ec36182490d79015e03287e1009206e43ee849b0d921bd4046848303960fdc0a78648809306e43ee816f093608bc1df8471002e1f1c364808d0242072c054804900ae01a405380738b5a1922032c49b02b211c423a80650bda1c9c37981c50cc501960ac847508e611c400d849b045e01cc01880650e420f5c1f28481090612fc203827b0d1901960dc85eb0da6019437840738cc603143908660806f1b5c05685ee805b11d438787350e121eda014c475019d006e01b802d0052006c0128445089e11c43e3807301b6140a039c69b03b6172c3c486170c3e17cc19a82d30d2a0d3c39d402d805a00de3a78028805b006c0d28029004a1114227847103fa06a410780370f8e172c039802d0d4901ce01487c7003607f40d4820f03da042434b8072806f) (ReplayFast.packedGroup 6 0xd04236805f01261f6a028c11103d2037c36b4041815202bc062403f86ca0dac23b827107c20b4c0208553033e109423c82d5044e00fa020c3e10b0216142ba85330082033c028803f019900ee10280348043044c01040358076191c3248035076d038610285ac815b12d424040ab808604fa004c0ad015e02a406280088027004c02c407d85660ac4143404585de02aa01cc07d04b600e402240df841a06c426d40d381aa035c06940db836208340f387ad076901de03b822881b3120436340cb819605e2069c0cb099502660658098819f032c29a40cd81961382002c08d000a00643b940cb8d6a081431c408580ee0bac04280130619003e032800e80a30f8c028401b8172006a063c37b023d03161bd83608187130c09340898976049a007c0770112003c00640c180ee15c2025c04b0149006e0b7801a817f04a40ee402985d611b2001c0030051004e00180128047000c01140158006005205dc00301dd02de00183f28167000c09040b180060932057c003054902b600182a68157000c12540a980060a7a052c7330901028e02e806b0775015e2c482050a6d003622e8320801706c410683808007000c006800b0b9a015c0518579000e15542588588814717340068003001612f42c44053877e014a023c433008d005600a8046813f05ac023409d81fe011a04dc0fd008d025e2cc8046812b1e2402340938b96011a047c653008d02260cb8046810b0e84023407b82ca011a03bc277008d01be1d1804680db0efc207406b87e2011a034c3f9008d01961fb804680bf0efc1d3405d8736011a02cc3bf04f5015e24085cc80530bb4183802880a706e400780a70d1d011e0ed86f48067070c0af80470305006e3ec801a8053119c1778029049500163ed830d000a00ca009c26104ba1fda008c467074a005a004c2ab00260024008824704960c22028c42d02aa0f22026c4c1090100ce00e80328093142433f4041884a01a201ec0070d9600042f84035800e0c143234033816e0332017c20d0b6d007e24783468037007c00d8628804b106c017401b809a013c02080b90036009421c80550122020c2c440258f160bac240848300661fac01e87188037013c02680410036015c0d4803500ea04f410181cb035e199430586d7041a014a00dc04d009e0104332870d040601443c586fb0092182c37186ad066e009400d848306c61fac38c403581721e2c01a848280af07e40204055827a1dca029c7b70e221e5a027c0010d9101362dd80408093083407340418c8e00ec2588648807b12a4256877b03720fcc07a403b8902191a01ac4030fd602ca018c337031100b62308798805310841de402785e20ddc18f4001800e1d24064814109060b340004025820a199436b81070eee08d2010c2d90711007e166874e800f001c3a780070dfd005e010830904ba1fe200ac467074602aa003c0150f16005c0fe81a9000e081400a8483080e0fdc30781ed022d005e00b801509361f3a00bc7c7002a0b7c37d80f90352001c00a80170c92080c30586bb0a3a1cd404985cb0de9005e00a80070f16016200ac0150e9e005a00dc2d30c5d005600d8029002e126c3e380ed00521e3c00b80290f46001c00b802900361f1c02480270172126c117801f0d52201436986e90dbe0da408881fd0352122402e869f0f5e00d42d085a7069210e401882b50a5200540778773061e04bc12787890de20e4c1ee82710762112c18a401f802e00a4013800703fa06a438987c7009209e411780250ad6007c1df802d007a04ec01d86ce807b04440b780d90f8500ee16981110936028c244813b0f2e1ac434585c30cb218bc28e852500760d9c39a873d04ea12841a8852d020100b61fc822f0ad61b3432d802d0a3a1e5c281401f840a007a012c2790936081400f83f90e45006e0148017004a0ce425c801b0d7100960148027002e001c03287a300be07f40d4848900361b042df86870d7e1b140888337004a1e24361403b83620f9c169833709121e5c28e85210c5e1c3c23d87350a660d9c10c83790ed612841438097024a109c12b402587ce0b4c21582010b4e169439e85190d2210f42c684408037006c01284710f121bc2014c04d0052005c02080550c361f1c1758027000e02e424d835f007a013c2f981a9006a18443cb847500761472020c04d0052005c02084ed000e07b401380b909361f1c01e81a90912013c3d5827b07e20e6c20f864102061474290852300ae141c28c865500a61982027c06d0097194c13d403d8f8e0bac01e804f0f560e6c13d40418052005c2768007002e00a43e381ed004e126c02f81fd0352010436286bf034a0fb4169808f0222026c137842b04d21b0a020c1ed003601ba014c041000e005c013804d0f8e126c02a861b02ea0d7c2f986170c3e0cdc088862501120b4c02587970c5e148429283630a661cf438c879b04de0d24014828680970bac01a8483090206e402583cb081d015600d80250c4a11c42ca86228083005c0ba8007009a009c00b806503fa06a4145806b0e260d7c34d82eb03da010403b86df0c0e0cdc2e287650a4202543ca805480ef01041af869b03da02e424d81a50472148427885070cce0cdc047817704de1eaa035c28b03da017c03586c500df04243b0406b808207b400d81a50d8216fc34386bf0a02044419b82d30462))) (q (q (ReplayFast.packedGroup 5 0x1b9a005c093008e1ab437d81a501d5000e00180058076171a001c0070e9200ec2408003037a06fc02b8091011200140a84003811200ec24080050006023400a808100460c42001c03b00ca000c00d85ee8007022401d8481000a12cc0068019001e000c1758016800700ec04480030bde0cb436b4003801e1204009801d05de002c3b980910546118c05b8123000601d40a6803b0bde12cc0448111000e182c37686990eda18a436b863b0cda07b428e85210aea13c43dd80bd021e01e421680988017002c0428044803b003400c803b0112120400284b3001e005e236848d002e120c184826500d9004e00680f9011200ec2408005001e007400c82eb0a7e166c2368571091a004a00ec03b003a022200cc48f0e39004628e870f005e1992006c48108c2003c04484b1000a0064041808d016e00942cd800d017e120c2568719051e0162006c467001a01640088377004e01c400f402588c202242588005003202dc094808d011202d407c801d80a206a200cc4670615003e00781b90126009400e800b010a01140e48018803b06e400a87730122020c00e805700f602740ee802909561202012c04100ba028c035802504ca00b438e4015811a072a007c11d002a00ec2f7801b002a199431485ef03d6003a00ac089011a120401d80050102054405481ca801f05bc17a8089090212c425980050cca17bc37d8015022219b406f85210a4a1b5c3c384f10e7a0bac007807500621ab2044c0ad01121202055c0070e91022606180890092001c3814023810a008a01ac0ab006902a607080348007000c01a405580aa00d2012c025006902562a68034810b04e401a4077835600d2037c13d006901961018034809b1be402682cd0df5017e25884bd0be2001c2ef404d8dfa001c0264041828e00d2002c0050069007603780b08017051401a400983fe00d2002c0a9000e017c25981f903520014101801d0eda04441a4860b0686149439e84f70d5a1d5c08883490c160d0c292873d09ee1ab429185190a42141c28f84fd0d32173c0d281ed01721bb41f4817f00161dcc04980750122020c07d80dd0012035c06a8123055e133c065400b8cca014400582eb00ca030403b8084803b080c002805f015207e40ff84b3000e1db40d281a90bde182c046802b02160d4c3b981cb056e199423281bd018a079c373800b00820cf42918093003a146435680e901a2154c0638423045612ba002c62900be02a400d82030bde1e2c0598095011a0d4c02c80bb056e001406283770e3102a60ff867e80a317bc028866480bf051c09c8145040607240e3804105de017c06282b70619017e02082ef0552) (ReplayFast.packedGroup 4 0x1f401f400d834a042c1a781230b9e1a6403a846f001a0c9417182ff0a9e152429384ff0ac208dc06e80670042082c0f784dd0136096c0f884f8801b0fa423781a50246173c34c80b9006e1b5c04f81df03c202941c9820b029a09bc11b851d0a3e15d427e8705056a0f1406e803900c210940694001823a00040048049015612c42f78009009202ac25880030d92002402480ab096212cc37d80110016021c03a80890c160d3c085800f001a18a43c586ad03c6151c3c2400f801601fc03980030dda1d5c04b80db001d0046000800b0116017c2f74001800202e400180090076004c338400180020012005c0090076002c37680110092010407c8773039606a4047803b08d2025437d80db0cc9005602480030027013c2f740118016003e01d86ed00761e3c314400b8092001c001800b0fce0362005c049001e0044009800b00761992005c16f000e02240dc87490ee6019401d81990152014c05387a70015004e00087e0802300ec314803b001e0154332400f8092000404480ab001a019407c803b035217bc10681990c520d3c085806f0f161c34026802b03961ab407581bd06620f9c3cd819b0b1215742af8035008615d438282b500d206141c683930ae6053421d83c2801b079c05581cd011203e401d8065035208340cc800b0022)) (q (ReplayFast.packedGroup 2 0x18c006806f0076002402480070e9219940c1807700661622006c00d097a12c40558048801b0004005808b00c601fc043800301121b24332858900e61a642e7860b0c52002407c834f009206a4055810b09661bec0d2800d0dda1d5c04b804b0d5a016c31d87fb0dae078c16982e704e20b8c2b080a10a66) (ReplayFast.packedGroup 1 0x19212040008003000e00f40024007800212dc258801480030004005808b00fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1954953 : (runProg 6 (evenMask 217) (s1954953,get4 s1954953 0) p1954953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h22 h60 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1954953 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 (R u90 Z1539 90) 94),Z2687,Z3973⟩,⟨Z470,Z1819,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4078⟩,⟨Z768,Z2141,Z3465,(R Z4166 u60 60)⟩,⟨Z1006,Z2457,Z3826,Z1006⟩⟩,⟨⟨(R u65 Z70 65),Z1572,Z2798,Z3993⟩,⟨Z509,(R u101 Z1891 101),(R Z3233 u64 64),Z4105⟩,⟨Z810,(R (R Z2220 u108 108) u123 123),Z3616,Z810⟩,⟨Z1191,(R u121 Z2525 121),Z3882,Z1191⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1666 1) 37),(R Z2884 u64 64),(R Z4010 u22 22)⟩,⟨Z571,(R u37 (R u7 Z1973 7) 37),Z3308,Z4134⟩,⟨(R u90 Z904 90),(R u101 Z2310 101),Z3689,(R u90 Z904 90)⟩,⟨(R u121 Z1274 121),Z2615,Z3922,(R u121 Z1274 121)⟩⟩,⟨⟨Z334,Z1753,(R u121 Z2939 121),Z4046⟩,⟨(R u94 Z694 94),Z2064,Z3384,(R Z4150 u60 60)⟩,⟨Z948,Z2379,Z3760,Z948⟩,⟨(R (R Z1391 u92 92) u123 123),Z2653,Z3948,(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u94 Z1550 94),Z2691,(R Z3977 u60 60)⟩,⟨Z479,Z1842,(R u57 Z3118 57),Z4086⟩,⟨Z772,(R (R Z2164 u108 108) u122 122),Z3512,Z772⟩,⟨(R Z1021 u92 92),(R Z2461 u64 64),Z3830,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1598,Z2810,(R Z3997 u62 62)⟩,⟨Z525,(R u101 Z1901 101),Z3240,Z4110⟩,⟨(R u65 Z853 65),Z2227,Z3620,(R u65 Z853 65)⟩,⟨Z1215,Z2541,Z3886,Z1215⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1698 65) 101),(R u57 Z2916 57),(R (R Z4015 u22 22) u62 62)⟩,⟨(R Z594 u108 108),(R u101 (R u71 Z1999 71) 101),Z3319,(R Z4138 u62 62)⟩,⟨(R u90 Z910 90),Z2329,Z3710,(R u90 Z910 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2619,Z3931,(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u71 Z369 71),Z1760,(R u121 Z2943 121),(R Z4063 u62 62)⟩,⟨(R u71 Z736 71),(R u57 Z2076 57),Z3425,Z4154⟩,⟨Z964,Z2388,Z3764,Z964⟩,⟨Z1400,Z2660,Z3955,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1560,(R u37 Z2716 37),Z3982⟩,⟨(R u90 Z486 90),Z1854,(R u121 Z3149 121),Z4094⟩,⟨Z777,(R (R Z2169 u108 108) u122 122),Z3575,Z777⟩,⟨(R u7 Z1148 7),Z2481,Z3837,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1627 u30 30),Z2821,(R Z4002 u22 22)⟩,⟨Z538,(R u37 Z1908 37),Z3291,Z4116⟩,⟨Z868,Z2234,Z3653,Z868⟩,⟨(R u57 Z1248 57),Z2565,(R Z3902 u22 22),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1723,(R u57 Z2922 57),Z4036⟩,⟨(R (R Z598 u92 92) u108 108),Z2025,Z3328,Z4142⟩,⟨Z921,Z2344,Z3716,Z921⟩,⟨Z1349,(R Z2642 u123 123),(R Z3936 u62 62),Z1349⟩⟩,⟨⟨(R u65 Z424 65),Z1773,(R u57 Z3010 57),Z4070⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3434,Z4158⟩,⟨Z972,Z2401,Z3780,Z972⟩,⟨Z1463,Z2675,Z3959,Z1463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1566,Z2765,Z3988⟩,⟨Z497,(R Z1869 u108 108),(R u94 Z3200 94),(R Z4099 u62 62)⟩,⟨Z795,Z2194,Z3589,Z795⟩,⟨(R u71 Z1175 71),(R u57 Z2499 57),Z3868,(R u71 Z1175 71)⟩⟩,⟨⟨Z157,(R Z1631 u64 64),Z2862,(R Z4006 u22 22)⟩,⟨Z546,(R u101 Z1937 101),Z3301,Z4130⟩,⟨(R u90 Z895 90),(R u37 Z2281 37),Z3661,(R u90 Z895 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z2589 u122 122),Z3914,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z1729,(R u57 Z2926 57),Z4042⟩,⟨(R Z621 u5 5),Z2031,Z3339,Z4146⟩,⟨Z932,Z2366,Z3722,Z932⟩,⟨Z1365,Z2647,Z3940,Z1365⟩⟩,⟨⟨Z451,Z1813,(R u57 Z3014 57),Z4074⟩,⟨Z758,Z2135,Z3445,(R Z4162 u60 60)⟩,⟨Z992,Z2432,Z3789,Z992⟩,⟨(R u94 (R u90 Z1531 90) 94),Z2682,Z3965,(R u94 (R u90 Z1531 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 (R u90 Z1543 90) 94),Z2688,Z3974⟩,⟨(R u90 Z476 90),Z1823,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4079⟩,⟨Z769,Z2142,Z3503,(R Z4167 u62 62)⟩,⟨Z1012,(R Z2458 u64 64),Z3827,Z1012⟩⟩,⟨⟨(R u65 Z71 65),Z1590,Z2806,Z3994⟩,⟨Z514,(R u101 Z1892 101),(R Z3234 u64 64),Z4106⟩,⟨Z811,(R (R Z2221 u108 108) u123 123),Z3617,Z811⟩,⟨Z1199,(R u121 Z2529 121),Z3883,Z1199⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1672 1) 37),(R Z2885 u64 64),(R Z4012 u22 22)⟩,⟨Z572,(R u37 (R u7 Z1974 7) 37),Z3309,Z4135⟩,⟨(R u90 Z905 90),(R u101 Z2313 101),Z3690,(R u90 Z905 90)⟩,⟨(R u121 Z1276 121),Z2616,Z3923,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z341 7),Z1754,(R u121 Z2940 121),(R Z4047 u60 60)⟩,⟨Z705,(R u57 Z2067 57),Z3385,(R Z4151 u62 62)⟩,⟨Z952,Z2382,Z3761,Z952⟩,⟨(R (R Z1392 u92 92) u123 123),Z2654,Z3951,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,Z2692,(R Z3978 u62 62)⟩,⟨(R u90 Z480 90),Z1843,(R u121 Z3138 121),Z4087⟩,⟨Z774,(R (R Z2166 u108 108) u122 122),Z3525,Z774⟩,⟨(R Z1022 u92 92),Z2464,Z3831,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1600,Z2811,Z3998⟩,⟨Z526,(R u101 (R Z1904 u69 69) 101),Z3241,(R Z4111 u60 60)⟩,⟨(R u65 Z856 65),Z2228,Z3644,(R u65 Z856 65)⟩,⟨Z1220,Z2560,Z3899,Z1220⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1703 65) 101),(R u57 Z2917 57),(R Z4016 u22 22)⟩,⟨(R (R Z595 u92 92) u108 108),(R u101 (R u71 Z2000 71) 101),Z3320,Z4139⟩,⟨Z913,Z2330,Z3712,Z913⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z2623,Z3932,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z1761,(R u121 Z2944 121),Z4064⟩,⟨(R u71 Z739 71),(R u121 Z2093 121),Z3430,(R Z4155 u60 60)⟩,⟨Z966,Z2389,Z3775,Z966⟩,⟨Z1402,Z2663,Z3956,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1562,(R u101 Z2729 101),Z3985⟩,⟨Z488,Z1860,(R u121 Z3150 121),Z4095⟩,⟨Z778,Z2170,Z3577,Z778⟩,⟨(R u71 Z1169 71),(R u57 Z2490 57),Z3854,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1628 u30 30) u64 64),Z2843,(R Z4003 u22 22)⟩,⟨Z540,(R u37 Z1911 37),Z3295,Z4118⟩,⟨Z880,Z2236,Z3654,Z880⟩,⟨(R u57 Z1250 57),Z2567,Z3905,(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1724,(R u57 Z2923 57),Z4037⟩,⟨Z602,Z2028,Z3333,Z4143⟩,⟨Z922,Z2347,Z3718,Z922⟩,⟨Z1362,(R Z2644 u123 123),Z3937,Z1362⟩⟩,⟨⟨Z436,Z1787,(R u57 Z3011 57),Z4071⟩,⟨(R u71 Z748 71),(R u121 Z2106 121),Z3436,(R Z4159 u60 60)⟩,⟨Z973,Z2409,Z3782,Z973⟩,⟨(R Z1469 u30 30),Z2676,Z3960,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1568,Z2786,Z3990⟩,⟨Z499,(R Z1870 u108 108),Z3211,(R Z4100 u62 62)⟩,⟨Z802,Z2195,Z3596,Z802⟩,⟨Z1182,(R u121 Z2516 121),Z3875,Z1182⟩⟩,⟨⟨Z158,(R (R Z1632 u30 30) u64 64),Z2863,(R Z4007 u22 22)⟩,⟨Z567,(R u101 Z1938 101),Z3302,Z4131⟩,⟨(R u90 Z899 90),(R u37 Z2291 37),Z3663,(R u90 Z899 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z2591 u122 122),Z3916,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z1732,(R u57 Z2927 57),Z4043⟩,⟨Z652,Z2033,Z3341,Z4147⟩,⟨Z935,Z2367,Z3724,Z935⟩,⟨Z1366,Z2648,(R Z3941 u22 22),Z1366⟩⟩,⟨⟨Z453,Z1814,(R u57 Z3015 57),Z4075⟩,⟨Z759,Z2138,Z3446,(R Z4163 u62 62)⟩,⟨Z994,Z2435,Z3791,Z994⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2683,Z3968,(R u94 (R u90 Z1532 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u94 (R u90 Z1544 90) 94),Z2689,Z3975⟩,⟨Z477,Z1831,(R u57 Z3116 57),Z4080⟩,⟨Z770,Z2143,Z3508,Z770⟩,⟨(R Z1017 u92 92),(R Z2459 u64 64),Z3828,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1592,Z2807,Z3995⟩,⟨Z515,(R u101 Z1898 101),(R Z3235 u64 64),Z4107⟩,⟨(R u1 Z823 1),Z2224,Z3618,(R u1 Z823 1)⟩,⟨Z1200,(R u121 Z2532 121),Z3884,Z1200⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),(R u57 Z2914 57),(R Z4013 u22 22)⟩,⟨Z583,(R u101 (R u71 Z1988 71) 101),Z3314,Z4136⟩,⟨(R u90 Z907 90),(R u101 Z2316 101),Z3707,(R u90 Z907 90)⟩,⟨(R u121 Z1277 121),Z2617,Z3924,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1755,(R u121 Z2941 121),(R Z4048 u62 62)⟩,⟨(R u7 Z723 7),(R u57 Z2070 57),Z3390,Z4152⟩,⟨Z958,Z2383,Z3762,Z958⟩,⟨(R Z1393 u123 123),Z2657,Z3952,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1554,Z2693,Z3979⟩,⟨(R u90 Z482 90),Z1844,(R u121 Z3142 121),Z4088⟩,⟨Z775,(R (R Z2167 u108 108) u122 122),Z3572,Z775⟩,⟨(R (R Z1046 u5 5) u22 22),Z2471,Z3833,(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1603,Z2813,(R Z4000 u22 22)⟩,⟨Z529,(R u37 Z1906 37),Z3247,(R Z4112 u62 62)⟩,⟨Z859,Z2230,Z3645,Z859⟩,⟨Z1227,Z2562,Z3900,Z1227⟩⟩,⟨⟨Z189,(R u101 (R u65 Z1704 65) 101),(R u57 Z2919 57),Z4034⟩,⟨(R (R Z596 u92 92) u108 108),Z2011,Z3321,Z4140⟩,⟨Z917,Z2340,Z3713,Z917⟩,⟨Z1341,Z2630,(R Z3934 u60 60),Z1341⟩⟩,⟨⟨(R u1 Z398 1),Z1763,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4066⟩,⟨(R u71 Z740 71),(R u121 Z2096 121),Z3432,(R Z4156 u62 62)⟩,⟨Z969,Z2392,Z3776,Z969⟩,⟨Z1411,Z2666,(R Z3957 u60 60),Z1411⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1564,Z2753,Z3986⟩,⟨Z493,(R Z1866 u108 108),Z3155,Z4096⟩,⟨Z785,Z2191,Z3578,Z785⟩,⟨(R u71 Z1172 71),(R u57 Z2493 57),Z3861,(R u71 Z1172 71)⟩⟩,⟨⟨Z141,(R (R Z1629 u30 30) u64 64),Z2856,(R Z4004 u22 22)⟩,⟨Z541,(R u101 Z1932 101),Z3296,(R Z4128 u62 62)⟩,⟨(R u90 Z892 90),Z2238,Z3656,(R u90 Z892 90)⟩,⟨(R u57 Z1251 57),Z2583,Z3906,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1726,(R u57 Z2924 57),Z4038⟩,⟨Z605,Z2029,Z3335,(R Z4144 u60 60)⟩,⟨Z924,Z2356,Z3719,Z924⟩,⟨Z1363,(R Z2645 u123 123),Z3938,Z1363⟩⟩,⟨⟨Z440,Z1791,(R u57 Z3012 57),Z4072⟩,⟨(R u71 Z749 71),Z2117,Z3437,(R Z4160 u62 62)⟩,⟨Z976,Z2415,Z3784,Z976⟩,⟨(R Z1470 u30 30),Z2678,(R Z3961 u22 22),(R Z1470 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1569,Z2792,Z3991⟩,⟨Z500,(R u37 (R Z1888 u5 5) 37),Z3225,Z4101⟩,⟨Z807,(R (R Z2217 u108 108) u123 123),Z3614,Z807⟩,⟨Z1187,(R u121 Z2519 121),Z3880,Z1187⟩⟩,⟨⟨Z159,(R u94 Z1636 94),(R Z2880 u64 64),(R Z4008 u22 22)⟩,⟨Z569,(R u37 (R u7 Z1962 7) 37),Z3303,Z4132⟩,⟨(R u90 Z901 90),(R u101 Z2304 101),Z3665,(R u90 Z901 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2592 u122 122),Z3920,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1749,(R u57 Z2928 57),Z4044⟩,⟨(R Z675 u30 30),Z2034,Z3375,Z4148⟩,⟨Z940,Z2368,Z3758,Z940⟩,⟨(R (R Z1389 u92 92) u123 123),Z2650,Z3944,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z458,Z1817,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4076 u60 60)⟩,⟨Z761,Z2139,Z3452,Z4164⟩,⟨Z995,Z2440,Z3792,Z995⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2684,Z3971,(R u94 (R u90 Z1533 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 (R u90 Z1545 90) 94),Z2690,Z3976⟩,⟨(R u90 Z478 90),Z1839,(R u57 Z3117 57),Z4085⟩,⟨Z771,Z2152,Z3510,Z771⟩,⟨(R Z1020 u92 92),(R Z2460 u64 64),Z3829,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1597,Z2808,(R Z3996 u60 60)⟩,⟨Z522,(R u101 Z1899 101),(R Z3236 u64 64),Z4108⟩,⟨(R u65 Z840 65),Z2225,Z3619,(R u65 Z840 65)⟩,⟨Z1202,Z2537,Z3885,Z1202⟩⟩,⟨⟨Z184,(R u101 (R u65 Z1692 65) 101),(R u57 Z2915 57),(R (R Z4014 u22 22) u60 60)⟩,⟨(R Z593 u92 92),(R u101 (R u71 Z1997 71) 101),Z3318,(R Z4137 u60 60)⟩,⟨(R u90 Z908 90),Z2325,Z3708,(R u90 Z908 90)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2618,Z3930,(R u94 (R u90 Z1319 90) 94)⟩⟩,⟨⟨(R u71 Z367 71),Z1758,(R u121 Z2942 121),Z4049⟩,⟨Z728,(R u57 Z2074 57),Z3424,Z4153⟩,⟨Z961,Z2385,Z3763,Z961⟩,⟨Z1399,Z2659,Z3953,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1557,Z2696,(R Z3980 u22 22)⟩,⟨(R u90 Z485 90),Z1847,(R u121 Z3143 121),Z4089⟩,⟨Z776,(R Z2168 u122 122),Z3574,Z776⟩,⟨Z1125,Z2477,Z3835,Z1125⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1606,Z2815,(R Z4001 u22 22)⟩,⟨Z535,(R u37 Z1907 37),(R Z3263 u123 123),Z4113⟩,⟨Z864,Z2232,Z3651,Z864⟩,⟨Z1235,Z2563,(R Z3901 u22 22),Z1235⟩⟩,⟨⟨Z190,Z1712,(R u57 Z2921 57),Z4035⟩,⟨(R (R Z597 u92 92) u108 108),Z2023,Z3322,Z4141⟩,⟨Z919,Z2342,Z3715,Z919⟩,⟨Z1343,(R Z2641 u123 123),(R Z3935 u62 62),Z1343⟩⟩,⟨⟨(R u65 Z415 65),Z1765,(R u57 Z2954 57),Z4067⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3433,Z4157⟩,⟨Z970,Z2394,Z3778,Z970⟩,⟨Z1459,Z2674,(R Z3958 u62 62),Z1459⟩⟩⟩,⟨⟨⟨Z35,Z1565,Z2754,Z3987⟩,⟨Z496,(R Z1868 u108 108),(R u94 Z3188 94),(R Z4098 u60 60)⟩,⟨Z791,Z2193,Z3579,Z791⟩,⟨(R u71 Z1174 71),(R u57 Z2497 57),Z3866,(R u71 Z1174 71)⟩⟩,⟨⟨Z155,(R (R Z1630 u30 30) u64 64),Z2859,(R Z4005 u22 22)⟩,⟨Z545,(R u101 Z1936 101),Z3297,(R Z4129 u62 62)⟩,⟨Z894,Z2241,Z3658,Z894⟩,⟨(R u57 Z1254 57),(R Z2588 u122 122),Z3910,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1728,(R u57 Z2925 57),Z4041⟩,⟨Z609,Z2030,Z3337,(R Z4145 u62 62)⟩,⟨Z926,Z2361,Z3721,Z926⟩,⟨Z1364,(R Z2646 u123 123),Z3939,Z1364⟩⟩,⟨⟨Z447,Z1799,(R u57 Z3013 57),Z4073⟩,⟨(R u71 Z751 71),Z2126,Z3439,Z4161⟩,⟨Z991,Z2420,Z3787,Z991⟩,⟨(R u94 Z1475 94),Z2681,Z3963,(R u94 Z1475 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1571,Z2797,Z3992⟩,⟨Z503,(R u101 Z1890 101),(R Z3232 u64 64),Z4102⟩,⟨Z808,(R (R Z2219 u108 108) u123 123),Z3615,Z808⟩,⟨Z1189,(R u121 Z2523 121),Z3881,Z1189⟩⟩,⟨⟨Z160,(R u94 Z1648 94),(R Z2881 u64 64),(R Z4009 u22 22)⟩,⟨Z570,(R u37 (R u7 Z1971 7) 37),Z3307,Z4133⟩,⟨Z902,(R u101 Z2307 101),Z3670,Z902⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2594,Z3921,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1752,(R u57 Z2929 57),Z4045⟩,⟨(R Z678 u30 30),Z2061,Z3382,Z4149⟩,⟨Z945,Z2374,Z3759,Z945⟩,⟨(R (R Z1390 u92 92) u123 123),Z2651,Z3945,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u90 Z469 90),Z1818,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4077 u62 62)⟩,⟨Z764,Z2140,Z3458,(R (R Z4165 u60 60) u62 62)⟩,⟨Z996,(R Z2456 u64 64),Z3823,Z996⟩,⟨(R u94 (R u90 Z1537 90) 94),Z2686,Z3972,(R u94 (R u90 Z1537 90) 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1954953 ok1954953)
