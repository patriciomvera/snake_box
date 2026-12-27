import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2454422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 811075) (lf 4353927054535982596166)) (node (node (lf 112711552966797) (lf 12214460470) (lf 112711552966797) (lf 112711552966797)) (lf 101716168319113) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 14362001487) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 972894631594852500) (lf 139105000063196)) (node (lf 981871590655615122) (lf 101717107974313) (lf 139103322218709) (lf 3252619))) (node (node (node (lf 4630683653) (lf 12886278184) (lf 4630683653) (lf 4630683653)) (lf 125905424130211) (lf 112713432342661) (lf 57731273498697)) (node (node (lf 3288473609) (lf 117660227125306) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 8707854109071898083468) (lf 909361)) (node (node (lf 30238650343447) (lf 17047388244) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 9076798001593970114710) (lf 3187075)) (node (lf 4228128799) (lf 102816351084699) (lf 140202833862871) (lf 1572871))) (node (node (node (lf 581639) (lf 12886310956) (lf 581639) (lf 581639)) (lf 8412526037914533249156) (lf 7896134315035445444742) (lf 7047028777)) (node (node (lf 3025491222364862709779) (lf 2064576) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1062946280693907620) (lf 941365585509941392) (lf 2056419)) (node (lf 7896026205551489900678) (lf 828761849185206420) (lf 123709622509721) (lf 3260687)) (node (lf 18144022470681) (lf 1432179320012783646) (lf 1013431976446263456) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 12080144436) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 8560262142083443769540) (lf 16040943843)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 414379549934633028) (lf 17114783927)) (node (lf 7969822186296669536392) (lf 9076653869361651925142) (lf 14967070931) (lf 3178821)) (node (lf 123708011454617) (lf 140200551833759) (lf 55531981545509) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 24741763391493) (lf 1859779) (lf 131407277777063)) (node (node (lf 647199) (lf 15033876534) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 5167947789) (lf 1067481769849749676)) (node (node (lf 117110136316053) (lf 15301640271) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 4353854988144777773126) (lf 16980476124)) (node (lf 3394471143134332092428) (lf 101717107875993) (lf 139103322218653) (lf 10201653272))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 125908377247941) (lf 7047274537)) (node (node (lf 10805715085) (lf 16912957498) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 909391) (lf 974899)) (node (node (lf 84023517438318590189256710) (lf 16913186902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824099) (lf 48934106603545) (lf 3252619)) (node (lf 10805829787) (lf 1126004372998078618) (lf 140202699579551) (lf 1597575))) (node (node (node (lf 1630343) (lf 11543371820) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 14161191059) (lf 647235) (lf 14161191059) (lf 14161191059)) (lf 1062946280693858444) (lf 5704933395) (lf 1859763)) (node (lf 3246879172297385738248) (lf 30239992635415) (lf 119311307448473) (lf 3178785)) (node (lf 123705863954589) (lf 140200686117051) (lf 7181475939) (lf 2064519))) (node (node (node (lf 110512261177481) (lf 13893009460) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 46732801155093) (lf 2080963) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 414379549934518292) (lf 2056315)) (node (lf 32437673631771) (lf 1515577) (lf 16846119067) (lf 3342663)) (node (lf 2617548835) (lf 106115691389105) (lf 468429893160960036) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 55530236715013) (lf 9076870068535266394278)) (node (node (lf 1302673) (lf 17047142454) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 15906513101) (lf 7449960495)) (node (node (lf 117110136283269) (lf 2064591) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 122610110881943) (lf 140203773386943)) (node (lf 121506572181645) (lf 106115288604825) (lf 139103053652125) (lf 11275395112))) (node (node (node (lf 11074183301) (lf 15033761832) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 8412670170696942895236) (lf 860261)) (node (node (lf 11879456905) (lf 13423345736) (lf 11879456905) (lf 11879456905)) (lf 3984766962290204688420) (lf 1958095) (lf 811091)) (node (node (lf 100615985504407) (lf 2064608) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 5973385289) (lf 3350935)) (node (lf 10671579287) (lf 33539064504349) (lf 123710025212121) (lf 1105999))) (node (node (node (lf 40134925950981) (lf 15033794604) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 3837319124235667931144) (lf 128108407095464)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 14295916691) (lf 974951)) (node (lf 119307280507029) (lf 4353683833214512447510) (lf 1794139) (lf 3326247)) (node (lf 88521223381137) (lf 140200686117039) (lf 15504023779) (lf 92369177608216))) (node (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542605918217) (lf 876623) (lf 7315693645)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 121510330785941) (lf 16980599019)) (node (lf 87421711769747) (lf 31339772715033) (lf 51132995575837) (lf 3342667)) (node (lf 15235063971) (lf 106115624272032) (lf 128108474179749) (lf 16912678936)))) (node (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (lf 88253503491431971867082756) (lf 97926681079912863791333380) (lf 9076870067985174806694)) (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 10994736881380318609451) (lf 13758931085) (lf 140203773485231)) (node (node (lf 7822230220957683957892) (lf 15034122324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 8191327264458147414166) (lf 1148555359906676926)) (node (lf 990878240020267148) (lf 4501284810151336230954) (lf 1576312102422429726) (lf 12080701492))) (node (node (node (lf 1105927) (lf 17047027752) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 98530627489893313900199942) (lf 7047258153)) (node (node (lf 14027202705) (lf 14362869846) (lf 14027202705) (lf 14027202705)) (lf 95119232770189) (lf 12396576851988690042896) (lf 2056439)) (node (node (lf 118209782145171) (lf 17047519332) (lf 118209782145171) (lf 118209782145171)) (lf 270245118056103956) (lf 123709622509781) (lf 3244301)) (node (lf 14966579351) (lf 1423171021246398492) (lf 1013431976714764496) (lf 14362402902))) (node (node (node (lf 79791760533807327459983364) (lf 17047060524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100616656707747) (lf 110514274869385) (lf 16040960235)) (node (node (lf 46730922074131) (lf 1835203) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 8043744303020015894674) (lf 7986798647)) (node (lf 119309428007061) (lf 105015642742935) (lf 14967087323) (lf 3309885)) (node (lf 123705863938193) (lf 140200551866551) (lf 15504007331) (lf 102264782405656))) (node (node (node (lf 9887797112474236461060) (lf 102266795671606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3837174995301750308872) (lf 1925325) (lf 139104127639781)) (node (node (lf 99516339626131) (lf 16913072200) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 119311307415701) (lf 17114816731)) (node (lf 120407060603027) (lf 3825639465) (lf 139103053766869) (lf 3342687)) (node (lf 1351717) (lf 1597507) (lf 1044961022799544484) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 55528357404707) (lf 1614019) (lf 4353927054535982596134)) (node (node (lf 918828892453707908) (lf 13893025846) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160357) (lf 1679437) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 14362992726) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 990909030104334484) (lf 16980590828)) (node (lf 981886983952621714) (lf 101717107974297) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 99517413499043) (lf 125908377215173) (lf 57731273498665)) (node (node (lf 5435957257) (lf 15033909306) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 663631) (lf 495455339618631728)) (node (node (lf 47832447000599) (lf 15034138710) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 1777753) (lf 3195139)) (node (lf 6375612447) (lf 138001260044443) (lf 123710025162911) (lf 1572999))) (node (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (lf 8412526040113556504708) (lf 8486430125394151096454) (lf 7047028777)) (node (node (lf 10134659219) (lf 2080960) (lf 10134659219) (lf 10134659219)) (lf 8707655931444491223180) (lf 1728595) (lf 2056403)) (node (lf 7896026205551422750854) (lf 99517749035156) (lf 119311441666201) (lf 3326223)) (node (lf 18143888220177) (lf 106115691405495) (lf 1013430876934635680) (lf 15435874311))) (node (node (node (lf 110512261111941) (lf 13087703092) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 7969930299079227113608) (lf 16846282987)) (node (node (lf 46731190542357) (lf 2064451) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 414379549934632980) (lf 16577781975)) (node (lf 7969822190145161576584) (lf 9076626847213796245654) (lf 16846151899) (lf 3342661)) (node (lf 123708011454609) (lf 7084410014100092207262) (lf 59930162274341) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 1613893) (lf 128108608413863)) (node (node (lf 647215) (lf 125356540198966) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 7315496973) (lf 1135037413930401964)) (node (node (lf 99516339626117) (lf 15435874383) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 4353854988144777773078) (lf 140204578824415)) (node (lf 88521223397525) (lf 106115288703145) (lf 139103053717709) (lf 10469212167))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 125908377182341) (lf 7047274569)) (node (node (lf 11879456909) (lf 17047175226) (lf 11879456909) (lf 11879456909)) (lf 1417261) (lf 1712335) (lf 1007715)) (node (node (lf 87421443301523) (lf 17047404630) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 5973401673) (lf 3260675)) (node (lf 10805829783) (lf 1126004372998013082) (lf 8265145767599913156766) (lf 13422362631))) (node (node (node (lf 1122313) (lf 13892943916) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 10403111059) (lf 1597519) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 5839151123) (lf 1728691)) (node (lf 3246879176145877778440) (lf 2287648496959042666518) (lf 123709622395033) (lf 3178789)) (node (lf 106113677910169) (lf 106115691372719) (lf 6778806307) (lf 2080775))) (node (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707362447494) (lf 8560262142083443753096) (lf 7315742821)) (node (node (lf 46731190509573) (lf 13422420040) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 121510599237843) (lf 8255266875)) (node (lf 32437539397651) (lf 31339772813353) (lf 9224371956933029675162) (lf 3162443)) (node (lf 3615787041520735256611) (lf 106115691389089) (lf 486445941139210276) (lf 15033630744)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 29140078338053) (lf 55531042086981) (lf 8781695141208057757862)) (node (node (lf 1433745) (lf 12886425658) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 14027432077) (lf 7449927727)) (node (node (lf 6641530511650192507012) (lf 2080847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 119311441649815) (lf 1148555360443678942)) (node (lf 720662262378037388) (lf 833265998702641304) (lf 8265136760400524181660) (lf 11543085063))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 8412670172895966150788) (lf 7047258185)) (node (node (lf 14026940553) (lf 1572943) (lf 14026940553) (lf 14026940553)) (lf 3984766962290204639244) (lf 1712209) (lf 811059)) (node (node (lf 118208171548823) (lf 2080992) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524986916) (lf 48933972287513) (lf 3178761)) (node (lf 12819095707) (lf 33539064438813) (lf 123710025212113) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 125355869110316) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 3837319128084159971336) (lf 1925227)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 14698602707) (lf 974935)) (node (lf 88520954929289) (lf 4353710855362368028694) (lf 6376104027) (lf 3195179)) (node (lf 106113677893785) (lf 140200686117023) (lf 15772459235) (lf 94568200896536))) (node (node (node (lf 24740957921293) (lf 126455917625396) (lf 24740957921293) (lf 24740957921293)) (lf 3837174995301750325284) (lf 12175328519692063703106) (lf 7315693613)) (node (node (lf 86321931657363) (lf 15034024008) (lf 86321931657363) (lf 86321931657363)) (lf 26941055115281) (lf 117112149942421) (lf 16980599003)) (node (lf 102815008792731) (lf 3825655849) (lf 123709890978005) (lf 3211601)) (node (lf 11476983971) (lf 106115624206496) (lf 1062977070778040516) (lf 17046896664)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 1908841)) (node (node (lf 927837191354318982) (lf 12482895930) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 15906611405) (lf 140203773452463)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 9076798002144061571222) (lf 1148553160883421374)) (node (lf 990879889489035404) (lf 4501284810151336230938) (lf 123710025195735) (lf 12214919222))) (node (node (node (lf 73735) (lf 98967589650476) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 7674638256168252833928) (lf 1835200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125925) (lf 123709085556937) (lf 2023651)) (node (node (lf 118209782210711) (lf 16913317990) (lf 118209782210711) (lf 118209782210711)) (lf 270246767524872212) (lf 119311441764553) (lf 3162383)) (node (lf 14966841503) (lf 1564735) (lf 8302034753247350751392) (lf 1835015))) (node (node (node (lf 79791760605864921497911300) (lf 100067638165556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127004935774371) (lf 128107668906183) (lf 15906726115)) (node (node (lf 46731190509587) (lf 15301640259) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 1744981) (lf 7986667575)) (node (lf 6789122479188201341064) (lf 135802505322647) (lf 14832853203) (lf 3211583)) (node (lf 123708011454621) (lf 140200551866543) (lf 15772442787) (lf 12886147096))) (node (node (node (lf 95117487743109) (lf 12886392886) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824421) (lf 1794243) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 17047289928) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783085) (lf 121510330671253) (lf 17114816699)) (node (lf 120409073885339) (lf 3825639449) (lf 121510733455517) (lf 3211631)) (node (lf 24741763391523) (lf 565315) (lf 1062975421309026468) (lf 100066027552796))))) (node (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 1630403) (lf 4353900032388126785574)) (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 6789194545579406164104) (lf 6241755205) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 1835087) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 990910679573102740) (lf 16980590812)) (node (lf 1286173) (lf 106115288719529) (lf 139103322218701) (lf 3219847))) (node (node (node (lf 2508919334607006007301) (lf 13087604776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125905692565667) (lf 117111478853765) (lf 860263)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 647239) (lf 974947)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 48934106603593) (lf 3219847)) (node (lf 4228112407) (lf 855786745484361882) (lf 140202833862815) (lf 1597447))) (node (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 8486466157489704943750) (lf 128108608659657)) (node (node (lf 10403094675) (lf 13422362691) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907596) (lf 5839167571) (lf 2056371)) (node (lf 1253401) (lf 101167217803412) (lf 123709622493385) (lf 3178773)) (node (lf 1297054836638056464) (lf 106115691405487) (lf 1859683) (lf 15436144742))) (node (node (node (lf 92919001391241) (lf 109963242962996) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 8560226109437932765320) (lf 16040943787)) (node (node (lf 29138736029701) (lf 2064579) (lf 29138736029701) (lf 29138736029701)) (lf 16040452267) (lf 396363501956268052) (lf 16577781943)) (node (lf 7969822190145161560200) (lf 9076653869361651826838) (lf 14967070875) (lf 3211591)) (node (lf 7084274890716363292816) (lf 9371810785588483047582) (lf 486445941139456068) (lf 13892780056)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 9961593105864873607174) (lf 126456051843126) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 14027432133) (lf 1957999)) (node (node (lf 117108525670533) (lf 15436734566) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 4353827965996922093590) (lf 140204578693311)) (node (lf 88521223397517) (lf 106115288703129) (lf 121510330736797) (lf 10470088732))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 7822338331541218279556) (lf 7047274537)) (node (node (lf 14026940557) (lf 1572931) (lf 14026940557) (lf 14026940557)) (lf 59926672416811) (lf 1695943) (lf 1007699)) (node (node (lf 100615582834835) (lf 15302656100) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 48934106505241) (lf 3293443)) (node (lf 12819112095) (lf 1126002723126591642) (lf 9371954918371161129118) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 116559775957036) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 3837319128084159971396) (lf 128108541542568)) (node (node (lf 14161207443) (lf 1695939) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 14430150867) (lf 1126035161941164210)) (node (lf 3246879176145877762056) (lf 4353710855362368127014) (lf 977398781112287384) (lf 3309861)) (node (lf 123705863954585) (lf 106115691372703) (lf 7181492323) (lf 2080903))) (node (node (node (lf 6198790635083801870468) (lf 117659824472116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486322024707295297670) (lf 647245) (lf 7315742765)) (node (node (lf 46732801187861) (lf 13893173320) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 119311307530437) (lf 8255135803)) (node (lf 50031738724379) (lf 31339772813337) (lf 1810525) (lf 3195211)) (node (lf 11208532131) (lf 869299194036617376) (lf 125909316706469) (lf 125354526933016)))) (node (node (node (node (lf 873787397950718084) (lf 16912711708) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 55531042021381) (lf 9076843046387410583718)) (node (node (lf 1302663) (lf 12482797626) (lf 1302663) (lf 1302663)) (lf 32438613270563) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 7822122132367603810436) (lf 2080975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 122609976533143) (lf 1148555360443678910)) (node (lf 990879889489084564) (lf 864792845361676440) (lf 9298154428528259072156) (lf 11543830572))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 1630279) (lf 7047258153)) (node (node (lf 11879587985) (lf 1695936) (lf 11879587985) (lf 11879587985)) (lf 97318390292645) (lf 5436448841) (lf 679987)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 270246767524986900) (lf 5973385241) (lf 3211529)) (node (lf 14966579355) (lf 33538661785629) (lf 123710025212065) (lf 14227767303))) (node (node (node (lf 40133852274697) (lf 126455380754476) (lf 40133852274697) (lf 40133852274697)) (lf 88859811084653856798556166) (lf 3837319128084159954952) (lf 7315742763)) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 14430134419) (lf 974903)) (node (lf 119307817394327) (lf 105015777091763) (lf 6376087635) (lf 3244331)) (node (lf 123705863938201) (lf 105015911309487) (lf 15369789603) (lf 98966247473176))) (node (node (node (lf 24740957888517) (lf 16912908340) (lf 24740957888517) (lf 24740957888517)) (lf 3837174991453258285064) (lf 1679555) (lf 7315497005)) (node (node (lf 99516071190675) (lf 125357748158536) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 121510599237829) (lf 16980598971)) (node (lf 120407194837147) (lf 3825655833) (lf 139103322218715) (lf 3211615)) (node (lf 12013854883) (lf 869299194036617376) (lf 1062977070778040484) (lf 92369446043676)))) (node (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 117111747322053) (lf 7047274597)) (node (node (lf 1187857) (lf 13893058618) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 1302559) (lf 4501275802401721630746) (lf 140202833862875) (lf 12482723847))) (node (node (node (lf 188423) (lf 100067101294636) (lf 188423) (lf 188423)) (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 860233)) (node (node (lf 1204243) (lf 15302393956) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 123709085556881) (lf 2023635)) (node (node (lf 6715326495144419672198) (lf 17047535718) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217918116) (lf 119311441764505) (lf 3211535)) (node (lf 8191210140627843104918) (lf 34638576148527) (lf 1013431976714764448) (lf 1835143))) (node (node (node (lf 84122371432581) (lf 102266661453876) (lf 84122371432581) (lf 84122371432581)) (lf 100617059377319) (lf 119311039013061) (lf 16846266603)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 51132995625029) (lf 17114783975)) (node (lf 7969714099905612644488) (lf 7010591510958326464662) (lf 16846135515) (lf 3277119)) (node (lf 106113677861009) (lf 140200551866527) (lf 8634112179769926238370) (lf 10201096216))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 1925315) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 14227767375) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 990910679573217476) (lf 16846250171)) (node (lf 120409073868947) (lf 3825541145) (lf 139103053766813) (lf 3285391)) (node (lf 29139809902627) (lf 581699) (lf 1062977070777794724) (lf 102265050841116))))) (node (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 1728707) (lf 4353927054535982366758)) (node (node (lf 647185) (lf 117659958689846) (lf 647185) (lf 647185)) (lf 8560118009301034123428) (lf 7315497029) (lf 1135037413930598604)) (node (node (lf 117108257235077) (lf 1835215) (lf 117108257235077) (lf 117108257235077)) (lf 797232803100295312) (lf 1761367) (lf 139105000063196)) (node (lf 3394471143134332141588) (lf 106115288719513) (lf 123709890863261) (lf 10200743943))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 125906229436579) (lf 125907571875973) (lf 7047274569)) (node (node (lf 9731940489) (lf 126456320278586) (lf 9731940489) (lf 9731940489)) (lf 1053944579064430763) (lf 778319) (lf 974931)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 5973401685) (lf 3227907)) (node (lf 6375858207) (lf 1126004372998078634) (lf 140202699612375) (lf 1105987))) (node (node (node (lf 1368199) (lf 109962706092076) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 1646665) (lf 128108608659625)) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (lf 1062944631225090188) (lf 6107603027) (lf 1859795)) (node (lf 3246879176145877778452) (lf 1499191) (lf 123709622493337) (lf 3277079)) (node (lf 106113677910173) (lf 106115691405471) (lf 6913040483) (lf 2064391))) (node (node (node (lf 110511187435657) (lf 12080242740) (lf 110511187435657) (lf 110511187435657)) (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 9224444023324234498218)) (node (node (lf 46730922074117) (lf 2080835) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 414377900465750036) (lf 16577650871)) (node (lf 1269787) (lf 9076653868811560468630) (lf 14698569883) (lf 3227975)) (node (lf 8264866511433774596240) (lf 9371806279240076607646) (lf 486445941139456036) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 15033663516) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 46734143692805) (lf 9076870068535266394310)) (node (node (lf 1187975) (lf 16912924726) (lf 1187975) (lf 1187975)) (lf 8560118009301034107016) (lf 14832771277) (lf 7449960551)) (node (node (lf 117110136348821) (lf 2064463) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 4353854988144777674774) (lf 140204310257855)) (node (lf 121506840682651) (lf 101716973658265) (lf 139103053717661) (lf 11274616839))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 8412634141899923931268) (lf 57731273269289)) (node (node (lf 10805715081) (lf 1597632) (lf 10805715081) (lf 10805715081)) (lf 2213825486369090469900) (lf 1827023) (lf 1007667)) (node (node (lf 118207768879251) (lf 15436873830) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 5973401625) (lf 3326211)) (node (lf 14966595743) (lf 33539064504365) (lf 9371950412022486253726) (lf 647175))) (node (node (node (lf 40133852209157) (lf 117659287601196) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 3246987285079943315464) (lf 128108541313192)) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 14698586323) (lf 2023543)) (node (lf 88520954929301) (lf 4353710855362368126998) (lf 1008925627771322520) (lf 3211559)) (node (lf 123708011454623) (lf 140200686117047) (lf 6913024035) (lf 85772107743256))) (node (node (node (lf 7379382255801213173892) (lf 15033860148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 745551) (lf 59930565189677)) (node (node (lf 46732801122309) (lf 116561655005256) (lf 46732801122309) (lf 46732801122309)) (lf 26941189365801) (lf 121510330785989) (lf 17114833147)) (node (lf 50031738707987) (lf 3825655861) (lf 51133398294557) (lf 3244363)) (node (lf 11476967587) (lf 106115624272048) (lf 130307766132901) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 17046929436) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 97926090784102505085681668) (lf 9076870068535266164902)) (node (node (lf 1433735) (lf 13087752250) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 15906480325) (lf 140203773485287)) (node (node (lf 7822230218758660702340) (lf 117661971955796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405331) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (lf 990879889489084556) (lf 1531963) (lf 1826911) (lf 12080021511))) (node (node (node (lf 7231862348606289805445) (lf 16912810024) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229502117) (lf 56630687899719) (lf 7047258185)) (node (node (lf 14027071633) (lf 14228652116) (lf 14027071633) (lf 14027071633)) (lf 97318390292621) (lf 5436416017) (lf 549504032302579762)) (node (node (lf 100615985488019) (lf 16913301604) (lf 100615985488019) (lf 100615985488019)) (lf 252230719546621972) (lf 5973286937) (lf 3227913)) (node (lf 12819095703) (lf 1423171021246464028) (lf 123709890961569) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 16912842796) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 4501501009324950700074)) (node (node (lf 29138736029715) (lf 1835075) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 14698569875) (lf 7986798679)) (node (lf 119307817394325) (lf 105015777091751) (lf 4501428942933745877018) (lf 3244349)) (node (lf 106113677893777) (lf 105015911309471) (lf 15772475619) (lf 100065759117336))) (node (node (node (lf 42334217805837) (lf 17047126068) (lf 42334217805837) (lf 42334217805837)) (lf 3837174995301750325256) (lf 1794253) (lf 59930162339885)) (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 3288670225) (lf 121510599237781) (lf 17114816747)) (node (lf 102814874558611) (lf 31339638497305) (lf 123709890977949) (lf 3318163)) (node (lf 8338730055520019054755) (lf 106115221553312) (lf 8707908163813707907236) (lf 94568469331996)))) (node (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (lf 99517145063587) (lf 125907840344261) (lf 7047274597)) (node (node (lf 2214731785) (lf 116560715481146) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 15906480269) (lf 1144045712696787118)) (node (node (lf 47830433718291) (lf 16913170516) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 9076798002144061472918) (lf 3162371)) (node (lf 2214846487) (lf 105015911211163) (lf 123710025195679) (lf 12483354682))) (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 8412490009117514285188) (lf 127008023060679) (lf 860201)) (node (node (lf 1543675923) (lf 15436611686) (lf 1543675923) (lf 1543675923)) (lf 792728653582860428) (lf 123709085524113) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 2081020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101167217918100) (lf 123709622509769) (lf 3244303)) (node (lf 1318945) (lf 34638576148511) (lf 1013431976714698912) (lf 15301640199))) (node (node (node (lf 92919001325701) (lf 12886376500) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 114912455598217) (lf 15906726059)) (node (node (lf 15944596496389) (lf 15435874371) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 46734814781461) (lf 17114783959)) (node (lf 7969822190145161576596) (lf 9076653869361651925158) (lf 14832853147) (lf 3350935)) (node (lf 123705863905425) (lf 140200551833775) (lf 1876069) (lf 13087473688))) (node (node (node (lf 95118293049477) (lf 109963377180726) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 1925339) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 14228774996) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 990910679573217428) (lf 16846119099)) (node (lf 837756402579759250) (lf 106115288719541) (lf 123709890928845) (lf 3342703)) (node (lf 55528088969251) (lf 680003) (lf 1892455) (lf 12886179868))))))
set_option maxRecDepth 524288 in
private def p2454422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a44a482830ce6216411a808108621282141c28309662a3255bc40d0bc21bbc55b81f9045227dc42c4ab982720d8a55bc5e10dde2abc2f086c506790a0e20684470a620a0a55ac6d511212ace54f85e901d6036c35885c90b96000427087270ade1ca4556c76f08e50a0e55685df0bc21b1419f834305061942558c37f11852ab630d80d3155a07e454f4aad8dde2ab42f086c5067a2abe1c588c285230a441cc4aad8bbe1942555c4c509c12aa62e385e4954f04d428e4aa5881a18cc2f54aa3848a09ca0b3c85902ce205a550c5c70ce6179a54fc5e90d62139254cc13506c12a4e02b814c95231b4449e45e18dde23a4378891510ee17844958a910dea22ac1868a1d152619fc3428a8b127225dc42c4a938dde2a6447489150de225243844a8d8dde245437886c10d722a34226843515252a36360840b081a2a3254ec6470be92a6e07484e495331bbc43b85e112562a4437a88ab061a205c54bc3b1152b03b419a4a938c2a183c174869e95231bbc48a87cd11d21bcc36286c30d720da41bc836f06f620e444887f3118604d44f3836306c209841e6809b03ba01940b185410a8616b42218520873b0dec0ccc0e9066d059e0408199058e059c148839c8bc31bbc4748915143a1bc42f080d301da03a440b87f31292230c547c1d30e12127c0cd45e18dde1bc437a88ab11d2245450e8a8b061a178433f86851272216410a83388bc3131429384e50dde1bd4455830d0de223a448a8a1d1516131436985e092bb25740f08a1f8a96287a546c5f312712a2e48a88e907620ebc40b885912922a2634287088bc3102c37486c10d6e0ce40fc85e10bf624e220ec6ef11d2245450e86f10d861072543c25906bd2a1621485fa9507082413c4a8181020b2253fc313023a048436a80010e461c9439e808d14fb092c1de834c94f70b840f982a894f3015c29b814894ef109c2fc4a75875e29ce186897894e32934119828b0bea17e424b802b085925f60e6897c94df04d41b14a6d8e121c0c378895c94d71744371843f0c8a1852534c6d9049a0d32533c30b14cb0dbc19a4a638c8e0a1a530c623049a09ca52fc24d0c5e09d252ec0e90675296e19183c3075129660ee830514af0e441fa475d863a0cf23a0c7410efa1d7252ac2330515294e0d78745816a026a078c00101e21c7c3c1874494a310a427e4a4f8ba2108c32285f8949b08cc21585f89497134c28b4a498262026a523c4cf09f929162e985f29487041c280441d92c21072520c3cf0e29107620e84fc8ed702d416f809a8e431c843b5847289bb1adc26e85e4947f171c2f34a3d888a19242204a3b898a142a51cc6b509c928de0f083f6946b130c28d43d79456026c0b983d7075128ae14e8a2a9467108c2f94a318dce0d82517c43f0a4128b63b6847294570f541d343dd87b60f7404d4a298b421b7c38b4a27853e0eb2512c1030b1e133427f4a238dea1bec49f49e9878a27a2508c3a9075a06b450846558a92040c0ae42af855e0acc32a829a944303e419f41d583a6075445d4a1f8976170a50ec6f10de6120250dc3f114330f441e9809a942f0f0c1b04a1584ba026a509c32b06520052508c2e30135283e2e885f2941b088c1a14a0b8d0217d2504c2230679281e334856d0e01281624b84950e01280e130828a94031bbc38049ff887e1b8c28e49fd8c1a1c724fdc36113f31ae41d449f78ce617aa4fac38b067927ce21185f893e30964192836293df0f3c370871493db0054201840508cd27ae185836f066d27a61e3809a93cf09744eec9dd0796279635f836493c70964192835c93c30b744efc1ad013527761e5835c93b70bf404d4941871e25024ecc21f0679275e1e483a893ab0ecc45449d38b8e187c2f449d1863e0cf24e7c4cf09fd273638187090de225824e5c1e102b926d636385d5136a14024e4c33d067e03d44c749c78dbe146a4e2c43f0c29270e19089c181ea0cfa4dfc6730c6217aa4dec2ff04520e2c14249bb8d021c0a3a9c7850ea526e61c7839110bd23464688014936f1edc47f809a936b03dc00a49b3898a149c27249b1912e1e7c00a49af871a0e3c41049ad8c960e3c118828a93571b7c38949a98d9217e24d3c1b50301269608486bf067d268e04684730e7a1e143b649a186be0d8c0db813e89db1b1c27685f8933f160c27f499d8b1e1c124cdc6ef0e0526662c084fe932f0c8407e833e932b0cf419f80fd1299264e37a86cc932317443238610931f089c11d8014931b133428d498b8b1e1c1a4c4c1b30ad5261e3348702930b093430149838a5e23c24c0c4cd0a2d25fe07b84d109fd25f60ef809a92f71b6430186b306a11d0e03e82c88e631da404687310e8525e6103833292ef08541994975839e078c04d4973881613924b8c20f066525be186833492db0e2c1f7496b89ae1b320c4c005001e08fa0c3c189030e01d40b5816912d3000404687230f0a1cf24b3c0010e521c9a4b2c4d30a41258e185833492c315e42c5848092bf046c1a7495d8aea1614240495b8122024c1f1495981a60d0a4abc00108e61c9c3c0876e92ab1604380495388fe16524a8c39f0589253e37b86f90901253610f822f0029252e0f782a508fb11f400a49498afa1644240469384a21a4c30149478a161ad41a74945884613f24a1c6310c4a24d24a0c33d067e03d4082821f0029) (q (ReplayFast.packedGroup 6 0x1314286495f92be056a52ac06314a92b6e354833495b31e7c04d4ad78dce1b3256ac66505492b4e2988a9e95a30a7c0fb4acf80d20a320e8c07d03a2066a38fc7830e3e0002566c36f10f52b2e091814895930984035828c958f04740a447378f021cda562c6dd0bb21b324f3c38513cd2b0e17f83ee932b265419a477187160d12239c77108e52b06107863504f12afe1228366957b0c2c1a84abb8d7a13f255bc3b106692ace2c185450a09277e1b1836105ce277a558c5010d960d0a557c34115531b2c2804aa186f603a40a64a938d720d7a545c06b08cd2586025896094ff1ab42714a6d824204744b44a1d841e27de1858336939b103455449a1866e265635a84e292c3091413b495d84b22682374c1230db60d3a2f0c30305f6026a289c6ef02ae257449044838246051a148c3790669059e377891511d2055c4908a1d02ce144c49c41678dde0a443f989150de223a40ab892112c2287437a88ab0dd2120c43b8a8b132a17841bd81668bc31bbc06984830bc221da4cac6ef0de21bd445588e9122a2874241887715160c3414887f30d0a216410a876f86f60cca241c6ef12660a443f98483122a1bc447481571242258450e87cd0d86273424b84fd0a06148c2a280d311f6230c3b78839131f0df4549495d8a4614dc20e88fa8e7b1cf4046476f8d8a0e2c4ca45e185221fcc1bd86f511560c3437888e9122a1dbc50e45138cfe2732148c6ef122a1bc447481571242258450e86f511561f3436185e110ee2a2c4ae89390852140c289829092bb1bbc4748915143a055c490898f10b2252447d86f112c218f437a88ab0bc221dc545895d042a29b420589f694db1f3447486c30522140a4c7c6851399257637788c30de21bd445588e9122a28742f0887715160c341b4839112e220e22f0c6ef122a1bc447481571242258450e86c3021217824a6c109067d0a46069810701ee0a4400a49498dde055c490854908390a4618686e90d8a1b0435c833506720de41b781f91072224412c835f03ee0eec14845e18bc2140a4a0c21513ed120e37788c30dde23a448a8157124224cc4e686ef11d2245450e815712421bc44b081bf09ba14e424186f309220fc42df81bb0b5d120e3778157124223a448a8a1d0bc2120a0b3c30d066a0ccc07081f9042a059a241c6ef090620e41b489150de223a40ab892112c2287437a88ab0d86140c0698aaf10ee0c343b7ca8b06691db6069833489bb1b0c26e448384de120a2f0c4971399144e36184fd02b2140a26ec5c3091a13f2241c6ef122a1bc447481571242258450e86f30d8627345468685092e13f40df8915118624cc29c85bf0b5e024404c81bb060e0fca0abc6ef02ae230a218c1b503050a0e3428a8084f709841af41578dde0a0c47d85e10d8a055c41c838b0ede0cf449c81f90452216413d861b0c922a8449e427b8dde1bd42f0815710721b141c5833d08621dbc49c81f90452216413d89150de21b0435c848305fa1a7c31886730c2228fc49e44838dde1bd42f0815710721b141c5833d086223a43e6833f01a625043f9853511220dd413d828d07ee012c0df814c84f709ec1c583f712da06b417383e68863178436286ef02ae20e41c5833f11d21f3419e894d018608a442c876f127207e435c836304c224f40b7c61f1541055e0ab86ef050623ec4748915143a1bc41be895d0fe5055e2f086ef086224e431c88e9122a287424186f511561ba43628157067a144c0b7820b10b21a1426e4725829a051c0298a7e82df09e40b782728a271bbc4748915143a24cc48a88e90a25055e3778431127218e44748915143a055c499851394da1a1417a885882af07e43778431127217844748915143a120c37a88ab0dd209e4139815702df239c3e5891306fe0e3444887f306261b54125824700a6013453f834f077e023439e87250e461db400080d9099203040b786b70b9211ca0abc6ef11d2245450e85e1151a07e4218893904e6091413c804b050623ec3e686f10d8a1b0435c833f131e2ac424b846508d6144c4a4844502ae18441fb82df0d3d144e36286b9087e144c49e836314c22242558c6ef11d2245426e4a8d8922123c384498f8dde07e4139828311f623a448a8a1d0de2263c4aec95d1265272626284e2931f1bbc122843104de0a0c47d891512921bc437786c10d72193421f86190d3e0b7c17583ee92931bbc3f985350bc21b1419f803101a607e4218893904de23a448a8a1d0f9a1ae449586d3098a138c2b687090cd21a142f3823f0d66003c4d088910246051c1a781bf07760fc2218c5e10dde0a0c47d88e9122a28743e686c10cfe107c2f985fb0c3619140fc898f046e24f442c82f5086209cc36286b9048a0934448837f06c6030c19f44318f9a23a41b4837d08621fca3b7c6c50e5308c44fa4727846e0d0a141c6ef11d2245450e8283127219fc26eca6d126510c636289c8850718dc3778283112214c4206843103f22a7c06985e10dde1b14558833e88631bbc14188910bc21b14558833c85071bbc55b8531081a1bd445583130daa0a0c37788390bc223a448a8a1d0906239c3e589130dd21b141a180d3153e139427481ff04221ac426384c909ba000439387290ede19ac23942838a6210342ef84470bc2136c37788e9122a287424188e70f96244c37881f91566274c2f58817127a) (ReplayFast.packedGroup 6 0xc7c4014b9197322e42510c32114412e6e28c851b0092134c26a8013080d2d5631d8b5497331c1438486f10de61a140044b978022004c3c04b9583f20cf25c9c01300221f7a5c8c7050e121bc43798685171f004c00889b0971b004c008878c912f004c44b402581d601d42078051041200925c5c24b048e29b25c4ca6d04960bbc13b4b87848e07ec13a4731894a1cc421e4b858cd2179a5c1c5f90bea125c2164b8181220c1a5bfc20b04f12df636e86970c1d2dee0d880cb02852de636184fe96ef235c48287bb12d12dd634b85d70ccd295e1e1838714ae0fb417d85e102622dca52bc2ff14ad2dce191835d06c21ae437283a7053e09a25b8c29f1682004a595c32b165600425b7c6ff0ad5260e5b789830fc12dbe29585370fd12db628c851b0dc6110a5afc5d30d9928f6195832908f528b6187831112cd27e624d84970a05275e54882630f2123a637d83a691cb1bec4eb48d985f60c0c46c48e18b921ada46ec6bf13f123664f4809b02e60e9246ac329075923463618500919b05940ad853d0285232e3658502918f1fd41078810915f0c2c1a746138c261aec30b417d82fa11ea44bc0110f5921f636583290806140a431c0110f45211644e8896904b1b6c5af40158f7a0052401c7c911951f7e3c487de8f6f1e6c43e47a38f4622ba3d9c79910c51eb63db88d08f531ee446347a78f8a21123c6c78d10051e963e088248f231f343d247858f221e123c0c7950f011df63d6877c895b12b451e44818f6612023b3c7b10ecd1d7e01c875e880b012420243f98f4e0fe2222c4ad088911062568440888712b422147778f661dda21ec4a5087910ee252843a8873129421c443d87fa10f221dc3fd087510e61fe843889031ea4240401380261202004c009090100460088480802b236400a48cb91ca00523efc7df002921f643e8014915f22bc00a486390c60052463c8d50029211647080149007200c00a482591ba00523d2c8e900291e1641280148f03211400a477d918e00523bbc8cd00291d9e46580148ebf1e9400a447b88f60052202c40500290fe61fc8014880f101c00a447588ea0052201c4030029102620480148e5f1d7c39747518ebe1d42000c77700011cae3be872a8e7f1e043b3472d8f0a28b2391c7850e45023639f808c80031cb4000472b8e560002397c72f00011c961b98724830f0ecc0c34a1388f6284a50ac389142929b601e8a6c94e3002453843d786460f5a5b5c527139129e61be8a78936b10244da4b5f8a522d7a550c535154113762bf84dc951f164454749fb864627ea349c6d90d2517de32385f6947f187c51f4a3d880a28f2515c3231455283618f8a0c935b01ac4d64257807e095a129c03f04a5095601f825488330fec20c469589521a522ccc4a70b31106e1fd841a882f0fec20b405b8076016a02cc03b00b110f6020843c8877010421d4439808210e225cc4a3097104a601e81288ed712c43b54a53895e294a504c31f141110b6201842c80e3010c038406d808601b2037c04300dd130625584c0827f011409f4143808a050a09ec04502790506022814084d7011c1354269808e09a234ec4b10d39099e023826684db011c1364b19963224622d6c4af0b59136620384d8885f100c217469f89621a7a2eec4090bb916be25785ae8b5712bc2d54445880a1112220c4050881110e202844295ab0b9456a4b69897e026a5b3c5c70c052d961e783f496c716842de4b618dc610fc3074b5f898a048c2854a8b887e2a2a5aec30b15292d6e0748ada96b3048c1a84afd8c8e2bf25abc6bb0bf51c8e391800096ab10342284b53849a09d25a8c30b0699278605a89e0969f09fc0ad4b4d8d66179a5a5c13906c127f64fe83669693179c5a3c6b3066d2d1608d824506a12d0e14f83a696831bf41d34b3f854207da59ec38707e12cee29385350fd12ce6373813b06c12cde36287168abb15742ac8716893b126c24e82c4964f14d45934ae795ce1c5c12e8b358d8a0d7a599c37b06f21f42598c1350a312b6644e8ad8965f01ac0b24b2d86462cae37e82a3074d2ca60748334964f03a44d04a6781da299a592c6fd0cb2197c38a86bf074d1e0e1e487188e9317542fd473b811a1cec3c187489647024c04883e6960b1a5c38a494f895e12ac2e048978f3e225c4a788a08a3f102c58245198a321af428f4b2181d2138a3a0c6450be50eae1e0874101190e961d586c507492c7e29a87ea963b083c4294b1b861629a258cc5271245284e2af8b19032601fc5094b198aba157c1d44b178da61b544434b1586de0dec3eb4433880610ca589c3c907e52c460c28594929f14fc4a74b0f87220fda586c30b06de25c2585ca1901362c2617d83f2960f10fc28b4b05898a149c2704b03841e27aa26fc6b109be17a2580c12f0a352bfe1168afd8ba217e22fbc22d0ba217da57dc0d302bd28561b0835f0262285257cc37912f12bde12e835e95eb06dc04d4af38ab6156428b4af1892a123c2304adf879a0f2c04d494f8dbe16842e0848f097e253c56f4aef86de0de440e490d896212bc441882b121a1c64576c3bb14d12bae10a820710652ba6185897893b70c144ed4ae78dc21c6438b84b10d8a198c1af82610d392b961ef83e101352b8e25f85c095c304d40b14adf94321c5a38dc43715b91c6638d86b90e31254e23c895295bb))) (q (q (ReplayFast.packedGroup 6 0x21142e185bd097e311c455484598f6227c0f0856d16d621144554c6798ce229c2a58893192e22aa65cc69b07a21c5264bc6dd03c2083c1bc889d0f3e0cec64b833301a621e4184838714922d94058816498cf22a42a5889303c2083c1bc889d19ca227c633858119722e4435e86c3099e20fc4aa8b8f18be196443c8a4111553396107837901da0cea501c3891405316621f8c5899c70e24098816299c305940d581609973160465c84fe99bf150466f85a10dbe145a66fc4c3099a227c076840d0a62139266ec3630d96271a66dc3330d6617a266cc20512cd335e076840d1365335610785ea99a7075c0e3809a99a3174453582e916c12c3e0e98b0e966f0f3c37083f107de2cdc3b54c918ab215746488712999f29a412686b30c0533360718b6a8eeb1dd42cc49698496091c4b44ccb837204f2663c6d9024614b421b8cc6993f0dc464f4cc998ba1cf2663c3510d6a14322d6c5590b591c6e36c81230e3533160a480d901ce1c8a661c215107d330635e850094bf1b641268a5f0892181265fcb4d06652cde0d581af166d2d1e2068b46997b15b42714cbb8c6a083c1394cb981a60cea65bc65312ad32d60138031051532ce15f865f05512cde59b836099631c1c36085f4995f030c09e4cad886e181a655c2290679327664e85f297a71314284466b8cd62f4a654c2770096058a653c4cd09f931be2f4804b18dd32963588600994715e427f4ca1884a290a64fc6b50d4e1d2a64ec0350859326e1858b2899331cbc3b14c97861625c264ac6f30af21c12649cb91107d32461e8869c991f075c646c30507ed322e378870299131d641dc4c8785ea1902642c2eb0d392d1e0748b4698f732145c8867d18f5321638187090de231ea641c31f0702257263dc89d0af231ea640c225047211f263fc5d10c2931f636584fe98f7162c5c7474784621dc2395c5490a0104a61a8834d0e5606943a3812898f31c8c3b2843898e70b846394c77842e0cda5a1c329168531d61958177075131ce0f982a498e300c408a4c6f8816118a50bc323142d2d1e1bb820f168e083c2f44c6d835604f2635c4ff18d300cc2174b698b7a170c2d28b6898cf15fc50f4c65809a037c0a64c6381c22ada524c38715be0d7c1b08265149131063378c4098c30c94193840298bf082c17a8a6098bb0c5418b872298b7048c1a94c578846315c2fc4c598b42260262bc6c70a01314e1b88c5298ab1a6438a4c5380ae18bc36c824d14be2e1c1a8827704120bcc53642e985d2099a4d4c23713522eca628c33f068a0c8418f8237189f08ec3c04c439026042c6214c4d827213544ff4c4b81f20d0a624c5291391311e2d28b0a877f0efc1de808c988b135c19086cc9887204c07c87a68e870c0c3a14c418b922efa61fc3f107ee0c0c50c42d58ec61062167c2d5059e09ca61ec5c90bc929f61898a7c98230c4c0908c1098771ac43024c3984f2086e38f821a986f2ab42e58966986b1e2c40089a2983b168460e4c338dca17641318610986310541088a9e985f0c4c53448ef8a6e23ba616c80f01f2042c00a4c2b80ae114a614c3210f6d309e1ff83fb09c12fce2e58bf2984b174432285f4978b2f145ee89a29847034c4b94c219212236c3df89a2983f0f3c5144c1d8a7e16f260dc4d30d9928be3718a2e98331a3c3004c17982a259c541c04d150530560fd824704e51d2e1a68b8b069d086e3a5821a891716842df4079891601e2609c04d042209e2356c6ad0dd61bb45ef8472806f01fc01b4c11877e0d3a5eccbcf17b219c43964c0f8ce219ac2f184730e5e132406c84e4981b244400980090022200a605c0e1066930260b38704912f23fc44b4b938de61bc43f280091725301e37886f31731301602981c3029928ee3698a3a98070bb41f9486390c62102600c30d16512ffe36a885a97fb083c19b4bfb82ae1c125fcc2f510812fde3348681114a2fd61078b4897e707fc2f34bf186360dfc19e4bef834a051a5c9c7e50de21bcc5c94bed848a2fae0fc8272803709cc00d82768d231c8c4b3873d0d222ab25f4c851046e24b25f3c05704e92f962e7860497c70c6c1bf833e97c3101c20486cc8eb300043ac4bdf89c612142724557898e05b42b785530aad2f761ff83fb09c92f6e17682728e771a043834553898e154c27141c58e7607125eccbcf0bd6104c3964bd190562f425ebc6f10e0d2f5611a834497a719c45564bd18012004c0088784822f031408b4bcf8cd617242f34741883e1d025e6c5e704e61714122861097971bc433c8706912f002444b4bc987ee0fc41e685e0978f15bc2714b99916a2e625c6c00917192c761038b1c978b00f401d81489787081c3204bc18cfe19e43d9c8690f652efe10585e6977b0c6c13c827703f209141a0836301a6046c0a44bbb8cb21a725dcc35f06c606dc061813e976f220c009800900221eda5dac23b14ed2ece11b833c9763183c30a82e90d3d2ebe16f869c975b10342f44bab811a1cfc21d42c3815a0b0a5d4c6d9049a188c2e38604971f00245c7464180ae190413c4ba786e205340a3805314d92e9614a85cf03d50306264811d018101ce179807305652e5e0048b9697470bd413c4ba18992138a3d9c013002200243d94b998026004400487a290c71c1437987090d0a19f445a8b990026218a5c8c89d17212e7e3398aa4973b) (ReplayFast.packedGroup 6 0x15c0a54ccf841a07f44b34cc9870e0d82663c5a10a8216f2568c3290bb208745684b7f8c762dfa5b7c17b16dd327e0498c9e99071be46414b6986ea2da21b6c36d193530d60068c34974b0dec5d240c181b203024ccc4cd1331329637d86f70df22e3a64fc0491949305e1b88c168d2312a4348474b86e21d2a648c03b1991320e23f8c90928f1b6c4a34969807e25a21ffc3ff193d316e36c8cce96d31b6c62d46ed929e2da22abc6ed0aad27161c289c4826f002c09b4417870a34c21fdc3fb082d30d60078c8296e3201c61a4a7186522dc24efcd0b13bd295652a8a70988f191c623495d801a257251bc36f146d1c6e292871a98c719146684ba5861a318a18cc3191749030618b80c090fb0cac43e49cd86e2331a310c621139933fe3258cfe9a131b846844aa78dce2a9a625c32118951d062e887409477149c51d473180821cc24ebc9d715692ae63738ab8972f0df46974b758dee2dd25bec5d716f9212e4258b96971f22745c7460b808e182a61bc6fd186d12b602484ac888b012422244438092110a6a6c19b032a01fc0bb87909a6b24540048d349833131c264872f1831352e0f9826898331da4239843918313326029804d199135262b684e09a8f15642d74d458b8e18845d646b78dda1ada6a1c1051a8308bc1a04ce199c2050a69fc2a3075934f6059806c9a77108c2804d398cfa1c0a69bc23f0685331e1268cc68bd3050c0b144118822085c2f44d35922a004c0088790994b1a7422184bf0b8216e40ec895280f701ec002803500520ad415d83a9017612840c781808c4f189c21b8ca50a1934ce13086e518fd33961828ce49a570f0c191835e99db1b9c06549c58c921b94130843f138a185418282fd1a552716130864919da271252ac64b14a933b636486bb04c219246764a458846192c5224d319a46323c56f4c7f8c8e31fa697c37b103534b633c87028bc708142f14d2b8d922ce2220c04908812ce656f8b39013531ee63d806f05150f56191825d07aa0d7a694c5910e11349e36585169a4b0dec1ba885a9a470fbc1f882fd19a53486419887106d6222a68fc007004e32d4019828f0bf20b6c2e8826c9a3b176412d861092bb003c4ae4d1b86c606dc1af4d19806610b256ec11b15b9345e34782970cad34561fb83ef07a2334a67cc47919f1344e3398215147d3446193813e8b571c5438981bb0b55343e10f822f080d343628084ff092a10ba685c045008e0d8a684c25d07be0d7a683c1f906813416143802905192576192895c950f0c945434d0389a2030c2814c3b98761432680c26106c506c643a83af10ad032e06581b099db33b41af828d00d22b7a67fc06319fb08cc1474cfb843e08bc3c849d9863e276267cc47f0b2533de0fc8231147e24b25c6c6f5171933d62b6870499e7125c2194cf1887e119a677c4ff09fa03f42014ced8086011c1464ceb87860fba09bc32715be04dc04d4ce9896212bc3894ce78b8e18743014137826e0d82672c069051d06c60d8813e88b7184422d861899c7040c2a48504809f0394027814c933314e44cc4cdf8b3a1be438b4cd7864a098c1b14cc382be009c0b1460b8c16110a65ccb4d067132de0158432992f0c942024b478c762d1a120c005001e090263dc28701620a2a633c0ed01c21f9a55cc3271571311e2e882330442101430a4b8d863a0ea24f2c80917190d764f2835c8e8b06a43a246178dc6192421f8616986f1bd437f8c0c98370b8c17381f697ef1a044cd4bdb8df21b7c60d49d1844e27424e0c321071a27021cdc3b30735259623d87a9080a011436f8964865b004c1964b9189ae03142b54b85907a291e103881c946f0c2c199432d80220024240832d17c122860768b6a913308543188cbe912b13943cfc6b10bc9178e2f18c0f098e139238fc71f11451d861b7830b076a25da2e4c5c9186d0d961c8830505fa2b7c04d813106c91c7e45488930e3e0dec3ec836f10f20da43b08185065e177c44c81e1113a1e7c44a8b6507ea2b7c1e68a3691331c7c1bd87d90a82152c2a388a11132335c44f4a3780ca05940b18359018604d41428031023216042e185bd097e12f42d7842f148d225644e879f060a0bf456f809b0262338c4f1815f00be09fc4d880c706b91e7636e8cb88e3f22a431888950fb203843ce8535113e160438f8b9119860cea44ac8930ec2225441f83b5042a0ccc19d86b301a603b42f3889f0cd2151c2c08b790e0122561c882ff146d1e760708b85042a081410b883f18f6227c5c8889d0f3a225444d856d0b0a15d427184e9171e13242638413196d2e1619d83370e3e1acc35a889f0bce138c569c66914bf15b438447618ec21f64070881f041e0de431c833b115203841bc83b50e3e20fc44f8b270ada2fdc3844845970a25523b0c81f0ec2226452f889f041e0de431c8893108a229c4558ad310f222a438f8b0c95a71b741e78ad30d960c9419389b1020e228c454854713312b4e1c3889d0f3e29241af81dd048a2f6c1fa4a498dca2922422c81f108a22aa52fc20f0c7203b4520c40d15a521163b0879f0bfe110c2e386d11132083c1bc86391126228c66f89d31142297c21b88790c0218141c386e10d1a09141e78b3514811d8642288a28e3f0ed463d883e882f1c7c3b08416908b152c44981e1113a1e7c63383b5107e22a463d889f01da)) (q (ReplayFast.packedGroup 6 0x2ec625e8491091a026c507813b0c120d9a4ebc6d50da6275c36a86d10d9e35e45d88c1f0b4228a438983cf07a60f2444685d10d2e2edc2ba84d317b615ac067817e983f1b4c36886cf162e249c1e789ef19be1a5c3d44bb18b0a31a244ec6d3113a1b0c37786f70df2247c4948c0d1b8214e42bf84fc913b1b54369889d13af223c60f8928913b1b5444e8dbb14520f3c442489d8da61b3c48b8b171b7a25541e7867919be1ea6004801100261ea2434c6d30d9e1f3455a8a91125624fc2e8816710d224846ae8817113a23ec321805713ae33a4481885893af059c1da89bb10b1227654885d10da624ac55a86cf0a7e1914535843f189a2ec44eb8679113921a62c084cd0a721b344348ca69b8f24cc36a86d30da229e4367892f1246222449883cf0dde27bc38b86970b4e35b46e2c0110012004c00a4c87840e321a6e1c0090479370621584290902004400984029b7f004400980090f4d36f62c58c698cfe280262cc69713dd17f621486830bf929e641086d30da222ec46186cf14f2148c29a8537117e22e445b8c59116129e645d88c3118229e445b86d31172168436a887b0d521b3c377871707b2224c59483b11aba1ffa53cc6d31172168436888bf0d9e133429c8981138e10d421f811b1162015c3218a7901a603843ff858318d21142583c53f160d36ee3778db98b021c126dbc0130ef936d621485029b671b4c45c4db1808a012428e4daf906e36bc47c4b37966e27ba6d7c937168e247a6d6c045008e0d72258c6a7123212c44964dab923216244054da39266162440b4d81834a052a6bfc1ed04cd12c629984b0993f01242d08a290e26327c5724d6f8d8e13bc2fd4ccb9996145a483c4cd120d0f5e1eb8d809a470f5c69142bd87ae0af257ac3d715e927161eb89c493b70f5c4ed4d1587ae35ba1eec3d707b933c61eb8d148c530f5c314474587ae1d121b2c3d706c90cb61eb832c826f0f5c09b4b3987ae2ce220bc3d7082d334e1eb8cd2987f0f5c61f4a4987ae29225e4c3d7179100261eb800880230f5c0084b2b87ae2caa2f0c3d70bc12e6e1eb8b9a91b30f5c46c401387ae004a52bc3d714ad2b7e1eb8ade93c30f5c4f04ae587ae2b92585c3d7161528661eb8a18942b0f5c50a49df87ae277a4bec3d712f925d61eb897494230f5c5084a1b87ae286a4f4c3d713d1026e1eb809a99d31aa44dd89711271157e031842119e1060e0c9819b0abe060a24ec081057e1274018819a98d3102c2824a63988e298a54dc64715352ff627e803309fd2e8e27e84ff140a31a254dc5d1188e295463d494f8ac61b3248ac6a909fe24460698336920f14ec4a24903840e2e8a47fc6a917f922d631a85e6913b109c5074883815e01b2434c4ff00663182404c4230a091f964928681109d1dde2c785790b162792258c40d153512be18d872887af22d447f8915079e220c1dd8911096212bc3c1889d06261bbc67486df12061d343f283d7120d1d361ba86e889570ed44b143d7922212bc2558d7f10120f5c4a7874d10d2151c2b6877691ff245425784b10e311dde45088fe8ed31cbc3b443d787ae0e446bd89c10eee360e1178d9a93eb04f4290482b81ae0394397474d895612bc0f085be84330c744fa400180021d3410c43d787ae20aa486c4370a1123b64b4835087af241c45a8da311060dcc13783d711fe23b448a8d83121923b60ab891087af24446d1888306e612ac25785810b7215141eb88ec9b530e344a64da781da2c0a6d2c37914e9368e4888da30dde24526d1cda30dc224526d1cce9122933b61af8ced06b936860808d909b3f089c11d8d9d89a2101a6cdc105068936662e581ea9b2f07cc1334d9586360e0c1a04d93840e0cea6c8c31b07060cfa54cc6e715310a9615283a69b1f09341a54d8d845600b41644d8b97e231c45f14d8787860fc21ebc581095612bc2dc85bf0a72151c29181bf12060f5c3f2490d9106361c48683131139253e0f0894e96370dac58d4d89817e0d42574c36b15d1361e25784b10f05361618b811d06a1360e36e8ce89b0316442be80129aff076c2c485be9afb09146954d7b871627626bcc5890e09348e64789e91a4535de4388639103535d648d80e90fd935ce16d826a86a724d4107887286970d4c354834a9ae320b431c891a99a307540cd4c1b881a23e2513c4c511d3048c28647738d661a941a642bd857a0a7c0068007144e0ca44748d6f0e120b142c488d9117512e63b984b891d32304474893e94e30de442f42bd801a001c5138081057a29c2568c25b15a12a160fc85e691ab1bd44ce4629844a0f7416343e5844a1a0c54243dd8cf618a21ebc12319a10af614f800d000e289c194808100fa004c4f483dd0bb6235437e81b307ae0f9460d82eb057a199a6b7c6850cfa004a314c6830025187630e86350c5224d230ec8330c3a20d26b6c70309361c126b5c31d067d35a62bc858b176d359e34086f30e0d289e0bd86ff147a289a2f1c0e918ee178c19b4d6581ce30c25d0c0d91741358e391874f04ad23a61e488e89ac31aac5df4d5f878a0e926aec58917f5356e26184e29ab310ac4654d578c6e355620685311129354e0bd81969aa3089c1a14c29863e30a26a7c053029534c6360871691ab1bf446a4d2f8dfe05ec1d44b418cbe2d0257ac04307ee0fc416e80b115e92c0626a8b0099a3) (ReplayFast.packedGroup 6 0x122e36a81b90d9e240c2458511095a2c5c3eb881d0b421504246871d072207845b185c1091e323426044ad8a22240c367897104c212b42d08999026a0e242a08cdc93331b3c481851112e212b42d08b351b7912b64b889030da606e436787e9071236cc1e78db114b236b409884ac92e3144424589030da606e436787d1105e04d42d085410a32271c36586c313fa0f3c41048ff9af21c5a246c543087e01ac3248a8b16fa11a42468bb70b4e292a3b6c21510a11a9636482611332275a245c9030da606e4367871d0a22122c3b683cf0fe20e1c35289288edb122c36a888e8d4b04d451485410e19144636a88890da6248c0dc87eb0e3a240c1e783871b5a04d44ee83f0896300cc2fc448b86f21b543548b370962122c28886a512e2222a352c9030dde0de413786d50d520ccc4dd8b848a23240c38e86ef0f3a0de435486cf079e04d41c38dad1aba36bc3b6815a89632cdc481871d0dde1e741bc826f0daa1a94367848b1736371c4458639041e144444288ff01da1fec25885e710fe19a421f8709183e2dd46cb8ada8a2314f451285110ff5371e4dd87030e0a19e441e8c1f076a1fea5cdc3cf070e36b44e2448b966e240c38e86ef0daa06e436787d7079e13742458d6d16df00240098b6e966f240c38e86ef0da606e458b87e9079e0e1c6d68b368e3b06e438e8db3117615043ed471d92061b5436986cf1b7a22ec45c887b0b4204d44e386c30e3a23044bec5a118b21a5c4be471d8d360f7c38e497d8b42271c28c84d3009225f4663858500122e6a6dec1b90fb5240e36981b9156a1fcc3e6892b026a240c46189dd870e357413289dc920706e43f986d31256240c2a0893292072ad40dc87f311860e1c369892b026a1f340b18903107236c40328ade9207230c0dc87f3156a0e1c369892b026a058c02587cd12062f2442c49038c7e0de448146178712098430b8c7f108a0d8a6d8c38904c20d72521c42b14850d96130836489171be42454b058dee2c126d7c3f50e2e02c46bcc5a9013519d633a8077056535a621582390bf535760ee81cb013534460158d0c942f04d450b403781fe00da505c22d1415342629e8a249a0b107c2fc4b6f80221f7a099c15f02ca04cc032809a8f4b002400880130f49284e5098b6e99d31bbc2d08c590aea161434b832c96bf214433e8dc48e1b1b1436183610e1a146a256c26107122d7c04d86c90d3612b264fc1350a82168428c851b099a1b0c64f4c9792fa2b8a5d6c6810bf52d7e6858ae514292d6e5af8dc080bb01740b24a5580ce026a30bc05f071209841ae83630c2e32d44f0815a9333191c52a463b80be330c0b089e100620a12258c6a50c762eb20dcc37b0371122e2d3871683731b3c24581b909621b4436a899916b6090c44685a1079e0e1438b87190d8a1bdc6744b5b8daa1b3c24584b1133206e40a28b5b0b422cd444786cf028a122c0dc84b10daa26645ad8c970b422cd43548dbb1652221264bc5a1166a223c2d08b35192e22143778a29079221e46ae83b10ff5325e6dd888e96b71b3c64b8b16933324fc5ad8921091612c455a83850d9e2a441308d2b115634144cc4b5b891612c455a83850d9e2a441308d2b11562d6c682c7cd0762105c40b4ce99a121a7264bc261079e0e1459a835d06be16946884c698a72076c2c18b62966b09841e78385166a1c5a62cc6ef0e2523be29a88ee895b186425686108963230425886a91186316459488b698b336ec0dc445b8d2e175c22d4adb8d2e175c30c49998da624ac0dc899901a62b6a258cc69118206e44618c591b6636ec51483d9116e35745d141b989161b3c49986d10daa22ec0dc888d079e0e1454384b1127627163778b368963002c00187a6837322ec36a86d3037224cc24581450d9e248c4448261079e0e141ae8ab9008a27144798a9b096131a636a887a98b31bbc4604c4d8016000c00687a2983f15f42c88bb69747224c1d887fe837306e4368892e8e170ed419a455f8cf217ea121c6d10da6249a0dcc8bb1266122c0a2832f0d9e06e436a888904c2157c1c28ab91536090c4984511876a1c14381883d0cfa35a2121c38504c20f3c1ae80450276276c1af86c5150e157c266899d1586137438b83f503ce169c28880af17460a142c580090485185e36482610c2a341442241b9917624cc24581450d9e2c5c13083cf070a0d7c1ae86c5064e04fc0dc87168abf0984266853b189a10fc32486171b62145c30a8b7d0b4e1c2c36485d917c2157c0044bb18c8e174452689d70d992d1e2c58dc4960f0f64191836694f318f431888f493af09844228c7e922b097404d489d8b1621a62bc8d34908b0c9c64b448b94f2122c41c86d30daa20bc40e83cf1b8e28a4377883689bb1bdc62c448b9b8e29e4367848b10d21b4436986d5108a223c49d89290f920f3c2d08a2919be1c6436186f70d3630344ba84dd160e36ba26ec53909b9211636a86ef108a16846dd8a29079e0f4c1e8888b110a1e6c5a38975013621fc25f853f0b81211636986a9124a083c31c88450332245a422c6ef0d4a2112434ca791b8e122c354893f12721b4c107892b10d2066449048698b02133429c891489171aa436786d10da61b54434889d01d2275c36286ef0df61bdc37c888f127624a43e488a9181a0f3c2d087190d3625d45d8848b0b0e0cd45edc3b11029)))) (q (q (ReplayFast.packedGroup 6 0x258c4444e3b842a2a9271cc30b061a21e271bc1ad07c5281e31b840d1aaa281c2744e358dee1eca719c09d00b538c65a08c72940b281433f8a0e8c07189430145938b261c12332cd6d0e06196431a42e58cca0b9434e4635890218d2717c4c709c5164e51486df1ada15742c94635802219c218cc635041609ca124c1fb04920c622c3c8150b0e24c2716c1f91a9937262538dc897df06845f74e2b8c4621c26e4c4a517a624024d3c565134d352e0858d4a9b3308ec1a14d3f8cca31ca14cc2991b312c9e37e8d3e893307e4593402f893200ba64ecc9d0be91f7e3fe8e070eb90cc620685310c6e2a94198889483df002c00187de82fb0e0c6d68da11ad62e340f78dc913b204140be8d1702620602683c31b07062a62059c34d069e09441278a6c80db108c2338461016601b4014802718ad2ee65dc8d069a6f19f469b4d018d861bc43798d009c530cac2024e278aa23702712c11101fa0052711c6ff1b812ff65fe8cee9bd3108c32589f31bd2315a710c6f50e7500d601a84029c3f133c6e08505020e101c1f280129a03370427e405d820e01723bfc10504760d023a8c7510efd2f861c086e51a0128c61c08a310dce0cf419f89d91b5a04e40188be09a2f1bd418e83a7171a0e0468b833d067e27646d68031018a11f2518c3811461345e701838118e60d725bec0d116f919c6004801317c1139e209867109cd282e3238a0a9833131460c407b88ee01ea2e4c6e30b91185e37286168cdb19b468b4b2786f62c9a311c6d90c452a2e3248a8a942f1b9c50b4e0d8dde267260cc6a7183133a63698e0c80f7024403d497d8dc633a22e4c54112f9100620085c8891b06dc246463b800618ea5d8c6e51761185e32386168c4f1b5c3134d4d86fa190268fc2bd1a99345e3758d1696cf08cc68f46238c462d9a1b2c6e506c91c36370870c9517150c5454ae383be2b8a6e4c38313851b3e02086ce994315246504c9f8706327a6a1c38f1a851a9635f86a4942f0e1c50b445b8dba116a57fc64715fd359e2be8d6687cb17541f248af837222ba5a8c1b916a12d1e2c08b46960f1b845834b058dba2c1256dc6dd15b5365e24c8dc885c30b846cb4c29863630a2564c3890c36250c5648a78941717445054b7386220cd20f7cda103dd252e31f827683df0c8c37a8b8d070636441d389c31b5a1d7408281ef08f6060404c813116e6252a70ec0450276026a70dcc5d069d386608d815c9c2f041407a88029c2b1b941af4a6f8dce29ba709c5f517061a0c33d80088bbb196c2ee4e11855634de344865f063a0eb46ec8005001e031469b4e0f8cfe212a6dbc011001236da544c585151138162c48df89bab205407c8e0498eb1bfc63a403f80ae09da01dc03b007e09da3cfcdd50dfa0042219ca050865139e3cf84e695c7152c5714e0d8c3210d42864e0b87fa1004300499393261d746b580c90062101a704c20b02dd381e3fa822f0f1934361188d0c87af171c3118bbe84f71b9413d421f87ae08a410f822f0f010f5e40c823504461e12163c1910afa0f5c68a82a1058d38167028814805f00bc2164e058216200a6ffc5911bfd37765048ddc889f0c843c0443d889e1154315843c99271c1437a8c929c070c6c1c08caa9c031a145cc4dff8cfe1c1a658c681196137f63ab83b89bf70dec3ed4df98dea1c126a9c57d1aa537de2e985f49beb16446f9c6850e0d1de639787789b971b0c37f86fd1b9537c608489c3068a0cfc365831f19ba32843c84def820a37b611d83449bd70e3c4ec89c319f6366c3c84d9f8846367c5274ab188462ac46cfcd9f0a0137a608389b4843b087412d82889bcf0c8407a83409bcb270c00a455f8ba6157a6f1c215146d328e2678ca298d731ac6534de183d209526efc0ef18ed26e64dc885f13b2270c6c187a29bbb203c6168a211207240c1a24dd9874e37641d64ddb8c6610342264dd9836606026ebc10517a925ae195896a9bab0cac0bb8d3f00212d9e1268b669ba710d43024dd1803601626e7c22704761e9a01bc061006d349e35f8d26968f15e45a3403d807a00fc1a54dcd8d861bcc6e5cdc10a053726017842e9b7b0dcc43d4db3820235aa3b4c769087527760bd89dc9b5f185430781ed05d1264e18e89929af31a042454d4b846a0d0a6a4c853081a211a686c23b044e1e124e3c9c70685337668680350a01335e10a833a806f109c11c8036993f03d4096816097572eac45e4a0384c21b943238c471405325e0358c1f8846192c2334bab8b8e2e8e30f86048d5f1abc1994b8581da121a5bec56709b12dd63738135166f05840af80af13bd121e4498ba312dd0fee24383fa83e70c8c0f94b358d96211455340bf899602fc2864ae5843e08bc00a42538e461d3c1294a91843e08bc3d14a59820a0d0248acdad122a0d7252ac57d1b89292e1708d4a93af164469a41f383e6275a512c03d0082143a4fec04314a907ce1b381f3074d27762be81948307060c0d9819293af0d9c1d382e104d1271e113823b0f45266607a81050f4525c61118903846a005238ec71f11491b3e2528baa8a231b9466b44ad9a921c1a246c091035a056c038c02900e1122e37a8702848703f40888be083731b3c0dc86d10daa122c1218a910fde223409a892f0b42150428c8443193e168409a85410a361b0c28c804918b228a41758c9715c9) (q (ReplayFast.packedGroup 6 0x2b862a18ae08317062c6af4c4387ee0fc418189e897df06cc43987051bf21c2439288a70d0a0ebc42a4bd5876a364a5d3c3911cf923fe36f8a1911fd233667588a68bd3017c67e418d99a6357c14e818d058906ce0d988be87cf0bd454141b3836624ba0f3c0930132079a0d9c93b0366204c0ed8e050b120f9c38287090e4a127c0cd819701f210c20d9c1b3071620d449d88cd10aa2e9c49a820b071a1fbc33981671b721c1448e856d0bd12e9e49d8ae30e0a1c2433f872495c716142ba87251a5a36fa544ca7d011a259c060c16b0181068e090814717de068c4a3490b8386353a3d3c1210382051a2dbc3c90df628a2156c5a10dbe1f140f08ae3198e170450c8c83091e39e46df42238d7634c20d9c1b3126a16dc48e8c4304460ab41dd890b0d7e1ca43d3490b836624d448585b793a2265c6e785b6921706cc621893504460ab41dd891d15121e9e41a8e89111a0dc407189d11216237c36a85350c7e30145d3833d06120c843a580170f4d2e9e744888d06e2301448588df03f2373c11b80bd10aa0bd460a8a8304e6092c4b481c1174d2a260d9893513a2088c15683bb1d1222343e2872904621d1c18486cb06421e9c5b380270c96110c36a83750e9a0d3c1a689270236091429082850376276a0d9c93b0366292e42a895f925e233654487250e0a1c0c2ba867d1b7d1c9637986f11b7d06ce49782ad0f8a06cc4ba83d1127906ce49781b3102624ec11182ad0f8a0fdc49e83d30dde266c4ed87051b7219a441a856d123a082c2f4c53501c639821f3c7050b7e1bcc3788a8d1b7d06ce49d82ad1d12076c702858907ee1c1438482dd0de61bc437783e71b7e06cc24f81968b6f3a141a2422384461fba28ac091016217a2111c5b7044621544e0895f106a082c15683bb1d12223436a83730c7224bc0f088cd0e4a1e9c48e831f067e034c28a8a9f081a23dc2a583f705da09e4025816302360d3c3398b4c8a2b07842ef87c50a46149c298892711ee292c1fb82dd013627f432680b915c6058c28a846894970f4c49e48cd8daa23324afc9d91b061e9a466c105068a0cfc014830912bd1c967448e8f02120d1419f86cb063e1e9c0148ca1091a23322dbc72512690ab615689350b6e1fbc392c9c11d1516de1568c430b6e24741f88e89111a24bc29a80e3037e1f144ba82cb06ea242c46f83ef05da0bf417d883510aa18fc6328c15174d0c5618e8728855b0ab43e283f107de276c0e7892e855b0ab442a83150fde088e4e08a0904463a0a18ac2ad10aa0c542db891d106a3a2444683710c7214d46b283f1037e242c46f80e3180a051c5c5872504e60bb41f7472581c614d431c8e89111a35940df890b11be1f0c0fc81ff0e4a1d74453431597aa204a156c8350b6e24741f881bf1d12223448588df0f8a292c3f7892f12ea076c165881301c60dc410585350c722a7c20a8c05028e2e9c5c585cb062a07ac5f982ad1829292e52583f0971b1b7c38a45b787e21f144cb8b8d068a0cfc365831f006a140c28085b7125d2e36747899707e22e34088810f02121e9c50483ef127602d46dc81e701320c1a747c99713b21e9c1178e8d82220d12621c9351026310c5108dce9d17373c4e88e82971b059c49d4a4b83c224ba518c31b02fa1bd45c683a71462292c6764e89917e0dfc3e2893b138a24f2743c3f707e20f344ed4e8582221e9a3b4c4cf09e61da2741c345020a1e9a621c345067a0c7c6214cb38bc2026c03e8cb30e85088e11a82230f4d2f565108a0918862f543d34e819abe065a5c4cb8717111de61ee87488ed31b1c2688779080d047e2858509023e1da2559c4231565267e2668539133d2dce06b8b729cff01ac324828a953b174454e456583f608244ab44318aca10c2097c4d5025e147273ec3f707de07744f44e7b92ea1bb273cc6f70e2e31542d986ec98db053c0618c6c9cef38e41994c558dee315273acde90c96325c526822108092f6e5ed88749ce706e4369886c9ce319646f04e6f998a2102736c58118113786240801300120044201840709f9122633b82b3091217aa138c2711bc139ae17b82769cd321045fc8e67840e09ca700cd791081331633e8e008dd3048c262850d104a0d443748247049a092c0d386cf0876014c662876491db0c4c60888ec807f18bc01f4c91849a363c311835105ae3242711c0c507511bf637e8e229cbf0bdc17889a29c2b1bec1d382e50e2936762e88a4f128a29341108d9c99bf0c8c70a4c859cbe321466f4e65861a08541d783329cc70a8c46c82c49abf334c14e8d5e9cc3138c35888b49cbf167462c4bc390822fe45e14e5d8d0619ec0084e5b8e121c143798d14964f03140638b269cb339644608581117511de23b847f0d11396660488c09caf149c2628a3b0a1204943b4431985ea0c62670cce102c1394e11d8e529cab1bbc3824e53844e101a6a0c31b07023502728ca4f044e08ec2024e4f90420df43ed45ed8bda1b32726cd5d1185392e36984370c561812724c31b06fe0d7a6c0c20f04f106860d08d809bef19ec6fb4b4b864e2d2a723c53916c539162cb850e9c87126c3454cd9842e3362085c10b01f21e4268bc3130e9928c619183a91462032c68b477987ba17ea2ccc7790b31390607485e3112938fe127800086c7158c2d7427d86820d8c13e8464851b2784057828c9c7b) (ReplayFast.packedGroup 6 0x35a41acb0501ad137626e80d688b7116c06b48139762035a3f7caff01ad1f3654580d68c2f185c06b47c98bfe35ca3e0ca6301ad1ef654d80d68c3b17fc30e47b9945e035a3d8cad101ad1e7663f80d68f33311c06b47898f3a035a3a0c5ff19051b965b080d68dc7283c06b46dd98c6035a35bca4901ad1a763a080d68d37309406b46979866035a332cbcd01ad17de2fb80d68c9f2b1406b464d949e035a324ca6b01ad191e4ff80d684cb099406b425f84be035a306c60d01ad096e12d80d684c7098c06b443f887e035a304c60901ad191634d80d68c331a5c06b45d98bb2035a130c26101ad185636e80d68c271b8c06b46118c8e035a307c64901ad175e37280d68ba3191406b426b8bfe09aa134c5ff04d116de2ff869c84db17fc13644818c32035a222c61301ad110e30880d683df185406b40978c1e035a04ac5d701ad023e2e880d6809317fc22240478bfe1932021c5ff088500e62ff864e801b0f2437d8b8c8007000c3e4400b863a2392001c0950de21c14001800b001a1e8c006800b00061ef42c087ad0ada023c3c681ef0f2200e43cc830b06de010c45087b90b6e2adc4d84039812a0124023800d0006002c3c88adb01ae18943de85810f5a15b44cd8665164a19a433c89b10f82171c0f78313098a149c36a86b70071025600680030016025400a85750b0a120201cc00300160034047878d0f6200e45b580d301b6038c075878909c20e34209834508022a1204ace550f99023e00680030016005404785890f91023e60487c8808b0fcc1f882ff0725010e0698097012a023c021804501da03844db87890a8e272a3cdc3b116b91e5638c86dd05c919963dc800d0006002c3c885a10cc91b3e24984c08c07093430140a184e6028413a46658f7201240068003008a002c3c881570dbe259429087130d9619921a9c05716a50b4e09183750daa1d341a882d3049a1b3a072c0e518ed07be3cd81ef0dc21f320f7c3530f360034001800b189a1fbc3cc830d0f220f3c6d6838703de1e543c683b110691e563cd8c4d001a000c0058791079e36b43e486ef06a61fbc3cc830d1c1a21543d68795075e204a42acdf50e0a34e42be8480906b0dec6054813801a0da41c38b2903dd1fbe3cd800318520dfc68543538f3601140238095011e025c56c8b070f990ab600982a88367031421840d781ae21544af893a81af24ec0d98873055a229c48e80ed1026034c49780d70fde22fa156c93b055a249c41a88a7123a06cc4398935042a2e7c47b83530f8b15b45b54353925e035c2a5893d117e07843e28a1f111a39ec1a983d118aa36fa446c1b310e61b845f7888c914f24bc736893a855b0ab448e893b01ae24bc45f81e10b02331c49e42ad906a24d406b892f0a8206cc4398215117e19cc49e82ad154a23da41ac92f01ae22fc0f08835124e150449d893d15c62d8a41ac835123a24ec06b892f0a8e22fc0f085811a0225542de867f0cf236fc2ce893c911b28dc4464835836621cc41a88a706de269c44648a7836621cc4a188a7061a237c19a494381ae22fc49781e10f8a1f0a41ac1b310e620d41bc820716d615b44a1833a934f035c45f8391125e07843e28e86933f2bd40af427f84fe0d724a1cbef1275237e06b88bf072224bc0f081b310e61f141fb83f113b60bfc1e38855075e229a3f7c58919f91f0e1c88e7d07e20c144f44751870e361a392c7510d290ef637d87150e2e0ef456a83a7074a0cac4d343bd801e0ca44d383a886a711fc64240d7917e24ec0d9887301ae0d4c48e83bd106a0e14446830b1d0624bc2c0895f17de21544b1897701a624d4392870486a724ec3f78e83036621cc1a987c31d123a3a3e1c353126a1fbc0d9887301d23a0c4a187090cd22d2410a8a4a86a724bc3f781b310e616244098ba5114e0d4c49a80e91d06257c24588550cd236e21a9cae3125d035e49d87ef0f86247429a81b310e603a406b88351d063a2c1a989a11d0a2972466c63913422b4c5a447c381ae20d41dec92f127616040d988731d06257c42a8a751b69035e45f88cd125e035c49d858117dd035e49787c501ae0bfc1de88a707ee0fbc0f189e8877b06cc43987ef125e035c17f83bd174a204a1dec1db07ed035e466826f036621cc74187ef125e06e446f87c50f86215474880d301c2039406b88131a46229c186833304021c8c3a7899f124e095420b888c84ab1d340918351077a0952748c1b310e63a0c19a81b310e60c2c186888d114e0f0c1f881b310e60c34453830b111a3a0c3f7892f0f8a06fc4ba89e707aa046c37389270a5e051a466c91d119a3a2c49d4e8f980236d2745ce890fde14d40d9887301d23a0c19a8995061a15b46dacdf9114d233649a87ef117e06cc43980e91d06250c46682ff10aa19cc6da48cd8fde22fc0d9887301d23a0c49787c5119a0fdc1f78337037e25d40fc8aa105ce012c14248cd836621cc185830d119a2232744c92f15c62fba742c56d17dd3a0e3f781b306f621ca73cc6e10dde0f3c38b4961870e0fb417685e10262056c4b0835c9cc31bd452b8a2b1ab92c961e48b251335373e058815a9b73250c6dac2151691364e1ca83931b070f0c19183a699fb2a3c67e4d4f883600840118338975b08b45d641559aba05544f34c978a92325a392c6c31b6a1c92698c06b07220a3a67ec7250e09))) (q (q (ReplayFast.packedGroup 6 0x54445183090786122c6fc8b41168d02fe2d388511262054c0a78831040e0de40a284db03721eec46b8889061629d44bc89eb11460ed406986f5101e18fc17a858f1a1207544c5849f124606546e28b7b04f2305433c804b003224b40ae865501e2055429188f3089202fa1adc3790c5a079e1268b3482a329d44bc88a3076a079a0a7c851029e102c0a88dc102aa24b20a8c14f081622ec1c888510de205441ad888906ca13ac4968ac9128113ae2eb8261102613443e0435b8de2102c1b7830b02aa24b433c896503f20ccc1da898b101d055610a89be82a3053c4288155111205441da880f0b1e040c68481d5033606545e58d9716f601ac32a415582aa1bc41ad84ef09ea174c5218a2f0d9a1b84499435b881624b410a89d282ab2f5c33c8d131259054642881551915053e42888bb11322d1c2c7880f076a05440a786b9111109fe110855e82ab19e46f1892c829f0e440a784f702aa2a3c1f689db026209fc0ad414f89d62d1c1c8850101ee041c00a85db064a1b340a783cb14160d6c529806502c5053e1c889e30262053c4ed83ec89d70e4436586bd09d613c446a816500ca282c4ff48d58d7a1b2c52981dd079627fa44cc8bb10a20544382476d8a922a6a35cc36f061628dc4bb81f90abe24b224fc3b50e0e203c24f810319a116a6339889882a30e4436186b90de21bd45a38dc5114613f4281830d075e054406980f7020e11d44f88a651111169e0a9893105b22d1c382893106631bbc4994305974a203a0a6c14d0292070c53642d98de234e2141c99b1265087618683b10665079e46a880e82a722ec0f3888902a60dec48c80e9050627da0f3c1e71062054c1bd89190a6a03a4498863f05060cdc120830904390a0e0f38831140a24c2120ca5f134108763348bf5125a1a0433c867f10a2371453a8bd51146203c1e18d2e840b26c41d441e782a60dec48c893105b2222449981e707760f4c50183d10792326c451809d13b60c2c1bd853501d206e43dd88d7120a0ebc1d88aff10a2203c49686311c8227ac6ef840d03f202cc4798ad30c1e01a410e41e781d21bbc0f3892319ea31220f3c37b01d2258c4f581f90dde09bc0a286df171a1c5c2d485a713b608141f9869903ce371412082830eda24b2102c6ef06160dec29a80e90f76235c48283f3037e28c440783b510a22fdc49685e313d6377c550814706620814091811d12461c8c47f87351c650b660a9837b123203a44988933079e0b641c283ee85b3072c20b880f05fe1c2c42841cb870a0c2418688a30dea0f0c1d38a5b000633ac0bac2d90e89054e3f581751062054c4ed81cb060a0e444da893282a70e4448c8b0f101e2a2c0a98a671111054e56a88a3061a0e44587880f15162464076815307ea2a3e1e7893282a70e4452989e704ba054c14281f906712a2e1d88a8b114529561da8cd682eb24c40ba8a05841e081c496885113bb2fdc49941758fd624644988175126509066ff8a550e090746501871682eb0de419789dd11460c3453a83370666214406980ed15fe203c5cd892d03aa2a3c44482411b8a15f40ca81d102ea2812120c26f0cfa2c94501807d0e8609040c14b2587e620d41768a6093bb2e6c44489eb01a603b440781d5151e27745928dc4966b0bd47334b0b82620d72583c4b70e612c161c4826112a92bfe1d783b110a2203c34089bb1a52359c3788dc495fb0fc416d81ab016a026a57ac00f053e0af46ec4ae38bae0d9a56fc4cd0c261b32001c0031d0d1f0e00187c292c3000c4b04adb800639820aac00302a9062e001818a95b3000c6214ad580062e9a47fc00311fd0636001818c8ed3000c3b44ad3800632ca568c0031d012b160018e4c956f000c731497d800625f2558c0031ca52a760018d5e806b000c01a4a9b800639d2545c0031cf90a36001828c8ce3000c3384a85800637a2535c0031c3d298e0018bfc9327000c4c948e58006239252bc0031561271600189c486cb000c1b24a138006284a529c0031ab904ce00181328c2f000c30b42438006090a4edc00313b5293e0018cf08e8b000c3a24a4b8006343a524c00319dd28f60018b38882f000c20b4a318006334a517c00318c1287e0018c809437000c61f46ed80061bb235bc0030d6d28660018bc8942b000c51e45e18006178243ec00310f9100e00184028813000c204447b800611ea4f6c00313d911f6001847c880f000c20348d98006236223ac00308e928460018b6c941f000c52b4a0b80062b7a4f0c00313c128160018b0a9407000c50c49ff800628523b5c0030ed527a60018a5292eb000c4ba49b7800628424dac003143526c600189e8934f000c4da409b8006026a4a8c20b15490e8e59a8135070e330a1d0c43917c9063e60280571712052203dc003091e126c03f8173031e178424e82c912a20a741d183a100f6026a28ecccb0a3917fe2ff8bae932317fc51842e58bfe0b9206bccdf01ad25f66ce80d692cb2a7406b495f8bfe38524aace7f01ad250e72880d6927b17fc5dd493b940a035a49acd1d01ad24be67480d68bbb17fc2ee492797c2035a13dc27b01ad247669980d691ef282c06b48e59b3e035a46fcafd01ad087610e80d6917f280c06b41f38bfe07ca453cdaf01ad144628880d686cb0d9406b488d9322035a352c6a501ad21ce4be80d68b93172406b48559b62) (ReplayFast.packedGroup 6 0xbe66b687050cfa21a216cc4230a92269a165c38d1bad0ad615a88d8858f0c0417c809a855f0bfc4b642a5835606a44fd429b86460f64370895e8507175c6954255982e09dc029808c847f192c53b41f183ba280a0f6c1dd0d6d072e1bc8a728377108c0358a85192e0884119804913da13340c1c0f70a0105be2118c5709da140a0a7c08f0d9904e646c85e1056e05cc56840bf89f20d0203cc94301fa2392016c20b173d00560dd83f0800308fc48c88bb000220c405f886f120a18fc0f6856d005a1fac58f837d002a0bd409c8079101e362c071888916d6248c6028a8302de138a03cc931017e21bc45d807911120dfc4e2893280f307b449885910afa37143298185000220c400a82f5005a1fac1be823f12322c7c2b6863f017e1eec46b8905182a2a0c5d089670e721d543ab8079041624b433c828280f30df45418c150daa09cc13c824b00a62e2c47683b705360abc03c82b082730004418801505ea0aac01687eb06fa08fc48c81ed0ada18fc49880bf10de22ec19081390b2228842be80f906fe37141a1888903f2062433c82730396091412685d10c921b8c28f8922827302fc4378321017a003c0008831002a0bd401687eb06fa08fc48c8b1f03da15b431f89311176203c67c80e316d6248c09c888906fe2fc45f68ab88273038c155837d0f76235c48286d5180a1e9c60a8a8309c62a245bb83ff11460b2c1dd86f5054900560008831005a1fac11f8919163e07b42b68931017e21bc45d8851002a02f4190813917e2312c1a18889101e034c0a789dd1259053e1be863f0daa138c35886b514fe38bc3d38c050f76235c48281831aca139c0ff8c0f0e962ddc348895705a2195a09cc015017a003c0008831005a1fac11f8919163e07b42b6863f126202fc43788bb0f76235c48281f917d2053c40780e316d62a7c491840d09aa23cc0c1888906fe271409c86e716962ae41e583cd04d216b43dc41838c7e0df40718a9f0826105460287a71c5e2f3c4b48e5f04e5053e42881ed126216442be82d91b89005642880bf10de25c4428814f005a07b411f8931017e21bc0c18015141a0b1c08a418390a207b449880bf10de060c2c8857d1a9637143628d388307005c0008831005a1fac1be823f123222ec05f886f06fe222458f81ed0ada241440780e316d63014271892302df0ffc1dd823f123224c449981570b25053e0008831005a1fac1be823f12322c7c0f6856d126202fc43788bb11ae24145048ddd002a06140718017046a362c5b5833d1112248c18486c50daa30143a58365126500b605f886f11760e344e0802d10a228240f8402d829e22ec016892d126202fc43789c1071a07b411f8919000220c4155893302ae266c4e28d6d0d12222467c8c5f020207546d98a4f106a26d40558182829f22ec016892d03da08fc0008831017e21bc1b98889029e36844288cf902dd00b605f886f071a27044e88015005a37b20f8c02d120507b611f891917f624c20b7c0011062082c11f8919126202fc43788bb06d20dcc1be88890fd62f8c18d8bf1138a00b40f681f102de175c35b85110126046c09a869f12462c64262892e847f24c41988001106202fc4378931117609545f1888906e61c143818d6d168e15e432d86791a722d7c4968c5f060a0e344e08da9134a0d14365831f006a08fc2808ca10a7a110432888a6860b24c405f886f11761c0c3828b470cf200046b68579106209545f18889125a2d7c1b98c5f04160bd432c865b039624cc41a861507a616ac266853b0c8e2b7c190813c84ab24c405f886f1176000441881091c4a1fac18f837d04aa21443828703168e13c433c8659125a24cc4f7864f18be222212ac0bf10de38944988d39168e396a0a9c43f025d053e05f886f07063644504802c81e30e0c18d877e800322ec05f886f071635ec0a98001005b02fc43781051bc900060788889017e21bc1c58d7b029e24640a98c2d030a1fac000892d0e521afc3658321022a2d9c308864b11e6153c021851d0e36248a000c0bf10de35ec0a98c2d030a0e2c0a780010cd219cc42882ff195636341908114800302fc4378931071635ec07888890fd618c40a78919163e054c616818501a609bc3dd8905112a104c20a83050eba0cf445183090d8a0c842ab8115004e00b406084010bce00041018851137a0bfc164867d14f60afa000c9190fd6030458f83750daa061449880bf0f76235c48287230e5e255c000874f0d5a0a5c33683b304aa0e64499892306cb0eec2c94305912a105420987bb11ae24140fc8ae5179e179c05e86b10b962f1c4ab4153817e21bc1c5833f068a0c84572414f932e00545728e8c81e302fc4378e0317e22f8c18d84af10a22b9449680c30ce633dc49340bf9262054c64a85a710a2054c49880bf01e2053a0e5c7eb0c8223ca0a8c3b515d1053e3f5837b029e1bc44ce880f076a038471e414f8fd62d1c6e2837b029e24b47328df91145053e6fc867f114634a418240f190a222ec0788831029e05444074155870a1bd467583c314b60fc417e874482a31fac0708851076a22ec1bd81cb0669053e1c287eb06f621440a788a30dea0c8c1e18a5b1b06262c7188cec829f163c18683af1cca0cd449680d3179637346ff8dc481e322ec3f5837b01e102fe2d3893102a602fc45d814f10620de442880f194ea)) (q (ReplayFast.packedGroup 6 0x1c823b3c24d00ae0d4c01f8b8704120bbc17985c28eab076c1f942e385c6026a3a5c6df0a9e1c5a3a2c06905111cf656c83ef03c626c239cc52f122d16962d287048e5b15d42a28b988e4315d444b43318a9604d4324843f0a320994198471b884614f467143a3826a0e1c0f081630746019c5058a988ddb04241c6815e8ac304241c68cdd02ca34445574487899e15cc4a241bd81c215820b8c31b0bae1b32095c12b02e206f212ac7ff17aa38042434087810e09520a6c0870299063e043818e8dd3021c544466b810e19aa2dac0870b69159604385648dc7021c4ab40b3810e02ca200c08708011b5e0438c188bc7021c2f146b9810e25a21ffc08707fd0eae04383aa8d5b021c62943bf810e0efa0e2c08703891a76043874a8d23021c4d14657810e2f6232ac0871789193e04387208c83021c3964473810e11ca317c0870e7918060438b8a8b93021c556408d810e02322e1c08714d9061e04381868b7707842cf423d800a003c11e45af923a098455c84408b0718f4413456990162ca43e7456781322e022b1c2f51a99044e0c281128ac30ddc5ea44e795de0cca253c0131b850d2635983490c09129625f8462894701f44d84471810e048c0d185bb029111be2b0894e88db159c2b486cc88cf0e2c4cd83ef07e20bf44f4893d0e31113625f81e3000111261e985810e310d9621f853f08c10d8e1188de68663150c2c1809b13fa12fc2344301899a31aa03cc5d109ea01e4211864d11ca119c23082310476042469e4087810e243a129c5d1011e28ca117c59f016e16720d7c5450e11021e043891302ce266c2a784e70cb226aa045c22f011304143b840878662240436b84a7094a021c04487e30a5e13bc226408986620224291854b11d618ac04540898662094c43388b3071a07841f883f705ba158c000856d09ee02e447e809b0a4e06dc57d89c8810f22cc043833112021b5c1298867002a0e341bf87e3110214bc224401581121c141b181af002902262ba8589002a16ba043c9010112021a045c6d7094e12941b2408786621b5c04340898c4a0cc2043c33108e211bc236808b0112021c18085c70b863082198c9130dde16fc2388087011611b42378089066223ac47e84a31842244c2e1c6ef0b85128e29884a50946376a2e1c7030cf2139a198c8b30662219c20e88fd08e211bc236808b0112021c489815713361c1430a84e70ada147c32c883509ba2dc43898a030a12153c2c489010a4e272407187e3071a270428a83f689cf1c146b6857509cd17062a787128ac71c142cd859f0ac61bc454684e6883b10742dfc4f70e0916f62a581e10b3516ee36c8c908b730dc437445b586e223b22d9c6db1cad02ce36c80b28b630ddc5e143058dae0c121a9c62f06a506ee2a481ba8b5b18444be45ab8ce638ea152c1ad0549054e2a1815280070e14001441d89ea10722d3c0931589169627b8daa8003170400045a38b7600022d0c5bf0001167e2de80008b3b16e4000459b8b8600020efc1df0001078e0f180008393072400041cd839a00020e7c1cf0001164e2cd80008aef15dc00045758aea00022b9c573000107860f080008a7314e400045418a82000229fc53f0001152e2a58000897b12f400044bf897e00022c4c5b5000116162d980008b07168c00045818b4a00022bfc59f0001157e2ce80008a9f168400045478afe00022a2c585000112ee25d80008a7b160c00041d983b2000228fc589000114262d8800089f3151c00044f78b0200020edc1db000113d62a28000866313d419888eb04a606e400088b31226055c30a878912ea13dc2b685850aea162427388070c32228462c85a1120113de3768c1d0a46372227ac8fd09df39b400044ed8cfe1a72273c013002200243b3444d97a623f220dc613087e07ba198c8b304a600044878913083623f40ab8789066220a422687e303c21f0c29881b9065e372466385c9026a21ca226c90f04a6106c47e85310946129431e837b089a1034484808f081603a4000833110522eb446f884903f213b419d441b8002244c6dd890e8663129425181b90c8612a43f184e708a611340258051066223f46e4800106f2243c12986131226055c2d08a2918b20eec17585c9023604d44578880866306e41bc88c908da1ebc25384a509b6244c00085470662142428786b50996046c277820f03fa106a277c33701a6272c45944e78946129425487e30a5614c400088fd12260cc648088b3121e078419844a98c8614dc615441b9932106a24fc3bb1585112625384a5076f048c28743658a121ac41804253800222cc31283b712260d942e389090b9e1acc25484a5037211243f1860709ce094c24f884884a7232404587af09da2be41998b730426094a273c625094a11243f18913076e0d942e389090b9e1acc464846d0f5e128c273884909da258c59480d301c220ac47e88070ec631a45598d4f11d6260c22644ed875e0ed4487889b1c0a201a273c909093f2fdc48744498c4a12a425281b90892220424f839109cd127e224888103c2244c24f84eb87a60fc2273c829049a181a24fc3b706ca1acc1f883bb14d220a44ed83f68893078448983cf16790ede489836906f20dec1b788290fc6220445986e1079e2b9c00081e10b4a276c5b243658372189418043318b02391a182c52b12190c0625284a90c01) (ReplayFast.packedGroup 6 0x360a3bac84110ae271442c474386fa2f9a173c2610c1e0b9a399c859109a215c386c6ef0b7d1b9e28f8a0087f714e465340218666336c65f830f062200841fd46bd8abe0d72320c4cd09a21af418d838114960d04084895d0485109621285048c77089c627449d8c1e12722f6c5d5095d154e29385310fa6213c1d18846898f093428e446b932e04443c0438982ce1c0c382857d06bb19e4707435999da2372173c385079a282c4ed8ace851f11b42b541df8cfe19e400841ad8aea16820b6c441090105a604d89fd03be12940b1843515b9017e1ac82e7013627f402f416187060c6c59b413597be154c3208774825f05b40b48690816f0c6c493406580ca017e0ef816280671ccc2a080030e660e24373813513e204bc3d1803300be058c05b863b035a09740ef809a816f04d41c48a9910aa1b2c0218aa68067017c09a800307122b8401988bd19fe278405a81cd122900ce1c4805f15c2058401987cd0a86000c3c6885f006206e409a85c7016e2a641ae86cb048a2a9c21a8ba2816f017c1c4863b13c206b4122825d051e026c30d80b71ba6118a097c73300061e3442f81b90dce04d41c48327157213545a5824504c21d0c0358ae10a86131c4ef89e1025e1c3405b84351756192c14785ed08d51d0e39983891572098426a80430a822a9a0b0c3890dce04d44f8800302c21e8c193874282c304d41c4805f0a8205823c6c3890dce04d44f88003063626643a1c3890a822dd2399c8b90007078400146e38e0215142ba80108daf0f3458546a780d6152c0b146958da230ea327c539099a1b7c407416f8c9605ba300c1df039a026a2adc4d1080d156625f809a89c3077c25f8000894713042ce442589a21094203449d8bb2096c20d447f82361472232c4f909ee25fa044c38d13861fd46bd878d1c0e02221d0c54b165d0e7e2a285751a5a2792160c4cb024a142a15ec2fd14a5031e0638e22857326bc3ed838b0fa108fe119823e856f023c2fa42b581fa044423a4077870a000c03b81cf13b60fba141c64f0e65064e21b8dda83230e141308282831b1a54351414d8246048404685c30e7e0e82053c0ad014e119206ac247029a180406a814b03821ae20c5cc5d1c360d3408e82470e4505ce20986e28273294c0b2407b857a01ec23c847f0f3e1e4403f8ab70cfa24fa03dc07b027206340c581731a6a1bfc0bd8ad100fa01fc50a820482e70af4040819702ee05cc3c88031093a009c164829d092202ec04d418d80f6076c68f407b80f62a740c6849b1a6a156c2ac81911426128c0c9419180f62a740c884e0831b01ec54e818d0e8626c416083a5056e13820c6c39f00f60e9415c818c80f705ec03d8d34831b0ad40c684e080f70af40bb807b0f210b0615e8a8105920b0403f82a30f2231d469a42f982ce0be438145a79386375c50487908a3b06e455e405380a639aa1e3c6cb064214721e2c57d13ad0e7e15e88c3136201f41e28a31078e1784270839f02ee05ec3c8849d1a6913864618ad109c234d42c8893e89c3354c49f44af8c9627ca217c005001e03f4531850309ea10ba085c8c3021637ac27084af1c0601dc40945718dce282c57b8a3c8217042c49088c309c30e2c4cb89d919f63a343c8410b9bd61fcc29a810b093f24fc49c820382ce1c0c3828d6d0cf207a62ba8d34821724fc6f587f31186042c40b80e302ae1c142b687030cd2138420688fb082a104c1c5889111ce1f2c5d08e2f09c6100435a86a706ea15c430d860f0bce1b5c10181e910b2127c1a645719bd61fcc461815709c2103447d87050ada042c40b80e3189224ac27184c30e0619a46bd840b071615c451f81f90ee20cf40638791004e32d4147826d85b609b22b8c613087e14fc1b285850a2d13866f587f30ae2205c07184e90ada13822b8c10b118513865fd893e82170e2c51089d919f6042c1a244c795c204d42d389de88e714c431b840d0bca35542f58c3d0d62172c00f80db09c21cbc2b7857108e50e3e27084e9098e132407584df04061b8a010c02300420cea1b1c38f06c51ed627b87008c2f185c09688be8f5b25640a4472183b2026a03ac0751242247c4cd86790e411e560b38d2c8b4b27444e18def0f590ace2ba8545112d0ac66378278854b027405942958b3e06d6247800080eb246c03a889f052a248444282a5105a0c7445b800b07920e2c3ca83ef036a276a152c3731242247c45b83c910510a5603a889f12361fac42688b707860dfc67583f1054a02d44ed8307105a0b6c70480d680eb246c45b884900ea20b41c5892102d70f4c50189db03c60fda03bca0b03c6000a03ac91b116e1fac42682f510920eec31886730f6a233c49083cf110a247c0b387210b4a194c1d9831304160acc158807700ea0a540b58d61073505ae0b5816d0dc52126418882d10920da41be83f103c21f9a424c91f1242059c4cd8721105219644f7888490630e2c1f783f11057073c4ed48298fd62134390883518be119c416481386fe2fc41f783f103b6073c6c589db0311165611b869a892b12542ca480f8a9e145a171c2c9058202a417147eb8fd6247a171c1ad05c51fae3f5880782ce1c0a3f5c91f0d0a19f444b87e38de61f062ba87048f77179c51f85c502e11ee621f86508f5f184c21f8af28f2b1bec38b8795074d1dfe0e781e301351c8637787051ada))))) (q (q (q (ReplayFast.packedGroup 6 0x196424087b9088518ce37886590e05187e2ba87a48bdb15dc2d74529824614a40a445958b2a0052112c2250029179669d88090d961344267849b0ce117660098009002210120e8c6f90abe0742204c5d90811178e0b389ba8b7708b400a45af8b5e161e2a285868b5f303428f89e48af3173433645638d4a09ea22bc4f7194e1b7c2a7898108ae1672299ca19002912b62d782610f7911c612686d9130a25ec2e785c288d730bc42e445b80ae18cc2998b55160e115217ec73f0119074622681d081cb0e440728a5307a20bf41f742dd87e20fdc59181b705ba026a0f8c38d0fd5022640a8811102e02243fc838b01ca20ac1f781e3140503961f883f707a6276a044c26f00ee1fec229881701121f3c37783130daa20043c58e6501ca005417f845b101606640fc81f1005206fc40283f30776280c1a6809d048a02cc307874483e3114c07485350dde07c44028147024609c4406445b8e0a34e43bb41f190021e2c01485bf10150226137839101121fe4732801505fe2b0c0f883f688a70dd41b787cf01121fe2227cba50e39029618b881680ab015422980a50295049e4b381270119112e29c8980871f19dc3378637081a309c1c744458a6213a221dc6810dce1ffc6bc8b848713059c28f873a860b072439042d390fe000c4134299844217b2125cb151a4a1f52120c87107ae206a10fc6590889062e105844705ea19cc68986511582062c332868d08961a8a0d2c20b0ac5062e10a85ea806b399400ac01510ae147c18240298a6e178c0748d56802b00543a9884d10ae00a441d84ad05a500a63a9884d0fee215c12583b1107e1bd40768015108e215c2988299140e214a00ac857034a213c20e884d002a20ec014856d0a3e22843fb4029883a2fec426401590b2210400a838d0fa61c340c54015908200541a2833f089e00a401a84df0fa500d600a8c511082087c1a28189067e0c7c01a88190d960c24120883d06e6069442784470daa210c3c9852f024616e4426830506a215e4280858b048a093442c845b1095087e137838b0ee20cfc190821e802b210400a826f1af60e2c1c4846b05a7062c3e942b18f8a395200ac01501a606944278447048220f4421879310320ac43e985e5024614bc1b98471034610ec0a381490eca027c0268c5d05a50ac608482b0802b034c0d2884f1082090441e88430c3e206431d87d302120e344268b6b0ada395400a854b0b7518ee1b986d50a5e048c0d1850d028e052435a84cb013e013435c83508c3f06944278841048220f436a826f1af60e2c235884d0a4e13141c488e90fa50e261c48840834b215c0b381a48bcb0a6442943c78d8202543818d6d0d110af656a82bd0f850c5e0b3880e834b21041388858803332ec18b801905ee06921c4c9c1043e219a125c85910ae092c1e3881884971d4c4268241107a092c41d836f161a214c1c48b5d0fed0f1e3a9884d1082090441e824b10760dbc185833501da03a43fb87d303a60e443ba42718a7e153c3a5844d1405092e42b87530c76062e42688430f260a6442988490cd2062c4238aa503f2355c23980d30fee0d0c28f86c50e09062e42486690532214c120883d109a111c2f2818b0236048c427853f087e14642a7885883170a6442988490cd20f1c40c8639048220f429a8d65088e1794421879303160eec182849b0aea212c41a8858831718e41ba86d503160d3c1a5874f06122d3412581f904e21eb21e3c8410532214c4248669088e1794120883d071620c41dd83c70c620dd436a834f06122e545a643c790820e2c0a28241107a046c091884f0a7e184c21f8647078e1354525833c8bcb090441e8375065e210436a88430f26187c2e3864310320e2c41883bb147e17940fc8023067a0c241a7834d023a38fa424c1af0e121c0c2ba86f110950a6614c88068c87090441e83750c5a14d442187931aca188c424868d024620946c7859707761c6442c463b8ea61f4c158c84d048220f436a88411382219c10f863b10a618e41b9838d03f212b40f083f107ee0bb416e83bb0a9609e4530804b02c6046c0db834f0136050c35984bf087e0ac226fc54b03c20592256c8411382219c31d8853043e07e41c688470a62190c6a48aa5153e19a4069833f09be1b14256486790820e341a2833d020a113a42ac4f710a31bc438248498c720dd436a824d0c462ea46c284390eca062c3918c5d05ae07fc1a880a1029904e61c6810900ce04e23b5c1cf0ed60fba414c77f0b3e166c2c085588ea713bc42b4487899a14e427f435d89ea121a14cc7e306b90696185851d16a20694317808d0ea61c8c66c8298902737444a545ad89ea16b2407c51f0e091dd664789b481ab052c0a48313182229f41a881c501be03522eac5d506521b32399c08f0d1617ea227c31f089d0c1672a8858803f165c18240198032007c13a4317862e362235ec64b00d61a9c5a2828a8c07048c28e45538daa180a120c8590e6621043ba837f10760e1c3e980e9070a20641b485530d7a214c58e8639169219a412088568d7b1ccc420885702ae39e435e87028fd707841f847438c861d0a3cfc167029d0f364fe8ae082d313142a5809300ce05a46118164874707842a583a307e20fdc1e783cd141602e42708d470b35154e39988410a4614d42a9478d861a2a523c0c36115fa0fba0baca5b02ea) (q (ReplayFast.packedGroup 6 0x22a201bc03710be008c0f0800b0a820dcc43b854f0b3e000424780bd07760f2423540bd8dbe1d2c2ae8e34807714c44ca40378c4609341b9862d166a00540058023006e230446188bd02ce1c7201bc54103c200dc49f89370dbe153c580859f00021d042478c0d0cf61bdc50f874b0e26280c17280b9058500de0b385e312721d2c36f8a1b0a9e280c1e883e90e26000405682e5127a0b12005c023049a18b41b985c5006e002c45c838d10da2cd465d86908017002c0b385bf004600dc01d838d0b660784005862d0daa093465680bd043600547158623163623d449c891b0776144c5848828843709341b9835b063221c205ec023006e00ec1c6800b02ce178c6048d6d0f2a00542ba835b0f6500ee126862d0b8a0dcc00d82770016059c36a803b0046051445688c30dce005460a8cad0aa61acc1a881250e461cd440980a3130e1a8a01bc00b02ce008c05e81e1006e04a62df88b6806f1714316824d06e6008c05e81e1117209dc025801b04e607543ff88ad006e002c36a803b068e13142938cad0aa622c435985c70b9e17342a588bd19c20d44069812516d609545ef856f0aca086a05ec0370016059c2e28023049a18b41b9826f0daa0d1c05e827704e6012c0fc81291186088c0b1854b195a22c2111c143013206dc2c0826b04461c6438b82e50b6e24f435f81f70e021ed423e856d0a3e22dc52c87ff1142217a094c5c50c5a09341b980bd04ee012c01b8023068e04a41588163028606dc1f842b18046093431686d50a9632b447d41298b8a18b41268373017a09dc02580370016008c1a384eb0286058c0ad84f90b66034c1588074817b22e4011824d0c5a0dcc2a985c70d222cd43b9886d077607c201bc62d06e61b542e2803b0046051412680bd006e234c00d85530d66173c0944037801618b41b985c50046093401b8277009616cc09581e11186217c7348623117a10ec23288b68b67002c31683730daa008c126854b0b6632b459a862311f600545fb88f48257058c0618164806f1714011824d0c5a0dcc5f58de6801709341b986d5068e230449f8037002a0d6c43a812b02362dec005849591520c4c1a8412b8daa0dcc316824d004624a409588c1006e00541ad8875071a07842e28ca88257152c65688f8806f008c46081e1127e24a431683730daa0124126826f195a188c47c8937006e12541f9403783c2286c2a5872110ea0d1c3e482fb0bc20fa4414858104461c6417285b70cc61c5c35f83a7115217944a980370256200c50f8b3e8bcb152c185871b17b617922e2c023049a18b436a82ed05ea18ec2e28cad12511c861c68a1a8b8b111c00a862d02ce171439086e711851c860f083f7071a16ca2e2c62d195a1a442df820f0b8918ee17a8015004618ec45888c111862524373471d8d0210ec3da88b68dcf266c3828575198918ee17a801505da012401181e107e60fdc1dd838d092a178c58d8e2a892b078447c893f0a96280c1e88623097e18ec03380bb105224dc2af846300fa108c24a45e588460ccc4b181f901a617ec66088d10cf61792348c9290fca201a16cc6c719420b622e2cd45122d16ce4368cad10c9144e2b6851f1142204225ac07510d511c63bc8014887b0e340848aaf15621402210c62d06e6316a17ec92911f2241c48f42f1884210ca011c409004609343168373024625ea011c409004614dc17e40238b66238c3e383730c5a102412680530a2609bc17e855312f6111c02b803f06a617142e681210ece00e417881f9011a0054238873f002e008c21e84b5170617e46fb8e270d2116ce1b9862d08120934029851304de1b5437382fd1c16154c223803f06a6171401c82f103f22e0c00b847085fb0dcc316824d00a61b546c28e0b0aa6181c4bd85cf008216cc21c812105e20bf2373c4f70dce107402188f10c9e23ea373c24d06e609bc223803f06a600e417a81f919620052352c5471819144e20486230d49115e29a85370a46144c45c88c31162115c45b45138a2614d42df8917124209c447746a5917a154c126862d0daa181c2e786b30f7e236c126862d06e61b546c28351024616cc36a824d06e61acc1a8812102461dcc1dd85cf0f7e236c17682f105ee02342e1873f0eaa0fcc21c8811037e14dc63245b3807e006c63c4409806a1fc215cc31f1aa103ae1e186f516862fc45f1837f1322264c11a80c7081100d6373801502ce1fcc01a871d0e061c142df880f0fda19a42b686a50fce1f3c32c87db01d61f4415c816b82d620c2075c9ef0fae18c43c387dd04160dcc17a895118be1f8430a82710e261fa42cb8b6b04e603ac12385b28dcf059c3f9899b0cfa1a9438244bd94160fba01ac7d50fb61b9c01a42e785ce158a19cc4bd0b3500d619c870906721c743828df90fda2e4c3ec868500690ce62a2851f09ee1a945c987cf1a72319c00a83b5067219a433c87ed088b18c410a8cb88673147c3e7854517261a9469c8015076a13dc63387e70ada122c3ec896f061a2ccc19c81f9042a1fb42e985f50bf6192c20584450fc11c7660487950d491b9e58a807716651b661188d048d4b15d42a28b6e846f08dc00a46778476174453b467189ea2512337ca09002919b639d80148ccb24944368887161a20ba321c0d1018a140a31dc54b089908b6325822d1a6115862a081e1099a158231bc0950c26) (ReplayFast.packedGroup 6 0xde09083ec8033183c035849d02a627b2006c00d102900560f0834a801b00643fd8089001a1ffc0c887f50dea296c6c183c3002a1fe419185d7073e136c31f80370f9e14d402d808f029e11b42618b7d01a22c840c0856d027619b45e5846b15c5016e00a87f901120e7c00c87fb001a175c3ff81910fea18fc01b87cf01d214d41cb88010f1620444638d65033229745fa8a2d0ce637f201bc5e5070e35f459a4015801a00643fd801502d21ffa00ac00d00321fec2eb808909b61ffc0c883c306fe00540be85da8033003400c8615102d006606387f9073e00dc04f8b030c72083c5e780dd161a0c2c6ef86d501120e5c400878b102e016c644820f0616172c1238b5103d60b4400c40c7806e09bc04486f50431027e40b881108fa003430a808900b71ffc1e483bc806f1fd404487ff057a02243ff80370ff20c2c1cf87cf01d20cdc29a84db0ad21fd41cb88010f16031c40882151bbe00a41dc87570e6e336408e80d9028e027c02d40c783f2022400688df081613a42b68df8806f1fd437a839708760e2c6bd87df006e031a1cfc39f0ff60dcc22987fe873f02241cf87f506fa0de43ff87cf0ff20f0c0be439f80ee1ffa14dc6eb11c102263fe87ff0112205a127c37f17e20e8c0c48d8a82d3023c0b38bf117c605c40648ab081131bbc4cd8705049e19a400686ef0f1215d43bf85af0f2a196426e82d7106a204404480870ff60ebc1dd83d30fea203458b83130ff22544293874d100a1f3c1c68168849f19a400686ef0f1215d43bf85af0f2a196426e82d7106a204404480870ff60eec1e987f5101a2c5c18989510416149c3a6880509ce1f3c0b4838d0ff1003600687fe843320546fc87031ada15d42d787951a6d07f60fe830f0665085e25d859a82d305a404d400d902a00340b3839f181100de1e48816801b204414d87f501121ff437a803703f2003410c82150ff100de4c38a3e801b1fd43fe80770ff60af4368800d19ce093c40b82830ffa01dc3fd82bd0f9e0dd429a88010f160f245898467037e1fe4074836d042e051c1dc811d0eb100363468817001a1e0c40680370b2e28ea14dc81105361fec1b98c5f102e266c72a822b05ae15d44f2429b90220a6c3e78e0907970e1c2998a5307960bcc1f7429b84de0df440b89c505360dfc3fe87f9061a231c0cc471d85d618020f6c34b064607b238dc66f13320cfa238c22508e11bee08886630d92154a378c32101fa154a373c683106d02fe05f85f88bb71d746b5818918e10a862ed82a10ccd1a2e46188c10dde1a263828d6d0f2a15d45cc44c98992036c27140e7882a039c54f46859196140c2fec2ff0bfa0d0a341c88f0d061fc2212c42509fd1a0e49489cd11f117f60d3855a89fb1bc42fe44b18d8e0324258840688b7103422d449b87ba17d223bc497093613f2075c1891bcd00560758014845b08b400a42ab855611da1e3c2ab078d1a06155873287130e2400a407b80f600520d8c2ab036119f66f980148cf71cf400a45a78b4e0052331cd6900290be617c801485c70b8c00a45678556159a31dcdd700290b2e16580148c532bd400a42c7858e0052157c2af0029129e15584a6847b0aac11e46238fde00522fbc5f70029181e3b480148c0b1ec400a45fd9a7200522f2cadb0029011602280148bc7258400a43bd85560ef22f0c2ab1c85173e593801483130aac0c445b1855616c22e6ce5d00290b0e16180148b8f37dc00a45c5855634fa2e1ca6b0029170671080148b67384c00a45a591ee00522b2c5fd002915764dd80148aa71c9c00a45139a2a00521eec3dd002913ae5a1801487cb0f9400a448f8c52005223ecbf7002911ae1558c7288cb26a400a443d9766005221cc2ab17f10f06595801486a7178400a434b941e0052183cb2d00290c0e515801485ff283400a42fb937a005203ec07d00290bce17d801481070aac04142a385460052150c2a100290bbe155868a85af19f400a42c98cf6005215dc2bb00290a9e155868880ff01fc00a429f853e0052141c2ff002909d6155830684730aac15340818102005211ac683002908ae342801484530b2400a42098d0200520fdc22b0029069e11a8014834308e400a414d84520052090c3030029028627186b1177d02361418058810f1b7c2e0404d8dea0e9a01fc37d0daa09343168d85001614d401f808704ea0284167804d029a363c1a88c5d0119021e1268d85041207ec3918765010e1dcc1a58605024610e2043c1fb049a3614104872305ae02341a881210b860bcc043408d85ae1d6c3b286b30626181421c8825034e0f0201fc24d00ae0d4c3b3803f170e08246c782f305de259c0d0808c81b30364563443b871635aa210c5410b3d0d6e18983b101da2992162c2eb0b6d0b0e2ed8b3e857f178c00a429d853a00520ddc64b03750ac615f801484ab100c280422390f600cc410421b871a16944e089d1087a10ac20141639382200a011c023002900de3e781231019008e2f083f28017002c01b80230c5a0dcc36a81630a9e1504126831304361b0c576874a84371b7c28b84350c0d058e00580370a9e008c2a0821b03c200042cf848f194a058a10dc00b006e224c37d81638e960eec21040379186008c01b838d03c2002c2a0824d0c5a0dcc21083bb07ea0bb413b804b02c6046c4bd41e99ada07a205ec3bb185e))) (q (q (ReplayFast.packedGroup 6 0x52072c0e500290e7e122851c87371b1454940c5901e0032043c8bd1812147c00681670b7e246c1a380c50e0a1c0c6b6856d054e196400a8087089224946668b6b11421fb4069887103e20e344e081e114060fdc0a18dce85f70a0c15842e189fe31f42fe42d3899e13e42b984fe8337066c0064195832a0032151c38d01d508661648662820f0b8433341058afa0032049c219001902362bd800c81170bec1418a7b056101ce0398865061a0b4c54b407391ea2704049887f00e6209c6bd808b0ef901ce4e0838d028a23143d58373020a1df418f866f067e19cc17a820b07663104069807304f212246188557011904161898145002e18ec33982f504160ecc6208bbf00e609e424486ab00b204bc39b83be81272704001831b17c62e6c32886b7020a024c3be869f0d2d01763da867f0cf20a8a015c107070e01740b286b700562aa2169c36f06f20b4a0e8c8b103a200521cbc3850ae10e262a38a5084e308bc251426584ca110a0e8c5370a460e242a781d111de193c0218271072e15cc2a38db6872f08bc2cf8a030efe191438c42718dee186404341d18712153c36f85350a4609c40e886c30dde1bdc28b838f0bb2151c48f438f8b3a12ec6f08896871314bc0a282f113061074494434b853a1dfc02243198c7e18c431e8837126e16b447c43178b261082183c1a5060e21ac5ea882c860f0be41da8aeb14b90be64388d5510c90bc629a8738842b21ac442817d12c5069607180e110d5010610a804107fa0bc40d28d7685e314d40718157112a21b440d8241082a13145f9811e835721ac0d5891a842b14d410a8bd310d9085610a82f10c722d340cc42f1903e0b761d78c0085a315fc4c441ab9ae2095a0a0c1ab18da121c0a041af8a6206ba099c6010a8204ca167c20b1a890af615e885a858f2074137885b06f20af671c8a4706650ace42d88a1110d0a4e27b82b2825f0e641cd8293025d0aee44b85311b6d0a8e27b84f91bc1095e10a837b02fa32fa127cba5103d08b62b685750b5e0acc10e88a10f6508762ba85450f5108660c285ec83f70b1c0fd82b083d306e45ff410f821e00320edc42306ba11c20eac46108d20bc465b41af871e11ca0d2c3b501da11120abc0ed14a9053e09585148217218c2a28575180e39bc381410383aa0032062c4fd029e187c38240a58206003200ac49f018a21dc00a836f061602943f981a50332085449f81570215069649f892105f224fc062887702fa02943f9801506de258c0b9c0e102a903760b3866c814b24fc0528173127213f406e4173814a0afc49f40dd834a2484062887701ba003407681e910722c0c00a40ef845606ba06ec0a5127e069449081570aba0f1449c87090cd208ac69a855103d220e40628877041e076c0d28921002a239c3e589eb01de03745e78bf302e63352052c0c510ee08641d788ab076a029449f4219818a21dc0f48839040e28dc00a41db83d218fc41c41a5927e07a441c8015018a21dc0d2893903b605f458641a5834a24fa0f4c1e9127d080e21387cc83ff108c3b680f709a21caa0f4c4ef1242080c49c81e9118507ae1da8b5c8033150c309801883d30054062887706de0af44558e6505062c3c3cd800c82fb0ed40aac317001902966d18df880f714f4006401580f622ac00a88391122031443b88c3082e000c0068ba50fe501ee00a8839112224fc0aa88c2802b224405288c302fa22ac00a807b0fe614bc22b893e82fb031443b88c3014a0c3449f80c510ee0de40b383cb057e16fc3f989391242083c0cc407b818a21dc46180a500f600541e1800d0fe60c1c070893f0c7e288c15f85bf12722484618817c834f06cc2d040a5834e029449f41a7927e031443b83b503d2069c49041e9818a21dc1bc80ed17a9069e062887709ee37e40e588aa834b059c3828795113905f6062887701c218fc1bc88e70f96083c19b86b3145a179c334866b0aa206bc69a415f85ea081c33a40c5818a24fa09cc38900190316101893f0272055c062810b89fa07a438240c5821620e449c820b127e04e40ab80c511f6103431c87030cd217aa09cc8c3124204e43f9838d09f237c209cc0c511f624e40858839034a076a062c93f018a107449040c5927203140af8891127e055c38287031ada15d409c82a682bf136c0af8939018a230c085824e82bf0c5c49f40c5927e0314006817d02ae203a062c8c3127e042c41c8639018a0dfc5f88be30cde069c0b3879101922fc40fc89870f75031646180c51156057c3f9810b10720df431c88e70f96224455a81db124214d40718d6514fa304460285570dd218bc0ff865683b70be449f40c5927e03140bec2f912410316062837f1122288c18e839702be1fcc085883906fa18e429a80e31aca30140be804d0546053c69a8575192505f61dd83ff197a324a062ca23063a35ac3ae866f034e1e442e780c5075a0aec371415f871a169a0a9c1db0019053e2a2867c827719cc1058319059e31045f9872504ad04e60b387050a3e059c38182d70f2a24e4085883906e6317c33487050ada11e40068e1111862154490895111f604e44958637048a0c6209cc34716d63334069803503c20e342a582dd02bd04760b38d6c81a31c7c40f838b10b9031e38f820f0439027e1c889af1035003640a8817001a1c344054089812604e202dc2830459) (ReplayFast.packedGroup 6 0x91432388c102360a2e1a8851d062621d418a88a8843f18c4312863f0c7a24dc047883711f20a2c3f8821f048a096c130888f06ea0c6443a839f125214fc1ea847f0c8d0f5626a823f080d0e7e1ba86028633189431f88370516087c12d863d11f218c449b808f0c3608c4229849d056e2304401838b064210f41a082ef0962197429e86cc851718f447c863f106e18c449b8625051626b412d8362851718f447c8631126e18fc41b862500d6185c30d820390ea0be414588c08033080c00c428b80d6185c447854b0722078426f86a70256046c1cf8955196a0884401421f8c4a18c449b808f0c3618f447c841b125218fc41b87f1043e21d41bd88c105ce0644447828b123e108c14c8a4d09ea0c64311855b1a7601ec069870a851714bc369808f050f289c21a853d03dd087e047823108a617e415b88c107160a1c145828308b2087c177436386c612744014359864609741ac83d4840b01f403f89b109d6200c195817704090646186830b1152064444745af8b5a0eb22c0c5810e090b86087807b05c116b66cb819a89f713ec68c45a7877200020fecaf103f900860108820827b00442ec83b90a4a145c29085410ad206dc5cc83cf027915f61dc85250029112e1dc8525089514b628a852c8a230c741e48b408a0b333449444ff86362b5a234c8ef0a621f82224c53d0ae1104641b893712a223e212ac57309f2042400480130022101c12a4395906e002c447437182a60fda19dc3d307a2026a19bc16502b615040a1432988921f6a17cc88f06de21d216ac2f909690196032891482e3023c0b842cd8a2a0f3c2bd420d95de206c1b9885a83fb118465b8468832f0e440e983f6829315f438440dd899a14e429283b906e22842036c07d001900ee51c833680430de406e87db007622f431c820f00da008452e88b680431e8426d802080db00ec45e820f0c7203743ed8379115a1e843b78057161a07f435983111b021d0c20882cd1ac500ee16a826f065e03741ca87db06f201b401d82531162015c282814911262e9409c88c08293023c331814901a6038403d8dcb10fa0ca43d18177032e06520a4c08f02920cec4b18335023607e443d83090a2217ec2eb87a30ab61bf424f8b5a807709bc06e806d0bbe1f6c1bc88ad0f4222dc07481fd14ba0db4600820d03f2081c43d88930076230216ac2d50cd213fc45e850504122302282c8b101ba16c43ed42d586f209bc06e866909fe22f403681fd0fb622b43d08447041a396445b420d96e603a452e8b29041a1ad439784e517be0b52036c7db0a46074429a852f0ba222dc45c843f00d913fe1bc8639041e32fa161c4f9014a01ec27f40dd86f218fc2d382c3116e03b4460851f01ba1a2c45e851f0e1219a465f42c38a0a2302150c2a10c120b0a282c4f90b4e034c31f8ca309ee2de4282840b0b5a22f42d7867319a916be73787b48b5b13dc27c850519462f2c6e040dd841e081c06e88bc8b4f0de42d3896310f5169e1bc833b1182083c45e820703f20de4104869b116200ec4b788928077175c19185c10b4e15b401d88b68b4f17041048d6f0f3d09462b989ce838b09440e2452d87b215c21d6c0a500f61412194c29f065205ec1d644778a5a2b2a180c4cd08ee0c0222bc57d08ad167634685688b271b345be83a880c3018407f81648b2302542ae801509020ee4220458f80d212fc03e80ba8b1b12fc05d42c5802a0b142bd4457820a2e620f2c6730c4107262cf822f0392026a0ecc4570335065e0ec89b6830b06140f24115830a045208cc1850231020e0c28082830306140c0417f830a05fa006c197001907260e4800c83b30764006451f8a3e00322bbc5770019071e0e3800c80fb01f4006407f80fe003207fc0ff00190436086800c83af075c00641d383a600322c0c58f001903ce079800c81f703ec00640f981f20032080c10100190206040800c8aff1634006457d8b2200320bdc17b001905e60bc800c82ef05dc00640158e2600522bdc717002915c638a80148ad31c6400a455f8b0200522aec6190029155e34c801487b70f6c00a43d387a600521e8c3d100290f7e1ef801487c30f8400a45518c8a00521e4c3c900290f3e1e780148a9f1c3c00a45438e2200521ecc3d9002914f630a80148a771be400a45378dee0052292c6df00291456370801486e314ec4c6418b84de062a097c3b3025d063e1b8818e823f289408f413597ba04d2274c6db0b7113862988a06807b00f470d43198c4a0c62256c1670d110d5e21084ac80bf0d5c02f41938a4a064a05ac0b50a29137626885c280bb059c02e415f876a057a0fec37903f9126e112849a87470e1c1d143318ba20cc2217c4d1085d0d263548348898f14dc4c744a382ce371a24fc6ff12d50bee0a682fa86d70dac26342e7870a0b9a194c3290c511276047867685831b6c16044898a961382171c9e105c511f62ad8a488433174c10c4473870e1b5a235c1111a81119e361864083a314dc0e84457815a1b3a229c64b0db111261ba887a856b0ad44fc416d811e01e40b6444584ae217a21dc70109161514196422d89ee08b2213c7050b7e1c0c6b682d7045907fe16c81fe884300cc48e85070881105e0928cce8307156c0c14305860a00321ffc55f00290ff62b98c0c878b0dfc18d87811c910ef624b82ee8773153c00a416b82d6)) (q (ReplayFast.packedGroup 6 0x157420081c30d26195202cc8c102ce138407180c480673964016815706d223040b3818d0a9601ac0c285150066141c02f885f0636327c6a18a910f4610cc5828259150e012468d805880bf22dc01681850066149c262818d010e23041f6816702ae0da413780db00ca344c02f40658066152c2cb855f0a16046c353806507be18020c6c087005a0fb445b88b10b5626e20c2c157005a21ec1b789b882af22dc01683ed010e23040aa8157137104ee2ae80148253059c213410b87fe15ea075c25d08a5036e36986d5044500b601688208147151c12a408589760a9a02fc515002a15ec244855107c2026a02cc3df094a026a016c0591b7a021c29985590636393c1b4894d010e14cc2ac805906d236f4727831b0c7222dc460871b01d6082c02f854b005a22c202fc31b0e3619cc0b388b700be22e428a8085002a15ec17583e10c02026c2cf800109121cb425988b103261572042c05f07fe13643dd405f86360ee42a0805e80b3021c29985591182059c094810b0ce610e41058167115a1e8402c8035154a0f5c458853d010a22e41dc857d087e14fc2bd855d0a321cb40db8184810b14d4105863901c62a7c2098673169a0f5c5528b6b0ade13a409d8c050cae12e43514059821610e41058167115a1e840a2801d117214941dc85410afa16042bd872d05d6157430082cf14c222c443d838307c20f3200ec673041618e42938aa507ae09e462085eb17e6007402c86570e4615bc06d8e2e80b31cd43bd8059010a028c0c641858b3e08bc0c244e3828e138c08d8a3480bf29bc5ba8d07166226641f0826300be010a2acc85f14e223040b38559006a038409485350b151566460816710be29c40948559041e18e40768a411162287443d85150b16152c29385811171162e10788cc8b03059c1dc857d0b3e1c742bd455982ce083c2b684f70e5a22dc45088b90a4a0ee42a0857d0af61a342ae855700163514300887b116200041f085588a670554460411f8da618e451f8bf3023d14b62b68093155614dc2be892887db042c460439b8a7a14dc2c8435f944614b21acc59f02ba0ee45bd4087810e24da0eec38500060f0c0ee83590efd04fe1e78385000614540e7877f04ba279c1af839b064e0b341dc813e87971544300427b8a2a054c1e7838507ea276c2af857b0ad21b1429b85ff04f50dde0a983c907e10aa61fb83f103f70f4c1a941dd85060e141f6417d80f613e405285ae82e715ec1f981058abe0d4a043c087117903be32d86590dc9021e082808710e2039403b87ed11162c5418580ef02e60cd20bac51f1bf1001e00382a903f505261e48570820b021c438883301de041457581490fda0ddc52e891b02ce06f42c041499066021c438810501de0524445838702fa07745298a0b07de0b6c1cd8da502ea22920bec08710e21d442994149810e2ba4438410581de20cc0a4808710e20b5c11587a50de6325448d81050fda35d41bb853519ea2652082c08702920b5c11587a5192a246c37980ef10e20f2c4458d2106160cd4076810481df021c438817d01dd0c5e2ba81e1062d14a6074830b09d2015c294457f867615ea299cda511490d6e28f87088293322c0a4891b0afe1e942c5870882930d6c445857f0f4a052424588a5010e21c42ce83790a651676043887107621e321adc08710e215fc3d2814909160d6c452457f8de61c0a299c37b1066000c3f6451d87fe0b320b5c38b02d513ae22c833a81df1f8c27e80ef0f49021e275888b010e24da275c3c5117901c6058807089bf07842a5899f09bd02262a4808885cb288c2b483a70af60b9429e4191863a0642170c10f05c201ec34284f50b590bde2bf80810335014e02982f7048e30e225ec3750daa2d62258c5970b390f161e785150789121e29981c703ae0d4c25e447f87de0fc4179877e88b3078c646445387be0d7a1edc5410b4d064651183db0321041638187051ada0b5c08287a4876f216c1db87d4883714dc2bd43d5879e14542b8439f8d922ed41b1c32117390c662af89da85730ee42bd429d8ae61a92148c53d0aba14dc08384808517023c29e82b705de157429b80970afa11020f6c15300f6043c15c8195090e200c22086e70642190c29e808f068617c445341d380ae0df45bf4037879e0e1c01581dd006d03fe1e7802b03ba2cf2015c6b7064a0c9c401802b01fe0c6c43a8a0b03a61adc18d8875000620dc19188a906120a2a015c6b7064a0c9c40181e103da13e401541ed8d6e0c6c43a891f01da07b41848003052220da145c3af15f10a1e2b883f50aa209d20e9c1d3000620dc1bc821f0bc509b61e783f480ff01fc07f819a8407000c41b8387043e0bd4101887506f2081c13982451b4a22a428a8d2a8407000c41b8387005a24dc07889d102c507b646083b5076207b44544191853a0e9a0bbc007196a09b42f44019906e23e449b864b003205dc0358617135a080a0bbc08f106e23e4325841b12521b4c3f8852f02ee247c46082e7050e223a0bbc08f0c96094c32684230532293431181f90462156c401887506f623041738191111e1d3419989eb07760ed41d780d3115227e41958177186e0ea200cc937106e23e41228261111e0064494828b04c2096c325836304050a2e3f881230fe20dd436a828b1181006649b853f04c2223c00c87f106ea023c12d83d50daa) (ReplayFast.packedGroup 6 0xed42d44033810e0014015888f06d20e2c1c887f1005202ec43a8033089d042e29282b8817702dc43a807113b6157c2d48067036222a205bc28300e100a6002802b07221fc41c5887506d2021c1e480b7089e00a205bce65115100a600283e907d60cec1dd802b071621d418583910fe20da404386d511c61f1c3a68929077202ec25f88f9069e00a405b403394460d2c02283a7039e1afc085803282131c7c42e40bb80fa168405d8587050208a4158865f0d0d041603e806d0366066a07fc53b0ae6133c1288b9102fe15aa073c5390a8e0502044c76b07e1019e511857b0d7e0b92019ca2306960e9c1d2832b030100ae002802b0112021c0198067059a288c45483cf0a2a20dc105837d0c720bd413982451c92369443a4067906e223c03385690d1a0e5429e81930aa20bd42bd877f03a614ec47c8c0d09760a542d084f50a7e15b40498505123d0226019802b106e021c4718597077224a431c837d0a5e082c17a867307ce074c45a86b1023d00ce015883706fa021c0028033078a21d41078089059a288c29d8537115230341868199123e0ccc1d8815312220bda044c00500660f1443a83cf0056157c1a980710112113a019c02b106e0df40438639000a223c36a80a300ce15a434683950a7a064c2a8857b0efe1b04511853b07e622a460682ed06a60c4c0ce80e714fa304c14a80870daa20dc015853d11c61f1c07f8123097a09141238033086a07bc328844709ea13a448f40ff925214fc29c88f908b6247a073c5230a6a06dc48f40678daa0df431c88e307760f2419d88a9013a019c189874d12521a741a7821101ce02de08d80dd123d028e44786d5106e0df447181450b2e157c1dc8353125214bc091894705820eec03883f30146242c0df88a918ca16d2051c3f30efe288c0c8867b0696364a044ca2306060412033c523089a0742015c005010e019c0158409111e0f3c1c381e107ea14542b3808910ea0c6c7248d0719920b6c494811b013602e405880b70002165c05140b789f2152c48f820311f1028e0b281091476247a044cd1301fd00ae03380050812223c0f08515079e0e1c1fa812106a60bcc015813108e609a41928cc880e3054c1f9406780ce1024038800503c2021c41b8373068e317c05b876110ea0e3405182a30112053a05bc005016e20dc1b9808700ce317c0c9867305ea102403881e111c61f1c48f8411003a152c0e489290f5e2c441dc81b4816f00141e488a906260cec04e8067081201c44ea83bb010e20dc1b988e30f8e0d1c097887502be02dc48f415f80ce021c339883705ea1024038837311c61f1c208801d09120ee4494412f84161abc1cc815f052e04ba038c087000a20dc1a38071038621d431c837318be14f40c980930392062c47c41c983c2152c2de859f09760ffc60641c390ea0f240c6cda5115102de151808880cf00140438837081207840c6887500ce02dc6d3891f09f20fcc1a9855f0ad2167c34685470ae6002c0c98c0c836f06dc14e859e836f0ee41ff89290a5623e46068547042d064e29e85370aba15c20c2c53b0a6e303205bc409031a21d41b983c9018d019e0438837000a063443a820f03c20d1c05b891f00ce0fcc23f83530abe15a4346800b0a7a15742bd80930a76167c2d08c0d02b2124c0cd406783c20f4c19d818506a601f40498067091223e420685311a8a157429640678ada0ee42c289290176149c0338c1b155506360f0838d0551062625f85bc830b054c1e483d306760f441a983f700fa066c03680f302b210c40e4417d94460c742bd86cd0752157c1ff84d10301055e0f08387079e0fc2044c1e109f21bb404880890ac2050a0a7c53d06760a1a051c10909f214dc0518b78828f14e40a0c3b901ba05042cf41058efe0fca075c3c9063a06443bf83f3020a0b9206dc135104901c60a98101071a0d141b884df07e206242468071066d0336058814e816f00140a982e1016e0e4c02281fb07ed02de03d800502a613e4052817d075a166c0ca845f06b1021629b85b680bf0f240224059870e121a019c50d0a1e15542658598805b0ffc2d0400580b2145401983ed005a001426d88c102ce13dc3da82ab010a0ee429c857d00be0c02042c0870c6219a427b87db088a11ac2338c35056a10bc3d140058a66016428a80330fb60fb401688c102ce00141dc857d0af60bac1ec83e11126026c5d2885f070202143808659127a0a9c13084911572168454880af13c20a12042c059006614cc45b88c10fb614540b38005077215ec1ec8893174a217c2be80e30a6a15b439686611ab613fa002c087005a0fb401980590a6622dc46086310ce6059c3ed80e30a2a111445c831b0702019404287010556036c45880050af600541f0893d0136183c13084bf051a1682002c3810636019428a8c350b2e157c04d8069097e02dc02485dd0d9a136400280c9019a33cc13e40b7816e046c51d40db87020c6c0f28b9f04c22ee2042c7c51171019628a80ea80bf19641c740599182059c2df88b7118214cc04380330fb6038c318832910f60fb43398535112a105420987a702ce0164458805f1172048c262882516d6051c2cb81350ada06fc3298701010a168202fc16710f614941dc853f0afa15ec175805f1bf238dc2cf405f8772149407185350c621e9c3d0856d0e5a2e8471784e30ca6)))) (q (q (q (ReplayFast.packedGroup 6 0xd4412280de824f000404785370736064c56f824507762da4494411f8a760ffc2b984cf051d0426000808f021102fe000808f0c222934118838b0bf20d8c3268c7b08520d0405f825b09e613ec53140d18002051408780d100f601e408f8d9903d9047e0008d5906c5045e0008875011e08dc378853d022e0444303880306c61b341f28184822f000437882ff0aa6200c10c86fb1ab208d41fe40df82da07dc2a8823881ab142409d85e08053015c0918477121603540a580df038200a2086c3c902f904262fc84290515011e1e4804681a3000408787468177177c000405180a21142040c0810175033623e81110849031e0928126817730dc10240b981f6043440140af99ca0e5a01ec371024200f41a940a985960e34337816281170534141838b055e0fdc1e4833b05c602a405782fb0cbe022a059c3cf150d025629e80950aba110a058c3bb07a60f4445789fd1c3102861dd82a5067502261418196810f288c0a4406787ce1a7201ec33b038e0fc2015c313077e02ca014c3ab007a18ba002c1011b2100060028029005600740004041859a0c64136401d88b20cec00e40338aa21122000c02b0052059c00280870b7e00741e783d3067600040f187030e0a01d41fb86690ada147c090815f0afa02ec01980351676038c5b5811e806702c44e180cd0286148c2a5815b035e034c050401d82ce0fc404485690b121c12000c005079e0834002802907920cec0f1802b07ee02e405580330242021c08483b3079e0eec0b385bf0176007402083b9000214fc06340418282345c332401d817200140f18029006a0f6c0028121010e04241d982ed02820c4c3b08665025e206c4308797003900ce28f819b034e0032015c041005200140158391006a0e141c5826f06d2059c04385bf0066042c033815501a206941d981e905e216a442d886d096a0c4c09184c51476068c14d8134815b276c2af857a80cf001401481670066042c015838b0b7e01041c88035070a0da40438047034a295410a886d19ea3332023c067063201c2019c00500560e2c014816700820e4401a8385010e0eec1e483eb015a1c2402383b90afa168432c8032808f19cc3188257008e2172056c00507920eec015838b0052059c0208391006a0e141378369010e147c06883b3015a057c2be40ad8b52011e42d8d1710d90106014800500560e4401a838b04de059c04385bf008e0ee408583c907a60cec1e883eb00821c2411785a10cd20b5c29f80ad14f2001c03980d1034a2e9416a407380da045c0cd404182ce011c08583c90a4a0e141c585750081011e0b3838b084d01062a2813080570da4002802b070e0dfc014803500e6059c04385bf018a011c38486690082344c12040418052001401a81670b7e0f3c1ea810b059a01cc0628165008e1c2432c82a7092219a404385970aa21dfc2cd854d088e39cc02081aa808f00140148167079e042c02381930301011e002802902ce0b342c2850900e60f3c08580870c3a011c02481fd018f19cc1834073800a00a40b383cf07aa147416680c70046054c3bf87090606155c115844f0f6500ae01481670056062c039815f0ad101ce0c5802902ce00ac085807306d2021c0c8853d0726011c02487030e0a16fc334856d0a3e14242c2807503aa06bc1058c5f154a21fa0d7c8230f1e06bc4134191831600a40b3802b0ae2057e382854502be1c0a0c5c02902ce00ac0858073006a16fc382856d0a3e15d42a284fd112e04a6666821c8047157c2c4802280e700ac002838d03c2031c0438073071a14f40948d1310b501ce002838d005600a40f080c702ce15c403981650281057e32c82a680e700a401581670ae200141c6802b005202ec0f080c702ce021c2df83f305be09d405c80ab02be059408481290626064c0c081890e12166c09786690a4601cc3b08951103506062a2822c82cb18cc2458d6d054d057e28f819b02b2166a063c02902ce00141f983530abe15ec2928426805700a40b38005010e0f4c2df80bb005600d41c987e30e061c1403a8d6d130e15b428f853501c62dac06382a70cb215f408fc0a1105d031e27e85130bb2087400480110a4a0ee420389f4805700a40b3800507d60f241b48087071a031c015811f062e14942a0857d0b020a5428f810907660af409483130aba2f4457c87b2823f031c002838d0792047c0a0c2c710f20ebc42d411f800a0cec0158489088200a432880c7071a059c2df83eb07920eec1b48087025214f41e380970d1a15740a0811f0211050628f835b0b4200ce54682a68057031c002838d0052059c2df83c907760da404385970772153c2a187050a3e04241d982c7025200cc1e3802a82530da462f8d13013d031e002838d0052059c1f583c9018e04a418b85250a820a54098c4fd0659047e0f48313023e04be41684b5041e0ec4273411f88820c4c1a6879b048a206c00581ee818f059c1dc8426817718c40434033905a031c25a402b82120c4c0f4802b0a4e0d345e9879b048a10d440d8a69090100ae41780c710d900a6002802b00ee021c002802b111e00a405d8033025e1fac3f8811f106221d208fc375023d04be0a983f0806702ec014800500560a0c15780710cf60fd443a81e1006502ee014800509d600aa019c44f0fe100a64478087000a00ac1b4838b10ea00a405d8033023f) (ReplayFast.packedGroup 6 0x4040e0813b868a058c40140ef84660b94047813b03020d0c205849701a60bbc4d980ef1251052e1c58197035e070419081b5080500661378018812314f42a8809082931c141408456828b0e340b18d9a8207095c1c581971af606bc0938321036a100c11040ff838227043c281fd1b3502ee0938246805f017416b8283059200bc11440798c26023c119843f114e08ea037c16702ed017603c806f011e14f427c805d038e0ffc05d81cd01fe040a07dc1670e0e21440a58634817f071c02e4079918201e40ab806e812f063441b407980f22302048c25f04a901e604b8079012202fc5778179106d03c61cd8233012902fe072806e812f01e419780911182025c047806f0a7a13e405d8a2303c20f240c9857b0066074c2af817b0136151c19c4097944614f404782570322025c078855d02da156c3668a150656074c23a82ef0285025e047809700de07fc0c8893503421102048c06f011e13e4048817f118207840e380df058e02fc0a48225028a060c40140df829a062c60640bb899e127c05d81d508f5024603784f90a7a023c0ff825703220b5c0eb82c101be03ec267853b07fe15cc07f856b012206a426085a283af023c12b819105ae0a7430280df093e100a0e3c3ff0ae6167a0b9ca23079205ca0d0ce2915bd065604781ef05d2025a0bfc53d00de023c2a482330462052445382250342133c20280f781ee0a8a0bcca75115101be277806e82ef052c0c2863480df1fc4460817700f20dec197806f079e034406a8193106e05fc0bc810882ff034441b837b04a604220bdc4a7051d05e611884f5047a129c2f0822b092200c408981530b3505de460806f079e034406a819302ee0534606417783a6088c2eb808f04a60b1c09881f9106e23e460688030e86151c1938d03157d047e0de824e8213321c47c406f89de1fc4447807906ea0c2c460811f11f201bc6438837021207e43b783af076a033e02388a880df1fc4460832f111e0dd403781f905ae27dc1c980e1007901be3f888c1065e01bc0678ba5028f0e4c45483c908fd047e460888f06160cbc2238231023e00641378393028e053e1da8af8828f13d403d8153054e166c36184bf029d047e119827f0291042611882570211033e29e808f04ae064406f853b099e047c2b983ff142a15ec2b583d3019e05fa037c2310a7a023c03d803d028e0e4c220825703220a7403781ef04b6100a0a4c1a1044a0b5c29e808f114e101410b814303a614dc2ae8107012903ee27c808f014a0b0c03d82d30d961b0c2ad820501be0ae415040f184ae023c12381810cb2052417740df8302083c0e9400d82f6003205dc6ff0521023631f858280df03ec14e8257041e074c141808f032202340bc8195038e075c037809b04be0a2203cc8c100f221d418d85d706fe0f3c724836104c602ec078812d100502ee18d837f054a175c1e78e4904c602ec47c80df05ea087c3f8837d03a2015c5de40bb84a60a642ad8171056a14dc177400182ee0002029c0bb00a50b961cf8000803302ec00c417182e2000209cc13900010a2e145800085c70e24000405d80ba000210cc21900010b86210800085bf1a2c00042db862a00020ffc1ff000105a60b4800085b312b400041db83b600020d0c1a100010b5e2dd800080b7016c00042d581761a42167c2d90001086e10d8000841308240004237846e0002165c5a500010afe15f8000859317dc00042c78cc60002160c56500010ae61ee8000856f123c00042af89360002112c22500010aae17e80008553170400042a78ce20002152c43d00010a8e69d8000853b188c000429b86ae000214cc49d00010a5e2b1800083bf077c00042918baa0002147c68100010a3614c8000850f1af400042858f3e0002129c25300010a063ca800084ff0d74000427d8662000213cc4af000105be0b7800084db165400042698c2e000211fc23f0001097613f8000837706ec00040f181e2000212cc4ed0001095e308800084ab22340004251923a0002123c9650001023e0478000848324ec000423b8d36000211ac79d000108ce2e8800084631934000422f8dba0002115c8090001089e3248000844711c4000422191be000210ecab10001085e2e6800084231d24000420f8b8e0002105cc9d0001081626e8000840716cc00041fd9a1a00020fdca57000107b660f800083cb271c00041d5948600020e9cdc10001073e25180008387291400041c193a200020dbc799000106d65b380008367119400041af8e8e00020d5cbc10001069e5ab80008347251400041978e5200020c8ca4d0001062e1648000830b19e400041818bf200020bec5ef000105b6110800082cb08cc0004163847600020afc2270001056e05d8418829b08d4000414b8cfe00020a4c429000105162f88000828717cc000413b8bea0002098c5fb000104be2e98000824f08c40004117883e0002086c4230001039e325800081bf0dfc5f88001132e343206ac53b0a39034600085d705ce0e141ab407980f21fc4460800110ea136c27c821a817f000404785fb056e3704148860b073501e6460800110ea051408b80d1017e20dc17a807911f238b4000853d011e037c36286cb06c610ac08885fb1196035428040df8002223c047853d021a22a4189814500f20dd436a811f0686044407e8803024e303407389290246)) (q (ReplayFast.packedGroup 6 0x59c0a4402180420b6401b4021800e0084022803702ce019c02682bf023a014c1da83d50aba03545e881cb171d014e08e816707aa157406a87b2809b059c2eb805d011e0c8c50b83c30b25008602e8037000e175c01a806d116e217c29a80e91bf601345d2889306460a1426184e51642102c2b682a9076a008452e81f90441013600385d7006e00d40b3804d116204e42d8882104c2095c128829b012a1104085811d06aa058c2ec404d80ba22dc01b80070bae023c119825900fe015c0268893075e00841308251047e025402985d904720a1426b8407036e07da026c23302ce175c02e808f06460f642c9804d0dca1714113407f82ce0824383823b0ada1262036c007006e00d403383cf0326035403c811d0f662e945c7406782aa00de01b8007078a230201bc03711810116170806b04d100de0228007070e000c1e78875106e0de401b821f05ea081c13982451b4a035c4544045808a2302029c23f1089011600385d710ea1fc402280d1106e2e94454835f037a1544019404580ba247c3f8853510ea001c1e7805301aa09ec0a98193106e087c0498c0d00ce23e4643804480cf06e402e891f0bae023c11981170976015c1b285a11252165c2af8bd3013610d405381ef0942091459a80de80af175c047855104c9014e0038369052e014a022c153000e0f3c2eb805d00e205cc179812100e601142a682cd0ad2387436286c306ce18342904053972e2ccc3ea402d8a760ffc244857e804b0ffc2bb859e800f001c016802505bd005629e81670aea0ffc2cf83cb002900be0698973030100a60b38c4503bd009602e816702060afc0aa87e300ea1c0c382811d050217640048011002615b45e88bb70ebe0fe431f837305ea1b5429e802900de06545c78309046605f46db82bb004a29f460a84c9005e10240f8838d07760cec1a2834f069a027406986b9033e061a017c0e3031d00b6003802d00a600bc0b38057018900be29e8167041200bc38085750875015e42f83b50041014e02b811d0a7a059c047809100a601b41f1895b1c6e157c00a855d065a15d416885a10b3e135c260823f08ba11ec0b6822080af2b3442f405390f605d4165805d116e07ac42f402d800e0afc02b820d005a01e40298057041a055415f806703d60afc0aa83b51c72015c02e807d95f220b2033c11d00da0cec04e83bb00ae02341068155057e07a402e886b10c2206c432885d05ea0c4c03380250812305442e8057103629f4189879710c214f40b3806d07760cec1a7834d013a031c122886d01e20c5c196407982ce35b403c402d800e015c29e823304b201e4036833b07a2078c25f807d04ce35fc0fa823b00de15d4016407d80da14f40b3808f01e2110c19685430359019e31f806680f3059c1e48df90502042c116405782aa0afc29e816700ba023c12b809104821dfc02b806d07a60cec4ed8079041606143e0832c80f308fc04180690b1901b629e81670af6064c1ff832c80af059c1e480ad07e5014e42d81cf057900660958118801f122c6fc85750355001e003800f118200643f88051871a27040e08e17027500664478051106e0dcc02e891f043e238c29a83e700a6038c0c7801911f1014e02e821f00a220dc4478373123e1b541f3853505ea238c29e808f02a6006447c805701b2252c12280291152304435c809d096e0cec25483f3086a09d42a88480805314f402e808f14460c741e4810b0b25006602e891f111e1b5429a853d011e08cc0778079114e24a421a8a26801f2304447800700a220dc1b986d500ba087c47187c7123e02a40758409115214d41898c1114fa014c00780e30182301447c84c700ae00a40df873100321a7435c83bb180609da029c88f000e014441b83730daa03ac454805d123e087c054840914fa30440518535005e238c3e3832f02a6024c03685a100e623e4259854d00ae12a428380d908aa1cc4207805280a30144460400f80ba0a6403e800f022a0bfa036c23302a614f4047807d063e0abc236853b07fe15dc036857e80fb09b40a68233011e08dc0c0820f053214f40ca84030bb214ec62240518176095c04781270302125c1c5808b0516339403e82ee800f001c43a8051041a223c41b8151111e017448f8b5d0a7a23041d888a900661544043405190ea001c02e891f111e0be407684ab00ba247c048853d0f36230445480338efe05ca003c8c110ea001c106815300a201fc046888f106e0c2c10382f515f209cc0d88245115203c44f58a23079201c404980d30066066c055827480ff017448f888f106e087c185820705ea0e743f8807f01262a8c078407f8392062403ec33b032501460a9853d02e600f41c9802f0126011403985a10a960142017c08f0aba14dc0c5802e80e7054c022859e80a305640ec404582a6157c0828353067601c2017c10701e100662078050801b020403f800d033603cc401829f056d001e4608091060a14f400c81e9008e001c1c8808910ea38e444782f911520ebc19a80d30266110411a8245069a0d441dd811b169e0fba003c04700320174125800710ea247c20482dd1151001e0238091060a017414182d7008a00bc1e9833b029a062c03e82b1000e0ab42bb80728033111c00c4177850602dc2c7833a82c7184c269828480f308cc047822f0dca01e40af855d077a0602080c38d1382) (ReplayFast.packedGroup 6 0x8042258967125200ac21b812300a9005600286d10002000c204824b02aa21d43e388e311f2223c0068e391152304400a80b70079005600283bb067602841a6809d038a013a009c05700090036023839306ed00260df81728007001402189830896000a003c10910e9000e0e884690fcd000600280030012152c0f0811d00021f8c1c6814503e227041d1828107ee070420385ff027a02d419d400180120e8c003800903c2000c0aa82bf006200341da800100f200440f5814080232214185807c8003001400481e10a96001c001800102a900360028003057e0554003800d0c4a00240f080310da2152c22388610f2e003c435885b10da217429384c50626004412682f50492252c00d83510096046c092815d0e5e034c3b184e517be056a008c003001e2174189800903c2152c0038155013e206c143806b0742059400c4009800a000c0b38035057e055408e8007002201d43f187030502077c009800907f21d7c08a8be3035e2edc01f8bd08023000c01a8155000e069408e816700221474006801502ce010428e8155057e01e40118ba5035621b43e28700804721740de881e802b21ac44b818509162e9444f4011800600d40aa8007034a0afc1258011042a003400a885b039e0acc19a856d1bf238e200ac00502aa0afc25587a7001e21744368579004d003600181670a7e0032008c0070006059c29182f1001b0ee4085844d0675001e20e8003801a0144002800d11c61f1c003887502ae223c008891f005a000c0768929106e0e5429384c50d1e139445084850ade17241b5841713d50046002830b037620dc0a782cf04fe152c0ed80df058e156c07b88028007000c01b400d8fe20044006891f002a20dc1e2802e802b00443f880e7024e0e2c1728ce5002a0dd44478515027e02cc032803b026e1b040294015800a039c008838b024e339419d82db11520b941a080290fe2003448f8535000e038c36885790046145400a806506c224a404d811b098a067409a8a3a8047039c3f8891f01c6223c0da8c11022a032406180231252009e26280da804714fc1dc85250a35003600280110fe21b44086827f09ea008c0068049125220dc013837d0a8e3034097853703f6044407e84f106c6200c366815f0a2a04c44478511049a048c24a40118fe2238c3e3800710ea0dec008891f0a6a2e9445483c91446042c4948045106e14a40de888f0a2a0c0c01940459152288c3f8887501c200940f5888f008304fc01dc385008100964548a230792042c49487f103ba017c44781bf0905004600287f110ea001c13f8023009200942a38011181a20dc5d281bd1152076c10c83c90782200a01bc00503c2152c003800181ce0e44000402d83c2152c00383b90a4a167c14a802d162100c600283690a960834073800180d60e840008018805308dc5f88036804f003427a827f021a0a9c55d822b019a1b1c36586c309a208740888211004e00a425d80128053118c441859a804f001432f865903ee0f542b883d104d500361c5800c804b13d413f810d000e0a9c55d822b0d8e1b0c2688113004e00c4252846302620cec25d8e710ae100462a384f504fe043400380e7051a07b4230806900c6161419d855b0ad20a8c08980110cb2070a011c4f5099a0b8c13f844b0772149422685d90676106a006c127051a003435d86c10d92090c1a0401586360dfc0738127015d00360938278800f001c080800710ea003400a83a3000a20dc1bc862503ce223a00ac00510ea1b44003854b02a6000c073839100d60be4447806102560c2c4f6816d050d003600280070046247c2a5815300b620dc316837900b20094447839501be093434686a1001a01cc2b680930a6e15f416a852715562dac139840b01a607e40d380b10ae100360a980150019008e2a580a500f608aa00ac3c9004615a2003c0150052001c3f8891f009a00be002837d11c61f1c137888f072a00fc34680a301d602f42b44007800e011441b400786fe2fc400381fc805313d403d810f0455005600284470f8e238c3f8887506f6005441b862d00ce081c014853501d2066435a830f062200ec1f38bdf005d00a622387f1002a20dc036888f123e043427a807b03460fec55d86c31b4a00a4454406d800a238c3e3803f0616093448f84bd00f60aaa033c00510ea005401e8057879e01c417983530abe0b340428568807b0e4c01e40158fe2015c00a891f00ba09ec447405d86da0ebc067401580f6005414680b880af054c0bb4029878600a2029c23f100501361bf8be303823752022c0e7024e052c0cb86c9030100de073814b071606ca017cc9902b500a60028a5b019607ca010c6c10d9204bc31a4015851a04340b7850302ca156a003c32101f20cfa002c007006e059c010831b02e200141c18028800b001c010803700ba00540b38169116e00d407180050ada1cb45b5855d0afa22e2002c037011e008402e800702ce00142eb811d06361c04037816308de15341384029867a270c10e401582d20112002c007004200dc0b38171098605a42eb805d011e08cc0028029081600bc2a5827d009a03d400a84d8809b36540b0812d043900be02e88b7006a14d407184e48053050c0c08029043900161198007004200dc0b38171098601740b488b70636175c0478005006a14d428f80fb188a079410e802e808b))) (q (q (ReplayFast.packedGroup 4 0x27040e087b6801b0ee429285410b3e0a545798b10800f001c0ab8005000e07840008043002a083401c800d0022003c22583b90a4a150428b8d27052a1b1c36184d30c6a082c32c857c8023000400a800d041a223c15f81cf00f20af2007c1e10002006415f8155076a003c53380108033001447c8395106e24a4346824d00110036002820d10ca21d442d881b02ce0934005868d0afa003200ac0e5000d004e00288f90c4e24a2007c4f9017d00364368009800a18ac36884370a561a541a4834d1c960eec358801f0ad1001e0008409001a003c1bd80770012001c0aa8079023d001e00388368013145400082bf002623e441b80e1174a131c00488a8801f001406a8515000221d40b3811d0356010401087b50072082a006c4090496003400a800f01c22e94255887900f2223a007c005002a092c20486d1000221844328875001e216c42e83130032206c53e86ac8033001442d800f10ba0c4c08e81670002219443080030da2010c00c83bb01420d3c3a68017023621b406e83b90a4a10b429082c509aa09742034019800a216c085886d086e048c1db84b10c4d0056006824b0812000400182bf10ea03845d28025028d0036002824b08120004001804302aa003443a87c711c623e444788a90c56005404b83af00ba39dc5b9891f0426) (ReplayFast.packedGroup 3 0x59c382828102aa15f42b68129052500460028001000609bc204803900161a3400380430f8e238c341844b0afa01d4360853b007e08dc10140038006059c1408d6d0fc600545e84003800a004420483750002000c003804311c620dc09382db071622a4189801308960ee4292801b003a042c16280a1025e11e432c8017085a04c200ec0050a4a001c00080430d8a1b0c29b83410a4216dc04c8cae8037001429283b9000e0004021857d0ad21b1436183d3068232bc2904013800a001c16d88a90da2000449484370246345c1dd801b0d1a004a00dce450ad100560b580068023001c00088f9104e0e2c00e400f828a)) (q (ReplayFast.packedGroup 2 0xe340078005000e000c008838d0002002c12683730d1a00340b38145050235b43f1857d138207043be80090f510036002801106e6001c001826f0026078400080430202003400c4013800e136c27c821a8023001c001838d002a03fa001c003111e059c1408d6d0fc62eda001c0050812000c005868d0022) (ReplayFast.packedGroup 0 0x5be001c1e280070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454422 : (runProg 6 (evenMask 217) (s2454422,get4 s2454422 0) p2454422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h32 h56 h58 h60 h64 h94 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2454422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,(R u37 (R u1 Z1678 1) 37),(R Z2615 u179 179)⟩,⟨⟨Z293,Z4039,Z293,Z293⟩,Z1010,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1220,(R Z2167 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z647 u69 69),Z1422,Z2367,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,Z894,Z1751,Z2650⟩,⟨⟨(R u7 Z340 7),Z4057,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,Z1957,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z499,(R Z4139 u63 63),Z499,Z499⟩,(R u121 Z1271 121),Z2222,Z3318⟩,⟨(R u7 Z713 7),Z1490,Z2414,(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z914,Z1813,(R u56 Z2666 56)⟩,⟨⟨(R Z410 u137 137),(R (R Z4077 u32 32) u62 62),(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1124 u94 94),(R Z2060 u120 120),(R u121 Z2939 121)⟩,⟨Z544,(R Z1338 u122 122),Z2256,Z3386⟩,⟨Z759,(R (R Z1577 u32 32) u63 63),(R Z2486 u128 128),Z3928⟩⟩,⟨⟨⟨Z182,Z4020,Z182,Z182⟩,Z952,Z1865,(R u101 Z2738 101)⟩,⟨⟨Z452,Z4094,Z452,Z452⟩,(R u71 Z1167 71),(R (R Z2138 u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z596,Z1390,(R u101 Z2313 101),Z3632⟩,⟨Z803,Z1598,Z2551,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,Z876,(R u101 (R u65 Z1704 65) 101),Z2627⟩,⟨⟨(R u7 Z315 7),(R Z4043 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1019,(R u37 Z1912 37),(R Z2802 u120 120)⟩,⟨⟨Z482,Z4120,Z482,Z482⟩,Z1235,(R Z2191 u171 171),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R Z678 u142 142),Z1428,Z2371,Z3896⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z901,Z1755,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z362 71),(R Z4063 u62 62),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z515,(R Z4145 u62 62),Z515,Z515⟩,(R u121 Z1279 121),Z2227,Z3322⟩,⟨(R u71 Z733 71),(R Z1496 u94 94),Z2427,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4006,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,Z1822,Z2683⟩,⟨⟨(R u65 Z422 65),Z4081,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1128 u94 94),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R Z570 u140 140),Z1355,Z2264,Z3469⟩,⟨Z788,Z1583,(R u57 Z2493 57),(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z186,Z4024,Z186,Z186⟩,Z966,Z1869,Z2753⟩,⟨⟨Z456,(R Z4102 u63 63),Z456,Z456⟩,(R u71 Z1174 71),(R (R Z2143 u58 58) u170 170),Z3105⟩,⟨Z602,Z1394,(R u101 Z2322 101),Z3651⟩,⟨(R u1 Z814 1),Z1637,(R (R Z2565 u58 58) u178 178),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z880,Z1728,Z2642⟩,⟨⟨(R u71 Z320 71),(R Z4049 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 Z1934 101),(R u56 Z2810 56)⟩,⟨⟨Z486,(R Z4129 u62 62),Z486,Z486⟩,(R u57 Z1245 57),Z2203,Z3257⟩,⟨Z696,Z1437,Z2375,Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,Z1762,(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u71 Z366 71),(R Z4067 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1098 u150 150),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z525,(R (R Z4151 u48 48) u62 62),Z525,Z525⟩,Z1305,(R u60 Z2237 60),Z3328⟩,⟨(R u71 Z742 71),Z1506,Z2462,Z3919⟩⟩,⟨⟨⟨Z157,(R Z4010 u48 48),Z157,Z157⟩,Z935,(R Z1842 u164 164),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u65 Z431 65),Z4086,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z576,(R Z1365 u155 155),Z2276,Z3506⟩,⟨Z795,Z1588,(R u121 Z2516 121),Z3940⟩⟩,⟨⟨⟨Z190,Z4028,Z190,Z190⟩,Z973,(R u37 Z1880 37),(R u56 Z2765 56)⟩,⟨⟨Z462,Z4106,Z462,Z462⟩,(R u56 Z1189 56),Z2150,(R u121 Z3136 121)⟩,⟨Z626,Z1402,Z2347,Z3670⟩,⟨(R u65 Z847 65),(R (R Z1655 u94 94) u128 128),Z2583,(R Z3958 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,Z885,Z1735,Z2646⟩,⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1047 u5 5),(R u101 Z1938 101),Z2847⟩,⟨⟨Z491,(R Z4133 u48 48),Z491,Z491⟩,(R u57 Z1253 57),Z2218,(R Z3261 u128 128)⟩,⟨(R Z703 u94 94),(R Z1469 u157 157),(R (R Z2406 u48 48) u63 63),Z3904⟩⟩,⟨⟨⟨Z88,(R Z3998 u63 63),Z88,Z88⟩,Z909,Z1787,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z370 71),(R Z4071 u32 32),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1108,(R Z2033 u48 48),(R u121 Z2935 121)⟩,⟨⟨Z535,(R Z4157 u63 63),Z535,Z535⟩,(R (R Z1313 u58 58) u154 154),Z2250,Z3375⟩,⟨(R u71 Z749 71),(R (R Z1524 u32 32) u62 62),(R Z2482 u128 128),Z3924⟩⟩,⟨⟨⟨Z163,(R Z4016 u63 63),Z163,Z163⟩,Z945,Z1848,(R u101 Z2729 101)⟩,⟨⟨Z444,(R Z4090 u48 48),Z444,Z444⟩,(R u71 Z1158 71),Z2112,(R u57 Z3014 57)⟩,⟨Z588,Z1384,(R u101 Z2304 101),Z3603⟩,⟨Z799,Z1592,(R u121 Z2529 121),Z3944⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4034,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z996 u148 148),(R u101 Z1892 101),Z2784⟩,⟨⟨Z472,(R Z4112 u62 62),Z472,Z472⟩,Z1209,Z2158,(R u121 Z3143 121)⟩,⟨Z632,(R u60 Z1409 60),Z2361,Z3757⟩,⟨Z864,Z1659,(R Z2591 u122 122),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z871,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179)⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1011,Z1905,Z2798⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,Z1222,(R Z2168 u122 122),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R Z651 u69 69),Z1423,Z2368,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,Z895,Z1752,Z2651⟩,⟨⟨(R u7 Z341 7),(R Z4058 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z503,(R Z4140 u48 48),Z503,Z503⟩,(R u121 Z1274 121),Z2223,Z3319⟩,⟨(R u7 Z714 7),Z1493,Z2415,(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z915,Z1814,(R u60 Z2667 60)⟩,⟨⟨(R u65 Z415 65),(R (R Z4078 u32 32) u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1125,Z2064,(R u121 Z2940 121)⟩,⟨Z545,(R (R Z1339 u94 94) u122 122),Z2258,Z3390⟩,⟨Z769,Z1580,(R Z2487 u128 128),Z3929⟩⟩,⟨⟨⟨Z183,Z4021,Z183,Z183⟩,Z958,Z1866,(R u101 Z2740 101)⟩,⟨⟨Z453,(R Z4099 u62 62),Z453,Z453⟩,(R u71 Z1169 71),(R (R Z2140 u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z597,Z1391,(R u101 Z2316 101),Z3641⟩,⟨Z804,Z1600,Z2560,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,Z877,Z1712,Z2630⟩,⟨⟨(R u7 Z316 7),Z4044,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1020,(R u37 Z1915 37),(R Z2803 u120 120)⟩,⟨⟨Z483,Z4122,Z483,Z483⟩,(R u57 Z1239 57),(R Z2193 u171 171),Z3251⟩,⟨Z679,Z1431,Z2372,Z3897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1758,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z363 71),(R Z4064 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1076,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z520,(R Z4146 u63 63),Z520,Z520⟩,(R u121 Z1280 121),(R u60 Z2231 60),Z3323⟩,⟨(R u71 Z736 71),(R Z1497 u94 94),Z2430,Z3915⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z922,Z1831,Z2689⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨(R Z571 u140 140),(R Z1362 u155 155),Z2267,Z3488⟩,⟨Z790,Z1584,(R u57 Z2497 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z187,Z4025,Z187,Z187⟩,Z968,Z1870,(R u56 Z2754 56)⟩,⟨⟨Z458,Z4103,Z458,Z458⟩,(R u71 Z1175 71),Z2144,(R u57 Z3123 57)⟩,⟨Z605,Z1396,Z2325,Z3661⟩,⟨(R Z833 u145 145),Z1638,(R (R Z2567 u58 58) u178 178),(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z881,Z1729,Z2643⟩,⟨⟨(R u71 Z321 71),(R Z4050 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u101 Z1935 101),(R u56 Z2813 56)⟩,⟨⟨Z487,(R Z4130 u63 63),Z487,Z487⟩,(R u57 Z1248 57),Z2205,(R Z3258 u128 128)⟩,⟨(R Z699 u94 94),(R Z1444 u124 124),Z2377,Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1763,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z367 71),(R Z4068 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1102 u150 150),Z2011,(R u57 Z2927 57)⟩,⟨⟨Z526,(R (R Z4152 u48 48) u63 63),Z526,Z526⟩,(R (R Z1310 u58 58) u154 154),Z2238,Z3351⟩,⟨(R u71 Z745 71),Z1508,Z2463,Z3920⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z938,(R Z1843 u164 164),Z2700⟩,⟨⟨Z440,Z4087,Z440,Z440⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z577,(R Z1366 u155 155),(R u37 Z2278 37),Z3519⟩,⟨Z796,Z1589,(R u121 Z2519 121),Z3941⟩⟩,⟨⟨⟨Z261,Z4029,Z261,Z261⟩,(R Z992 u148 148),(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56)⟩,⟨⟨Z467,(R Z4107 u48 48),Z467,Z467⟩,Z1194,Z2152,(R u121 Z3137 121)⟩,⟨Z628,(R u60 Z1403 60),Z2356,Z3690⟩,⟨(R u65 Z849 65),(R (R Z1656 u94 94) u128 128),(R Z2588 u122 122),(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z889,Z1737,Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4054,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),(R u101 Z1939 101),Z2850⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,(R u121 Z1265 121),Z2219,(R Z3262 u128 128)⟩,⟨(R Z704 u94 94),(R Z1470 u157 157),Z2409,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3999,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,Z1788,Z2663⟩,⟨⟨Z386,(R (R Z4072 u32 32) u48 48),Z386,Z386⟩,Z1109,Z2048,(R u121 Z2936 121)⟩,⟨⟨Z538,(R Z4160 u62 62),Z538,Z538⟩,(R (R Z1314 u58 58) u154 154),Z2251,Z3382⟩,⟨(R u71 Z751 71),Z1553,Z2483,(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z164,Z4017,Z164,Z164⟩,Z947,Z1852,(R u101 Z2732 101)⟩,⟨⟨Z447,Z4091,Z447,Z447⟩,(R u71 Z1161 71),Z2117,(R u57 Z3015 57)⟩,⟨Z593,Z1386,(R u101 Z2307 101),Z3608⟩,⟨Z800,Z1594,(R u121 Z2532 121),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z285,(R Z4035 u32 32),Z285,Z285⟩,Z997,(R u101 Z1898 101),Z2786⟩,⟨⟨Z473,(R Z4113 u63 63),Z473,Z473⟩,Z1210,Z2161,(R u121 Z3144 121)⟩,⟨Z635,(R u60 Z1410 60),Z2362,Z3820⟩,⟨Z865,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z305 7),Z4041,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1017,(R u37 Z1910 37),Z2799⟩,⟨⟨Z480,(R Z4118 u48 48),Z480,Z480⟩,Z1225,(R Z2169 u122 122),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z652,Z1425,Z2369,Z3868⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3986,(R Z61 u130 130),(R Z61 u130 130)⟩,Z897,Z1753,(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,(R u121 Z1276 121),Z2225,Z3320⟩,⟨(R u7 Z722 7),(R Z1494 u94 94),Z2418,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,Z1817,Z2676⟩,⟨⟨(R u65 Z418 65),Z4079,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1126 u94 94),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z546,(R (R Z1340 u94 94) u122 122),Z2260,Z3412⟩,⟨(R (R Z782 u32 32) u48 48),Z1581,Z2488,Z3930⟩⟩,⟨⟨⟨Z184,Z4022,Z184,Z184⟩,Z961,Z1867,(R u101 Z2742 101)⟩,⟨⟨Z454,(R Z4100 u62 62),Z454,Z454⟩,(R u71 Z1171 71),(R (R Z2141 u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z598,Z1392,(R u101 Z2317 101),Z3644⟩,⟨Z805,Z1604,(R (R Z2562 u58 58) u178 178),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1726,Z2639⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4045,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1021,(R u101 Z1932 101),Z2806⟩,⟨⟨Z484,Z4123,Z484,Z484⟩,(R u57 Z1242 57),(R Z2194 u171 171),Z3253⟩,⟨Z680,Z1432,Z2373,Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,Z1760,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z364 71),(R Z4065 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z522,(R Z4147 u48 48),Z522,Z522⟩,Z1282,Z2232,Z3325⟩,⟨(R u71 Z739 71),(R Z1498 u94 94),Z2432,Z3916⟩⟩,⟨⟨⟨Z155,Z4008,Z155,Z155⟩,Z926,(R Z1839 u164 164),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z572 u140 140),(R Z1363 u155 155),(R Z2273 u124 124),Z3495⟩,⟨Z791,Z1585,(R u57 Z2499 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z188,Z4026,Z188,Z188⟩,Z969,(R u37 Z1873 37),(R u56 Z2757 56)⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,Z1182,Z2145,(R u57 Z3124 57)⟩,⟨Z609,Z1397,Z2329,Z3663⟩,⟨(R u65 Z840 65),(R Z1653 u94 94),Z2577,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3978 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,Z1732,Z2644⟩,⟨⟨(R u71 Z327 71),Z4051,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1028,(R u101 Z1936 101),(R Z2832 u63 63)⟩,⟨⟨Z488,(R Z4131 u63 63),Z488,Z488⟩,(R u57 Z1250 57),Z2214,(R Z3259 u128 128)⟩,⟨(R Z701 u94 94),(R Z1446 u124 124),Z2380,Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1765,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z368 71),(R Z4069 u32 32),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1103,(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,(R (R Z1311 u58 58) u154 154),(R u60 Z2239 60),Z3352⟩,⟨(R u71 Z746 71),Z1517,Z2465,Z3921⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,Z940,(R Z1844 u164 164),(R u37 Z2710 37)⟩,⟨⟨Z441,Z4088,Z441,Z441⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z579,Z1368,(R u37 Z2287 37),Z3521⟩,⟨Z797,Z1590,(R u121 Z2523 121),Z3942⟩⟩,⟨⟨⟨Z264,(R Z4032 u62 62),Z264,Z264⟩,(R Z994 u148 148),(R u101 Z1890 101),(R u56 Z2769 56)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R u56 Z1195 56),Z2154,(R u121 Z3138 121)⟩,⟨Z629,(R u60 Z1404 60),Z2358,Z3752⟩,⟨(R u65 Z851 65),(R Z1657 u128 128),(R Z2589 u122 122),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1749,(R u56 Z2648 56)⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,Z1051,(R u101 Z1940 101),(R Z2855 u120 120)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R u121 Z1268 121),Z2220,Z3263⟩,⟨Z705,(R Z1472 u157 157),Z2411,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z911,Z1791,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨Z387,(R Z4073 u32 32),Z387,Z387⟩,Z1121,Z2052,(R u121 Z2937 121)⟩,⟨⟨Z540,(R Z4161 u63 63),Z540,Z540⟩,(R (R Z1336 u94 94) u122 122),Z2253,Z3384⟩,⟨Z754,Z1564,(R Z2484 u128 128),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z178,Z4018,Z178,Z178⟩,Z948,Z1855,(R u101 Z2734 101)⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,(R u71 Z1163 71),Z2122,(R u121 Z3036 121)⟩,⟨Z594,Z1388,(R u101 Z2310 101),Z3610⟩,⟨Z801,Z1595,Z2537,Z3946⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,Z1000,(R u101 Z1899 101),Z2788⟩,⟨⟨Z476,Z4114,Z476,Z476⟩,Z1213,(R Z2164 u122 122),(R u121 Z3149 121)⟩,⟨Z644,(R u60 Z1414 60),Z2365,Z3823⟩,⟨Z866,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,(R u101 (R u65 Z1703 65) 101),(R Z2619 u179 179)⟩,⟨⟨(R u7 Z306 7),Z4042,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1018,(R u37 Z1911 37),(R Z2800 u120 120)⟩,⟨⟨Z481,(R Z4119 u48 48),Z481,Z481⟩,(R Z1231 u120 120),Z2170,(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z675 u142 142),Z1426,Z2370,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z899,Z1754,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z361 71),Z4060,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R u121 Z1277 121),(R u60 Z2226 60),Z3321⟩,⟨(R u7 Z725 7),(R Z1495 u94 94),Z2420,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4005,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,Z1818,Z2677⟩,⟨⟨(R u65 Z421 65),Z4080,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1127 u94 94),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R Z569 u140 140),Z1341,Z2262,Z3427⟩,⟨Z787,Z1582,(R u57 Z2490 57),(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z964,Z1868,Z2748⟩,⟨⟨Z455,(R Z4101 u63 63),Z455,Z455⟩,(R u71 Z1172 71),(R (R Z2142 u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z599,Z1393,(R u101 Z2320 101),Z3645⟩,⟨Z806,Z1605,(R (R Z2563 u58 58) u178 178),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3973 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z879,Z1727,Z2641⟩,⟨⟨(R u71 Z319 71),(R Z4048 u62 62),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1022,(R u101 Z1933 101),(R u56 Z2807 56)⟩,⟨⟨Z485,(R Z4128 u62 62),Z485,Z485⟩,(R u57 Z1244 57),(R Z2195 u171 171),Z3256⟩,⟨Z682,Z1434,Z2374,Z3899⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,Z1761,Z2657⟩,⟨⟨(R u71 Z365 71),(R Z4066 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1097 u150 150),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z523,(R Z4148 u48 48),Z523,Z523⟩,Z1288,(R u60 Z2233 60),Z3327⟩,⟨(R u71 Z740 71),Z1505,Z2434,Z3917⟩⟩,⟨⟨⟨Z156,Z4009,Z156,Z156⟩,Z932,(R Z1840 u164 164),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u65 Z430 65),Z4085,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u121 Z2096 121),Z2999⟩,⟨Z573,(R Z1364 u155 155),(R Z2275 u124 124),Z3500⟩,⟨Z794,Z1586,(R u57 Z2503 57),Z3939⟩⟩,⟨⟨⟨Z189,(R Z4027 u48 48),Z189,Z189⟩,Z970,(R u37 Z1879 37),Z2760⟩,⟨⟨Z460,Z4105,Z460,Z460⟩,Z1183,Z2148,(R u121 Z3132 121)⟩,⟨Z618,(R u60 Z1398 60),Z2336,Z3665⟩,⟨(R u65 Z843 65),(R (R Z1654 u94 94) u128 128),Z2580,Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3979 u63 63),Z35,Z35⟩,Z884,Z1734,Z2645⟩,⟨⟨(R u71 Z328 71),Z4052,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,(R u101 Z1937 101),Z2843⟩,⟨⟨Z490,Z4132,Z490,Z490⟩,(R u57 Z1251 57),Z2217,(R Z3260 u128 128)⟩,⟨(R Z702 u94 94),Z1447,Z2382,Z3903⟩⟩,⟨⟨⟨Z87,(R Z3997 u62 62),Z87,Z87⟩,Z908,Z1773,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z369 71),(R Z4070 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1105,(R u56 Z2030 56),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z531,(R Z4156 u62 62),Z531,Z531⟩,(R (R Z1312 u58 58) u154 154),(R u60 Z2243 60),Z3353⟩,⟨(R u71 Z748 71),(R (R Z1523 u32 32) u62 62),Z2474,Z3922⟩⟩,⟨⟨⟨Z161,(R Z4015 u62 62),Z161,Z161⟩,Z943,Z1845,(R Z2722 u181 181)⟩,⟨⟨Z443,(R Z4089 u48 48),Z443,Z443⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨Z585,Z1372,(R Z2299 u173 173),Z3601⟩,⟨Z798,Z1591,(R u121 Z2525 121),Z3943⟩⟩,⟨⟨⟨Z267,(R Z4033 u63 63),Z267,Z267⟩,(R Z995 u148 148),(R u101 Z1891 101),Z2772⟩,⟨⟨Z470,Z4109,Z470,Z470⟩,(R u56 Z1201 56),Z2156,(R u121 Z3142 121)⟩,⟨Z631,Z1408,Z2359,Z3756⟩,⟨Z859,(R (R Z1658 u94 94) u128 128),Z2590,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z892,Z1750,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z339 7),Z4056,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R u101 Z1941 101),(R Z2856 u120 120)⟩,⟨⟨Z497,(R Z4138 u62 62),Z497,Z497⟩,(R u121 Z1270 121),Z2221,Z3317⟩,⟨(R u7 Z710 7),Z1487,Z2412,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z913,Z1799,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u1 Z389 1),(R Z4074 u32 32),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u94 94),Z2055,(R u121 Z2938 121)⟩,⟨⟨Z541,(R (R Z4167 u62 62) u63 63),Z541,Z541⟩,(R (R Z1337 u94 94) u122 122),Z2254,Z3385⟩,⟨Z758,Z1565,(R Z2485 u128 128),Z3927⟩⟩,⟨⟨⟨Z181,(R Z4019 u32 32),Z181,Z181⟩,Z950,Z1857,(R u101 Z2736 101)⟩,⟨⟨Z451,Z4093,Z451,Z451⟩,(R u71 Z1165 71),Z2126,(R u121 Z3037 121)⟩,⟨Z595,Z1389,(R u101 Z2311 101),Z3613⟩,⟨Z802,Z1597,Z2541,Z3947⟩⟩,⟨⟨⟨Z290,Z4038,Z290,Z290⟩,Z1002,(R u101 Z1901 101),Z2796⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,Z1219,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨(R Z646 u69 69),Z1421,Z2366,Z3825⟩,⟨Z868,(R u37 (R u1 Z1677 1) 37),Z2594,(R Z3965 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454422 ok2454422)
