import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 121510599237843) (lf 140203907735787)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 4362543129) (lf 14698569883) (lf 8255266875)) (node (node (lf 8117414157133615939724) (lf 15301640271) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592305) (lf 1859683) (lf 3227913)) (node (lf 1417381) (lf 647245) (lf 132506789404873) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 13422362631) (lf 22541666230281) (lf 22541666230281)) (lf 12819226795) (lf 122610110881991) (lf 132507192074449)) (node (node (lf 14295474325) (lf 131952938975276) (lf 14295474325) (lf 14295474325)) (lf 35738222026797) (lf 123709890977949) (lf 139105067049149)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 811075) (lf 107598382910851810972958756) (lf 3408153)) (node (lf 31338833174565) (lf 15906513101) (lf 15906726115) (lf 3490133))) (node (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (lf 106114751783085) (lf 6510288981) (lf 1007735)) (node (node (lf 84628054252200188107210772) (lf 12885450816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953559213) (lf 1826911) (lf 140203706269886)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 15369609413) (lf 108203214782563297027211302) (lf 3424553)) (node (lf 128104984289445) (lf 1712209) (lf 68726792429645) (lf 3391845))) (node (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 123709622493337) (lf 958565)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 106115691405487) (lf 1843297) (lf 3195139)) (node (lf 8264866511433774596240) (lf 57729259970569) (lf 7047274569) (lf 3375425)) (node (lf 26941055131685) (lf 6107603027) (lf 132507057627309) (lf 3244399)))) (node (node (node (node (lf 1613961) (lf 3391869) (lf 1613961) (lf 1613961)) (lf 3288719403) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 67624193450011) (lf 53332555817045) (lf 16980599003)) (node (node (lf 2214846487) (lf 16912449615) (lf 2214846487) (lf 2214846487)) (lf 96716463925156082222497824) (lf 7181492323) (lf 3244301)) (node (lf 1368103) (lf 1794253) (lf 132506789388457) (lf 3244363))) (node (node (node (lf 9740061028098951421958) (lf 15301640199) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 16040583343) (lf 999917878962176150) (lf 132507057856689)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860077) (lf 123709890928845) (lf 139104999932092)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 55531042086981) (lf 130307497681093) (lf 3522841)) (node (lf 31338833174537) (lf 15906611405) (lf 16846282987) (lf 3473751))) (node (node (node (lf 1207006484530069517) (lf 126454038577176) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132504104607919) (lf 5973385241) (lf 1007715)) (node (node (lf 88520954929301) (lf 116561118134336) (lf 88520954929301) (lf 88520954929301)) (lf 139101174472877) (lf 52232909938719) (lf 1040481)) (node (lf 123708011454623) (lf 56630687899719) (lf 131407143297191) (lf 3391789)) (node (lf 8560081976655523119240) (lf 132505178579145) (lf 110016824881924623630434348) (lf 3539301))) (node (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 1540260) (lf 1008925627905540248) (lf 7852564565)) (node (node (lf 119859250970779) (lf 116561655005256) (lf 119859250970779) (lf 119859250970779)) (lf 12953575583) (lf 123710025212065) (lf 3285391)) (node (lf 2886000675) (lf 99135754527527676485861384) (lf 62129454227529) (lf 3547567)) (node (lf 59926672416805) (lf 14430150867) (lf 139104127393965) (lf 3408241)))) (node (node (node (node (lf 1351829) (lf 3539325) (lf 1351829) (lf 1351829)) (lf 7449468967) (lf 990909030104334484) (lf 8855513644349823500462)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (lf 94905178124558541550600218) (lf 53332555767837) (lf 17114816699)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 106115624304816) (lf 15772459235) (lf 3260687)) (node (lf 10846892702916925472774) (lf 1679437) (lf 1049465172316979368) (lf 3178833))) (node (node (node (lf 11342585993) (lf 85772107743256) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 48934106603593) (lf 1085498367919390896)) (node (node (lf 14429659287) (lf 116560715481146) (lf 14429659287) (lf 14429659287)) (lf 68723839311901) (lf 123709890863261) (lf 8523735103)) (node (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 1044961022799544484) (lf 3359011)) (node (lf 89464347826477860678582308) (lf 663631) (lf 62129722712165) (lf 3440987))) (node (node (node (lf 647185) (lf 92369446043676) (lf 647185) (lf 647185)) (lf 132504104607917) (lf 5973286937) (lf 811059)) (node (node (lf 720660063086346376) (lf 126456722931776) (lf 720660063086346376) (lf 720660063086346376)) (lf 16980091037) (lf 123710025195679) (lf 1024065)) (node (lf 106113677893777) (lf 127008023060679) (lf 1071984270166769830) (lf 3309873)) (node (lf 32438747504683) (lf 132506252353737) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 10805715081) (lf 94569274638376) (lf 10805715081) (lf 10805715081)) (lf 12819161239) (lf 104576584825608357357961242) (lf 8523800679)) (node (node (lf 85835946946058649289785356) (lf 126457259802696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17114325179) (lf 123709890961617) (lf 3416479)) (node (lf 55528088969251) (lf 119311039013063) (lf 57731139051561) (lf 3342661)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 9298226494919463764140) (lf 3391859)))) (node (node (node (node (lf 188423) (lf 10469212167) (lf 188423) (lf 188423)) (lf 11879702695) (lf 103367511432038939215151126) (lf 111225344864161882050265136)) (node (node (lf 14295441557) (lf 116559775957036) (lf 14295441557) (lf 14295441557)) (lf 1126004373065261210) (lf 68725718491165) (lf 8389500989)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 106115489988768) (lf 59930430971973) (lf 3211543)) (node (lf 15503532199) (lf 5167947789) (lf 7449960547) (lf 3375445))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 5973401673) (lf 1007733)) (node (node (lf 13745439023113) (lf 126456320278586) (lf 13745439023113) (lf 13745439023113)) (lf 12685107373) (lf 139103053717661) (lf 140203773386943)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 14295834821) (lf 108203214782563847118798918) (lf 3227943)) (node (lf 89464347826477860678565896) (lf 1712335) (lf 68726792478765) (lf 3318163))) (node (node (node (lf 1302673) (lf 10469531676) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 123709622509769) (lf 2056403)) (node (node (lf 972865490711134344) (lf 13422362691) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244511) (lf 140202699612375) (lf 925761)) (node (lf 123705863905425) (lf 1646665) (lf 57731273498697) (lf 3506491)) (node (lf 102266259734699) (lf 8265082710607389065360) (lf 132507057823949) (lf 3441003))) (node (node (node (lf 14027071633) (lf 109962437656616) (lf 14027071633) (lf 14027071633)) (lf 1360022) (lf 14832853147) (lf 8523849851)) (node (node (lf 85837127663781805736230924) (lf 14227767375) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 3547567)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 7047028777) (lf 3375433)) (node (lf 103915728511147) (lf 102762089264516544363790356) (lf 69826438291503) (lf 3424633))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3187075) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8707655931444491223180) (lf 119311307530437) (lf 132507192090799)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 3825541145) (lf 16846119067) (lf 8255135803)) (node (node (lf 8117414155484147122316) (lf 15302516836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592289) (lf 6913040483) (lf 3293449)) (node (lf 15369347237) (lf 745551) (lf 132506789404841) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 14227767303) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 122610110881943) (lf 132507192074417)) (node (node (lf 1745045) (lf 138550008840236) (lf 1745045) (lf 1745045)) (lf 35738222026781) (lf 139103053766869) (lf 139104127525053)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 1613893) (lf 107598678058756990325784612) (lf 3424537)) (node (lf 22542605918217) (lf 14027432077) (lf 16846266603) (lf 3539285))) (node (node (node (lf 24740957921293) (lf 117657945423896) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849709) (lf 53332287332377) (lf 974947)) (node (node (lf 84628054252196339615170568) (lf 109964048269376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953559197) (lf 53332690034775) (lf 1040509)) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (lf 15369674949) (lf 128108608643239) (lf 3457321)) (node (lf 128104447385737) (lf 101553310987325458780586000) (lf 68726792429613) (lf 3424613))) (node (node (node (lf 1140957193) (lf 117658213859356) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 123709622395033) (lf 958549)) (node (node (lf 10404224882845128286226) (lf 16912449603) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691405471) (lf 106389051217826615441096736) (lf 3227907)) (node (lf 8265006124671624773784) (lf 99135754527527676485877828) (lf 7047274537) (lf 3408193)) (node (lf 24741897609229) (lf 5704933395) (lf 139104127590605) (lf 3285391)))) (node (node (node (node (lf 1220749) (lf 3416479) (lf 1220749) (lf 1220749)) (lf 3288719399) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 15944596496403) (lf 138549740404776) (lf 15944596496403) (lf 15944596496403)) (lf 94902964506261946789871642) (lf 68725718605909) (lf 16980598971)) (node (node (lf 4228128799) (lf 16913129596) (lf 4228128799) (lf 4228128799)) (lf 106115691421873) (lf 6913024035) (lf 3162383)) (node (lf 56627600613411) (lf 1925325) (lf 128108474212521) (lf 3260747))) (node (node (node (lf 9740205143287027277830) (lf 16107044871) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1450033) (lf 999917878962077846) (lf 132507057660081)) (node (node (lf 10256777031044682629126) (lf 109963645616186) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570860061) (lf 139103322218709) (lf 139104060407996)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 11953868503918762827842) (lf 130307497435301) (lf 3277083)) (node (lf 57727112224777) (lf 14832738445) (lf 16040943787) (lf 3490135))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 6510288969) (lf 1007699)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472861) (lf 105785658228184424664121374) (lf 1040449)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 1071984270166999238) (lf 3522861)) (node (lf 1044928033423917192) (lf 132506252353741) (lf 132507057873125) (lf 3359079))) (node (node (node (lf 10805715085) (lf 131951865233436) (lf 10805715085) (lf 10805715085)) (lf 1540244) (lf 1008925627771322520) (lf 1040503)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 17114341567) (lf 123710025179345) (lf 3293443)) (node (lf 87650737709102135901454371) (lf 114912455614661) (lf 62129454227497) (lf 3178821)) (node (lf 59926672416781) (lf 14698586323) (lf 9298240007368016167084) (lf 3457393)))) (node (node (node (node (lf 1613973) (lf 3383707) (lf 1613973) (lf 1613973)) (lf 7449600047) (lf 990910679573102740) (lf 9372022478413690945710)) (node (node (lf 10537345173) (lf 109962706092076) (lf 10537345173) (lf 10537345173)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 16846250171)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 106115624304800) (lf 15772475619) (lf 3293455)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 1080992018976014504) (lf 3211601))) (node (node (node (lf 11342651529) (lf 92369177608216) (lf 11342651529) (lf 11342651529)) (lf 35737416605737) (lf 5973401685) (lf 1085498367650955440)) (node (node (lf 14429708439) (lf 117660227125306) (lf 14429708439) (lf 14429708439)) (lf 68723570745373) (lf 139103322218653) (lf 115457101795695841518534718)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 125907840344261) (lf 1062975421309026468) (lf 3457315)) (node (lf 89464347790445215167578120) (lf 647239) (lf 62129722712109) (lf 3490139))) (node (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 123709622509781) (lf 679987)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9298023808194401632412) (lf 140202833862871) (lf 8389533793)) (node (lf 123705863938193) (lf 117661570236615) (lf 1071983720075411622) (lf 3309881)) (node (lf 32438613270563) (lf 123709085524113) (lf 130307900350637) (lf 3506535))) (node (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 12752044182) (lf 14967087323) (lf 7986798679)) (node (node (lf 85837127663781805736280084) (lf 131954818023496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866543) (lf 123709890961569) (lf 3449251)) (node (lf 55528357404707) (lf 128107668906183) (lf 7584161865) (lf 3211591)) (node (lf 90673421238057828838834188) (lf 51132995625029) (lf 9298240007367613317292) (lf 3252619)))) (node (node (node (node (lf 319495) (lf 11274616839) (lf 319495) (lf 319495)) (lf 12819243183) (lf 103367511405016791359471638) (lf 132507192107241)) (node (node (lf 14295441557) (lf 117659287601196) (lf 14295441557) (lf 14295441557)) (lf 1126003273486385306) (lf 105181121531399715726917660) (lf 114852565098911132447113276)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 565315) (lf 59930162274341) (lf 3227927)) (node (lf 15503581351) (lf 7315628109) (lf 7449960491) (lf 3391829))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 48934106505241) (lf 958563)) (node (node (lf 18143619768329) (lf 131953878499386) (lf 18143619768329) (lf 18143619768329)) (lf 12685107357) (lf 139103053652125) (lf 140204511707358)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 15369576645) (lf 108203214782563847118798886) (lf 3309863)) (node (lf 97318121824421) (lf 1695943) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 123709622509721) (lf 1859795)) (node (node (lf 972865490711117960) (lf 14362001475) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705583) (lf 140202699579551) (lf 794689)) (node (lf 123708011454617) (lf 57729259987013) (lf 57731273498665) (lf 3522875)) (node (lf 128654538801323) (lf 8855378520966094717072) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 12752044182) (lf 14967070931) (lf 8389615707)) (node (node (lf 121508719730837) (lf 14228774996) (lf 121508719730837) (lf 121508719730837)) (lf 1581121) (lf 1013431976714698912) (lf 3383707)) (node (lf 1384613) (lf 8560262138234951729288) (lf 132506789404901) (lf 3408201)) (node (lf 103915728511141) (lf 102762974726248130400632852) (lf 110621361578709332567638062) (lf 3449251))))) (node (node (node (node (node (lf 1220745) (lf 3219847) (lf 1220745) (lf 1220745)) (lf 8707709976289488437388) (lf 121510330785989) (lf 140203907735783)) (node (node (lf 3422740499) (lf 125355600674856) (lf 3422740499) (lf 3422740499)) (lf 1405158271937216536) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 8117414157133615890572) (lf 16107044943) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362575929) (lf 7181475939) (lf 3326217)) (node (lf 15369347237) (lf 876623) (lf 128108608430249) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 14362001415) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 122609976533143) (lf 132507191877809)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 121510733455517) (lf 139105000063196)) (node (node (lf 12819095703) (lf 131955757547606) (lf 12819095703) (lf 12819095703)) (lf 55530505183301) (lf 107598678076771388835266596) (lf 3473689)) (node (lf 26940786663433) (lf 14832738501) (lf 15906726059) (lf 3359063))) (node (node (node (lf 42334217805837) (lf 123155503644696) (lf 42334217805837) (lf 42334217805837)) (lf 106114751783081) (lf 5973385289) (lf 974931)) (node (node (lf 84628054252200188107210760) (lf 12885549120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16980123837) (lf 53332690001951) (lf 8523849825)) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (lf 1026937276964864197) (lf 131407277777063) (lf 3506473)) (node (lf 792726454291169416) (lf 101553901350691461298487312) (lf 59930162339885) (lf 3457381))) (node (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 12684927125) (lf 1008925627905638552) (lf 8389566565)) (node (node (lf 102265185861787) (lf 17046683715) (lf 102265185861787) (lf 102265185861787)) (lf 140200686117051) (lf 123710025212121) (lf 3252619)) (node (lf 8265006124671490523280) (lf 99135754527523827993837576) (lf 57731273269289) (lf 3440961)) (node (lf 59926403964965) (lf 6107619411) (lf 139104127590573) (lf 3309935)))) (node (node (node (node (lf 1351821) (lf 3441021) (lf 1351821) (lf 1351821)) (lf 7449485359) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 46730922074131) (lf 139649252048936) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665770) (lf 51133398294557) (lf 17114816747)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 106115691421857) (lf 7181459491) (lf 3211535)) (node (lf 56628003282983) (lf 1925339) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 9740205152083120300038) (lf 16912449543) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 26941189365801) (lf 999917328870719638) (lf 1085498367919587536)) (node (node (lf 10671562903) (lf 12482895930) (lf 10671562903) (lf 10671562903)) (lf 35738221912093) (lf 123709890928797) (lf 2089087)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 11953940561512800755778) (lf 1062977070778040516) (lf 3391773)) (node (lf 31339370061833) (lf 15906480269) (lf 9224444023324234498218) (lf 3539287))) (node (node (node (lf 11611119757) (lf 138548666662936) (lf 11611119757) (lf 11611119757)) (lf 132503030833321) (lf 53332287234073) (lf 1007667)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 12684992669) (lf 123710025195735) (lf 1024113)) (node (lf 106113677893785) (lf 98531217785703672605851654) (lf 1071984270166999206) (lf 3359023)) (node (lf 1044931881915957384) (lf 123709085556881) (lf 139104396091627) (lf 3408231))) (node (node (node (lf 11879456909) (lf 138548935098396) (lf 11879456909) (lf 11879456909)) (lf 1343636) (lf 1794139) (lf 974951)) (node (node (lf 51129505521691) (lf 123158724870216) (lf 51129505521691) (lf 51129505521691)) (lf 140200686117039) (lf 123710025179297) (lf 3326211)) (node (lf 1351717) (lf 119310502125765) (lf 7047258185) (lf 3227973)) (node (lf 59927477723173) (lf 14698602707) (lf 8855504637150434525356) (lf 3482023)))) (node (node (node (node (lf 1613989) (lf 3408255) (lf 1613989) (lf 1613989)) (lf 91277957943850287122169894) (lf 1761367) (lf 1974385)) (node (node (lf 117108525703317) (lf 11543371820) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559979) (lf 51132995575837) (lf 2072701)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 869299194305052832) (lf 128658297356515) (lf 3326223)) (node (lf 11745435815) (lf 6241755205) (lf 1925227) (lf 3244369))) (node (node (node (lf 13490135177) (lf 94568200896536) (lf 13490135177) (lf 13490135177)) (lf 26941055115281) (lf 48934106603545) (lf 1085497268139327664)) (node (node (lf 117658348617879) (lf 123157785346106) (lf 117658348617879) (lf 117658348617879)) (lf 12953559227) (lf 139103053717709) (lf 140204578824415)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 13758963909) (lf 1062977070777794724) (lf 3522851)) (node (lf 89464347826474012186542088) (lf 778319) (lf 68726792478821) (lf 3277149))) (node (node (node (lf 647215) (lf 102265050841116) (lf 647215) (lf 647215)) (lf 106114751733905) (lf 119311441764553) (lf 111830139851395718072385586)) (node (node (lf 972865490711134356) (lf 138551351017536) (lf 972865490711134356) (lf 972865490711134356)) (lf 1564735) (lf 123710025162911) (lf 8389533761)) (node (lf 123708011454621) (lf 126457663258823) (lf 1908841) (lf 3359035)) (node (lf 58827831877675) (lf 132505178546321) (lf 139104127639725) (lf 3539303))) (node (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 1556646) (lf 14832853203) (lf 13872483031964266987576)) (node (node (lf 85837127663781805736280076) (lf 138551887888456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 17114325167) (lf 123709890896033) (lf 3482023)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 7584161833) (lf 3227975)) (node (lf 90673421238059478307602444) (lf 46734814781461) (lf 1957999) (lf 3375481)))) (node (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 16040468655) (lf 103367511432038939215052822) (lf 132507192107217)) (node (node (lf 1286293) (lf 123156845821996) (lf 1286293) (lf 1286293)) (lf 1126004372998013082) (lf 123709890978005) (lf 139105067180253)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 581699) (lf 107598678076773038304280644) (lf 3277079)) (node (lf 126455515512999) (lf 14027432133) (lf 109412288176133265261609002) (lf 3424597))) (node (node (node (lf 110512261177481) (lf 10201194520) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 5973401625) (lf 958547)) (node (node (lf 31337759301641) (lf 138550948364346) (lf 31337759301641) (lf 31337759301641)) (lf 16980091067) (lf 8265136760400524181660) (lf 140204511707326)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3326247)) (node (lf 128104447402149) (lf 1827023) (lf 62129722662957) (lf 3514795))) (node (node (node (lf 1433759) (lf 10469629980) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 119311441666201) (lf 16779067602)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 11732696719620923834398) (lf 8265145767599913156766) (lf 3162371)) (node (lf 123708011454609) (lf 40136939708425) (lf 7584161895) (lf 3309887)) (node (lf 128655344124075) (lf 1728595) (lf 139104396091597) (lf 3162479))) (node (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737953443865) (lf 16846151899) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 14362001487) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592317) (lf 1013431976446263456) (lf 3178761)) (node (lf 15369314469) (lf 8560262142083443769480) (lf 128108608659657) (lf 3424585)) (node (lf 130304812884133) (lf 102762974708232082422267924) (lf 110621361574202983892762670) (lf 3473785))))) (node (node (node (node (node (lf 1351817) (lf 3375485) (lf 1351817) (lf 1351817)) (lf 1433647) (lf 121510330785941) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 126455112319016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638576115739) (lf 1810525) (lf 16980599019)) (node (node (lf 1302559) (lf 16107823216) (lf 1302559) (lf 1302559)) (lf 4362543153) (lf 6778806307) (lf 3178765)) (node (lf 1876133) (lf 12175328519692063703106) (lf 132506789388489) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 999917878962176198) (lf 132507057856721)) (node (node (lf 47830433718291) (lf 105565599039546) (lf 47830433718291) (lf 47830433718291)) (lf 33539064438813) (lf 139103053766813) (lf 139105000063164)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 55531042054213) (lf 107598678076773038304034852) (lf 3490073)) (node (lf 57727649128487) (lf 15906480325) (lf 16040943843) (lf 3408215))) (node (node (node (lf 1207006483456327693) (lf 125354526933016) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 132503030849705) (lf 48933972287513) (lf 974899)) (node (node (lf 84628054252200188107194376) (lf 13893107776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115557073053) (lf 69825364451415) (lf 1040497)) (node (node (lf 123705863954585) (lf 139654889193596) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 127008828350631) (lf 3522857)) (node (lf 1044931881915957412) (lf 123709085556937) (lf 68726792233005) (lf 3506533))) (node (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 12617810068) (lf 977398781112287384) (lf 8389566549)) (node (node (lf 119857371906203) (lf 13422420040) (lf 119857371906203) (lf 119857371906203)) (lf 12953575599) (lf 123710025212113) (lf 3260675)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 7584161893) (lf 3522881)) (node (lf 26941055082509) (lf 5839151123) (lf 130307497500845) (lf 3342703)))) (node (node (node (node (lf 1613965) (lf 3473789) (lf 1613965) (lf 1613965)) (lf 4228243495) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 102266124582956) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 17114816731)) (node (node (lf 6375596059) (lf 17047347326) (lf 6375596059) (lf 6375596059)) (lf 869299194305052832) (lf 15504023779) (lf 3244303)) (node (lf 56628003266595) (lf 128657491869900) (lf 1080992019110461608) (lf 3342667))) (node (node (node (lf 10268844169) (lf 17046683655) (lf 10268844169) (lf 10268844169)) (lf 35737416622125) (lf 1777753) (lf 1085498367919587504)) (node (node (lf 118208171548823) (lf 13893058618) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311917) (lf 139103322218701) (lf 8523735135)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 11953940565911115702338) (lf 1062977070778040484) (lf 3522845)) (node (lf 57727649128457) (lf 8707854109071898083468) (lf 1941613) (lf 3359067))) (node (node (node (lf 385041) (lf 139648178307096) (lf 385041) (lf 385041)) (lf 106114751766673) (lf 6510288921) (lf 811091)) (node (node (lf 119307817394327) (lf 125357211287616) (lf 119307817394327) (lf 119307817394327)) (lf 16980091053) (lf 140202833862875) (lf 1024097)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 1044962122311188646) (lf 3522863)) (node (lf 1044931881915941000) (lf 132505178579089) (lf 132507057873069) (lf 3424615))) (node (node (node (lf 14026940557) (lf 139648446742556) (lf 14026940557) (lf 14026940557)) (lf 12617810068) (lf 6376104027) (lf 974935)) (node (node (lf 51129237020685) (lf 125357748158536) (lf 51129237020685) (lf 51129237020685)) (lf 140200686117023) (lf 123710025113761) (lf 3350935)) (node (lf 24741763391523) (lf 110514274869385) (lf 7047258153) (lf 3293509)) (node (lf 59926403915789) (lf 119861130461395) (lf 9298240007368015970476) (lf 3359091)))) (node (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (lf 11879702699) (lf 103367511432038939215151174) (lf 62129856946257)) (node (node (lf 1253525) (lf 13892943916) (lf 1253525) (lf 1253525)) (lf 1126004373065261226) (lf 68725718556701) (lf 8389501021)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 106115624206496) (lf 1876069) (lf 3522835)) (node (lf 127005338443943) (lf 7315497029) (lf 7449976939) (lf 3342673))) (node (node (node (lf 13490266249) (lf 102264782405656) (lf 13490266249) (lf 13490266249)) (lf 62125695672361) (lf 6510288983) (lf 974965)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 106115557187757) (lf 121510330736797) (lf 140204578693311)) (node (node (lf 53328528777241) (lf 131956697071716) (lf 53328528777241) (lf 53328528777241)) (lf 125908377215173) (lf 1892455) (lf 3211559)) (node (lf 89464347826477860678582280) (lf 909391) (lf 59930565189677) (lf 3211615))) (node (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 119311441764505) (lf 2056419)) (node (node (lf 972861642219094152) (lf 139650862661696) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356244527) (lf 140202833862815) (lf 925793)) (node (lf 106113677861009) (lf 126458200178887) (lf 7047274597) (lf 3391803)) (node (lf 58827831894059) (lf 132506252353681) (lf 139104396091621) (lf 3359083))) (node (node (node (lf 11879587985) (lf 11274838056) (lf 11879587985) (lf 11879587985)) (lf 1556630) (lf 16846135515) (lf 2056315)) (node (node (lf 85837127663780156267462668) (lf 139651399532616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325151) (lf 1013431976714764496) (lf 3514795)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 62129453998121) (lf 3342663)) (node (lf 97318390292645) (lf 102762974726248130400632900) (lf 62129856929895) (lf 3408249)))) (node (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 122610110882003) (lf 132507192107185)) (node (node (lf 14295474325) (lf 125355869110316) (lf 14295474325) (lf 14295474325)) (lf 1548349) (lf 139103322218715) (lf 139105067180221)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 107598678076773038304280612) (lf 3375385)) (node (lf 1384489) (lf 14832771277) (lf 16040960235) (lf 3473749))) (node (node (node (lf 110512261243017) (lf 13892780056) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645491191824) (lf 53332287332425) (lf 958515)) (node (node (lf 84628054144109948558278664) (lf 139650460008506) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100906021021) (lf 9298154428528259072156) (lf 140204511576254)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 14295867589) (lf 108203214782563847118569510) (lf 3408169)) (node (lf 97318121824393) (lf 1958095) (lf 68727060930605) (lf 3375461))) (node (node (node (lf 113261375897744) (lf 13892812828) (lf 113261375897744) (lf 113261375897744)) (lf 8855234388183685070992) (lf 123709622493385) (lf 1024117)) (node (node (lf 32437539397651) (lf 15301640259) (lf 32437539397651) (lf 32437539397651)) (lf 12953575611) (lf 9371950412022486253726) (lf 3187075)) (node (lf 7084274890716363292816) (lf 57729259986953) (lf 62129454243913) (lf 3350935)) (node (lf 1417261) (lf 5839167571) (lf 139104396091565) (lf 3211631))) (node (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 4362543145) (lf 14967070875) (lf 8523833403)) (node (node (lf 8117288054694580748428) (lf 15033172047) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592313) (lf 1013430876934635680) (lf 3211529)) (node (lf 15369314469) (lf 8560262142083443753096) (lf 128108608659625) (lf 3457353)) (node (lf 6936768500368374268044) (lf 102762974726248130400518164) (lf 132507192090855) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b402f4a6f899e1aea536c1590c6a29ae123805e94d3172c288852c949f1b5c527886a94cf0d44532c1990a9d293e5278a638db6215a527ca4f14c31b3c4364a5f85d6152c52dc6570d79293e527868514b5293e0698a4f14b71b244374a4f949e1814434855710ce294e2eb8962949f1af42aa885f05da0bbc02f8a570c5e18cc2eb83d510ce15b442d40d381a619ac336886f10d2293c43286db0d9e1b5c42b886d10d60bac503c685140d293e069866f10c619b4434866b10de293c269886b0c0a1aec360868505d6294643689618da2215a069c85f0cea10bc4b0886f0d961b2436386c310ae2194435886d14a6297c42d80d31062112421e886110c612ac1f484cd081629441988a5a81a7297c42d83d114a610bc42f815b09fe12ac4b488610b9a10cc43184d514ae18c4301805f007601f4005800f01a610941bb4a5f94a610bc42f8445087211444308863106212ac1f484cd02b6102c52884ff073a296e343838e94a710bc5298861095613e427b815b07a220c4228885a94a710bc22484451062298442d49618cea10bc42f896110c610dc21e843908662194418885b10c2296c5298a5f095621b436686d110d6215c530c3d102b613f252fc4f909ee056c1e8885714bb1b644354a5b8cb2256425483310815294e33a896110c610dc432843310c210e442d843d106210bc529886b0db21b3442b886d0956296616286a894a7135c267885f07a2294443686d110ae056c27f898d0c02294a52bc25b0492017a529c85f14a6017c12482ed062d294e42f825b007618cc03e858106ae003c1bb4a5189561a942e68a4c92c310bc42f896110ca110436b86db0d9e112c430886b10ae21b442d83e90d0a294426d84d914a6173430089c10d7a0c2c176863114ab0f5402f4a5392de0e3c507840a94a31a141f4885f0d761afc30082e50b3225bc24286a5149b17741c74961885e217c269896110d61b64366885710da1a1435d86bf04520bbc02f815d09fa13e41e984ab14992586217885f12c2215c368886d0d0a1aec35f86090c0225a427c84f702360f5c02f4961885e217c52889590d761afc30482ef12c2017a528c42f079613f427b815b095220c42248860949f1b1c437866f10c6134c36c86cd10ae21b4519c2eb14652936430844510b51e1603b821d00bd1b7e36f8785070d0fce32a83f30a39292e33085030a3d289640286e08b33048407241658d561aa42e685dd1449058e0b1805902c9165e2cb85990a3929261ef8418948f0d940338362948b19fc1464a438c12091c319414d829a053c4664a41901a1e763fd879c947f0f742144a3d82aa0c5a51dc3370a5928e61a8842c8f0f1e1c1c34a3785a2254a51ac2a1117928ce34286be9463134c35f4a2f8cb210a2171c4b907d21032170c2e105c528b6365886e945714042914a29878e13fa513c687144b1a241c74a2387a2118c27f4a218db61b644974a1f85da0bbc02f4a1d849a05e40e74a1b8a1e14b2396c80b0e5928662eb852e942f16bc24386a4942b09342ef8634942713dc27f811d02bd284617b8276941f0e9c1d286a4941b0b3c1344a0b8c12017a504c6850d49281e30286bc940b1bd43fe480f8fda203a501c3370a61280628185570a4527fe17586bc85c70b8c02f49fd8f8a1fb43cf49f7832a27da4fdc21b13f3046c02f49f785ce09ca4fac245032a0732397c6f90e5d256e4ad87c093e7091402f49f190161f021ffc44113c60ffa4f7c2b3054e22f24f6c5df0d4d27ae1f5840c93d31a9c355868712dd279e21989e587be0ff21ffc49108820ffa3a4c80b0e91278e4ec867493c32784125824d11a5278644882571141277e3fb867493bb179435349db87fa27664b587f693af0f7c334865493ab196c20547c38ff61f0a4e9c2570c5d27462c5817d0395273e12b8632934f1a1426786a50ba2269a4e6c0b504ed272e1d2852c9393026c13549c780ae0e1c38688050f0d271613a8279024a02d2201c65b080614c24e1c4b90d51270634286a6937f028c13647cf8ff61f3a4dec09b13770b1413549b9830e09b24dbc18704d126d613489b3802209aa4d8c0a504ed26be3fd87f8935b25bc28883430a6526ae287857f0a9926a63e587f4934f178c1c749a587d619724d1c4b109420e3a4d0c43d11d5267e15788c2933b0fa4213499b90161c824ccc09704d9265e3f786548e2b08ac311861f036205b4297402d80ae00b438588030df91bbe02b86ef0e2926560a4899382ba017a4c8c32307f9263e2ed81830a5d1e8611586348def1bdc3d0498d893a12a41c74809901620224c5c17d12f926261eb84fa930f05ec0e2498587da260e07284849303145432e497f8f7e1f2e40987ca92fb162412c81cf00ea18d24bdc7f912f31fec3b249778006015c37088050e191c2607c80f30092037c384897580061b9437149738fda1f124b8c3ed08591d9e37c876692df128c25a838e92db0bdc02f496b90161e6a4b4c49f095e0e3a4b3c17f0a5d259600183870dc61fcc3c44963858a1a9a4b0c3d702ba13f2295c52b039d257e1eb82590c652576404895b90161fda4acc68d0d1e0e3a4abc1530286017a4aac583033207324a9c17b04d10fe61fc863d07fd254625384bb071d253e21b844f1085253648884371225252e19b840a926b252449a855d126d25262b385571279) (ReplayFast.packedGroup 6 0xff41fc81730c8a193c32983e107c62b241f949878d0a261c46b8acb858a254a4c3c6850502164e42781c382f626620dec3270cd20d643428555088a164c56582c5059e235c4528acd0de21cfc3fb86e515a22a2444681c3038206f44c34a8984fe08cc33a81b9036219bc0138189151224a2568c327088a0d642c9826c959b1a14168886f0aaa243c513839111ca20bc48686e30dcb05b413646e38f821e6c3348ac50a46023c32785050a0e000c1fb86e3091a1b943c4c789070d2b2e13585938b2605ec2c98acb0de21fdc13485550d0a0b1446b8acd0cda25042c18acf8db22512566c685058a235c33486750502025c4274acb811215543348685121e289c1c888e5105e243433b879b0f821fc456283fd07f21914327865307c20f8c1f98269059e22940b98ac98b6e25922c9c0890d0a155428b890f144e22342c985dd00222b1c3fb86f10f362b141fc8175090e229416786aa958f19a43428269058a2b1c46b87c504fe1bd433a879f0c8a0ff2563c2c5059e235c452827f02ea19d43218522958b19a43cd87c1156d2b0e3a187ed0e49266e4cd879a958327c439f4abf8a06147255ec2c51369275e28183df0ce60ff44eb879910261fba55dc3270ad2149a55cc49115652ade291864f07f92ace21f8ab2956b0c9c4f24ab3864e0fe24a8c95105961aaa558c0b104ed2abe09b8aa8955b0c8c1fc4aab888e2aa601380c6954f19b44a04a678cae19b45338940954b195c2c5852e954719b42228a9f8ac219d2536c90f12d20f1c54f878b11ae051c36c89450bba163453640cd819a0712550c58d0c692a7e4b4815b0f17118c5144335866a002c1d746e9870e1ba43c54a9d843e077254dc11f01d12a6606087ff0e4f1ef43934a958ade19d43fe86f50e861fe43798765026a0a7c54a830903620b5454bc18904e92a5611988a5059e1b444a34a938cae14444b486a495230cec298497984f209d405282d501820c244bc8722951f05ec0e581c7043601cc02f4a8d8d36192428f4a8b82fe072c00485309513213c543c0b104f12a1635586a70d0e25a20b2c1650d4e0e945134a77894629da3d2c8130f492a0e0ab8255062d2a0615a8268935b047403b805e86db0cf420540d381a61984433818701a61984433866310c20d0c069866310c21984433865f10da217c1b685330cb626b453dc0a308210db6069866310c21984433865f10da217c2eb85d10bc621ac1c7896f0d121b641b64a7787d61042527c2c513810db652c8856832f143c19b857d0a61034e42f80d30aaa293c432819710b615cc435856110d215b4433850f06da0f2c53b886f0af2214436588570d86095c43685d70c5e17fc4b4838f0d121a9253bc60512b2152c35d84d306a50db6069819710b61584434856d10ce143c2b9886b149e21942aa885f06da215c365886f0c0a18b42a585d906a62564509c4d30d750db6069819710b61584434856d10ce15cc435857910a2293c432855510be095c4d3863510de175c0e4c6c310d9065e527886501a6155442f819708b2072443686cd0d861b44435886f10ae0f441b689a710d20d5c2b1855710a2219c12b8a430c6a17641c789591426017c01e8a5186760de2509c4cf05de1afa4d3c6050c66264e52b82ef06e3135c360436d949e219406981c910da1b3443583d10da2215c361886f0aaa217c300868d0c66295c17786bc8393034c5278865032e11642aa885f039229ec1b8836d06ae144c53b8a7910d6159c43385d10a5907260698a4f10ca065c2aa885f12d2264c43786c70d9621ac42b81c910ce175c35286570d1214b4199838e83930f4442f89690aaa15bc2ab885110d2095c31986350c0e17741c781c9132a13ea0e4c85f09a213b402f803d00fa003c00683790a9207224c9c0d3149e21942aa885f0d0a264c43385670ade155c435885110d20f44521860512be1af435d812900bd264e34280d3149e219442f86a50d52269c2eb886b0aba1b6443488570d761afc30782ef061a017c1e984fa832f034c52788650aaa217c4c9886b0ace15d42ae886710a221a436c86cd0d8e215c436886f0d0a065c4b486a9134e13e418686be832f1a14287860b0ba2153435e85ad0a5e065c172817903b1264e50980d3149e21942aa885f07a2264c52888570da21b2c436886f14ca25a427b84ff09ae133c3c2838f0bba18b2532c60114f129462aa885f04ae295c42881490ac613f427f886909ae21bc361886d12d217342ff862c9327155442f86330c6a167c4c9886906ae155c43385d90bae0e3c43684cd0d861b4427e886f10ae282e0a4815d1415284e0698a4f10ca155442f8a7b14ca21a42ae85630aae21ac428886707a20dd41be8333007e00f41c78a511426095c31a85d710da1b0c4378609099e017c0a484fc9427217c42b8a130da225a44364a518c5a18cc2eb825714a129960698a4f10ca155453283d114ff0dd453ec00906f9264e42f86070c0a21bc36186cb10da215c4b484f709fe04744c94a6581a6155443585670aea219c428850f14c929ee0698a4f10ca155453e83d110d6159c2ae886710d2143c53d4a7d81a6155453e88690aba158c2ab886b10a2219c2e586350c5a095c3008a2d10ad29f606985550a2629ee53b854a94f317343164a778bfe182c43586c710dd29d62ff85130a9529ce19c837e94e3)) (q (ReplayFast.packedGroup 6 0x161c2964ad38a1e2a12568c50f0a22184a564c5ab03b52b1612c8abf807a073236ec8030dba000a557c64f082d1db63f9876c954b029420d47018fe61c0254ac2f10d7927664ec83f6950b18142a54a6d86c6105c3d2877894cf104420983e908d1290636789468f1f1e3c1c34a29857209ba513c19d04f52816256845f082527e613c8277044a27e24f4c6d111ad26ce0528272930f0b0c133497982da07124b7c3df08620c9c1fe89fd0a3925a6284850b12c9203e32583fa8f8b0c9c47b47c1831209e23c5c327157d1d0e333869b14820fea391c189036d1bc61a4853c8483093c120805e889b203c3e243ad858209a219fc44d155d0cf63fd872283770044208413b8d0a243c34380cb123a25bc51386590cae04ec19e893a82771a144878687019624744b78a270cb204ec19f840a82771a14065891d14ce24cc4878a27027625142ee8a850cc21d0c42782c511ae0a0416788a505a221bc1e5868712de1964217845f08a623dc4948353075a19bc33a87f70de21f040518411064606ec4468175152906ee13686610cae05b450089410b06153c0dd863482771a1453389330e86213c09d890f0d0e032c48e896f144e19644b489e9074e102c208842f08be022447b866112a62234141878b004e1ca640080c70df31be439449698d0a0b14547470d8e1a015a4a8c2d513610cd61e4833508210cf62f1833d13d2104413285328fdf140c29c46a182b61a823a1c685121e1a1c065891d12de289c32c809b081a104423083a7126627a416287ee8b27026c165c17b04d904ee342890f0d0e032c48e896f144e04ac165884f0d4224cc2c9886f02761a7e4de88d68b271a144878a2701962474343896f0596213c32c80950e850b2e34280cb123a0b2c46b813510de0b44050826a875b1a14065891d121e289c2b68969067a24ea165c6850d0e1a24345890f144e032c48e896f059624cc1d682c513d10eb6342890f144e032c48e868712de04ac2c984530d121a7c1d0831309f604a426f42cb8256243c09b813f10de235c4a882cb06260eb4080812101d125a6342890f144e195c2aa85730ada251449d85dd0a591e2e217845f08a623dc49485790cde19d23a1c2d108220e9c4f445938cb2164a350c65908c2164e27f839d0815048e09180e88197164c3428abd11ae032c47b890f144e1d0c34f86a10db624cc1e3833504d91d0e2c982688e83060445246f3940a1d0a2c9c59305a20274135459382da1a1455e88d710de26cc13287f90d421a1455e88d7019623dc4878a270f161a7c35082cf12d21a142c9888d157a235c06588f70de610bc22c84631252213c331827f0cde1b6454a89450b0e24ea379c685121e289c06588f7078e1a7c35082cf12d215542c9888d157a235c45282330d1622fc151868909ee28a408e866304fe137c36c89450b0e160449d89410cda1bcc427844915291bce13f89790e821bcc3b2830905aa2ac24bcc1b9003e02c406b49698d0a164c55e88d7019623dc4878a270d121b6c49983c7159e18b431a821d04ba016403b898909fe116426f46f58dea1d0a3fcc6db1265164e342890f144e032c47b896912761fe4224859292d3178c0be8aa48ff3261c3428abd11ae032c47b890f144e1a2c45f86870ff215542ab8567128225142ee83c9159222941508a67126625a4542863505a208ac437878b14da213c048819912f1299e3428abd0fdd1fe63428ac5128a254c3318685019623dc2c68a670cea1fe43798765157a235c34588bf15922294150890f144e0f242ee868705a21a84437862d0c6a087411586130db624cc3c5830905aa2b360cc827494cf19bc53389288f1704ac09a878b109d2b2634280cb11ee16344878a2707922852562c685157a2a3e36c88d68f371bc43cd87c107f6193c28f4a898cde0f7c33a89d907f528de3fd8740837b05f413440cb8d0a243c51381bd1276178c2228a37053e0b1416882cf11ae21bc4528ac5111a15e413f823315121bcc3b280cb109e024409a80270612031c16a872504ea1bd40c48743036d032e3428a37058a235c4878a27037a24ec2f184450d420b444378ac5111a09fc2bc80cb030e04ec49986630cae14cc1368323073a022454789290cde278c4f34a8984fe15e422286630cae1d043fc8aa315121b644a0816d158e2512065c685146e0b3c45282c511ae243c51381bd1276178c222829f0d422b14446823304fe15e433186570db21b6c4a289330796032c3b286f30e821fe45518a89128205b4563c57b0a5d032e342890f0d120c2416a8277016202b40c384df04da032c27b4ac58cae05f42978589159d2a3e095813509fe116c4274a378d0a06f44db893a8fdf1b6c46b43f381222aba0dec56d0d0a06f444683f304fe1b8e55e88d687e71a140de888d088a0c9c334890f144e0e44472882f121a0fcc0b686fb0fde0b1416882cf11ae21bc45286e30de21cfc3fb8a888fdf022413546fb8cd22b1437887f70cea190c322852313fa0ff21f9c685037a223422283270df609a4342890f144e0e44472882f121a19dc16882cf10de2b1c1f988a48df7022413641bd82f6261c22281bd064e19a4342890f144e0e44472882f121a19dc51b826d141a21bc04488a507e619d4551866f128224a40cc827904ea02cc54743f38cd21fd43fb86fb0de21fbc3cd87c10dc6) (ReplayFast.packedGroup 6 0x6e25d0cb670bba234a5cfc3cb09f52e760108133018d2e6e2ef85e9120d29362eb85e3120f241c1c74903926e240c52645e58bbe17925ccc27b031214ea5cbc66f14912e561e884fa972722842eb889e972321ac2eb886695132a244484b8f9362106211ec237047a22425c6c1710a3d2e2e010813d018d2e2601381b4970f0b1416888568f5f0b3c16888528bcb179449b46df8f1e1b7c376876b04c21ebc196439587f60e541fe4b8187c203842468b810e652e1618f831b07f92e0e11581b097030f8423783fa8e330f7c1f1871901552dfe13081710a0e0fd44cb4b7d8b62149c194878690fb21f41c74b7b8302099a5bcc2e914ad2dde04e886c96eb155431a45b18b62141428f448987c212241fd4ad586662b525b9c3330afa14b25b8c51f036214040c4854c96df0b443544b6d81be0a4a023c1f503e2011c0ea87078dbe1c1a5b5c31906260ba41204b69831226ca5b3c8c7071d005e00c801701852d963768796956702442488ab307e52d8e1b2852316c327c43bd4ab38e4225ac5594b5d8e8e1be45ae4b5f82ea147a5aec1b9036e05b40c4826d04f202245adc0a501852d662cf861096af04fc09a886496ab1e9438f44438886024424883fa96a708743084b51864e148a5a7c53703392d360c08a0c9697140c29e4b498bbe1aaa2bbc0270aee06e25a0c09d04dd142e0e9850b0e252c2e11a804303e92bce44b8a4d11412ba61f183fa95c706e43a387829513231c5444adf8b7a2aea568c57116812a2635486ab0d0e1a242f4838e820303a408049a186a2152c32d8426929f07444bb481380b2097a405c17503712016305854a900724ac2b788828ff7196420647f387ae13fa3f8c3d70c691fb630585130b591fae4a7891f087a21123f1c84f08a223da3eec7dd134220ea3eec43908a2210a3ecc7d7108a114447647d7889e112c41d47d18a2219723dec03b07aa01f23dcc3a9074e10423d9c691052d00c6018807c8f6314144cb47af8a0e265a3d5c659081d1d7e4578ae28777198c544435787760d5a1a9c3bb06a50d561dd8354869f0ecc1a7434d87660d321a5c3b306950d3e18e834e869b0c741a6434b863a0d2a376c75f0dd91cf63af873c8e0b1d7c38243878f720e1a02bc7b900ad000e3dc80028edf1ee43b747038f721c0a373c7e30dcd1ce63f987388e371fcc38d47758fe61dd23c3c8050f0d1b8640286e08e17200c385476990061f7210ac769042905ae3b4816a810f1da404347478ed21d1a3a5c7690e951df63fd877c8cab202c32a475790161d5a398c7bd0e611e363de87aa8f031ef43c0470f8fda1c3a3bfc7ed0fd51d3e3f687d08e9b1fb43bf473590261cd2399c8130e651c5e40987168e27204c38946558fe219522cec7d90b391cd63eb859c88e31ec423847338f5e11c2398c7b308e10e1e3c68386842b1d3c10a47178e9a08520b5c73502d51c4e398816a8e1f1ccc0b540878e2e021a02bc71300ad1c2e38580568dd71c3c02b40038dd6000a373c6e700051bb6376800295930f445744ab795be2bca4ebc66913ad25a63348ab687ff198c1ff443f864225a21f9c43f07e525be334896e951310cc544402d802e00b21fac63d07e92aee3348aba8d4312a43504ac58b1a2b12511c15b1445268e45789a29497155c5254aa38cc62a8a4f3c66313cd28762c48a1c93a300fc4e84a018cc228020c9c01b0325064600d81908bf70edc2fd432d86360cb22fec3b70bf9132e1da84ca865f0c6c197432b86360caa015c017005500a600b8028869f00741a7434d803a0d321a5c01d06950f0e1d883c2878b0ec41e240ab803202aa4d6c3bf15a11e161df878487b70ef44d643b987720f6a1ecc3b907b118461df8610929b2c2c4a644df877a137a26ec3bd09b9184e1df86128447088c5644b478a0614ea5a2c8b90ac222aa5a1c2eb062d28961a8854a8e231c4402b47198006289438c46e18dc2000a5a0c32706c92cfe2b78575126d2cf62fa853a96771ff44b985268eb71da43ad475590261d524fdc07713f52ce6406869a966f15e433a4b3589a62cce1e8845909ed265e40989968487094c121805e96630c8c1fb4b2f886611244214b2d816609da595c275032a2652594c47708e61afa593c6cd164b1b0c4a24b238c1218c2590c0b108552c7e1cf83a90c612c762ed853496371a4c2d28296963315b433a429981ce0a624aec95d0d352c5e302862e82f3176c0bc8534962b182c35e4ae395c622ca589c35108552c4605280d48e231f8c3884b0f8c0a296c5424b0d888211244224b0b888210cc48f4b0988ee11e414c4b078bc218c24d1c9a310a92c162c08b038c0a18ca25fc0eb097d2c0630085cf0c612b8e22c8ae295ff13a40ae8995143e18243604a2f89a6116451786be87eb193c1fa852295fb02c42144afb87be0fea57cc08901a92bde0528a4895eb065413a4af38c6618d41d4859f071d2bc605280d095df11d42398426954f19ac5534aed874a0e7c1ba4aeb85d20b9c02f4ae389a613f41cf83d312b22b8a478c8f10af2158444348f190f2158c4784371943e0dc2574c15b08c613f426b8a5693e709544f94ae78d821afc1df85a904ea0664308496d85ea25b2572c0b101b12b8e50f86be95c31e943fa4adf877e0ee43194add8c8a0fea56dc3df08352b662e185bf126d2b5e00380d095ab))) (q (q (ReplayFast.packedGroup 6 0x317645786cf116a1b3445d86d1114e1b0c45f853715fe22cc45583490872318445b8be107ae0f2c50f89590d792f864578c5d17c218b41b8863097c322bc5f04c5d899e12743608c5d09f531860cf87ff0f021fdc4f887f50f9614dc5a288ab0cda1b4445386cd1176301428b8503149616445f7853d0346223c1b38251078218ca511c8af0d9e22d436688bb0da2229c36188bf132622c429b8aff116619b4602845f07a2318451184f709fe20dc26b84cf132a10f452b86090c6618c42aa858d0b0e2c0443988b7111e05d41418c659496318e4ad867498c31b3445d86cf116a264c45888af0da2229c36188bf095212744ac838f18af18044ff4aff89a6114c4ce835507a213f457f84f693271b0c45f86d1114e1b3445d86cf116a3014457899304b6095c52b8a1f10e6052426b86c10c02181431288b909f613f42b18487134610bc3af88ab06aa315c4598a3108b6196433b8837085a1a6c14180270122029440886f90185315e36788b50d9a22ec36888a70d8622fc4c988af14ae052426b825b143e1b0431284fb04ae21cc30288b90ac618044d1875f09fa0fc420a8467165702b45084ac98fea1fdc3e588090a72192434d475f890e22bc52b814904ae21cc564875f106e0a0c51ec0910775264e4c986c3117e1b4445386cd11761b3c45a8a3d09ae22bc62b86330c121ae45954c57915e0f5c1e58a1f00be2564624c6090d7931164ac86be947b1b0c45f86d1114e1b3445d86cf116a0bac51e49938d8622fc36888a705d61b3445d88af0d9e22d436888a70d8622fc1b889931156161c45b83d1160a22e4281866d0b1a21cc2aa8c05147a133c26988b3086631143188b01111e2fbc4f887f70cea0a0c18b815b106d2c064578b0118ad311645783710c122cae4ca8316947b22bc505437184b6295c311837093271b3c45a86d1114e264c41b815b0d862d0c45f49938d9e22d436688bb0da2229c36188bf165621cc2aa88af188a18144c982830d8622fc36888a70d9e22d41758a3d0d822154269849701220eec4594c458d9e22d436688bb0da2229c36188bf165621cc1418027088a22e455188010df23112505c31714161b02622c8af05d6311462483170256031a595c8af04ae0bac5954c5f800a09b23dbc9730e49132e3db84ca98bb0bb44ca4c5b8b6a05c44b24c5986462fe262bc5e1071d2d8628e8b6106c531563e68c5392d60fda536c32714d9131626284c3138d31463a7879e989f02243724c4d814609aa625c2eb114d31261758a570c461b040938a10988f046413b424182a205045758240988b02240488bed10a9310e19c841297cb2f941b44c418646147252dc60514b6154a120c241062130fe0bd81c6987b066413c4c3b87d22f5a61cc3230a5930de1ef8416986b0d8c29c87cb0ef130ce1f4840a97ff148c00f8bfe9863144c32e4c2f89461032292c64f0a4930b63e58538985718d4316821d0c25308e2ac8503184530a62cf8c1a984f0d2429c4c258d12128c3544c238f4e1ea44f8874d0e9e148c1b281a30a7930861ef83fb183a105a60fc3fb183b25ac3d34c1b8452184260cc51d182f27f41fb45778f921d1c2bb4c1593360302608c0150a5930166088c04867f200437c833e96ab10645aa80c09823198c6084c1387d21972608c0a3116105962eb86a702ca195c2964c0f874a14d2606c78d0fa5301660288b10cd226e445b4c0b8eca0c22561cac30189302600a826c980b198445b865f117a30144538bc90686061c53b8c09115e1a8c25a85330a220e3a604c6d90d9622ec603c13b1749301632f89bb117928662c48a189807089411386bc843f19141ef83e30a7a1b843b9834a83b7087c0ed4a6b84b229aa595cb2b062d300619386690a06111c339834912de27943cc879f0f961d3429c861706c52ffe191837697fb049c05a4bfb87a20dfa5ebc40b00261032538caeb04ea09dc0cd8a70960f16dc5eb44c98f12132437549778152029c4bb425384a60f3c5834bf98cb6103a5fbc659084d2fd630686bc97e715941a4867306ca0d9c19183c10a5a18b428085f50a712fc612882c106312fbe2e18b5e97db0b0c1354b1d83062c725f5c51d0c9e0fda5f4c27d012204d4555424f8582093a5f3c89d058e21924f2c43513c92f963a6879e95f710d457d4be381ba04b40794be18bb2172c1c74bdf87a211641a88a7e97bb0dac3164bdb8306176c58e800f04092efe47f8bbe97b324cc47b892907a2116427f498f8a1e263a5ebc50516bd2f563018630849f0c4c18c824f143d195613085070ca92f4e13183e30ca92f46108820d0361042608480c2979f141428e4bcd8c9e14f25e5c6010d1a1aea5e4c18704dd2f1e3c4850712e91d4640c8859138d08fe3a8823e978b0f841fb4bc3905e23944e34bc1905623844e34bbf904e23744e34bbd858226da5ddc45111d12ee616182c110a52e3604e8864970b0c7c18d83f69323141c5c64017802e2e144e348df81122642414c90111be20a44e34bb787da19725dac2c514b21aac2ee85cd0d1221f2011c023018d2ece17586c096f30c645bc831297630bac1894b7d827a1baa2ddc1b902ce06da2d8c5b116fa16ec3c34baf83122eb6175827497570bac13b4ba992160e3a5d3c181168123ee47d838e907f1a24343883f071d2e962eb86a4920729344814ba3846a) (ReplayFast.packedGroup 6 0x2cee2228327167619d2660c3bd121532f64f8878a921f0ce41ba43bf800a07121dec3bd077e1b4436188c71766243a5e3cbc7197932fe2c4817d116d2f1e3428bc6997b1b2c4874cbb967e22223a2c6f70e891e4e43f856f12290f0e3c983c29973256c50049c38d16270a65bc6a707521aa2574c08d15d11ece17287b2996b12cc06586a899670f741fd4cb18c660e843174caf86aa10b2656c9af0ce932ae2e586010c612c0e2bd8b02858f0c9c22282c69953015c3f24ca786320c4c12d8a1e994b195c35f4ca38b860c9c636471d8b9614ba28dc5cd0d4d14661ef8afb14920fdc05c851b0a3206e2388c7110e3a02aa650c5d90b962ea264fc6610a06318c5af4c0b946e302a405c571101532762f085cf1751324e32d852c8e3304ec25186a4843f0c7c10f45f3863e1c622f5c5eb071617ca36fc31b0dbd087e327821e96ff19a45bf4bb7978e2eda636c66718d916c633485b098ff19cc64949a7863631fa163c669134d09061638240898b0ed42624977803225da264c3b509912e063418b80931f18fc4c74c9b8cb62f5a36ec31b0db930062af8c008e33006438c4bc3921a2f0a5e0c90517811d4642e875097df0bdc6234b9b8cca2fba5c5c27d1715142e130850a8f1715643c54a518b1629420bfc58b02fd2b1e2878ac696e7143c5b94ad58bb22b525cbc433172d2bce5c98af29173160445c41ff8bae07fa5c9c5d5173529362e88a4c8bcb17945c947ed8d1a1fb2402c5131009225e44b838e9933243c1c74c97890e2ab42964c4b8586312a0b2c2c502c9325623984de98a3140c33483df069210c4193853d18a20ff2649c43106920f7c33485030ab20c9c29187bf0f8e1e943c086f708360d941fe80a5003e022406b4c9198a61dea647c5b70bf5323611789c699171754353444d889a1a6a644c5030ab2147a12ac2551601321e19383fc988316bc6204373885a0dcc2144c858ba21a9a63dc9f5032a091463d4c8395d62cb402f4be597ca0fda55cc09115712d2e2ac8b4a8e6b075439a4c8190121a6a378c5590a061bc263fc32512c9072e62f81ca98fb09e4092827498f7001c0e34a958d222a522fbc5f70b3b07542ce4c7986320c44176814098ef0f7c24b80910e8531d605e841c98e70fbc32e4c718f1a1f1a637c12704e531b634d880d0f3a1f0c5f54c298d7e30a435d478b8cd21e2a635c6bd0d7604a426e4c69832a0bd413a4c678ce61924325853d181a106a630c5a70cb92f365e6841a94a300dc528417f806e05fc0e74c5d874e18d2625c09d187131161ab8378987305ec1334c0587aa18d25f9c2df06212f861768c48978f0efc1de86ba976f017c50f8317023a1afa5a2c59f0c252c8e01f81ce960300f40e74aff823e02d20ebc78903ae1baa578c4cf0d1e1afa569c5130bfe154a564c0d5000a036252dc49715f5217e42f838e94ab22fc155886e94471a3c5db4a0b854e0a3a4e5c2eb0621269e1fe864f0a39263e3238651131e19d24d1c505178d264e0d886f30ce91dae34286a1140e295c17688aa8dbb1b743b5832a931f256c28f498d8c1e256617686bc841b0834105853a83ff15ec50d41dd8af6263a0a8c20503fe173c0ee414182a2050245cc5ff0a26289245bc257038d22be2ff85130a9905060a0805e91572c143508a5491530bac1898311188e1e1240ec57b15a51a8630286bb02521af21b8c8af0d9e1b3436886c3116a22ec45388bf0d4216bc62583711152095c52b8873050620dc3afc0ad04ed0dc636886cf116a1b3445d86c3117e1a8462586970b5e229c60288af131a21cc4d3825114ae0dc4447814909ae170c3608993116e180430284fb09fa22e44d1881d085e19b42b188b10cea1d7c3fa87ff11561e943e58781141622cc518865713962562505c5630cda10bc20a83df07760d245f984670836022400f8af0934f312c2d788a7115e22a24c9c8af079631124c6c6d10d9e22d436688bb0d8622fc3508c4b0b5e229c457825711530c5c505899509de2c8a40ec8af13191a8636188bf0da2229c36688bb0d9e22d44c988b1103a22e41758605180a22bc36086bd09ae133c26989590d42295c45983cb106e19bc4d38be10c622c1421e85550b0622dc58088ab06a621cc4478a5b0506009c0ba81890cea1bcc0da481d932622c436188bf0da2229c36688bb0d9e22d445785371446207417588a90c12265418b825714ae189443984d709fa0a0c230883691530bac36082eb115e135c52b8317132a13bc5f0863315ea164240ec8af0d9e22d436688bb0da2229c36188bf132622c429b8aff1166288c455834908722d143368c050cea1fd43fb87ff0f4a20243c08c5d159230e4260841707ba192c34d8487103a0f0427583630646102a40ec8af0a6e2bfc4598439180a19b433a87f50f960d243d284170c9e14e429e821107ce1fdc4f8881d11522f8445b8a4b02ce1cde3708737032130e636188bf0da22ecc4534ac9932622c45118c5d10e61ffc3c087f50f961e9445786cf116a1b3445d86d1114e1b0c45f853715fe22cc455834908722d143368c050bea182429c8ac9132a14043278503090e105c45b84c10b1213ec1e0861d18720d8a62ec7f50f961e9445786cf116a1b3445d86d1114e1b0c45f853715fe22cc455834908722d143368c5d0bea14e429f864f0312106c05282eb04f5)) (q (ReplayFast.packedGroup 6 0x352e1cf83a10d5514663348518993f04946a545698cd215a260bc669182d2cee3308b3a8ab7156c64f45258cd214924d1c6731ad90c8619089a295af049456b45f78d0217da4e1c6611b090afe4e182be8d2719cc3494d9d8cc63672628c67318a135a601e8d688de319cc3784dcd8d0a1aa2081c2cd02052c362708b0c896f145c25b4c9d8bbe3272650c5d71941372e059805e9b9304d404880c09b8f05dc1334dc5814a2b6a6e1c16d04cd3056219892496d32da40624ab5888e04d40488c15156937062d085149b7f0f7c55a87c10f312a962d7862c8f830d243d28aa50f811ce62188ab48b4b1ce40c840e78bda16940734dbd8d0e1a241c74dbb8bba0e3a692cd25112536e6343868910bd2d962838b649b6f1a2c15e86a70d5232dc6dac5cd093e0e3a6d9c49f10bd2df60988b7c9b630c6c190851c9b5f025c06d4dad804e06da6d5c263132d36a631986350b9a184a6d3c58d14d62c040ca81c6960316345358b0100bd28660be8a18969712bc35247c18f961f045a54da5800e036a6d1c49506520fda628c3df0862333250cc5d715262862349c55918a10a660ed838d0d260a626d0c17b10a1367e281855b16bd36761ef843307f5366e0bd818110e136662e7838e9b2f0a04426471180321c426cac0270af206e26c9cc7d14d60712407c639101d3646119880a9b1f1774355420f841e14ea3cbc5e916cd1c1638287969aff12ec2538b66857f1a2c15f8d7e996719742438cb2961b113c5868840832f061c0cb4d8d8b9a32626c5c78106cd36262ee8d829a0f14446834d878a2217444b34c2f87d630ba6c2c56d0b2d14963e1879d0a4a0fda3f7c5570fdd360e2e6838e8a4f35dc13645218a4218ec293429b94022342073c29701ce0a6a6bdc5dd1af50a9645182a5111d15a62b48327192332441b140e78242039a6c0c09716f535fe3548cb70d4e129c6bec5cd11f528a60c08a289a0b00541bd4777894634121a6c777069935ee2e6887c99732a8c1938cb89af30c9c5004d77802a103a6bac0a5159135ce1b28d718e9a1ff26b7c6630cc2245255ac669156935b6524841d069223a26b4c58d1ad135ae28885ac9ad30f541be4cd78946335a6b3c0971abd359600a84129ac7140c2ad8b9a9ac30cdc2c383749abf02c406bc0d701aa01c44fc4d5d87ce01fc20d4d5b8cbe198449c4cfb99f609ca6acc93b1aaf025c4dc4d55830e24aa60bc503064e305c2914d53848608126a8c4bb1931353600c801d0839351e6a68d469a9f1b2c4994d4d8d961fe26a5cad704d9352615e8bc69a8f235c36488cc9a8b02945cb414b8cbe19841368187127104e6067814a825f04bc09c86ea9a87128c25a840118620e3a6a0c189132507fe0ff85d7002a2b1a69fc00704d92b5e08d8ad69a7b018402f414b829627e23a0c16d037208cc3a04c318d0e30c269dc007002a0de2171c0a105c500a61b28a47005134be69786be9a731b4436d89309a6f1b4436c89429663121c5984d358ba614ca699c3d5160934c65958a569673125c59c4b158d1a2c52697c4db00bd34b612d8634830b0d0c0c285329a57055c0a2805e9a530f041b44d278d1e136435d40af81aa036c057803900bd34962ea838e8c6f2b0431b4d238cb209dc35b842892ab29ac4aa4d218672103a68fc62d1a3b01ec3174d1b903a175c0ff835306d633aa68cc05f12da2cb268bc8430ce6212268ac02f01b5344e4b6827504ee066c056805e96a300ec02f46378c8618dc2b88b509a23133464c4d0f83322eb2686c6850d752eee2248bba9a17160c30285509a131a144544d078ba214ca491c66d0cde248a682c4b5071d334e66989370ada23ca669c5730ace23ba252c3f119a61292681c5af0a3933ee0ca805e99f31a3467c4b5b804e2d6a4cdc22b0e45110e2578cfa87e7110c4cd83f29a03066c4d94cff8af215bc4774cfd8c0a27fa67dc5e3141133e630589fe99ef0d44302858114bd33d63028a1299e70f446754cf1972a33be4fd86c099db18142bd881d0c5a0d1c1e0836699d718142c0862c970706245c14ce98b022a125d0c8d30b9a2e82673c5790aea23ca672c5dd079218b2671c96d0d7e1af426d8ce18c12017a454c8a913fd337e495878b1259337648984b310c1011e236804699b718142a64cd98d1a2ea266bc4b516cd3356339892693e7196c20285328bcb0fa42f243bd877a27ca0b2c3bd02c931e61de8c78994f0ef46534c83877a320a120c3bd048122ae1de88aa82830ef40a0476b877a1daa5b5c3bd16d5093e1de824e94e30ef45384a6b877a29aa5bcc3bd16f10e3e1de838e95d70ef457549fb877a27ea4b6c3bd12d9287e1de8a1e84870ef412149f9877a27e252bc3bd14ad2a4e1de8a92932b0ef44ca42e1877a0b8202fc3bd00bd255e1de895681fb03f4082847901d12a2e1de8b09071d1c6e2bf871a93870afc4e1471b8a1e2a2a2f2c455129512de2f288a30bb6250a055c71b0155129648d886d096e12945d44cd38972128c25a885e92170b444854cd186460de23bbc6ed0eed333e0be89be999b0d2420b4103813a01340814ccb81d6039a380c7010055332604d89b897db02745f64cc783020eb2611c3491846105a662c17d14312f1e04b826a9217024c13548c7831a06da1dec8c7077a2f1c4854cc3858630e2660c0a117d9231e4638abd1981) (ReplayFast.packedGroup 6 0xbd44b68957195e2624250895f17512a2e4a9888a82030e24080495f8d1a0bf23fcc3d70982133c35c84190f4a1fd433a855512be2a2c3164361972a119c27c435f94622bc47008cd885ff0ea427d42fd8d7618041c7828989622e7a031c2fd00c50a1e16886a680c70d8417f86cb0cde198c14084350da2251c06582d50ff204d40488cb5057a0b3c45f88a50db225140318487092224cc60386a5127616bc180810b111a15bc0ba8675132620040c486f904f602946e4410b8cde198c21a8415159a25041ab85570a0619d44b788010fee23dc37c896b07a2163406389e5003e3342031c2d705020d841ef84350cde024408581350cc61b2c17f88e5121a20bc57d87990f461be43978dc9018e2b7407c828901c20a1c031804506be265a65ac6cb0da20bfc4a380cb0d4e1aa465b86db0db224cc4a28b33893e36323fcc2ff0d9621bc36586d105fe251c1688cb50ff12b7609a809101e50d8636582ff06c21fe23e2c0910df2381c063436185020bfc36586d1128e236c437809105aa032c494844906c22b7435182cf114a37ec6888aa7159a223436c89450bae173449d8c990ade05d426686fb16661f12688c4490d961b4417f89471bf61b644a285cd1a2216bc33185d712762ccc47b856d13c63826331856d0cea256c1634dfb8bba2b3a56ec6a9196e127c64c86d90b9a25121b0c66308920bfc36586d1128e236c437809105aa032c6fd88bf054604d416c82d7121a1a9c35282cf090e12bc24f88a51932165470480c71c0e0d843d18adc9c131c7c390872d12d603e45c0804500862f0a1b0c6630892024417f86cb1252243400f8e070f4620041fc867506460d8436c855511ee251422c8bfa9c0f024409a86f90e5e372407980f900c6020a6fdc2bd0d5232dc353849f163632625fec4af0bd2282254cc5dd10bd0d6e54c867485ff0bfc1ad45ab812212441dd435b85fa16ac5fe835a9bc711ec32e4ce9996e1a9c2cf838e93bb0b3c4ee4bfd8d96032c20a82d5016e2ff24a8c65d08f60fba46dc2d119690d6e2d586d90da2250c3378663086a236c32b868f0d1a2ea46f1886d012225446e4871f0e421c9c3d2896b0ffe2b6c4f28675068e0d6c47a8ad5127233a42ab893e9bc7236c368843505aa34e46c1c68d0d1e2ea44a1866f0cc60f2c6fd84c10d6a135c13b80a514921e943fa86750aaa32c43168a6b15173284445856f1271236e368866f086a0f7c16a88db10da289e09a80910d7e26c626089b116a9236e368843505aa02dc69c804b928619bc331841507e2316c02d805902a60f5c35f86bd15e213043008605175224fc258804b0fe6119c46d888b0ac619d43fa87a5172e029451345ab88920b5436580b71516032c2d58bfd84ee2ff435f45ab951616ac36c8d829b6b0f841fd4d8385aa1b2c0658a311b0604fc5ab82d11b69360e16a82d70d96198c0658a311b06288436d86bf0d7a281c671860111fe220c6da84d9125a01841c782d10cda158c2ee88650cea28240488801090e1be43978de31b91381644485550ac632ec673893d0a22182c5124db5946236d44974d838d96032c5188277159a0294059817b04da022406087270ffe288436d8da7125a2a8c476456b8ad605d40d84c1d82de062c2854a8b8da2249c54586d90da2198c347868d1752195c16a89431a72134c70086c110da1814517893f014a19b46e487270ffe2a8c33a88f50aae2b5449c4b0990da12c44984a8b8db61b4449382d5146224c22d5c6d905aa1b4460e85411612250c45d82bd052e1af465b86a90b562a2a584c6d105aa2c246c186db1169360e368854105aa3812584c541124e22cc15e8dcd196e1a9c5848d829c0b1b6c49882bd1b6b1afc35e8cb709b218041c74c1d8a8228c4493892511660af465b86a71b6a37322a0c6850d2222f20d2c1a50a7504561da8ce082170454085450d8e723074628435f938e14344bb41118a8214ec1af834a8217042c0888b54904b23f44124e03848618c2700c4d31bf70f2c2588dfa9bff1a34347838e9bfb017405a4dfb8d8213ec3048956995f255c2588988945f134c32c8a2f195d33861d98c3711f9316e35f86bd09ae338246dca6b18b50406258804b0201209646d8825138d37e634886bd04460a5a0edc5ab03b51cc633d848b0e6137de437886510d621a467a88629beb0c8429141e984c2074c522402d80ca07a40164d538bae1a9a62dc03d00f92f165e283210a46316c28e4a35809a06046a942a5854a0abe1578a349be700cc0e74df18bae1a2c15e86a69bdf1a2424f8ba49bdb17642e5838e9bbf0ccc6ef4deb893e2ada5e2c48b178937666ec86aa9bd32d344504de78b1a18ca0f4c78b03d235e2616cc2d0fe937960518d209bc7020c0794a29814628a211cc2391111302e01382a11815378605480c496930b3c5a44c0b8466302c4054ddf8bb214d26eec5c70b721e3a3c8c15313f11c2e38587910789376e2ec852c8e3b028c16547018a221c7204cc099188504be380812e9a2b026468a4dd98bba20fa6ebc17b1b4d37562b0855711dd374e0e18850803b007400d853c8e7b1cf43f34dd18b8214726e7c92701622132041c10d01061c42589c459162536161fc839901f135b65a883768e630f843984c179b36283228cc4350a312cee2ac8c168bef15b459d455b8cda156a2d9c5b30bed)))) (q (q (q (ReplayFast.packedGroup 6 0x26c4360410192da1b0426084d716aa340402f40658da2249c1e588e3121220b404883f1016e019449c8ad511ea119c55185610fea0eec24387a5020213da032c66f07be198c2248091026a018c28185570cea1fd440087f70f961d9c37c865517a60c246e480c70dc2019410680a90e1902ae368868f0d1a2ea4224813500c6134c055860505fe1b04445896d04a6228c11983090eca0cf46e48be9014a2c4c47a40ab8da21a3c3468ba90a82198c224893f0cda069405585af19420ea449c8b350aae23d433a895b0f1502ae368893f082a238c484882d0156121c50b41a589a625b451786c10c12372a088c0470da2250c3318449012204d40318111124e19bc105805907ae1c240d28d33160623d449c856d13c61ce20d2c063008e04d422486630da2250c08889270cde082c02c870907ae024449f8357072206942958d9d07761e8c2aa85630ac21cbc319888b11ea03e435c803d1ad201041b084f300f914ae04884490da2249c1eb8063026a198c33780590e12069439683df090e123424a83610d721fc431983090aaa32b43b2436187ae249c337866308920fc405b86bb06c213dc30d807108ce0de419189e712d61fdc33a85630aae222c29589388fe3018433788e3121220b426787f9175232740548595191a228a396c5af0bb20e9c2f089391146140c2ab855b12de222c47a858d05f906961eb86d1124e19bc484882d0cc61124048813500c60fc405b87f10c6215542fa86b90cea0eec3fa8801090e123424a87cb0ece1be427b83091b92031c23380a70b1a10fc0d2888a8e1308ac535830911161d9456e8cac8723011c36889430222249c33783df0892289a105c96d18b5044602386d111c6242441686630892024409a80eb00c610542698a31142633d46718bcb05ee0bc42fa893f117a04445d4897b090e02ac30d820b10021fdc3b3896b061208261fd8653101e0822105c93f04161c5c5114209826a018c104420b8cda198c33a8aa30ac623d44458459007a2fea055c66d0892024409a8063072202ac324820b101d0e4633686630892024409a80630ca2194c1fd820b8f321e8c3e587670f8a0c24106822b0aaa1fc2055c449012204d403180ab14ba0c243b1872d12d63612088c6d1127e19b43318449012204442d783a90bb22cd449c88f50a06155c193851d13fa3822088c3910da224fc3368061082a238c484882d0892024409a8063142e121c38480ab0c921a04341880f0f121e643d187750f961d9c37c87c50612031c10581108e131b444718909105a198c2248091026a018c38440ab80c2198c2248091026a018c52e80ab061129763318449026a018c11587f10aaa19d4104c7f50412200250bc3d7127e134c331844901222cd44c488f506aa01ac55183af10021fdc19186f912d637241fe80a507ba10b24c1c49f12f508263aa87c504120a324bdc3ed09a6260a384c65304c20fec3d187670e5e1f14184822f0e110dce216837306a902ae3b087630eca1d54396833d051a2f8c6e4896b07f62ba41f080ab03ad255e1178308920702a401648698b9a1fb242ec6010b9a299431885550456216633a897b061121562ee8b4a85ff0f2c302858319621b0431689fb05fd1c5e2948dc0808f0a04023404b83a21c5a023c04700961b6c432404b808e012c16886cb01962dbc3538cb7094e0e3c2e68a208fe70e3c2e6892e8a33293448185cd126d011e365804b11b62974365804b11b6034c3fb89f112d620043a3874b0df21fd43d284490196011c044885510b60f445ca88630cde0b2c42887f310ce216430085cd179618c43538cf30d4a130411587af10d2121c28c855a90b32ddc3548a090f5e05d442c47f387a21fcc2c38a6490b316bc2ee8a4b10be21a426786051a19215636588db01a61ffc3c087f713e225ac40087470fea1e943318449019621541ef866f10b221442bc802710ba0c9c1fb84870d5236443d7485d8c2a2e444338ced0fe621a40808bca90b3034c3fb896b0cc62864136886702da0c9c2fb8a1707ed215630a84e10196218c6fb84d317961fcc433878b0b5e2ddc35240478c2a27c44b5866308921b2c46d885d10b2032c4ab870f10b62a2c6db885110aa2e2c5ca886307be36741ca84870d5228243d785af0b9a17740ba8233008e217a5cac4d3166a2f2c5bbc4af1b652a2e1e8858d14ca2a2c4318d9d13ce121c1918a090bba217c57882f712da29ac699803d18892a2e2c683d11486346459a82591bd5255e5c888670d4a2a4c65947f3888637bc42f470f8ada0c9c1638a1707f10d7e21f853b0b361c3a17ec03d06f10a265e5838e8203130462840bb85e209d2025c1010da221b416688a3151634e469b835f124e19bc1ef82330cc6112403183f1016e185402582f512da0bf44ab83d709620a243f986b70d721fe42338add12be19d449c880102ea1d9c3a38309017606e2545c6d111162ddc165495f8bb2161c31641018da221b469c8a8b06be249c22480b71a6e1b6402582f705ea0bc44b689570202257c17ec2fd0d1e336217ec2f512ae25b41af89270cde198c224806315ba19d440082fd0ece2e5418442fd85fa12844c44b958cc619bc2248675100225b41ef87f901762d7256ec5790ac615bc47a893f127233cc3028a6f1941257e1198ba71145012e6c1804a86bf34e42698d3706be) (ReplayFast.packedGroup 6 0x1aa23a4c389071a17c22b5c2370ad51c3e2b88b9a8a83133c24f89888973160c5424139919e22440ba887481d302843a4826b05a233040748a050a8103a605084b904d60aec3a4841308220fac1368007001a03a409c870f01a103a61f484690f8a03a405a879101fd1f160a18a1115fe03fa3a4c0a118111cb656085208e53005453b47178da2228a387ca9b01fd08e61198238854b0a9446a88910552229a25cc4ad097233042a04709823202d236ac5e910ea0a0c41c45e9850209fc41945419a72235436788cc85370a6c467452b8d1e1212279c4dd08fa0e344c040e987d603a21fec17d0b12073a1d5c257168631a44ca439182b234ac6a343618cde0d242b0853c81e310e4336866101e21bc219ec3b7195217ea17fc31d063e106a117c02d04131b4448d41e787d60e3a0ebc3431bb5072e0cc8d0a83571b5448c410b8d0a2e92031cb9315e61734450402d805a0a7c4da402d85021b2c01686d1128e032c331844900c6042c44686db0db224cc4a288db03ce21bc16781350122229411983090ec61d944b5833d135e2fa447b81cb127615bc33a866f154e06ac49441cb974a175c5498587192d042e365802d0da2251c06586630892018c17d86db0db224cc4a28a1911b624ec43781350122072c1ac83d10b1a079c085822b06121d9419e89af1b92029461e8941154e075a085c2bd1266286449d88db0c6a18cc2d786a3021636a4566819918fa0be2085c86f012224cc05b805b00ba08a40af810b17b1079e42a86a716661aa20e5c0cb11ee15b419381af0df62a9c0b681990b06072a0ebc5570ce906be331856d0cea1fdc4b589f10e1d06ae2c08bde82c711f426f411188f6137a080c5bb036e06344bb40f1935219d2055c0910cce296a032c8930bd23492016c2810059011e1ea8aa0805b1b64365804700ca34e406586630892288405587630eca1b6c4f8833d146e3724052802d140e181435082f512da30f44418be911da22ac2c083d50456090c316889d0b5e175c495880302ea2dc2055c04700ca112451086cb1a72032c048813501d6018c1f8830904561b6c46e88ff005a281c30282f512da1aec45580610982040447681ff141224ac2ef85dd0fe60c9c2b6889d1a4e1bec117891f02e60f7c337897716a900b60238d390cc60244365802d0ec61d9436d896b135e24b433686750aaa158c2ab8883125605f4088402d808e34e43318091026a018c18486db11fe24b433680ab0b5e177c2eb889d1256156c11785570cea20043fb86f90e5e27c46e480c71496079c016810d01e102ae33688ff04561b2c0238d390196198c17d80eb016e058c04881350d4a121c05582f112da22d40d587f712d6367410441ab8cda198c551867511da155460240ab890e198c1f880ab1652247c25e83bb073e2dd2088cc070bae14d42438aac82031ae42398b1f097902ae35e86bf1652182426d84bd00be0e7c1d5863500fa155400f87290ce9019636c804701221b2c224866300ca032c0558101124a19bc08882ff0356121c24f83bb120e155430588050d760d1c2608c20835702ac032811105fe0d84080892507be1b2c06580470cc61124048813500c61aa450481af0d76167c167890708da16bc4b6806105e222ec17b89250cde0f7c482882b11c2198c2248047012204d403180b7114217b428b80b5187a222411983090ec61d943a4896b067a26bc4f283951b92031c5f4867501520cb40d5876d03ae07c20d7c66f0982133c5aa8b93149a02944508c3d035d0d865788b15120d0bfe03280ab02220404492866f07be1b2c06586630892011c048813500c6110c2578bfd126e282445083a1035e066461e80a516aa2ad426088f30d7e13ec2c2896d13f601c40e641af911232ec11988588223040449286cb0196011c048893d022206bc3528487093e0eec4838555126a158c2888967111106be36580cb185219bc1ef86cb0196198c2248091026a018c26084cf16aa241c5c98519015216542cf88a112921af41dd867512da123424a880100c22f043b38956822324f433789050cc611240238091026a018c22184af17fa24dc49a8a091142140c33a85af0ab61fd440087f70f961d9c37c89f106123724063820d1205040636580cb008e024409a80eb09a628c435d82f705e204043058111120e127c4c241118d96032c51882f1117625b4269844900c6110c2578bfd079a24dc27b84fb114211644fd807111e6334c605832711121bec0cc897882031b2c0658a3105ea134c35d84150cc61124023893d0c2219b42cf86a70d4a121c08086750aaa24d46c38e048203241409a806310021d9c3e28309045e0b3c45040ab8d96019406588550156281c30282f505e21aec267838f0b9a21a435386a509ce18c40fc81d88157011c07580650d96032c05588550cc61124048813500c60fc405b892306ae082c02c83d710ba0e3c24f8def099e282427b89890d76186c233807106f20c8c38b8d3b0cba369c1ee83fd0f4625ac3b386f90fee0c240638675035e221c2ab8884815721542698bcb071e28c417882f71305019602386d10892024409a80631286044432b86770d1e1a342a08ba90156249c1ef866f00ca24fc302810104a6228c1b086b705fe222c11983090ec61d944b5833d1b3a2fa424388f519e234ca1b0c6050cde0f7c2248091026a)) (q (ReplayFast.packedGroup 6 0x328a201c1870805276e504861b0d7524c60ba8ade8eef04a418945778aee2aea3b1cb77028a295a097c12f1782233231bc2c5189904be097889d169a24c2097cd4f0c6e04bc49586d912621a1449785d702161ddc0c389f30fa11ca62eb8a6e8c6f04bc4958913005a355c422445d8cc6276c33a412f8ec6211404b872912261d8c4228d4f17ea219415689310d0a2f3444181750ade1984119827f104e23fc22e891f129a19bc5ab86751326130451088010ece1d1c0dc827f0d7e1aec30282d512da32e40c6830900c204ba22ec56f0cc202c46af8279085e11740c488ed036218dc4c94b578cde10cc33a89930fea06243d28d4504f11ca63b188451a9e24c434286ad013609b422b86d914422d5c63587290e312d5e49886d914421ca430087f38eee282222bc4571abd1ca649885dd0e521fca3b1cd4f17ea219415689310d0a2f34441823304fe02dc0168b5712261b64510876306120b5450386bd0d7e18043bb8a090b5e17742ad87f309b21faa3b1cbcd110605d42b7866112621d8c3b289f1146e36544768bfb141216bc6cf86050b0229125fdc9310d0a1ddc251860118d611541f488b90cba28040518c5897eb24c448580e9108a00b44894be98c0a1aea5e6c1c317992f7e2c18550979b2f044668845005a1c744894bc1957a24c25d3c5990d7d2e7e3bb8bd6972b1a1c28985ff0b592e46239838e971718142c18b7b8d7a347c4b64b7796f20c441738d2a96eb2bac18b4b738ba228225b8c0ad04e52d6605380c29283026c4a04b53869219cc56d8c710f152d2e3d287cb17992d161898219023201dc02f45eb83be17aa59ac439153d2cce33184490ce92c66333896b09162ba44b24791857a1e4217ec58d07aa0bf22a7c5830332153a50cc60905da1b02407c80f0d35236e32686530e85067646d819c8a6f14dc50c494f8a6e253a58bc53716a512e625c819c89e714dc27949778a6e25da3f6c7ed03390a6e29b829a962b336c0ce4b138a6e2d621b9c53706e521a6434819c8397072c0ce4a7594ea0672587c5371b5126864d0819c960b14dc6e04b03987a06720cbc19703392bce6a1819c83ff07fc0ce4af198620672572cd13033926ae4d5819c959b2b340ce4add8a6e337a569c5371a2d25564aa819c954f14dc5534ac7962a0672560cd0f03392ad667c819c9437286c0ce4aad99d60672550ccf303392a4e68d819c951b33dc0ce4a8b99fa067238dc71b0339297e52f819c947328e40ce4a8595a606724c6c98d033907760ee819c950314dc61548ab91560672512ca25033929c6587819c917322e40ce48af915e0672537cac70339281e503819c8d431a840ce476b8ed6067240ec81d03392976538819c94b72dcc0ce4a4d962e0672522cb71033923c629b88f0946b2c140ce419b833606722a4c54903390d461a8819c8c0f181c0ce45458a8a0672307c60f0339182e305819c8bff17fc0ce4199833206722c1c583033915fe2bf819c8b0b16140ce45918a6e16422bec57d033916062c0819c8c2314dc30845538aa606722a8c551033915362a6819c8a9f153c0ce454b8a960672302c6050339151e2a3819c8a87150c0ce45158a6e1452289c5130339143e287819c86af14dc1ab46138a6e184a2c7c5370b1d0d5629b83548af715ec0ce4a3185ca1a4435e4a2f8b9618b246dc60511b5122e2458db48307060c2888d34944f1cf42fe4a198452184a50bc07301a10a5e16f829694270b246454a1188ba2b924f1c3130632096c1704981943e34ba4a7c3d500b616343198b45008d25061f48457081924fe02d805d02c124f6330856f100924b633087f8922f0374147485d8146099a105c17b150106760ce820b157a24fa1d5c31906260ba41de41a5892e36720cec1a504161b0c36786cd128224b449e82eb075609d413b819d04322d0c0ad8708834b082c42e81a504d523460f4894e90bb082c0088269034b0b1449f885d0d8625041758275033a016c11386cf0d9a1af449681a51279217610586c30d9e1b344a0892d075624f242ac4571093026c6af4541858a2f1a221c0b11591082e4688443122e00b44248a1113c624b450986850db224f442a820b07ae05642a0838f0b9a18045e58a090c6213940398dae8887234422186d1127d110e2218a1113c624b446884ab0d0a1a9450b885d0b9a260242ec85d071d285e2ee89818db224f242ec6851301110e50889e3125a284c25586850886042c35285d110ba0e3a509c93f0da22342508c8d10d962502502c5af064614824f1c6db11a126c60c389be93030fac4c0434d8832105c053834c935327c44048a8c932b1b3c46a447f87d234820b7c16f12c9048e23f812293130bac558444d8cca11346b1498586320c440ab82e0929f19fc1478a4501ba037c4a7470f8e1e11362e1844c93070b045bd497b8de225fc64449798d1a2fd24bbc8cb10ea20e446888cf087a0a0c2ad4967985e0e3a1ccc5c503ea0e64290495b844216b23cbc5d50f2d1086210835292af01cc1bc49498aca36b249ac8570b9a35fa491c3d50c65044608e811090bb217460d8af092070b1413448db8d1e29ba443c2e1163521762678d0c82070b3451a804d0206045c082485984ea2b144b647ed8fda2c5414ac29504420762402c44f0ce91fe62288b188fe31b0c46a47c587120e342f647918d16) (ReplayFast.packedGroup 6 0x13a6274804089cf139c02044d589aa010226bc4d7008113462688040899f133c02044d389a601021e5c3cb008112a62548040896312c402044af895e01021e3c3c7008112b62568040829f053c020415382a60102259c4b300811396272804088c3118402044ab895601020aac1550081117e22f8040901f0ea4607419d8f86010436586d9121a2414550819d1b11200e2ff8a788f871b6c46286c90dae24343b589048f5719643438b9e85630ac441e47078af2114401383671ae219d22dac3df14d914961db83b30762140c2ac8327186913ce2818559019111fe1da83b30762009c2b283670ef20efe3d287cb082e0e8e32780c8856f03246068416856300b447c4297829a2b8459a424b8d8624220b5c451153d053621c8ccc81930ecc1db853880930f245564041808203244c18048825f1454511404181460102037c2c11b010106097892f0082092c024c14d025d010614b8913108a03240ef8041005a23345f3825118f22192020c12f0192010414f82ab056222d44668251077d01064898041108a04bc3618933019204bc36888cd04a20b0433c4041825e125c33380c9012200b422488cd0d860944160893308fe1554279892b009205b402085810c0a23b45188327116a19f463685af00de0812020c04902da04bc24b809108fe1554064802d119a0b0412884490cce0adc33685250cea01043fb820512d620242d7880e809313cc495812f092e0adc048847f0aaa0eec48f84490d8624cc01688cd0cce05ac44180c903be23fc46e86fb06520c9c4768a8d0cda149433a88010fee1be44b589a9173a122c2da8707009101be2aa812f0d8624cc0648251008214942c086050c6201bc1d14525856e0324160866d0cea200439780f902562de2279c02d119a2ef4064447f805a233422480c9058209445ed802d119a0adc09786c312660324128816b110623fc46e88271256200c1dd891f08fe18145268d271962366223fc6670cda140c33a87f50fee1f2c4b5880907f2203c1cb85af0b6a2c64317818b16790ade0b58883050609fc42288cd0497025c4c180c8819b34ac0ca80cd13ed053634a814c82d704bc49780c902ee11fc02d829702d6233415b80c904960b04127815180d6054223fc29702d623340648a1f084b092c160831087470e8c1ec42b782d62334064824b056e0efe09786c312660b9418842df8b1a2c8a14bc297126505ae09786951a7103260978695029a2274097816b116a0aa433e80c90a4a11fc489894d171a125c3d586c3126618145458bab05d6109452f416b825e0ad416f8df916ed03264c280c9116a13cc49f894d04ae2fca064c89d025e0aa433e852508fe244c32f892b0b8603240b5816d14962e343e18b3882d724fc4a68257077e1492064c557025e227429280890192211423f89130892197c4138189171a140c2e182a90cfa125c3f58ca30e861a6c46d87cd1022087c0e9817302d513ce49f852501120324422847f122611244a6812f0cbe2274413829f04ca0ad416188b510ca19f424b897d09e61fac3a1880d0f9a193c3e1898512562b742ab851f11da05cc10f858d031222da4c2c525127e253412b800507f925f62928265129a095c44e812f0b5e170c49585890a5e195c361862f12fa24cc3048bb6927f19b429280890192211423f8913089204bc32f889d11fe237441388830506158c33a87f510021fdc3e586f90e5e1d1c4b5848b127e16e42e389b5053e0ad416188b510ca125c5ce8ae907f62f8c5df816f0c9e06345e8853a927f2274097866d0192211423f89130892158c32f82830cea1fdc2928089171a1fae404896b0566125c40747d98b0606640bd88b689e704bc14f82c310ca125c279452584d60324292847f12262534097829f056a0b0c45a88650cfa1b0c24b893305d62eac13a87d9169e18143d58a8b14e21096360868f024e109426e47d9843224fc5a147ab81922114224894d113a04bc2aa857b0b0224ac65188ec8a4b330c4328c3904da04bc23f8913092e227415980c9108a11244a6816d02fa24ac2e184f3101a1f0c2928a4b064e1f6223fc47f1982219223fc9bf08fe04bc44e85c31aa911fe06480a308fe04bc051889d05660fc4064865f11fe23744d8892b0f561fdc4f8871d1106200c0ba89a90a422c1c2438499091e0c8c3c48a670eda0d6419547ab825e1b0c49989bf02f626fc1758bab1256028c4a680c9108a04bc32f889d1106200c141855b002a19d43028a8b0cde1b043d58423123d1f6656288ec88ff10bc3f5847f0fb12536097892f8d9a24ba455c58b152119e6653831102ae287a2dfc2b5130913ce097865f0d3619f436888b5056a233214cca5711550a5e361812e819304bc34a80c9029b34e446640c9825e2f04056814d019219dc33e8679116a24cc16f82b501760a6414b40c9978202c405680c904da04bc366892f14ae04bc361893305d62d0c13a8d2b033628645f081870cb213ca064c89d025e053443282b3178202c448f80ad0112032404d8913129a125c1ef87430b7e1b0c4978933179b295c5a1414d85f604bc0a682c30d9a2de44974bc1825e2eac5bbc6c312652b7e0e58955007e0d4a562c199158a2bac5664abb8b12172c2888c110e0129be30286bc9443143c32e47b3815a2b220fbc26905ca1ecc34883110d7a07dc11149f3892e))) (q (q (ReplayFast.packedGroup 6 0x239c0ce866d02ca23141c2838307020154029805111f2111429288290d96301a158c165118a058c05e845b08a60ac2489c163082f12bc495440f82ca24ca0d4c3e90956114c5eb416582ca25f40b182c503521a1c49f43a3895e1aaa0d4c163058a146c497416582c60b1405e890d0276293c269892f0b3e1aea0b1c6db017a231416286d7120a1b24486813b17c2260412d89ca817b02f40b186db1189058e0b188f9017a0b14364890d0276293c6e68cb71445058e05e8165118a058c52f41658db602f20b1c3b3076a067447e8673017a10dc61b87a90e9e0e141c1838100aa014c02882c502c6032436485030276354c4144163833a0e141c1838100aa014c0288164817b067447e8673076a0ecc05e8163118a0b140d4883d087a103c47c8c370f521d3c1d18983120905962aa855702ca20a21d1c19d070a0e0c1c0805500a601442ae86c70192243428183a31051103e16284ab14b21aac343868902760e3c36385dd120906a60b188c5033a0b14339838507060e0402a805300a206a4217846308c2239c47c852510520e8c4c1897d121906a60ce8163118a0b140ad83130632086c33983b50766244c0208487095601ec47c805f0cc610cc0928af91841058e0ce8673076a0ecc0b188f90cc600b41ef8433107a105c3d487a50e9e1fd436c89050352239c1e8840f08c613dc020849f028e2532207c40f0eef1b2c486416382c61dda3e1c4ab056e13da3bbc4ab09ee1b2c36c890d0276241450482b78c3a1aea0b1c4ab033a0e141c1838100aa014c028842f08be1184473883d0ac20a041df87f50d961b64422890d120a198450485d7105102f605e890d0f8602f416282b70d52058c08e8776856f127c274877709bd02f626784d7033a23f433983b5076602f4473894d14620efc3fa89a90c7618f415b43bf8ce60ed41d983be946310bc219843d11f220f4255809893531a140ce8673076a0ecc20787cd0fa627c43c68c37082e23e41ee864f08be12ac4a586a508163104480494d833a15542b1855d0aae21ec482851914d616d61e88634881f06741c28383070201540298051076e0ecc33a80c90a7e140c0c488290746231413f828110f6274441e43a38d0a0e8a05ec4d70d0a067447e8673070a0e0c1c0805500a6014405e87a90e9e13cc0d48829120a1b6446283a3858a293c2e8892e817b0ec40ce856111fa10e41d983a30ef20d8c19183670fea19cc1da8865083a103c31e883d017a21120d4c3b1033a158421c83b307461de41b387f50ce60e141c1838100aa014c02883b7019213cc29f863b0a0220a44228cc5035221ea207c19d11fa19cc1da83b310ca30dc1ee88f90136103a1d1c673076a1e943e583a310c906761c28383070201540298051033a239c4d4890d0d0a29b448286050d7616d422584390e53134c41245b59352243453689050d0a181435d8a31058a23142da87198db6134a2dac19d11ce26a44868a6d120a1a1430286bb0d421ca441e83b3076223f4549866f120219842b685b511f2026c4a683dd0c9e103c1918b610b5e1a9438c84dd0955103e53b840f09ba11824a6c19d11ce1ca441e88fd1352243453689050cde2a4c480856d0b6a23e404d866114620b1446283b50766105c3d287f5129a19d22dac3b507660ec42da4a6d94620b14499c6d911891ca651882c5118a1ca436c89048e531ca443d819d14620b14462802d11f202dc4d4890d0d0a18145c586bb0d4617742e6838f07d61364267846917ad1ca60ce88e712660e14028805500a60e041c18a31058a231416788950db229b448281750e5220a2499ca31033a239c0b682c5118a0b3c44a893314db0a0422883b3076215e4013823315c60d9a533c6db08a5297e36b8904946326a44868685033a239c1d983b1196e1a9c35485af090e288c47c84450cc628c4480856d064e0d8c5b0877b0c9e314a518c9a9121a1a1435381ff0ba2241436b892e944712ac25186d7071e173448249a98d8e241436586c9118a2616162898396f205240ae8a5715d60c424bec6c712091f0e36588c4833b1f0c0ce88c492bf134c590494d84fe09b4499c17b10f51f0e16287c311fe23e449986c7120a16041e88803125e24fe344838f095e363a499c2c5121a032c55a892f8d5232dc495c49f071d247e26986ba92270b1452c84ff09f211f43438d4b071d23fe27e88ed89561aa246ec4f709fe04740ae88db80be295c468c6070c650d7e231815b09fd0006000835e919b19945e248b7854e23423e0c6730f8122d63398dbe8e1f1994387427d84fa302a14bc673052d1cde00d8736913b19944d4488388be2e7a432c673199921163398b3481e3156407848278236311a408c3c912bd1eae0ef8c1689fb117c3d5439180b60e420bcc58902f113862558cdc88d71384235446589c211920b0c4e102c112f627084bc88d3138423443d989c20f6226ec4e109b9010627e804089f713ec02044f989f2010227bc4f7008113fe27f804082b30564020415d82ba01020a1c1430081051e0a380408293052402044cd899a0102250c4a10081127e24f8040893b1274020415b82b60102276c4ed0081114e229804088b7116c020445988b20102231c463008113ae275804089eb13d402044f189e201021e6c3cd00810f5e1eb804089df13bc02043d387a601021e8c3d10081) (ReplayFast.packedGroup 6 0x4541448829068a231401683be868b040c33680bd076e0ecc1a288070f9614fc1258189175a24321a2c0bd1212059447c8269056a22b433e838500a20154029838107060b0c3a88497053e199c361869b0d9a24342d7890505d6161c652852e8513040c33680bd121203243e689f11ac622540ce83ad1189067605e86d112110456081866d017a24240c3890101921f344f88d6303022252081c0bd1212103c0b288f9070a0e0c1c0805500a60144081842f08661104222882511ce0d442c083d114fa25f2081c0bd09e60ec44418901022a239c2b6816511f20c9c1d983630ef21e941a28103033a0f2c3028288868b059447c83b511fa19bc670428989a6349c1444115820602f44ea8908820727440818345110624040b288f9017a24241d983b10ada0c9c1b187790da21b0c3d288c5121a045430289cf10f5040e1a281031106240405e890902ca23e433383b30762190c3358957121a239c302856d064e2a945b043459106240405e890902ca23e433383b3076215542c0858311ce21ec1938363033a1de43bd87a512d6045432186450cd611fc5b083f7121a16bc243860509f633bc3184115817a24240b288f90e52045412586d1107a24344c488c48207220c48080bd1212059447c8667070a0e0c1c0805500a601441d983b10646067448985550b02160c473834510f624bc1b183a5074e004c0ba87790ef622543d2896b02061d4424b83f707f219140488115049620f4486845b146b134c27b49138646220c48080bd1212059447c8667076a0ecc52f83450012244c2d78a350c6608ac536846308b220f447e802d0cde30dc46287ad0f4e095c128874713e221ec44a856f02ea0a0c5224a6d817a24240b288f90cce0ed41d9837d06a223f433783df186e1e9c4b583f70496121c48684f709fe133c4fd8ac7071d28d605e8a351211244e05e8909155a244a52fc0bd12120e9c3168a358c0a244a518c3db09ed275636783d093a3274447349578b020e141c1838100aa014c028866b0cde2434412860506a222e46938a71071e25b41e48957196125f62c0816511f20e141c1838100aa014c0288433088225f441249d1833a0f4405e890904961b4448688c50c0a28d452b82ef1353135c360437586a211641ba497d86a211641e88374925f02f4484816511f2199c1d983b1088a15b419383630ef625ac4f889690a420fd434b83f69107143c4c089050af6061c298857f802609b20dec57f02fa06f456681990616071a3bbc15b1a622d0a1dfcd5710790dbe0cc89d08663116c6b3416582ca067605e86cf121103262ab80c882cb05943bb8901017a0efc2aa819d0ade15b42ab890510f6239c1e883310bfe18cc53584d709e50cc619883d108be220c319824706dd220e19883d108be181c1b7c36f14e511f623e8de286df117c0b2803d06de017c4be811d071e12a427f433187a2117c0b28d6906ea0df419888830c0e17fc02f84d1071d220e31981bf0aa112e61e8845f06a2243a1dfc165017a24241df841d89a6244a1dfc981120a059423f8777120223f420e842f08c2117c210883d11ce1ca443d83bf017a242436181cb1219107647e8981120a059423f80bd12121ddc480866507660ec44d488e706a610e449786d10d8623144868983053e0b0415a8895115a170c33e841d0ef2201c1b1869b0646121c2098c9b013612e441e872910f510761da83b30f4a275420e8883107926a605e890913521b4446240c98a0603224d4c981120a059423f80bd0eee24041db83b31352140c29c87d30f1a092c48684d714ae28c441e809b02b6036c18b803b143d28c61da83b3087a1074511c0a5175526a64c0890502ca11fc05e89090eee24043328581135220f421e89d50fea19d41418ac510f5275621e80bd076a0ecc3d2841d049602945d5890c93530f4404d815b01aa13fc093849d14ae2ada3bbc0bd12121ddc2074981817a1b34484477782ca26043bb88e69303117c19b858714d225f41c784a913aa2b524bec47308f6102a3bbc16508fe333c43d8729199220f2394c0bd1212197c1d983b10e0f0a0c383447f870a0e0c1c0805500a60144335866f0e5224320b2c77702ca073c23f893f071d25361418aa888ff1ddc05e847f121124fe1f5849d17ad24ce24e838e925f155c281866d01921f4c3c68781017a24241da83b3076210e4368841d06ce0efc46280a5003e20f40ad80d889e7092c486447f9796244a0e7c3cb095213da0b2c777017a0ecc1d8842f08a6118422f88fd107a239c1a981cf120215b41df81650ffe1e041258367121a009c0e5887a82cb19bc05e89090cbe1fe436886c3050623140b2890c877f15b433780bd1212197c1da83b307620efc27987790fea1f4c1b387f90f1a31d20e7c66f017a242432f83b3076224bc2b083bf08fe1de43fa887b06ce21142c4817d003e0a040e78257118924be05e8909103a244e361890c9107056c04d8b108eef02f4484840f8d9a24120cec19d0ace24020cec55d032e15cc4734165958221ea0b1c4f900f213da05ec165118a058c05e840f120a067448986cb121a0b8e2698bca833b05944628163017a067426987768563220c27e85cd0d4906760b1840f120a0ac40b280bd033a13e427b807907a20d542158119125e0fa4171840d0136057a497c163081e241415884f707a2)) (q (ReplayFast.packedGroup 6 0x1a2447d86c9095d06ae0d58b4d1235109633087870a3d06ae0d58cc7119106ae21281aa91f32c3451a441f883e0fba212c8f90d862474347842511531b444644425858222a20a8c24d02ee0b045bc842515d60b9c0a84115859a04524d3c45909ed261e0a4815d00bd2606366891892fb04ec4ee4965885e10f45dd844f12220f4426684f692af092c5d2494b8bba35f2441c9190d4e1aa465b85cd110524be34286a9196e220a489c68711f524361e8837c92130f2c1eb805f11f6180c2e6862e920b0f5c02042bf857e2182480c2b5136923f65e588fa91f317842e788fa8443088402f45b58b1a16d2473c4d30d7d236e26b86b9119b29ac31948c58b96176447d48b7887a2442456c4af071d225636588c89107127c47d44438cde110c4948159102702c44fc47518ea2065c403cd57109d1d463678197109e24ec2b787510da2235c0ad8b27033a0a7c16082b50586229445f886f0cfa201c409879b07a213fc020848708e6137c226805914b9204e49d880702b623dc4f9891d013634fc06d480788c2118c48e89f311ed110e337892908b6110a3a8c6cf032e213c2178751123a10cc49480b1088605644fc479b8162056c06c803b15d62ac23a8c93b0ea210bc3678197109e1e6c36888d702b62c9c1e884ff093a201c409809b082a035405684de8f371d4421786cf032e213c36888d702b6026c06d803b14b91d462178197109e23dc21c84451252212448e474381360352293c29f0cfa113225cc09b0a4d065e3678743164e0a0c25c86c30cbe1e6c36888d7112a1d44337892911060a0c25c86c30cbe2c9c3a186d111ae22543a88bf1114a2de414f866f1252114c320804109fe133424384a9032e32623a8c79b0cea2cdc2aa856f11ee24ec22f83d10a1e1d4427f48958f3605740a4805f15d61e823a1cb27050612e4361865f0f36247401688d70e8624ec2b78b330c8a19bc3678929107a23dc193888710de125c04883f70df61e8c0ba86f9114a2aac0958bf0910f0b0c0aa8b78907b0f442c0845906a229f41ba47438d9e197c14184b90f362c9c2bd86c3123a00b446b883d11ee009c2bc8b370c82191433789290e86220e1eb8aeb19061e860cd82748e8700b446b887b16f20a7c161886f092e02441fd87430f4616bc3d08b5c907b197c14184b90f3615f428786c3123a00b446b83d10ec621ec41e84fb08fa15f43b1850f110520f6287883d11072b5464c487b82ba052446d483d8a1e11d423b865c8973112425c870e90530fac24e894a897312e421e844f016e1b0c59387e31252161c2f2c3370bca29a4412c4a9093a326225cc43d0892113c21780b70e1e12e436186d10fc624ec46b8813964e24a440383e917ae2c9c24384ad09d221bc4098bf1114a0acc22648138cfa22fc15a8b78900f0f4414484f7039e010424384ad093a05244378c9914ae017c30186310b9e2294159844d0cfa22fc15a88868e1f1b0c48e44b98d9a10f422780b70d861f8c49489450b0212e20cbc2830cbe1c3c47b879b032e24ec2b78b270cea22e433789288f37158c55386748e1f197c59b86430cda19bc593870f0bfe24a449d85cb0af618bc3c7cd1f0492320a3c4c24b14a51e1e280865c8593251401680cb11ae1e1c45282c913d91e1e01688d70892198c0658283058a29643538cb7090e16bc2eb85cd127632640ba856f0ab611d423984a7093e21bc09b8ab3012223dc1dd892914720294060879b0e411d8e2ff8a2e8ea312a451d849d0b963262394c76d076d1c8e3428a588e2304ac18486d10d961b6c16a815909561274274805f128e250c5d486030d811c364ba83b4802f2e7400b470b80b6184c318405180a222da0b7c05102dd000602880008203014408046ef80a22332375c0511bb91ba602889648dbf014438545b180a237d2041c051010514fe0288b7c8a4b0144388432180a20c82279c051134d120e02889c68903014436f447f80a216c200bc051002d0e1e0288386887f0144374441d80a21e1a207c0510f1d0f3602886ee877f0144386405780a2015a1dbc0510f110ed602886ea8767014421f43b180b20f3427d84ff08b6137a1c2c4d509f50e0e1e584fe870306644d543418ae621e2125c18704950cfe02e8812849736f432b85e3068214ca120c09105060cfc599419d8ec62de20b2c3d306ed04561208b6a80d31d1c37c80210186031c05280690e4609e2081c48109061972064c835005a224205ec2c5149e0c441898257048a0f6c58986c080ab0224048898710d5014e36b894280a302f448486cf020619b40b288f9017a0ed41db83b3022a23f42198c370f521d3c125890d033a2314028887b0ac62ebc29f4051833a2314081838500a201541c0838300a619b41d983b502ca23e408a88fd086630dc3d4874f019220a405e824b121a24240be83b111ce162c12a8a1f0d9a241412b83d1062e290c1d2c14900bd045605e8909083a040c336811511ce0d541df88c5076221ec39483a487630e14028805507020e0c029816511f2040c33684450a4a20a42b083b707660ec44c08905197e095c0c483fd0a7e007c6c587d2877f040c0b288f9022a0d5401683a5907a116c590411588b2059447c811510f6359c41e802d118a0a241a2cc8315d62bd2144c3d302ba010208ac10302ca23e41c283830702015402980510ac6) (q (ReplayFast.packedGroup 6 0xbac11783170f0e1a8448e822f13960b0c175831717de01243c4891b00be18244bc8be10d1e231447d859d0c6205841e5422f8d4224741758275045e095c387c249169d1a8602488950f12271a33cc48709f51676367815a8a770ad45bc8bf3104e295a297c52f0c5e089c4d643e582fa22aa14cc14f01b509f62678be8845f012411781ff123508be024857b0da22324387881d0c0a08bc1a98d27118a1e3c526422f8092143c56a810f0b9623ec34786a1131a0a62087c605103a15ec5ee8a1a8093012445480490e1e09f41178049021e1e840d5860507ca295c17786c10d9e135a1f2c60510821a5448a88990d9e0f9429d84d31a4e2f2c36088fb15d60f3c58f815d09f50f961f28a4c8a77244421e866f0c0a19842aa85830b0219d443f88e906a620043fb8175004e1d1c4f881b51736149e0c485010aa50f963028cb10c6617c41eb8a1f158d0e9652b830b135109f6024810f04fa1e82117c049021e1e84117884104fb297412d815716861c3a117c2830fb221fa024c10f0f42012413e88c9045e2104489828310fd08be48d87a1021e0124117827d84fe0a0443f88410d96247409fcb2b160602c456f4049827e210448d87a100922474365822f91920b140ce40498092246c08787a104fa0b143e740499236043c48a86610f4218540d58899045e220c16288c90d9624745f483a509a6133c43f87931222252c0ba82330cde282402484af11d20d4c47d843905433504542422f8f4204ec34386890d96252c47d88c9058a0e8a09fc91b0f4204fc150822f0f42043c48d887f074a24741628894874b160c3428a0717d21a8426788db14d62422150c13f10fe244c3e7427d8d0a37345f486a708e6252a09fc7a1123604fc46482c5045e043c150868914b211cc5f4827c85431e8448d813f11920b14117894b149e09f6364891c845f18541f2413f922a246c08787a10c2a06ac44c82fb0db6225448e813b140e2fa444182d5099e0b4415e894b10c222c4024813504fa23a2087c22f11921b6c0d58899027e08bc46482330a4e2104141891502ea043c47485570a0619b433087a107a21b2c48e82a112220d5c21e855b0cea16bc2e185bf12362824272849f095e23f2150c3d108b2134c27b8bcb0da2246c24f84af11f508be2938841021e23a43d0822f085e10f458689110542167215fc14909aa0102150c3d109a60a2450c83a5008108be2938841027e0a0c48a81ab1132156c2e189dc827f21fc33c813f045e23245a182eb18d22fbc05e805f0f0e246a117c6db0cf21ab4293884110fe0a04117813b027e1e8408788e90b1a24542ab85030cda198430a83d10b6a220c319894b0d4617d44b286750fea1f2c29d818910b104fe33c86ad10fe149c420810f11d224542ab866d0cc21e840d58899045629ac12b88c9050208bc09d82a1027e1b6c1e884d7057e19d4400876706120b5435f42bf885e10f4020891113f6239a09fc12b027e04d41e884d709c213ea150c2a1055a0afc45849139596246a411c259129d19e651a891c8a4f19e448e86c90a4d19e659585270d9e19e23e7c6db119119e629387a112361b6c4648a57058a19e2293c7a10a4e2324365891d0f9e051c0ac805f0c121b4448d813b12da1af23e7c52711921b4429388c90d9624743d0810f11d20f44231804109ae13fc239891b095e252c47d86010c621c645a88dae8e33086c4bc45bf90021fdc3a389f117fe06e2293c7a1021e23a41e884630c2a056c27f804108e6149c48d82c5095e244c4414527922a1e8408788e908c60f440ad84ff008211cc235887f090e149c52b84d70e1d149e0d588990b7e0c6429388b088d7163412b8ab687cb220c343868912960e8c47d412f89f20e7c020410f87ca232436883e51192043c488835906aa1e8448d87cf123a04ec09782d1057a208c352846b0e322f2c47d89a38db612ba235c49f08e60fb4577842d016211aa411c94b0d4613641f68ba7090904be3d086a71296173409747cf912a0f9608789110f420f942cec9ed12390f965d580b314ae272c5a182c512361b3c269815d1432320a087c359122a155c281866d0cc206ac44c882308720d2451a891d021e23245d582eb014a09d40c4836118ce1f343e987cf13e21e344d1841b09820f941f38a330d7e1b0448d86910bea170c458897b0a3a05cc2ce84f2821f28d448a87a10c2a06ac44c810f04fe0a0443f81c3108128e625786a4821f24741a4843906b2155c281866d0cc2208c078884503121fd405d827904ea1d543d287cb1162029416a896d0a720a844d1841b00c20844329864b051e0a3408781d5067928d64f68894945f08cc6ca49ed8d86277655e891a938f1b0c48d49ab98062d3a0fbc2b503ed1dbe3b787e48f431e8448c89c712320b144d549d195d605741d547a1923227043d089d093ab037c07086e88f431b3448d86c7123a04ec52787a1125d274648c89c78db223224e0c6d712311e862cf89fe82832ec417587a102811e1e367815c809318142c0804916f61a3c34688fa884f181c30282f882ef05dc0cc8583049a071a110c2f709ae1afa102c4d3084d080616789c083571e1c48d88a9138e24641608b790356271c48c825105820c440c08205040201ac11049c78f0e26ae366891a91f310bc47c4221823608823c3c2cf03561a9c09d86ab0d0e) (ReplayFast.packedGroup 6 0x277606488991122277451a86db08bd28d605183390826281e36d84aa940b067c0518d9b04d909c622f8bd6817721c44e482bd0175032644880c90d9622944ee86950386025c4cc827110e127b6231839a93bb1c5c44849d18866111441a889b0f36224a44bcbd7096a128c57888969397089c13a47ed8d461fb205dc0bb01d31b2c45240bb93920bec0cf80bb01d21a5416949058c12261c4d58a1f0d7224124e3c2eb13fe1b0434784dc9357261c18b498d90462baa486c3e90e1209da3dac58907ae1d0631986350b3e14da21ac4350b8631da08fc11f09091c460cc89c48b1f06642c282750a870ba457583bd157d14b62c6890c883f133c24f84fa84e305b405d827f1132228c33189651aae227c2b78271150e09d413c889b12da029433784330cea1b6c36c87f502b237a43d283d7172e13045f480411972118c44942719132259400386d91bd226ac5728a070c0a2fa413880d701a2107c4fd80790a8618ca20fc65d08fa107a05dc52d138202ec04d826d08ae163c0c088a30d0a126c00a8c0314ee2d3c26e8be88b1f026c2c7826c8a5b270405d809b04da115c13a896d05ea355c296858f83021b64450452d813609b4296814b0cb600540c08d7708222bcc451452d81361b6c230815907ae036c0208b5100e61ae42c88632898b1ebc436414b962a18142c083530aa502ee04d826d098a08cc0ef809b04da05b44e4829f08ae03a413f82fb124e0b4c33780bb002a052c0c48d57000e24e42b781b1132628dc21784370eca104c06d86d909521c42012c025123a026c13686d1128e131636d849b88c212ac6b24025804a3562237c45b1abd0096012899888870ddc1e8858e887f017c5a8815902ca03641a38dc4873709c4112805f16a22632012c88d1382009447b839b0db6118a1cdc9c1111a009447b816d0ade198c13f86db08860a6405280b1125210cc33a87f510021fdc3d2874713e22b6c3a08347003e34141cd8581159d0e6e28b8a010b1e0c8c2964299812e035a012c16d0ade198c13f88e5105e111419386fb011210fc6af80d71252029433783df166e17dc3fa88010fee1e943a3896b13e22e5c3a083f70a4611bc00f80250736141c28286e901b6023c1c8886f00be0a6410384c4887f0c9c0b6856f04fe111437d80891972198c472882f0db6110c22d8b370bee24a43fa88010fee0f7c3d2874712d627c41fb85230736141c28289c7014a2e5c237843f0dd21ed404786d10935271e13c8189033606d402f801f02b203424e0c0ad04ee025c64f44cb883a132a486c03f08c624324d6c2fd002a2c02326c0e101ba120a148c6510c920a3a145c28b0c9a0a424c6c15901b1257e22d895e8757137c2398aeb07ae13fa122c2e916e106fe0ad8895120a2baa066c15b08c2036a01cc17b0072033412289ac80730eac0668039037e2dd2122c3ab032a09121d5c0cd075626341de830b16e1091605682711506017a066c245019926b604b80d0935311cc26e49a38dae1b244a2498d838a033401c8b749317114c1f48204930305640a3805e92cb1b2c065495588b6239c0b1896c929f25b435f494b895e127c483492f89a6244c4b688e6922705641e980409213281435248fd89f613e41e8846691f7137c27d48db88be23161e884fe87130e241e584fb0252137a458c87b09f522ae1e8862c848b091469548a9857a0b14453489582b60c5a441c09b08c21032380c3ab13a205241de83108dc7095c4e883108c2f060442e456987be0d242b445fd8bfa1862297c3290dd10a1e28a865c841704ec10585cd050d11ae0a8888c841706f409d8b6e837b129c6a8415182f6070c4278151005a26fc48e415191ae312c46b86e3128e082c46b886f117e2954367867d0d9a251412b8151114a11ac38088f70a5e24a40de834502ba262c1eb8317127618d4318856d0b0614dc4f985a70b52304c48e41bd837a0f5c3138c7b190506f6235870104ae220c2c48617037a31ec3098632910723dc452893b0ada27cc441452f917e1b344a286cf114a14bc33e846b0386213c63b88838e3a2472297c2570b5e170c297893a8e03095c2c68ac507a216d4319859f0a6e2bd4309446b8386213c21784490fc610f448e83d11252254c15f846b04ca369a297c17d197e1624297461782fa1c02235c84f0fc6113c30b83d1093a11aa30bc42f087a10341f489288b2f12b4437433d8692140c19386690fea1fdc3ff87a50f9627c43c08c5115b61bc429c878b148e0d8c08982110b2e185c19e429981260a623ecc19918fa2552207c5c50b6e1f62163c4450ada0c9c334851d058e2f3c3278507011e0fdc376848d092a103a42cc583033222ba413c66912d627c41fb83f907c20f8c1fa87d982e61ba23e7c96b13e22faa3d0c5630ade07fc49d479389561a923c7c6bd07ae25b23c3c561108a0d2461646a18c022f2c26b8e028a5b0f441bb420982a6017a024c209035624640248a35123a1a8448d86d911920b142968a4e8d4306ac4c0452d8ba224ba117c4a716dd08264e081ab845e232402481ab0bae08220d5c22f11921a8448e80490da2246c08589a3045e232410481ab045e2324024852d0d42247435386db093e23ec38ac5110c0216b414a86bc8a5b1a8448e8685045e22a448d439d8a5a0e74316459d8d82329438a422f80921e2448d86a1123a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ec2688a568e770ea41c747038e06004238dc02d108d1c16421802d12211c0e0c089be8dfb2224366888a8b6716cc2578b088b672ea4259885e8a1314242d946f1930201021b5c4ab1866134c4ce836b09ed1a860cc871a8ae315c4223832712d627c435040bb804e15c4223832717ca0da43bd896b13e202ea350c0bb07ed0dd626b8896863f049c5d5425184a20042182c6010f1e0c12183c34907be315429c43058b9e1a8217fc96d04e906461e8858106e9063e162815b062505a60cf8da110b900a61a484390a0619b4330856d03220c1c29185310f7e1f243e3827f05021f2c3a587810e0600a437885390db205a437e818f0d960c140f88769191d06461a484390a0619b4330856d02ea05cc17f81910f521e943a687f5108a0a0438142ff869210e436d85030cc215b43e687d30f9627c43c087f50a3a0d8c52388450db2171414083c50e0a00a20c8c17302ea0d2421c85030cda15b4378853904220bfc523877b13e2270c36c86cb0bf61cf40c842ff8de215b4281817302ea0d2433685390422007421c819114fa1cec18f82ff00ae044c4324307887219b433083070a612a866de8792953f1a2c54bc2bd11d92a36229899c95070f9c39b4a7d8cda0d2429c8211003a064439b873b07ce015c20d81130299084e1fb83e307c21ba2107c213041d1c0e0c880290e061cea413c5c50b6e25ac330856d064e2e144134a718c0a2dea536c2a70cfe282c0f489d4948b0f8424683f694230c9c22283f90f461e7c39789731af21e2c0b985c503de275407b4209828608224e8cd1d07b122963a389f11489228e3438c849143130427d448989121ba2449c45909a6239c1448a1e911f118c0ad80da90e30b1425586870d5120d61f48453081920a622f8828901b026c20945ef89662dba2c2c9fb008114c62ab8c6314010d6e28785310a6615ec2f7426589820a5a064c3dd0982219205dc64f07c6374437740118b0a032445280bb00221b0c16288a2802303244528011111e02ea064c01101760bac13a8bab14be0b1445180c9106a1ddc53640c981760bac5d5827514be2ee413282c51146125c4e8835b01220324406889313a20d6c0b682650ada0c9c37d83f905061e7c43889731af2066244dc57905062e22406c80d002327441ad80bb002226ec36788a29133092c510485396a22842406c585101a116405d8853114a134c47386c10512348c4e58dca90a7226405d8853111f240c36388a090a70b1405d480d94fa20d44298a830b0a0a7c3d382651136198c05d82fb177229c416282b50f3a228c447880d092e19f4361869b0d9a22942d788a117562eb41e880a5155a2e5c2608a19135627845a74a838b0a02ec48188a10d9a1b1c4518d091149214e44d8a7d106a214c4b58a7184ca02ec5dc82c50156228a429ca7d017629c44b5889b106a02ec48188a110a61b1c452485384ca02ec68488a3062602ac0aa885292070c4c481831094fb27441ad80bb08c6056c6d289d100220d6a46fc3df08c6016c01d843f11be036a539c15b08c61e6c189831905d60ba4575807b1226325427f49d184ca02ec2178449088227421adc58506b529c617588a505d20b9c36386c91142261c52b831894bf2d141884a4d8232017a481c14914ad0d6e13480bb1206228c1ad88350d861b3436788a5114234c444a435b8176240c451835b17561b0c452435b8176240c45180a506b609d40cd86c3114a1b34450889f0d9e26aa44fc60514ae049c360435b84ca02ec5dc80911206228c24b86cd11420d6c12b8a5710e22cb414185630776226a1adc0bb1206228c1328663177219b4048889f114a2d0c0958a0710e20a0c2b1835a940f1b3c4ee489f8176240c44cc6c3114509962c28275113202ec4da889f085e29341328a07113610f421b8a711069281e1f48d76913f22644df8a0710e2297c4498579017626d416288a30cbe062444f858502da29cc41a8283004e06d437a87fd0cea1b3c3368a79833626aa539c26501760b144518a731131297e05d89b5058a228c44c8a5f106a026c1368a738d9e29c600380cc94bf02ec4da82c511460a7c52f8a6d8d9a228252fc6cf0cbe281c4388283016e227c2c28899017626ac22f83d1044e066c18b853b0c6219b42b1890d111e16bc33a8bd70cfa1fdc2438c80913f22644df85850176297c4508a57165a226c337822b140e21c40b68277015a20d40c38283087a227c330856f14cf2a5c4c94a5f8176297c13582c50d9a228a52fc0a3113129364df8898948726ac02d805d13ee0d1405a4a078176254c16288a30b0a0bec36186cd0d9e22944f089dd98d226aa2c2c0bb05d6229417386c90d8e1b0c4c388a111460b145bc4543833216142a14897877a26aa448ca190ff3261c27d46b58d6a135c52b86308e2f1a3462b446983122d1c0cc420588a630ca0c8c5390a7a08440c840e982da369a05dc89101761c5a064c187113d02ee44880bb0d0a03a205dc0c9113202ec1f588910db2018c50386cb1412229205dc891019222644ee80e91126290c32e8501040a293444b8a2101462bcc44f84110cc215b419180bb106a11a414087f90fee1e4c4f88d028177070c05d4a53833e366a526c6db14771974255879301462c142948410840b28ec1aa86db08a60812521c66d0cde226c1f48a3b94ce225a51ac45f1885) (ReplayFast.packedGroup 6 0x241c5c983b104bd039e16287010a2e23844158a590bde32dc243894b093e21ac2ca85d500c6039c45d82a7137629cc0448a1111e5050608a80550a0619b405e88890ac6005c42589190cc62594365827f128a05041678011047205d465c88f308c605bc4928357086619d44c985bf03120f4c17f416f88c624ba0a0c0bd11121c0435485af1296127c2cf8063123e30542ad4115802e03f436d88d281fb15044254055802e212c6ab8936802f005c4a18055123100860108ba280ab00b455e88d2802f246401688d3017a222400b805500220b0407e819705d62eac52f8bac81fb02f44448919005a234c00b805500222ef449b866311c220ac3fb896b01fa21ac24b80ab0ae224944798b250d9e224a07ec919005a005c02a88d3022a004202ac02d11a60154048886b05861b3c36181551762251202ac1df005a234c05e8889050611240a0819705d62eac5d680a5033607dc45d867d055201543d3872101860304013812b11e603f44358497026e224c492866f07be10641dd8c7709822cfc2d786bf14b637fa07ec0bd05860274187825f00da0cfc07e41418fee01564b5802d11a61124331805510d6125c05587eb07f224943678b270b5e2b6419182eb09a62eb450d85450d81015601688d3058605045934017923200b446980bd11120a0c224866311c220ac2b1866d16661fd440087f70df21cbc3a3896b13e20eb46b1893700aa122c4db829f05860ad443588bb092e1fac5f18ae907f616e42e3816f0c9e005c025c7cb17a208b40c6820f00950eb60088181123200b446983ad0021224e269845906a22fdc44947018d4e1aac343894a87cf08a430840bd94520f9c38082eb017a250c36783748e030f9c4a2898d058a1b243804a2987ce06645d68abd13190dd61758c6906ea2b9a1f3c8d30e3a246401681c31095021e13180df01160f9c04387ad08350d2e1a585fb0fa5276e0e18874938723543428ba10f25146e36386cb0d86234c45388d511521e44345851b082d0dc61b888bc931b2c9c4a1479780ba0bbc19f89aa84030b3c10086a9093e1e5a4bec15b12b32fc4008491187a2161c31a48f98bae1e4a14ac511027618042d68df112fa076414a82170d82139c65541458d0a0b1418983111a5605143c2895891cf2304470878911c508fe02b823e912f2ccc0244891805a0fec0488b8690f712ac1f482b089df261c5f08a1909de1ad2432c6cb107120fe1138b4e883f20fc20f48438332160c61f483f8db6072a38ac4cf071d072e0e5884b0e2a0b1443247158e1a04ec42781cb10961a9c35484170b3e27fc432470d8d96107e55e8838860b133427c41cb8396213c3658839060a107a2c2c3d10b0221ea2a1c98d0a85107e52c82c51bb10c160e5884f0d9620e42578417107e17344b142b792d61fdc55141cb860a072c20b85cd0c0229943178d1f09ce1c6402f82f70d81072e50485dd0b9a0e3c26782b709ee107c3428be9060a072c35f883b12da1164038835706f234ec2bf42b78bba17341c784cf0d0a0ada182c3050b0a17a62e68a088b0b1a1418289db060a133c1c785dd14110c1618281cb10750c1620b82e30c02155434285810b0e16345698357108e140c18289ff10710c1625588410cc6105c30085cd07a218c411588330d0a1ab42f48585060a2f2c00884e502ea16fa2c2c8410cc6213c342870d10760f442c285550cea2cbc47c82e3082d1c363318aa3088a2e2c59b88328b0b213c1e88aad0cc61a1453286350b0a2cbc33a8557108e105c603458589a6239c22c85848b330dfc22c835683cf11a40e240dd81ba1c320e5c1cb11222134342889710721b6c38a88470b320c9c42087930b9a17740f38a3a8b332244426889710721b6c38a88470d0a072c48885df0b9a1774008838f0052133c24f822f10861afc3c883ed0b3214aa488c2011412004424f84af00520e3c17188428e2b1a14356810b0bae25f424f84af0d4e1c541c7489785d61c5c44b838f16521c8a44bc5dd149d22461ac81cb06aa1b44367883905d61c5c44b86bf143219643478987071e0f2c44880410952119c21680b31799225e38b82eb0396133c26b838f14ae0f2c48888470bb2225c318491185d60d6428b8897196209d42c881951355225e30489aa839718140e5884d112e195c4e186b70d9e267426984d70296295c53c48ad8af60e762ec839c912f072c514884c839718141ac88970d0a27fc5f4883912221f745498353108e072c330856d10661b5433a87f713e229f436d86a71412080426787ed115929f62d785df0b9a1774008838f02ea291e23d842492231a1452348978cd619b4427889710961814488884d0d0a27fc41c866b109e1a14336866f1086291e36d8a4684a7094c0084a4789a62fa2514ca8b133911561f484551bc928962c08a24922319ac427866d112e212c302891113872ecc4cec6d110712446335884f0cde210c36784d2912f19bc421866b109e225c335884f12220bac4324955998e0042488c66b109e1afc34286cd109915f60c3857d1521225e36b84d290cb1b6441c485d945200423dcc0a30f7121265a480108307060c0084815859e00422edc5db00211fbe047840e8fa719b43f746f187a21bc23c7c4d312a91da622d88488eaf12842d94055926e061c02a435f87a20d7a3a6c757102a1aca39ec87b0c6a)) (q (ReplayFast.packedGroup 6 0x1b440cb87ff0f021fdc40488010e8e1fd43aa893b0ade0a0c09580b7032221bc096813303ba247446d88f70fc6009c16488d702562564076880a83bb020c1058947013e054444681970fee25ac49d865f025623944178497015615c45ec41918416251c368823e813f027c46b8191111a095c4a58aeb0f6a1a820c8c0b703ba24742f287e3050623dc013820b128e065c40080830256064404f88d70af21ffc3c082c90c6e21bc099812d0fee20243fa875512b203b423542dd81162d62076c2b311ae197c09588e5105e08ac1168057079a1d7416e853b062e22fc1748aeb0cfa0f5c27d84df08da1bac34d80ed09320a2c0ea8bc28c6f027c2cbcbed11ad027e0ee891d0bca23dc0c8820b128e020c140813510de0544446819710021d1c1a1809f0822196c1f58ded0a6606140b68a2e8593114c10284ff064634a20eec20b128e00b4164849703ba0b2401688d70322082c4a38083025623dc5ec83d10b0e02ac4b587f70ea2223412b874115890b26164886e881313fc27d84cd08cd0b26016823f910e235a0c8c083090e0b2446b8409123a165c0c881dd82a222342bc80270892082c4a381970fee25ac32f8ae90fea1f2c4008283010620bc30a812d026602ac048846b07f61914327863703ba083411f46378df2009c061822d0a49165e2cb8409123a1124105894701060b2446b8151111a065c3fb865f11ee221c488886f0b5e176c04887ea8b2f102448e820b128e020c16488d702a222340cb87f712d6295c2cb88f707a2221c43780ab1252116415f45978456102448e84490416251c0a8888d032e200414180270af211ae0a88b5d1119102641285110b96061c299840904d901f603e8aea859300b409a85971239082e30a820b123a0b24235420b8106082c4378137026a04ec46b84ab14b10ede05381a381160302041c151111a020c30a86cf128e0b2448e86db0c6e235a041c7a1128e1b4446b80830a7622fa041c151111a1e844a381970fee20244f888010df21a640d1886f0566197c041867d11f224ec2e1869b090e126424783b691f31e844a38151111a065c40086f9010602dc2f288f70fc6253404489b8876f0fc4472882f0ade05d45838b5f0a420edc191876d040a24a421e832b0642022c4a647a18d32068c437808302a2223414188e5105e04ec54b87a1095623e43c988ed117e296449d85af0bba173414f88d702ea326423683eb12c61f24212496384661d9c3a58309161607d40f882d905ae0efc02281d508391a660418699128e254609d881511d91a664aa89e88347020c1058947198227a2041c91d005a235c0418191910e21ba041c151111a18541648947032e1fdc4f8896b10021cbc37c87f50f96112433182830122125c0d28aab173a031c06083fb07f224a447b801f0c8a193c191845907a206441bf83770ac6161c1a3893b0a7a06340d1808314961a64079494b84ae162463d89aa8bcb117c1e88587066e358441485e514d232641ab85d914b50b86170815d13c524fe159843487571a1c4b141bf82b61ecc52b8895075606fa48fc2b50339238628a8950914311d41434893909a00b448d45658aca309a444c83b005a23a23f6c4cf10f91f163c9893f1b111eae02c89ac863f0bac4e3831f0d811d063a083168ea702f444442858122023c14280030ea51e5e2f1878f895e28223a4c49f16cd1c6e2ab856702ee005a377c56f064e1114377470187c6023c1fd469d957a24e20c7c18f04d117be2f789148c2f20542f045f1830209ba2f7c71b119d175634385d48bdb2054166ca89082e1a1c16686a688170e9c1d4840a840320542ef4011840200420efc1df0f890d6e0ef835a8bcf380c00845e18c2e00420c2c185002105de0bb8010867f077c19f45df9b0200422eaca13002107760ee80108ba7077c3a442a583be0a9209cc1df0271173e6e3801082f305e400841db83be076a2bec7ab002110fe64e8010875b2c74008423d83be08f2111c1df0445090e1218010861f283400842d3943a0042167ca15002107e60fc8010859b175400842c18ba6004215cc1df0be1097e0ef85ec809b0134008425d83be0972127c1df04bd07660ef81d88407080c008424d8bce004211cc1df05a5083e2e7801083fb178400841fb8bbe00420fbc1fd0021063e15c801083030604008416f83f600420a0c24d00210456166801080c70b0400840179232005c4258063022a0504222843311e624945588a87138227b20a0c84b022a250c5938d3711a602f40ad824f0f2e00444c482eb175a2ec4492889504320a7c16182b510d622ec24b867d1aae19bc05e8889126e2cfc56c8175194631b444e88f306461e9c231843e80df01bc00841158d9e250a07ec50f0af9018e03188d3002e03f2073c96b13e20fec3278b5e80c71b6c02ac055002e212c48c854111a6018c365894480c7018c16780e714121fb44a540e78a82234c05e8063059e004411c888904fe259433186a30f1e24940738ae502b2355c49b8b3f0bda05d41d088a116ad039e05e8239111209fc4b28663071a2dcc2cf8519167e1aec0ba80e680c702f4444854111a609fc4b286630e021aa44a5849f0ba2167c28c8063167e247c35d823902ea2494073c4c116ad015600b884b123202f402a81150282234c162818f02b61c0418c821b1a12039c34386890d3a) (ReplayFast.packedGroup 6 0x6fe368888a82e3159c3a9856d0aae155417d8170837b127c5da88750d9606ae13e802482e321d443c81710cb21a1c4b28689035621f419c85dd096a0cd20b8c87510f21b2c0b8802507a229c45f488030bba1c520b8c87902e200943b581938db621d20b8c6cb157a21d20b4c5dd0fd9054628085030a9d053e0a780d2827f13fc64a8040812b025406940cb893e0c12041c4ad01a500960b8808302a2032c01288d681971504041c84f0106251454780830196092c1628a59027e228c64c89a3093d032e0a8888d1276072447b81710326235c1628169019606fc037884f050617543548cb7037a32640698ab3093d06fe0a8888d127605d40b881690196072447b8445064e064c46b82c50ade1aa435384870b5e14843e386f707f202244dd416982e2054448e81bf02d2213a0dfc1710326235c1628083134604ec4764171928e27a40a8888d037e05c448e41bf928e2c9c041884f0d9e1da423081be83930544446893b0ade064c46b81c902ea082c0698397123a12944a385c30ea20acc3fb89f1113a2c9c3678d63090e138622f8585118912961cb891d0326235c16288ff094a213c04189a2894b0e5c4e4891c872f064c46b8151111a2af40b8420b8326165a0e4c95511ad05560aa80d28327064c4278083159d064e0a8802483232fb40694171928e1d443fb8b270d9e020c443884f01a6056c24b81911276020c4034169804a1a7a0a5c5bd02ea20043fb874713e215ac5e88b071322289c0c9413f849632da069c17110a20e5c437814b10d60724433816901a620043a3820b027e21845d681890ad613821cbc14b0d8e21aa0a5c20b05f6052c4368b8710da04fc43083970d4e1aa42e684a4872f21b409f88610d0e36e42528d8e829717940a586cf041604fc430886d072e129439143978416173452743758b1a248a0a5c20b06ea0e5c0a58850872f0bac4ee414b84161c5c1cb84cf10be0f2c26981c910ce19840b480d30fee27c42f08be10cae1ad42d781fd1b3e066c0a545e184160dd417589aa872f0dd410582eb143226aa1bac20b05d60724433816901a61fdc4f8825104ae295c42884d714661b044368d630c090b861708902839318dc4dc4169841604fc43081c902d221441418831013626ec53041698392082c17d813f10c205a45c38a608393082c0e4886f072e214463482eb1356095c1ba43978416072443785e1027e21840cf82831062026c0ad877705d62eb40668317043201cc12741c9872e07222f0c20b027e2184270cbb90bc10e5e09f886104160b140b48851137a0a0c418420b90ae28b442b86db072e219c330820b0a0619b442b813f10c21b4436c886d10d613843428a090dd61a6443184cf0f86118422f883110b60a043c385f50d751bae4c5845306d60d5234cca090b9a2a6231bc13f014621821c3c38708350e5e1cb88568b93028c41a4397827e1b4436d86d90d9621b443584e1180d082e42b86d910d604fc43086d110da1b6c365813b0f2621bc2ee85cd072e2fa20b8c13f0e3a218209fc20b10da1b3431b8857005a20c40b8886b0b922144365813f10dd18de2e4885110d6095c0b888428b9321ac105886d02e2172413f828310ae20c452e825b02ae2d0c2f2c6c310dd172643585c90bca219c0b8850f041621b4361886f0c0a22b41758a6f158e1a3c42f45e58b92034c3fb89f110d6082c43681710ade1b3c361886f0c0a0bac2f28a6f158e1b045cd81750b861a3c26b86430bee217c52b885b0b0232c22e4c5c910ad17963028a6f158e1b04347885f09ae07f41e585e68b93082c368886c8a5f2ac41a944c58b8a1ba2105c20b170e00b441884c504fe374a262c20b170e00b44188dd304162e1c016883101a620043a387f50f4a05c4365886f12ca1a5426282330a5e355c433856f0362062413c8a87014a218c5cb86d909822fa4435452f82da266219ec6810f61088632486830a5e148a105c20b005a2f1c4184197828216d20b8c17110ae1b2c437802d106219b440c85c9032e21442b1827f01a61fdc4b5822110b60d54222895f10c60cf46ab8866832f05c442b802d032d17260b88a6288d708c4463422182e2215c235886d12ca1b2c4378221005a20c43318463125e218c1ab843307be17242f2805f16a20f4c0b28b3109fd179617a89790d7e133c2d9885f078e13fa2e4c9810db20bd4624886a8b3b10cc11087f712d61fd43d2866311be142c4b68c030d7e09cc2608d448a171fdc4b587f50f4a237c02f44cb80b2237a235c17112c10e1e08984ca82e32af443686c302e108fe15f8a5682e32af4436886f0d9e2af443686cd10d605c45dc82eb120505c655e886d0d9a21ac0b88831070e034c3fb89f110021d1c55e886d0e2e0bac5d68189047e21442b18d6310ce11ac52b84d70b3911ae18b89ab09de28642ec8397899e217a1c3cabd10da0a0c428823f84ae0bac5034171957a21b4366877710d500063fb89f112d61fd43e587fd0caa2dfc4c88261031605c41f08969072e142c00085c9070e1f6a105cabd10ad07ee1148980832f070c41840ed83f6205435386870276212436484168107020c1058a408107020c1058947013e054444686d111ae065c3fb893b025603b42438887032107760ba85c3056622720c8c56f0a76256452a81750b862272076c0830416251c04f8151111a))) (q (q (ReplayFast.packedGroup 6 0x18c43098537044e09ea25ac011082e1a9432c86ab05a22a042768373023212d2262c3cb0bba004420b838309ee047425aca6b0e16057a057c011004a0e2c2ca85cd0d0e2a8402486cb015e230c2c8819f01da1a943538487170e072404889db039512be4ea8307898e1cca057c011004a0eac6ea83550d96230c057887501da0c1c36a8494860f173400880250d96111440f88c107561a1c2ca80ed0d4a1a9c09c8487053e22a45c38b3b14220f7c04482cf88de232a057c011004a1114193881f1182140c33086870b9a165433584af059e18d431682470bea1a943538487053e22a45c38a11011202440e580af060e232a057c98108b602ba257c3270cc21a1c2e684b50c5e29ac35283c1088a121c27884e7095e232c1ef8349192112d61eb83c10022009422283270a061a1c2e6866b0bea180c61a805f0692232c26a86a509e212be059842a87571b2c467420b841617341d544a596661fdc281855b00022f4c262449582ea32e2240c09115f5110e301895a886b261c27a8bd4874b056c18c43a3864e0ca4240439787a21604401436b8a0a16dc28f433581222e02171c28d14160744326420b9b760b141d1838e80231a140088a5905c61774105892a85c7293c008c2e30f1e0042187c875005a21fa17fc557058d0b8e2ee80118022082c342838f099e127c0b1894e858f19b43308c648023082c00884cf1b7600442728a0880231a1400883d7129d099628185590cd20c9c5b040118d0a1afc3428be904161a5430a896d00b60b8c14a84fb02b2082400888c9058e270a008c2f107e21a145f4826504160a5402c8615002228242d78ba105fe0fb4072852a85ff016c1ab84670f5625da171c96d04160b8c01681cb02b2105c27d42e384160b8c3f9804885c71a145f4820b0bba0e3c163c68500920fac51d4295893e12bc5b3426584161a145d287970e91082e342860104161aea11ec8891185082e34285cd0c020b8c26b820b14ca18c438c8a6b00be01cc2f484e5047a21a42d683570a2216441bb8013181108f626b86010b9a082c31887190bce2a540ec420b8b9a139c50441c9853e230440f88a91422233a0d2c7051195064e075875682e308cc11e88d28143028406941699682034a064c9b50133026443a82c51116110c017c09910ea0b1444586c3004a1b3c064802f1432261c1d28040805f026443a82c511161b0c01286cf019200bc43f84d714ae24144ff84cf0cb21a3435b887d062e102c277410b86922d2a064c09910ea0b1444586cd0ea6026443a8193058a222c06484950a82092450c84ed1685032604c887503260b1444586c3004a0bac5d68bab0336227c4d54099805e21fc36d81bf0416042c017887f0db606fc04c820b0956255c44286610052032443c86cb004a04ec3758a3b0f261f0c44083dd04c9032627e87c48133082c36d802f10fe114c440866f08be21e40df84ab013200a44ab888502e2198433a87f50f4a042c28187870d9600942fa813b1476032435d410b8d96009409d879317d217340b44099805e21fc04c844b10f210bc21b888107d2113c419809b1a410266368888b085e00bc43f84ab0216220421c843d10f20264419410b805e21fc21786d1111612ac4a0883308a221e41b581c8813f222c3688874805f027c0858881005a20cc0178d668217027c36d810a821f198c219866f0cea1fdc4f8896b064e0b1c0d787ef0a45042e087888b013e1b2c0128965086619bc01688330052198c0d286d90ea6042c44281710cea19bc2ce898102b2300c17f41a5821e222c16880d3013e00b4419830f0cc610cc3378029082a1b2c01283350cea1fdc4f8896b072e21e2085c09f0d9600942eb810b0f2e127c14a887c821f1b4404fc29f10ea0b1403182c3056a222c06988730cfa12942248091096a105433781a518ee10d437e87990b5e221436186cf0f4a027c087887906a620741a48a2315b5043e488810f049215065a78bac896b1b3c24a888109a60bac5d686c1044e320c4d5825b0885129643a82c511161b3c252433586a60cd2252c83310ea0b1444584a5092912b652b8894894b0b143bb86fc874b0f5c50f83170c4a0e92221c6cd0ea5064e367888b058a064a182c6cf111506f641382c6805f1b2c01781bd060a22020dec025037a21fc331842f0052105433786db08c621e41a98335088619d224ac6c3004900be069890b037d00a601782fb0daa0c14014887f05f61b5401781bd8db61182014c881005e0bec36a86cb004a1b6436d86d10ea6118c44588790d0a15f424a8885064e00a45f481bd09ca35ec5044495804a301c3cb84e5093e2f2c43e44438fee25ac4f8830f072f0f7c40d8877064e1ce416383f7148a023c24a84970b62222c207857c866b21e42b688f10ae6221440e8752861f355c44243058db6116a017c2fb0daa025c017427d886622d2017c2fb0daa00bc13e8d5f01b626e444088850d9600941828879061e21fc1368d9b1aee00a436d86590646260420982f509d21afa187c2fb0daa357c440830510f200bc4dc888518fe0c9c0b68029061e06fa182c26d05f61b5401789b91abe0d5c13e86db1a0a0054221427d85f61b54003899884171b643a9402f85f61b540178daf03922b9436d8158805f0bec36a802f15ca07263658024805f0bec01786d4827f181409f417182e2) (ReplayFast.packedGroup 6 0x1efc4f887550f4a1f2c3fb867505061b54388897b06921f4c2fc86af0d6205340f48a82815f05b44df403f805e127c0e5803f07d6220a01fc1cb005e1a2424f86a50b5e08bc069879101da010c008802512ae11b41d586cb0092230440f80af033e046c465803f02da05cc16f88c30ada043c2c18df2821f140c4b78285021d046e26683ed08b6121427c811701c900fe057802f093e1a2435488a9053e1a942d7822f01a603b4021846d1196046c461852d06ae00fa08dc81f118215b4077403f8b060f44296803f0c6615240e640af805e1a2424f86a50b5e1aa40768043002200943358957013204e405785f711860f4423184ff09ee260426688cb0866156c2c088d0815f0044012802f093e1a2435480990ade03b44ab81391152207c460829f0d4a16bc11780d30cd611b408d80af0722204c46580ef0866230c23184f7098211ec21287bf0f4a292405289f881df0f7c3308327088a14843e487c70e961bdc4f38da307ee023c07781f303a60754374411b8ade207c460866107820f444618327088a14843e487c70e961e0437b8369035a07c40fa81d303aa011410986e901de0f8c64340af89fe13ec217846308b6130423d88c31196109419387bf0f8e1e9437b8a4913ce02940448d3f01a1010e00880250cd600bc24f89570d12010c07687910d4a1aa42d7861f0c5618a427f84fb085e130426884cd14d6026408d81cb08c2118c1d586cb009233fc33081751196230c05783270432148417c87bf0f4a2bdc13b411b805e127c34486a900861a9431584fb09a229ac04c84cd09fe10bc314861f0b5e03b41158011004a19ac4ab80b70506046c46d842119fe1b2c4678977027219846a0855082370a0c05b84fb099a130427f842f0cd60eac02484090cc215bc2ad86cb0a360d6459988c1103e232c33f87f50fee0f7c3d286550699010e017849f0d121aa403b89fb005e1a241178043188e057a021c02f0d12127c35286290c56187c2d780ed13f6004401289571302091c10c8099008613dc260847b099a046c04d89ea823719ac1d586cb009219842b78175119610cc0578a7f068e30dc3d380cf93e21092057c8cb07be0d4c4618551064e308a021c0cf04e500be057804300ee27ec017811184ea09dc0cd8a4c820f01740af4043815e00441058d8900861e4c32b84ab15420f2c0e0802f09fe13ec229842109be017402c854f04ba2122057c02f041636240218aa1079618d431885450f261a2c05782750236109a057c0111b12010c255802f15420f2c31a86310a8a13fc27d8453071231bc26f4043802200941058043075600bc057838f082e0f2c02486cb020e072c08886350c621514303898109f60ec402f812704f1044600880250416010c1d580af071e105c02486cb020e072c352865701da0f2c01781c30222181c10d82190c5a154c2c0852e822326041d8825c820f1aac16880d3041603b41e58043005e02dc2248091020e230c2b68327037a160c31a814714d60e1408841bd82721b5437d4147841602dc076802f00ee057c02e811916060972083c20b01da0f2c01780110b0218b431a8607020e1164088825d00b201dc47d4111802200bc0888389159904464fd8acc820f0f2c5188382815f1a1c3528011004a082c021802f00921b2c34383ab0d4e02bc2c1820b0d0e1a9c25980d3090e0044012802f072e230c22283270ada207c46085ff172a198433580ed057a076410b8631078213d427880e10ef61fdc1b48675003e36bc36a40e1888a25ac4f881bc815f00bc2ff8b950c5e085c0fc82bd03b1010e0ff802f805e175c12586a7041600440128957082e144425584870cd6331402480990cc61b2c2b1804311960cc438686d508922ccc3fb896b0cba0f7444840438ac6355c25980d3090e1c3436a8a3c805f004405783d1005e12ac46d845f056213dc43d8110805f03b405783d100220094105866b0d2a18541d580490d96230440f8ba1005e0e3c20b8a810d561a942c688a9170e19dc04c81390086072c231838309ee051c0ac881309bd010e2ab866108920a0c59982c70fea1fdc2db896b066a1292017c011004a0124365881f11820eac28185570cc203b433586950c2a165434386a50d4e121c4548b870cfe0a6c05b844901c2232c021802f0daa2ccc25287f50fee25ac19a404388b20244353829f0d4a121c1e88011004a16d42c68a6b0c5a041c2fa84d514fe01041a3812b0a721f543e6875b0e5e25ac07c88911b6a0114021865314da0b6c24140e1812219fc40f88c10a06198433583df15f61e643cf899712e6098c13084af08460384183429b83960a6c29684c506ad0a6e0e58463002200941d580490d961a1c352848701da0f4414d81cb08c62ac454389ed044a12d214dc1390cc20d5c465829b064600d41bb429b87be10cc1fb89fd053512be1ef867f065212bc1d144c588c616d41238a6b096b13543784423903e230428185570cc20a6c207851c838313f43c940af84160044057838f0bba108c02487930cb20f2c5408591082e1aac16881c10c62184c02d805d096a250422984c4896b082c0088bd708c2057c47d41c1838226fa211c20b00220094057838f0bba0f2c5408591082e1aac1f886cb05a2108c20a81c308ce1312211c5dd0022105c35582d10796232c0e184c5096a13ec26a842314d6)) (q (ReplayFast.packedGroup 6 0x1bea1e7c5dd079e18c208fc127023d128e251890914ed15962c089228ab3234c01f88d48aa312945ef442987d2114c13184288a9f1b3436188d3094a151e2c088aa844b0f441eb83cb06a6017c5b3822515090d961a4843b06c9150e24e89ea8a830b041bb453783ae1352298c0950106104a297c48316cd14b62fa84bb89820092223c71d009106b625d81ac8213111c0138109155500d601a809301b514ae28984cf004a154c13183528a3f130426b43e785ea2d3a1bbc02507ce135a0d6c1ad16cd02e62de878b0f8e1e04193855f088e0d24600837701720d9228dc4c104c6314446543778b7a0dda28cc2f500bd143617b84d68a1717d4012450785fa13ec282c4b116cd0bf60a984a109f50ad62c683d100be29ac17e803d056a166217eca6b0b1a0ad417e44fd94d6379a277c20f0bcd137e25784d48473117c2758631047218d225ec5f5094a140c1ea42398b221292075c0eb04710586075816082bf03ac25e40ff81d6057a072c0eb01c9034e07f80d2822b045406941438286034a0a9c15301a512ce25980d2896312c406944a18942034a026c04d01a5027604e80d281f703ec06942c38586034a049c09301a512ee25d80d289b71ab430944d98d5a137a012c6bb0049135e35f802489ab1af401244d38d820092268c4d70049133e3058024899b183401242f385e60092177c2ef00490bb6176802485eb0bd401242f785ee0092263c4d90049131626d8024896b183c01242e585ca0092175c2eb004912be3048024894f180401244a58c0a0092245c6b90049120e347802488a31a3401244318d220092213c2a714210b8e15382e288472604285434d9a9a0d3205dc66901751086332857081cf19a4073413f8c4204fa20bc6691831042e15989f2814f19cc0854087814e021a204c6610a610f563398786878f10c42b443b18cce1faa120c57904810b1e15182c681f3124407c420b8d02082a1d5c6730ac90e963348da28747143c456439788c61bc21c8c2eb0a850e263348c86870b11444a6414d8cde05321bbc43116a505ae336816a86eb0a0c49e436d8506365212cc25906e90cf612b85b4863f118c3cd430788c6244a17cc57b0ec50bc6333848a808f096402342d78d0e0b5a0e0c511038106f628b81bc85c3161c6ef411788a2045a014c27f00510b7e0cf88550da90b66318862d14d61642132c8d51196233c46183df1baa10cc193834904ca0d8c3bd869718a50b5e2e88d6a85a311844064055807e0152104c20901a50b1e16c8916846308c416b83088583133c012401185f61b4436c86db1272004449b40f393aa03ca15dc27514be09da15ac3cb18b90ac639681b081f3024409b80f885370aec069428585a2034a138c6d9002d075e1788024820f20a422f83370b0e29a41c781d70cb6041a131c4d3004908be12b83a4828b00941758bad13122cac0a28939063e089c695831714ae1b4c49b41a782ea141c0e9826113221c4c0d381f0842f0ed4241897503aa098c5b6421393a218b20acc3270862275a01dc4630075041608280d2807700ec0ac80da841716dc39a41ff95d60c2c1eb863483f31164266804083e70f5469641cd856a2c6a0e0c2c1030906f628c8ca1128506be44380d2835b129c06941938326034a0d4c57919ce051e01f88f482430ad41704117889e2eec0a38117093a0e3c05b87dd07d20484012898b0d1a0d54289865c8243048436188f4828f02dc3ee8bbb085e30ea090cbbb016e1f7422781a8822f113c05b87dd085e2eec1f4810f89522f5a083c4a906d9040e24e80e989520e3a065c4f7078e0e3a059c89311a902be26689a68087112445b403f930a0042017c689093e2962008c02f093e1a241178791002213341f68485020600fc021811701660484065827b08b20d542a340438f22039201fc42d01660392008c03f016e00bc344849f0d4a16bc11780d30d5203b400880250cd6255c23680af0756012436588a9119619fc07484c111fa04ac02183df103e02442248661016e026436a81390ade2ccc22e898f0fea200419e86f9076e0e8a021c02f0d12127c01f80b701d2130405788fd0e12255c008802500921b2c465822f01a602441d586a50b5e010c58185570a0625bc08340e9815e00bc24f89570022009402486cb11961a2401f822f01a602441d580b7008603a447e810f0daa1c24581850d020f230c1e88106821f00fc05b80af005e127c4ab8011004a012436586890d5222a446580e911fa04ac1ef867f103e08bc069809108920eac33086a50b5e03b4021866b08da06bc5aa88c3014a029c1e88107013204e42b786fb16660ca43fa8321131e265a083c58d16062c3c411810681d300440178689093e255c01280ed0d521a942d7803f015e0eac02486cb08f6043c2688791008603a42aa85570ada2b34461842702370f4431940e9802200bc344849f12ae009407686a90d4a16bc01f80af0756012436588cb08f6043c268822f01a6024422480430cd60e3407487a7186e29241a380a502a22c0c4b788c307a2163441186330a6e33ea074c96b13e21ce421280e91185043e05b80250cd6026436a81390ade2ccc067c0cf0fed02be01f802f093e1a2435486a50b5e03b4008895707d609c401283ab004a1b2c0128661016e1f741f5829f0cd61a2446088a91196230c2b680af084a) (q (ReplayFast.packedGroup 6 0x375423a88cb110207340f188b3055619f44ae4325810600fc6ad83a9057216542d1859f01e2059c192819d00fa21d2192c66f082a0acc01f83a90572356c01884871baa0c9442282ab1186078c43c43258a0616542d787f50fee1e944f888090a3a36c434d864b0cfa19ec1b88325070f073446143258cde10e41a48325070e0a5a078c0310b5e00fc30a80f082cf00fc1d482b90b3e168c2ca8d5b006216bc30a86d101e323d4445819d06aa140c23a8927087203c41ea82ff02ce08442fd85a50fc111d61318a8c880f0674440840584c600920e6c2e50399088e23b847302fe00920fcc20d061607e4111424989d2181c4c341f98b960ea40bf81f901ee2e4426941f984a205fc2e580310752121c01f83d1038e08342c380490c6609244c38479097e11cc0fc839709a6240c3618099109a249c2b18a3c86170f440bf84050b0e18cc1858982880b0834111c3a9007e1014143420d82fe094410682228803213449c8927087a156a111c45f07a218cc52b82bf06ae243a106c45f07a218a41118041062e04a4304849d041a0fa426c4223820e12740bf81c704a200c41d484e902b60574111835b841e0e3a111c5af007e0ae42d185a115d600fc48184d301321b0c42689390ab610f46098926841b03dc22f8de481ef03dc106849d0bd1083607b81e304ce16144be825100620ea42d7803f0c2a12fc36181bd127223d43b4855b0872249a0f1c97d0752095c111803f071a174c11785891be503de361803f006209441068049093a020c1ad8671075216bc30a884d105a238c0de893911ea2ea4445843f022e356c6ea850305fe24b42ca81730fea20043fb81210eaa1cbc4f888bd0a3a0c944ea803f024227bc0b6848704da182c04482d501ee078c145435b8b5e1854361884d037a24e421f81170ab508361288031007e18541f8831906b610042038671090e198c33a86c30fea20043fb884d037a23d43e586f912d61284574809107760fec327888b004e04245ce80c30a4a08345ae440784ae05f462f83fc8803094401f86c30ac223d21adc2511baa0fc46b7831904a219c401885af007e19d436187f70b2624e2128c3a9007e01f4128838d08010946128857b075200fc15c828686332eec222883a84a301f40bf83a9007e0c64319825106b610162e98401897e06ba1adc17f063218cc12883a9007e172c0c3857f06b50c6631584f507ae2dd2155cd5b0fba19d203ec5990b42168c32e8c13080e1014200826d000e00341bf80cd06a6271453a819b0c52189c4c3807d135507de4c0831882ff00fc15585e108ea02cc01882ab0bc2012423a83a90b3e0e3c25081f702fe11244ce417f807e180c4ce84a50cda167c01f82b90c3e16bc016809107621fdc5998aa30ac6230c0bf88748c07219401687f088eb11d42f7c229139511d62f7859f007e0ea40fb82b9071e11d423b84db144117be30f86088bc3167c2ccc3a912650aae2cf83a9055624cc02442ab8752167c23c83f1075200fc2f081f783ee0a1e031898283ef176c1558287013627240fb826c850f0a1c2ed82ab007e356c30e859f00620ea42d780490d9612bc25289810cda0c643688939087e155c2398675072e1fdc2c9ccbd11e911e6250838e863310bc5c88040850f176c2cf83a9050d0aae01f8d5b0b3e00c41d485af090e0e3c2398477093a128402485ef063220e446a86c3094a135c336855703ae2ccc45387f7055619f464043198da2224a117c17d0572294a0aac15505860c62111c03f044608ba1c0c2ef05da017a111c2c30b2612fa0e3c58d07a2273a0cec583004a13542738129119905062be81ab071d00c60ce83a9007e180c01888590c1a050430f8381057100c6309803f0b3200c43078603033a0ea431b85db0b960e3c23b8479094209a407586210b96176c2c4861f038e088c0ca829d09b6075a31bc19d0cda184c01f85990062183c30183a90b5e18dc2ab864d071e0ae423b849d0282012431085f50c36071c0ca846909b61f344f884d70f160bdc6d3823c8c9b00fc30785a30b3e188231bc8470502233a310c6c30049184e0ce803f0c0611cc1d4826d0e3a12fc04e460f9b2e2352018c6030b320674371860b15d60c341eb80308c1b160c0cc81c68063095c018800b04d9182e12b8a428c130bac18b89ab09d2181e25784d28c0b12fc161460382f60672300c20f087e1b445b34599838606762cc86030bc903ee0ce815b007e0bac57582e907ae010423984d91abe03ec30084be8c07056c2f484610c021ecc256460188c2056c68a8aea8bd30ea401f897d04ce17862f084be8bcb00a41d485e50bb6083c143cb6708ee11d401f88d50d860a1c0d545e58b3200a443a85e5007e235436185dd875200fc2f08b670b46167c2ee89b48bcb00fc46a83a9090e1284041809316ce012423785cb0b46167c10788cb119e10cc2b786c311aa1354012812903ae0bd415288a700be19f401d8ca31185178601f8d570ba5177626a81d701d5099e0ad82c312060c641338a568b3316642cbc5970da916662cc847708e600fc42686d50d8616722eacaeb05ce0c2c1eb84db0c65167617584d68b330ea41c7859f0b4600fc36a8597109a1b0c2b5437f87a216041bf45978506161604c898284cf024c56b82668afb120c228838e8ae31cfc0d8456b85d613522b4c32702ea) (ReplayFast.packedGroup 6 0xba418b417f807e0fc40bf838b071a12fc0c58463035e02ca0c5c03f07e205fc1c5838d097e0f4407080e3031629fc1ab81af007e06720c5c3f107a200fc0c58357035e067646a80b30d96053c1318040831700fc2c6888b0a06155c336818b02ea0f4433086cb046606742df8674831706bc46a417f87a20384281803f0aae19b433080e3090e064c0bf819d0cea1fd43fb87cb12d6062c2fa87d3068e06c453f858d0c46222c0ba85bf0466182446a41b188c611644268481124d062e24380e302fe067401f86610326038433685570cea1fdc4b5870113e21fd43e583d10a06238c41686150c5a18c42c6822b111605d42ad8b07132617140c5818d0dd21b846da87df012217ec42687d308c60d1c2df419d87a200fc2248433109a249c1318397095e18c410d84d282ff064c1e880e1007e038c24386cb11aa0cf40bf84490866213418f892682ff222c0ba86cb11aa155c336866111c620b42ad86750b6e17143fa87f712d61c040bf86310456295c4c981890316091429d86e9109a0cd445e417f8bde136a070c03f0cc2238c41680e3090e05fc48d819d094a17fc33586cb11aa064c07088f507a2160441e833d0c6a249c445822b086615bc0ba86750776200404480910e8e21340dc801f111d0386330856d088a03844ef419d807e05fc48d86610a2e238c41680e3090e0674335854711ea059c2b68445064e19d43fb896b13e20fdc1fc83e107c6103c1fa419d807e05fc48d866111c620b407184870a8e23d42b68445064e03c44938263080a134c2418451071e16cc1cf8b1f01c218b411589fb0e7e160c020888b08b605d41b6884c82ff038c01f84a9093a2ea42ff851302fe114426a85ad088614dc0ec417f807e12a424e8ba90bfe038c36588d503c600fc07184a9093a2ea42ff854711ea15b436588d50cd619840d8884d033a200433a843902fd06fe11f8630833b17fc2a38747033a08ac31883d7037d06c601f84a9093a2ea433580e30bfe151c47a81750a2624b44008747033a226c11581890c620f0427881b10aa5078e445858313a506fe5758894836323d4330834706a61c1c1f484b9109906760ba803f0ade23d40d8818906da2134542876906a5038e07b803f006206740fc80e2833b1b2c46a417f8ed2249a07bc6c30061038e01886c3006200fc36580f711a901fe0168048806305fc1d480310afa1012018c07f0061027e26983d1007e15542b1863304360e5c05986d110ea0bdc27e4031807e00c449381e300fa0c2c07184d309a2295a018cded00fa0f4439d819d0c6600c412d8a5707021344269403180fa0f4410785a3007e00c42d7809f037e0d5c0fb840108c60094106837d09a22d420fbc563033e00fc6ad85af0da225dc2ee8222837f01f41e88633045616842d1803f0a9a00940c4821909ca134402f807306fe0c8c0df856f12721b4446741bf841e00c42d7803f037e24e40ba82b0837f083c2d1803f006216bc24381bf0a6e0a920dfc19f0da2233c09c889d0ae1027e03e803f07a2027c27e84d10049067639d820f007e37b403e80310b5e16042c681f7033a25dc0df86d10801067603e858106ae18a439d85a307a2118c012820d09d213440ce805e844701f4231835707a200c42438083029e0124020843309a203c41918d6d041b0bd426a41f78c52038a0cec7bd001e35b2086c98705da0922071c07d075200fc185820d0492181418a407d80fa088c6f6407f88e611dc012407d82fe0ea403f857d00fa2454477803f090e16bc018816701c6111401f8d5b00621014490866f0cea1fd43d2810d09763142086c6d104a2233a071c07f0752375467f857d033a221203fc3a900fe37542b68cff094a15f40ce887880ff00fc03e83a905ca0e3425f820f0b2a356c01882ab03ee15f40bf840511d619bc33a87f710121ffc3fa848711d203c41dd85af02ce01fc17f889d04a2267a03fc7a50652101447583df104223640b980250982106403f86e90dce19ec398872b0d36043415480e285cb0ea42be817f071e11cc01241f7875215f44748433063223ac202859f0c3a12bc0fb42ab807e01f46ad82ab088a0122155c0310b5e121c0e686750fee0aac1938048855716bc24387cf00910736321864500920c9c20b41679ab623d449c891b0ada111419387cf0fee19d43218645082d03c633783df13b219d203ec03f1ab600c41d485af093a03c467f807d11ea2ea421f89390b46167c0ba8405124e19bc21c855b0cea14ac3fa88010fee00940c487a50e8e27c426081b516be14841ae8aae80fb03c4041803f0752121c0b382b9056601f4155835508ea2484368844d039a232a155c03f07520ae42cf85a3004a098c12881e38da2232a03ec03f0752059c15c8083056603c467f8d5b0062121c33781e3055607743fb86d10cea10e403e88c2855700fc1d481670572121c01880f101060acc0f186d100fa233a0f1cd5b0b5e078c47788450fee1b4440488cf0d36073633e81cd06e1078e2d7844d0ab61b4433e8439070e0dc20b3c49d07520d6a078c49d07520d6c041803f1ab600c41d485af090e0ae42d1859f01e224e444288ef056606741aa8475124221143fb86d11012233c34d864b0cfa0a5c1b884c105ca134a078c03f07520ae42cf85a30b2a020c6ad80310b5e121c0b380f105660c9420383550cda))))) (q (q (q (ReplayFast.packedGroup 6 0x249c33781e3146a23d2166c153001e004402686d1012a00b40248083059e117c05087fb059a34da167c02d0092020c050883504e223d409d82cd850a23b2138c2330db2078c337892482a7054c0bfc41911a9054e0078839002215bc330804d02ea170c1f1817f01060b341e888db08be050c0a984f700be098c2578271119625dc21e85810cea18cc11581cc859b20e41f1817f0106170c2b7866102ea230c08b855b094a028441a88cb06a619bc49688010fee1d1c4f8889b0a4e2d7a0bfc6150b8615bc3308175009211242ad84a502fe230c1e885810c6608ac0e68b330cde232c22c82631341073640088a50fed05fe2e184490ab615bc3308175004e0c9c2fb85210c8619bc0e687c90f8e2d8c24987470f020d3c01083690eea1e541e2409583962132026c00f009a10041f8802d03961b44059404d8832003c00888d507c6045404a804d02da05a608a8168809b20e4224804d11860f440bf814302a6090c02f84af0bce18cc2d782ff0b0105fe02688c307a215bc0bf88390892230427f84fb08b2130426888cb0cde0f7c59987f50fee1e943e589f1172e029415085af0bce153c2fa848b0a062e62150c66f0ade198417f8991069901362b7817f10721124460881f064e32e437d84a501120234026814302a6017c1388b330bee1fdc2e0896b13e21bba138c66f1196098c0c9c2f509a5013608a804c82ff20e42248661090e128425880e3071e11442538405119603c419388c307a2179c26882f709a5048e16080e1895e13bc2f381fd16cd025602480a10be1003e167800f0832222a007c193059e053c0088271007e235411980e10092020c04a84610a6213fc27c800f07ae1344069805f05e6048a070c0e108c60f440bf84fe81c300fc0ba856f0cc223d424a8327088a038425282a108b6249c1a9866f166e264c3fb818913e228ac2a942a1807e13e41c182630582249c1a98ba90cde0a82138c419059e34dc46a4193859e064c21a888a83270b3c0a7813f009209c4166846307a213fc020819309a20b6a166c115012600446e1803f11ea11141938115012615bc330814f197212940268487032603c42288405124d09c616782cd07e209c221ac13b09661ebc35442cd91aa1ebc16644198276103e2598407850a1aa2167c6d1059d100609f804887eb10c429b42cf90ea041409c82cf0092118404a80830ff6053c36688d3070613e427f84d105820f5c5b3805f094e0832167c0110b86053c1f182cf1186118c1e884ff0082128425880e304c62d9c46584a70866156c2a342cf8b8617dc3378093059d0f8e36688d28357120c0d542f388620bcc26f43a98b0215946588250870f0bac57a898686fb134427d437187a216042a380f711b90dbe268839686db02c4214435b88a22c5c56643158702135a185c2c10b39051616282ba80230044467869d028a0c2a06cc0d909fd05163618315108e0d6c0088145119d0d6e1ad8011119e1d7c256435b80220bac467432589a61344256431f894a18cc65883d704a10c563618314861b04ac18689b301890c563678011119e0bac13a8315110a06544c3819d04ae0c2a18ac011119e0bac13b86cf016e067c18a831f04c6134405a431f8022233c1758275107e134a18ac011119e0bac13a819b130e067418a84d3094a0c2a18ac011119e134452b830a85770bac15d430b8d9a24da176c09b05d309b400a82d085cb075c13b42e385ea09d20edc1db04e9044617a811085b7129c2774105822a177a026c04d02090ac6049826a85570b5426a42a58d862354364803e84cf056c020421583a2063416d85f9045a0852128c3810afa06c2124c5790ad108fe2528024844713441de421b81c617aa0fcc26309ad07de2a5840506a5078e0138283125a1bcc405415794ba055c17580530367096c18b41b1894a13520cec2eb062d062e01c888b033a00ec3fb89f1036100ee0cf866303161854471882d0db219d446a82830d8e1b5c426815b05d6240413a82bb04ee0c5c45e8219053e018c16180a51b9e093c03d803b11ea06cc0df8d57127106fe33185bd02ea0c9c52280ee83671e7c4b981b19aae24c449c403b87be198c231803b060e13fc04484c1090e307c5cb419d8cd619bc1758ab1124d062e2b988f50aea222c2b389390aba143c2aa836f02fa280c2c780b2827f028408a85f0824f140c1ab85be81f7117c0418c4281b3038c020863108e6136424540d5807e121c445856f02ea062c0ad80fb07a2118c18f8041124e04fc0948127048a22543a180d501b20624115891b0112007c0d987451b3904fe2398a5709b2182207dc03f0316222c48f88bd04ce260c0ba856f0cc2145c471882d090e23d407d842f08c2116c48d8927064e0f7c59d83f714ba1e643cf806100b2096c3aa8973095a18242918b070a420b5433f86510b8a0b8a07dc15b01c61ecc52b84ad01f607fc58f85910a8a2a1c09f418b807e21342cb81b102fe062c48d83e9095212740ce8ba90b5231820d8c03f109a165c070866d111605d42b786610a2e038c47a8591022e125459b802712362004254849d0e8e2ea40dc822b130610d40ff8316833b00fc426859701c60f440c5845f037d062e0708357007e249c445817502fe246c254849d1752117c1e885030aae19b433080e3087a19d42df822b0c6210d4253804109b2) (ReplayFast.packedGroup 6 0x9c21d8b69129103662cd85fa811f17d41fa404d806201340064031805201240168031006b1b4404a4031805209fc0248029001a035c36c8055002e00c4131845b006a101432c8afc806b116c13184af094a2c841cb8354806300442b78669124e19bc219867510021d1c04788f508c60f4401a80d9006205d4119899303720624049c01f024e024a018c0310bcd0366219866f095e108a018c031087e0b0427b408f8ade10cc1ef86690cde19d43fb896b074a27c441683270e722914044808f0dca16c2032c8f50276205435386a9093e019206bc6d10051024e252858106fe22bc2a383a7057100ae17b805e805300a400686d500560136230809b1392150c13680d7015a332c0c08045093603aa022c43107ea075c0ed829c8057004400680290daa0cc4465856f1182207c024802b08662354100805502ea01146a48463114e230c153893113fa06fa022c055040216f409d80490662232c022802509ae08a417b898100be13e40208307090e0a541e088c3078e133a022c0490662232c219866f09820b041f78425009a1efa015c00d0092125c01486d5002215bc46583df08661b34469802b056607743d3804f1186024c231804481270e5c033c4af0325013e2e183271946192420b4045919610cc33784c109a2013c52488c3014a09dc1cd8278805700442b7800d0052012424b88cb0d9a234c21983df0cde1a5436a86610056019c23188c3064e0fdc3cc87a50f96024c022850306922cec0d0853c808b12940228025041e07f4297409389a20b04275851b094a179c0fe860080cf234c008866100ce13dc27c816307820f444c082650221019e26882c1009e230c1e8810501c22602027c4c1119610cc1ef866f0cc20c9c1fb8799009b1e9452480a5053100ae024849711961b34469843307be1b542f2802b08c61394461804504fa313c59d402b8092232c36688d300560114027804d1185013e1e88035072e12bc2f3404d84fa313c63f4045894a0094269848305ee08942f3402b89a2139c27482430bce036425784a5169e09d2014c011001a013446a813b007e234c2f681710052012425588ed053e22a401581cb0b9200442de81750ade1984460881f119625dc337843d03c619d43fa88010fee1e943a589f1161607c45af8b070a420e644c881d10c9e0cac1a6876d099100ae09d8029009223b4454829f09561e4c01f88d30bda16f40b881750ade1984460881f016e0db4230809b05a2232c2068323141e19bc1ee852112ce1efc3e489f10b2a167c3aa874b0e8e1fdc26a8b0b03ea07c40dc867505aa01140e984390056275437f8291083a1b843418daa805300fc46985ed0b7a05c40ba813b118200a40e584490aee156c461804f1196098c202835108b2135c267842b052a04940d5404f889205d42b780910df60ca42de855b0aee198433783bb1666123440087f70ffa1be44f8877f02962e7423f83c30c3100a601f88d30bda05c409d88c1103e02dc02788cb04c6116c202802909ae0a5411484cf1302125446182f710a5013e2de81750ade198433784330cea17dc2ad88010fee1ff43a3896b13e21dfc0dc8b071322013c23f86e1091a023c6da404f8dfe1f7c015804f00ce17f2026c011001a013441c8093009215bc330881f07c6047c465816f0cde10f42438499091e19d440087f70df227c40a783d111b604ac1db8321173601ac22f84f680d7236c1e8811d01fe0b040358153094e0e3c19c81fd075d053e00886610ade013441c800d012601241f1811f119610f433786750fee27c440086f902de123c40f88c3029e009c0ba85c3160e0b74290899109e5047e131842907d2114c0e7817f071e120c24e811f035713e40b180fe82ff1144253840482df0044006804d107215bc33088cb0cde10f433a87f703ba053a0a9c4ef04a60e3a0a7c00d0022013441c80930e060122091c661097903c601284d30906114417b80f081a7134416082430472083c06940f18bce034e0fe838e8127125c048856f0d9a234c1dd88cb04c6230440f80d311860f4422c84f701c6024a069c2630892198401384210e421dec3fb80c315a205ac0528347094a10b432c8404812715bc22486cd11a60eec46586611182207c04988c307a2010409580bb166619b42a740bb90021fdc37c896b01820fec0528a3e812702ec21083c10e4201040958384809b0134176800d009a0db404d84610d2a12a449984510d9a234c253826b01ae09b401283f509aa03ac056816f09ce13a406c404d801a012424b80110ade19840268093119619bc219867501e21fdc19381dd11861b3423188d307a2041401a84f702462602049c26308b613e40b18812809b00340248497002215bc3308331119619bc219867501e21fdc191832703ba230c23186cd11a6038c1e880350bce12bc25283571ad900d602e836e805304ec131840509f207ec26b400d801a0322007c4cd04190036007802902fe003c36a8093001a012404182e8801b003c01486d5029e00d400780290daa024c23788cb07be10cc36688d3002201342e1814f0ade19840ba83270a421efc3e386f707ee121c136826b0f820a6c006800701a603440d58a9a806b00d4461410588c6231201ac4630069013600781050da9003e064800f002201340a982330da20254016804901060b3401f80a1106a)) (q (ReplayFast.packedGroup 6 0x3342d785c50b7a16dc46986a70d4a22a406580b10a06125433686750fea20043fb89af0f9630743a3896b13aa012c38082210dd2000c37083e108e21f943b984c3069502c609d84a5041a135401282f7135211cc02f80b102be0f3c04b83db142d032e33089f10fee19d4323866d0196129415540cd88820fc42b786611182207c09d855b0dae263c46984a507ea135401288a705aa032c5af8521084a1404193847b07de289446140cb854e19843df87c713e21d5437b87f70cea1904322828d051e0e940e981d513a902b641c82010085026641c8043170e0ac2044cb870276234c20389350d4d01ee0138b691135010e02180738db6002a021c995001500b62ce82230339002e016800b058a00b400582eb02760c4c02184d309d21aa2016c00b005a0bac1c3819d04ae0ef426884d306b61672032c0e50909010e189831102921e12016c00b002200b4032808905d61674269848308a22ea4021894301aa12bc1e587f88087002c039802d01120044032859d0906114403d8ba905d6134c2fa888b02ea0a0c2b78661046e16f417f84b5130e04bc02189270cde299a021c0110b7a08dc2b7804308b2114c3f488f5123627c4498407b9752112403d84a91235022603980b70016134413182eb139901ee21780cb022d010e30c83c1008213ec22c8453090e059a016c00b005a00f604c82ba805b004403285c300e602dc00582830d9a0bac01684d30b3a120c228803d095e12944c3855b01a610bc08b807b008100f62ce845109060bac26986cd0506170c01e89250086156c00b82750a9211d2021c907085e112408b89190952032a01ec28302ea15bc330843d0cde156c33a84b51002261c13a874717060c5a016c07300ca004400582eb0d9a0a0c2e184c109a2098c0448a57005a156c18f84a50362160432b835314f2154a016c073016e0194008800b05d61b342608263011202b42688a57085e10f408b804311660f44154867d007a113424380d3130e12bc2b58631121a114401640ad8a76002a044c2830ade1984492843d0cde19d43fa87f70f4a27c45cd864f171d01ee1cf83d1120d01ce005801100ca02b404a815b05d60c5c039894301aa0332039c2eb02b60c5c44586150b7a0cfc13a8ab104ee086449380a500be01ec03980d70082130404440d7885e1184231891b031623d2044c56f09fe036c24380890136246c2198b9701ce1e9a056c06500160044056883305d61b3442582bb120209d4161829f106e19f406b8987021a12bc106819b09a6196422684ed092e2f5c42040d7862e295c26884d3094a189433c844c81a710bc27f84f907a2098c3ee40cd895a0c94268862509f502b6005815b01a61b3418b827504ee0864056805f095a01cc00b809b0199034e175800a81732d3c122407188a2133c26a40658016018e03182ba809b0b0c15d403d894a0dc2018c0a101f5002e069800a805b102c15c400d894a160c319400b801a002c024802d038600d2005c0d300620194005800d0022012402688d5027600fc05c8263080a135c11482f700be00f4352859f1626097c0cc83a109f605ec03889fb038900f60068011001601940188049009a235401f80bd0ace20e409d80b904c6135c202822905ee017c2fa8091089219842438295093e165426785a719d219b40e4865d11860f740bd8459007a0f4c1fd80410f3227ec3e581e681730044006800b00ca00c4024804d11aa00fc09d8839012202e435281df0e222c1463940b9919619bc41c803f017a159c09d84871b3a1e643d287cb017200942fa8469138902e6243802907be19bc2b385bd0892130426884e5172e30dc02f80a5068e2c0c28180b9082e230c191803d02c9013641c84490d9a234c06b806b14d601340278dd71185035e41c88cb127e19f4453804515fe0b92018c03101a71c7400640318832003404988d30062098c0bf8029041201ac02f83d70a0d01ae17b8b2c80630194024809311a6004400588d50b86003446580310b1a0f4403580d314d613f46d385b5094e12bc25282b5045d034e0a184d111f9024e36688d480d7002c25084b104362d9c253862c806310cc1ef84150022198446183530ada1b3419388d302a214743df87c10061013e24b82b30216192c027406583860032005c00b0bda2352005c00d0e3a002a026c5550aae15b4252811b118500a60ca82e280170034008802914a61b3446989e1009a002c46183d1032e369c07b84d105ee09dc08c84fa801705dc281871b009220e4224809114a6125c330832704fa0fe4465879f02fe063c13689730a3a001400585af1b262a74101404d801a067c4ed403183321542014c00d022a02742e7400d819200340148031009a035c032801107e209fc04a86d9046601ac09d803f09562a7c3c988bb0b5e172441582ad046605d42b78661026a2494138866f087a19d43fa88010fee1be43a589f1076e0e6429081a70db901ae00881750ade198404a8943023e249c337843d03c619d44c988f51002062422f83d10e8e024c0dc40658022013406b8029006209fc00689510db2250c08f892701a6129c091806b00c9034e06b80310052254436c894301d20134018800d09aa134c2be84d101a612a41c1825301fd01ae22f83d100d6073c49984f681d30bd417b805f07ae054c16080f080d70b04074806a81c3) (ReplayFast.packedGroup 6 0x148c04685c516ca0f12000c001001211240088015007e00cc445856f016e165c001866b16661fdc4f887f50f4a05d4365855901aa238c1ac83d1107a1604458892709820f7c5cb82a1014a16bc4c181ff04ed000600a803f0066222c008856f0cc2002405b8597000619ac59987f713e22c1c224896b0fea05d4471882d0d96156428182ff0b8a14ec0d788bd0cfe000419a8bd30dd100ce223801500061b2c2ac82571086005400186cb0ab2095c0aa80090122112401f8121117a19fc4f7819f11c620b43358011006623d4021834515d6249c4d5834902b21a4c103808704c21cda021c011064e155c281866100c2016c02c815d07ae26ac16a80470a3a010c2db84c10cf2109a023c00300221efc3e387550dee01443298388808700442ab8503000619fc33586610a3a28042d785c50b6e05cc0f282d913aa17d43a6828a8067095c0aa809108920cf42c683910b5e26ac18b805d13ee27d40958da7014a007c0b680bf0f6e292a004c01500061b2c2ac8011012a056c021804908c2026c06d803301aa002416840438006005401f86cb0ab2025448f88bd0cfe056c335801100720354445835f02ea011c52e804300b601641eb825b082a26ac27d82d5098213642e9873d0c6217d42a286b304f2205c052878d172d011e01f88f50022222c00185031af21efc3d287cb0086314435783aa8087025401f89271b9e116c56440298d86000a00ac6c9000500361a2817b04a9001e24184c709ad000e00380630005002e2398376800f002c36b800b0d9e000c00381451285001e008800d02ea001c001800b157a00a4426844f0506010c2d7801511ea009c02782ba808700340038003157a00a442682830016113c0088175008623d40138047009f0b0c09b82eb04ea09dc0c480a51586226a023c2bb0005010e14184a5157a15bc3308581075208ac52b81cd05de0dd4269866f098a249a014c00700062af40ab800a802b12942c081f30c5a0f24128400d801600340278304801b000c00382eb1599001e001800b0022001c02780150d9e014c026882d109a238c006853b117900361418137089e19b41ba88010df21fdc4b587470ab616dc2e287f502ea10243308c1d001a0bac13b807b014a068c36e40158022013c00380030016005436b8752802b013400a86cf1116095c2ab86cf0cc20bac13a827700520c5c08c805f00f201c402385af008501c603b88f4808719b42ab8da709fa05b42fa8a4b12fe11a200ac6cf1099003624880910e021222003c0030016013c003819f0dae1b3c4a182eb001a005426a8ab10085001e00380c8809f0514001404389a6017424184dc802b12bc006c2eb1a5606cc05c805e800f00e4001c00b0dae002c03980711186112c008856d000e00540018043001a23540278446801b02f42528583027606c4012812914d6003465883d900ea1f62021c0730022005400380711186010c005856d0006198441c8077888e140c55c83270f461e7c39789731af214740f781ed01f101c600586d700e6000c0058071132a02f4252813b0362096401281290a3101c6039800b132a000c03884468057011c0154071800602f40398007008620e4005844f027604dc2c683f1092202440148071119611941ab8d9d14fe35a43ce83c100be1eec27182f70a3d01c6001806b1bad019604780ea80970a0420f40438386000a003c043050a254c001c0c90086002c0088003016e1b5400a86d70db605d4227856f0cc204ec40f88c111a6001c0248089026e019414f88a900ee1a942438cd70b2a129c025866d0ab6102440285c50fea20040388c1d0e5e022c4ea86dd01ea07ac0f14077800e01244698175089e15bc330813b0b5e2e842ad83eb094a009426388cb0cde033c40240658d4e30945d0400791a6230440f8175089e15bc330813b0112024455985ab09221bec46188cb0652019414f88a901960dac03884a51172001c01284c7071d01c609b866d100a1fd44008c1d0e5e03ca032c8d302761a9c35485af1742156c239823e802b010c00580150db603b446940158dae002a001c00b0db6000a003c4a50b023392001c0430276002c41c8003000e012404d82df04da1b5c469801500e2234c2e68ba10a2a269200ac13b094a135401282f7002a29dc26e40078022002c0218839013202b409c856f02760fc436b800700ca292c2d786a501a20fc4066838d11410196469813b094a02c401286a50b5e291c5d040078086002c00881390ade04ec3df87c70f4a1bdc00380771152307403286a5012e034655883e7150d025e1f880430276002c066838d08da025a066c3ef02be19741c5851480cb010c09d8077057a22a446985cd0d462e84236809700d60fb42638064812f0044281800b08821984248870107e2010c460881f0276232c1ef83a50dd22384285820a80ef234c35386a90b9a22845d0400791a60fc4460881f02761294058820d07ea135401286a90d4a229c17b84c1053e16bc5d0805f08da131c46580971332001c5cb80ef014a230c06880770ac9000e0218011001620e405681390ade198409d80030092026c22b88cb086e19bc33a87f713e2128c36b88d3174201c63528cd7094e135401282f71351012e09d80710a2600940948c131351000e0218011001620e404c80ad027215bc33088c1103e04ec1f884410922))) (q (q (ReplayFast.packedGroup 6 0x35a011c00311ea03fc479401b924e00fc49240198ea600fc44540158b761bb43b8808a801700041aa87dd08ea002a008c0010032006c0538820801b04cc011400b822e0c64420400980020e340054003957a000a003c0a10021000e000800900ba19b4001846302b60054093806f123601a40038663124e005c219800d111600ec3fa87f70f4a25ac2658381062e093c10e84d3098235d45cb40158006049c003808c801b00e400140078002000c02e800900be01e41ab40038002017433688e3105a06441ac884d006600bc48d866301221124003855d001a222c141803b05d6018c3fa87f7135e240413a87cb12d622f40c48b81183a142410f845d072a1ca4001400d806600241c3802d0cae03ca003c00100ba00bc0048033002e001c1ab800d05d6005413a80cb00b500ce000805d109a19b4017891b0cc61124019888b0ac60a0c44b88010fee1be43a3896b010a02363638016810b00040c8809100120f44047898300f20d5c49389e5064603c41bc85d5003e030c06380a5025609cc4cd831680f3023c1e88459057e295c31a80e3015e032a019c00900661b1c05e40698012056c231819104c613e409780f9097d017e004846303220d7c1e8808f15da099c23984be80bb00bc36186cd0002002400b800706ae0034175801504ea036c02dc0010e1e048a019c00101ee03340e3822709b5003600483d1017d001e004845904c60a241c0800703f211441c7805f002d0026077819100121b2402d4009800200341ab80330e3a1194046800880b70bac13a8001169e016c02e8068801b00040c88079109a19b42278137001a222c141856308aa246c44b809110021be406080a504ee1b2417540798322003400086c505d601ac13a8b4f00b601a610c8161062d0036019800c8087010c1d7405f8cae02c202ac05f071d0146208865b07d6047409d8079071d0006077811501fa0144000803f029200bc02a806902162af4024841f0daa01fc04886c7010a121c14a83bb099e10140d2408580020144073802f021603f401f80770d4a054c088847d08ce13dc0b183b88003014407e8069022a00bc55e810b00020f7407780490cc6107c36a810507e608f2034c02f157a0a14158841f00fe0a140858155080d01460778159005e04540288069123602cc426888b12aa0bac2248091050609d413b81890336029407e88f50af2009c06187250dea06dc1158237062e046c4c3406982b2014401786cf01a9014601781570cd6045401789550d86246c41688e3109a222c331844901220a0c36480fd11ea06a459b80270fea20045ae87550df201a411682370212030c00b83b5014a260c0908277053e22f416a805103d202144ba415981de00bc0ac819102ba02cc06ac0d502cb1b3400b415d832200bc36780b282b303bc017819102af1b0c0594141830205a204ec09d05950416187883281f3120c160830706290396085840e80ef042c03b8a3881ab1294072810507a2035407c8140820b055c07384a5020a15f20abc0e7094a07da088c3ed0221055608681ac82a701dc0a7415186360c7446c81170295046e0738943094a039408d857d042600942a58139098e0d4a0a7c097071d052e59b8579004e35ca029c05301790526673875319ce0d020a3c073071e01e4038414581420a6c0084001944200020a1c2e1000104ee0e08000820f041c0004139837a0002094c2d70001049e6648000824b239c00041239222000208ec1850001046e1d180008233060c00041158d42000207ec0fd0001044644c8000821b228c000410b84960002082c39d000103fe3c4800081f720a400040f985f2000207bcabb000103d6201800081e70f9400040f194d20002077cd57000103a6407800081cf143c00040e58af6000206dcded0001035e1fe800081ab204400040d382f20002068cd070001033e25b8000819b32fc00040cb99420002064cc93000102fe528800081730eb400040b792ae0002058cad5000102b63e8800081370b4c00040998b96000204bc5d10001023e2c38000811b0cec000400380060cb2045c003065d01ee2ec800080f3093400040778bc6000203ac529000101ce1a1800080e314cc00040618a6a000202fc511000101662ed800080a71624000404f8bae0002023c17d0001010e1998000806f0cdc00040338b160002017c9b1000100a60c38000802b120c185401197920002001c5170003005401480110002000c143801680071b1c001402980061b2c01486c70ab1004600186c30022000c36588d50002185a010c14711e500464aa800180061b1c0004009806e0dea000c0030d86005400186cb0ab2000400b8943095621c4162802f14b2241c35586590f710006001866b0022198400a86cb0ab200fc00480b700660354445859702ea15bc00080490042138408b88f50cea009c40087ff0df21d1c3c081b50312260c18682c91389008600a80030d9615640008049002200fc019888b02ea002405b859701aa19ac33085030042045c47a859105fe10240f185af064608ac31782050bea0f544934021802a000c36585590002012400480b70066004406a845f11b6261c173890d17ad00060088015007e00cc445856f02ea002405b859711c620b4001866b0cc2112459988010fee1ffc3a389f10f02008400088f5004e0c9c12485f706d2) (ReplayFast.packedGroup 6 0x33c0138561030219b416a830100261e0c3d6880106ca2cdc191863d00e2053432b851e801f00040028007026a003430b8a051116002400f801706aa11d442e88bd054608c400586d911ea009c2b08927105a0fc433683090476009431c863b0c7e003c05482c7018a1c9c3ac400f8002009c1a483b500ae1db43f280290ef2003a014c0010eaa1f2c014828c804b000401383490cda05ac0a5870710020e4c37c8de10dbd001e0008005001219b400b80a1010604fc0188145000e20d400582af001a23d445e882d11c6249c2b083490596222c11980270db2009437c875b0e8e004c23585bb027a04c4181853f079a04044ba87e70186357404087a905160a443a7802981b214e2012c001000e028400480170062002c041800d11ea20d4493856106920b2c44580270cda1e0c3d687d510020d9459b83230c7618f42088539029a1964296401380021d9c37c874706120b54070400f86ca0d9c1c9808a801b1b4400240098db600160018017000a185400486d50596011c36b86cd11aa042c03b803316ce004c06840098002000c002855d0c2a19b441c80170012003400780490892198c59980910fee25ac36688d5021601dc0198b6700aa025c65986a4801f000c0048005001e024a00fc181006e03ec22f811901462fe40a3400f802e01dc08580050c2a008c04b8033071d00360018009000a039404940098dae0016001801711a6002436a82cb008e09a404e800d007e0014075843103ae0b9402281f915fd0016002809a801b000c00486d511a6014c02382cb0d9e2354027801300c10026001800111a619b441c881f1182005c004800f0092112433180290ab200940488497003e08f41aa856115460eec3fa88010fee06943e586f912d60ec4131800d07f20bc41fd85c70b720f74327841d085a029406180c106ba04b429c853d04220efa00fc0010006012424b88390122005c33184490cda0f4400f88750ac619d41dd81a504c6116405d812b0081007e000800307a220e40248091002e112433680f7008e050c1c78483058200ac2d780e3076213ec39087f702562ccc063809f003e187c06b402b8b6a143453540258002000c46980170052003c024866310721124004866d013a21d42b186750fea1e94015823d06aa146c0338209004a00b427d88fd07ae0f2c6e58971071d00b600184a10a0900962538451004900ae00b83d10056038c03d8099071e120c160802509f612bc104402b80060f4404781230c5a129c257825d00da00ac5b384b1008500ae16082fc8053000c000800f0092234c3368839002e00b404886cf11aa013c01588750ac609041ff88c30646023c01480608057000c00088d3002e20e40078049005a1b3c46a80b7009e042c048866d00a6011c03080e90646057c1ff84730ac2009426b88c3095e00aa016c00301122652007c00100060024469866d1072005c00788d50cbe00b40838355022e230c23a816b11961fd41a487cb005e1c7443a814b064600e403e807b01320e3c1f58a7a8073000400181071186005c1aa84750e3a21d446580290002000c00b80710a02028c1d5806504dd00be0018001002e20e4004800f11aa197c469802d020e045c461835508ea232c0b587ff0f020d243368083005e21d40a5832301421044209865b07ba196407a829700521304038861b004900be0018083002e20e44698107022e014c017807b01320e3c24183eb0cba028403a8410805f000c0008083020e230c1aa847511960d242b0802f06460d8c1e08635048e29ac104837c805f03240dd8060805b000c00b8009132a003e00188d3021602dc66b84a7001e0fd40ec81288013000400188d30cda20e400b8141001221d42b1802f009211243318091166620043fb86f912d600b42ac849701560fe41fd81a506460f7413180b9011e0dcc5ad823c805f000400188750cda20e400b80ed11aa197c3678107023e045c46188cb0692052c19181190146040c0284009800600040a088d300b220e40698009064601242248091005a15640cb8497047a0adc1fc402d80061b3c07688d48013000c00488d28047042c3c94017802e1b2c00186c711a5001e1428006802f1b2c00182a4801301cc069400381de000401d8017012a000c1758039009a09dc13a8abd120200240528189007a20b466a8943124e22f42af83490876029c0438799005e012404883df15b6198c6ce83950f5212341d9874f06c1000e017808d000200bc338803b002e02544aa800305f6185407f81af13060484016804900460494416829f117a222c47883190122198c2cb867f004e19d43fa88010fee1d5460e86f912d604240618b9d066a17cc1ca8215042d00ee07786c3007200ec0b2403d8002098c0fc84d308a2089c308403b8d861c74000801700060d5423a803905d609dc4aa80b50e120cfc0ce403980020bac13a802d169e00e41758dfd04ed00e600b82eb04c601ac2698a57095e26aa00bc0ef0d921b3c02682eb04ee029413a818912aa000c3eb890105760a7c162884d11ea20b447188bd026e00e401e82cb005a1b5c00b40398002158433680270506031438f87250e4e1d5460e86f50ffe226c0db8b3703c208b411a86390c7e0a4c06f80dc802f028c00b403380020e342a04009800623d408582c514b2043465b8009071d00b6023825718be)) (q (ReplayFast.packedGroup 3 0x4d400483f10cda005c36c871d0032158c119800f06aa008423a802700360d24008863b0c7a004c3c187ad0faa0d941b3814d083600741b08393022602940c4818d04f61b7c17a82f71a7900460008349004e158c336815102961c1c33a83930fea200400886f90e8e0edc00a400f820e03ec69b81390045002e0008005000e00241f8866d002e185c00f8355001611d400688f5124e15841a48a051116009c42e88bd05461b64012800f0ec21d9451b877d135e11ac1b28367166e0e4c31c863b0c7e022c3b78028804b00040028009000e04d400b801f0016185c00688f506aa11d44938a051116217445e82a30db2) (q (ReplayFast.packedGroup 1 0x14000800900690006004800d000210bc08b843d01f6001c493810b00ee053c3c94007802e0fa4087838f0afa02b2000c001001a0014003800b055a) (ReplayFast.packedGroup 0 0x3bc0018001000a012c368860e8003000c000800500fe003420f80b28003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h60 h64 h66 h90 h91 h92 h122 h123
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1124,Z2144,Z2834⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u60 Z1413 60),(R u101 Z2320 101),(R u57 Z3123 57)⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,(R u64 Z1615 64),Z2488,Z3353⟩,⟨(R u90 (R u66 Z907 66) 90),(R u37 Z1873 37),Z2679,Z3658⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,(R u71 Z1169 71),Z2201,Z2891⟩,⟨⟨(R u90 Z485 90),Z4013,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1502,Z2359,Z3194⟩,⟨⟨(R u71 Z745 71),Z4141,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2564,Z3433⟩,⟨Z972,(R u101 Z1934 101),(R u101 Z2732 101),Z3713⟩⟩,⟨⟨⟨Z247,Z3951,Z247,Z247⟩,Z1210,(R u60 Z2235 60),(R u57 Z2919 57)⟩,⟨⟨Z569,Z4065,Z569,Z569⟩,(R u90 Z1537 90),Z2382,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,(R u66 Z1757 66),Z2620,Z3510⟩,⟨Z1009,Z2011,Z2770,Z3776⟩⟩,⟨⟨⟨Z334,Z3971,Z334,Z334⟩,(R u57 Z1253 57),Z2262,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z609,Z4095,Z609,Z609⟩,Z1581,Z2435,Z3319⟩,⟨Z806,Z1834,(R u60 Z2655 60),Z3614⟩,⟨Z1077,(R u57 Z2070 57),Z2795,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3874,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u7 Z1132 7),Z2161,Z2841⟩,⟨⟨Z440,Z3995,Z440,Z440⟩,Z1463,Z2330,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z710 7),Z4128,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1627,(R u57 Z2499 57),Z3375⟩,⟨Z917,(R u101 Z1891 101),Z2686,Z3665⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3927,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u71 Z1175 71),(R Z2219 u123 123),Z2898⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,Z1509,Z2366,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1729,Z2573,Z3439⟩,⟨Z978,(R u101 Z1939 101),(R u101 Z2740 101),Z3721⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3955,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1217,(R u60 Z2239 60),(R u57 Z2923 57)⟩,⟨⟨Z573,Z4070,Z573,Z573⟩,Z1541,Z2395,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z794,Z1773,Z2639,Z3528⟩,⟨Z1019,Z2049,Z2777,Z3783⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2274 u124 124),(R u57 Z2954 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4105,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u91 Z1585 91),Z2465,Z3324⟩,⟨(R u1 Z823 1),Z1844,Z2659,Z3620⟩,⟨Z1089,(R u121 Z2093 121),Z2799,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3879,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1148 7),(R Z2168 u122 122),Z2855⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,Z1471,Z2342,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z722 7),Z4132,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1654 u92 92) u128 128),(R u121 Z2519 121),Z3386⟩,⟨(R Z938 u27 27),Z1905,(R Z2697 u124 124),Z3689⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3939,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1187,Z2225,(R Z2909 u128 128)⟩,⟨⟨(R u91 Z529 91),Z4056,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1516,Z2370,(R u64 Z3220 64)⟩,⟨⟨Z764,Z4151,Z764,Z764⟩,Z1749,(R Z2591 u122 122),Z3477⟩,⟨Z992,(R u37 (R u7 Z1962 7) 37),Z2754,Z3737⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3960,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1223,(R u60 Z2243 60),(R u57 Z2927 57)⟩,⟨⟨(R Z593 u92 92),Z4074,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u90 Z1545 90),Z2412,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z798,Z1799,(R Z2645 u123 123),Z3550⟩,⟨Z1025,Z2054,Z2784,Z3789⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3980,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1384 91),Z2299,(R u57 Z3010 57)⟩,⟨⟨Z673,Z4109,Z673,Z673⟩,(R u91 Z1592 91),Z2472,Z3331⟩,⟨Z868,Z1849,Z2663,Z3641⟩,⟨Z1098,Z2117,Z2804,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),Z2193,Z2882⟩,⟨⟨(R u66 Z481 66),Z4008,(R u66 Z481 66),(R u66 Z481 66)⟩,(R Z1496 u89 89),Z2349,(R u64 Z3173 64)⟩,⟨⟨(R u71 Z736 71),Z4136,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1658 u92 92) u128 128),Z2553,Z3424⟩,⟨(R u91 Z952 91),(R u37 Z1912 37),(R u37 Z2712 37),Z3707⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,Z1197,(R u60 Z2231 60),(R u57 Z2915 57)⟩,⟨⟨Z548,Z4060,Z548,Z548⟩,(R u90 Z1531 90),Z2374,Z3257⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,(R u66 Z1753 66),Z2615,Z3501⟩,⟨Z996,(R u101 (R u71 Z1988 71) 101),Z2762,Z3756⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3966,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2254,(R u121 Z2940 121)⟩,⟨⟨(R Z597 u92 92),Z4079,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1556,Z2420,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z802,Z1818,Z2650,Z3595⟩,⟨(R (R Z1070 u69 69) u81 81),Z2059,Z2791,Z3805⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3987,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z678,Z4114,Z678,Z678⟩,Z1603,(R Z2484 u128 128),Z3339⟩,⟨Z903,Z1867,(R u60 Z2667 60),Z3652⟩,⟨Z1104,Z2139,Z2824,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3866,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1125,Z2145,Z2836⟩,⟨⟨(R u1 Z398 1),Z3992,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 Z1414 60),(R u101 Z2322 101),(R u57 Z3124 57)⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,(R u64 Z1616 64),(R u57 Z2490 57),Z3357⟩,⟨(R u90 Z908 90),(R u37 Z1879 37),Z2680,Z3660⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,(R u71 Z1171 71),Z2203,Z2892⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z4015,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,Z1503,Z2361,Z3204⟩,⟨⟨(R u71 Z746 71),Z4142,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1712,Z2565,Z3434⟩,⟨Z973,(R u101 Z1935 101),(R u101 Z2734 101),Z3715⟩⟩,⟨⟨⟨Z261,Z3952,Z261,Z261⟩,Z1212,Z2236,(R u57 Z2920 57)⟩,⟨⟨Z570,Z4067,Z570,Z570⟩,(R u90 Z1538 90),Z2383,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z788,Z4163,Z788,Z788⟩,(R u66 Z1758 66),Z2624,Z3512⟩,⟨Z1012,Z2033,Z2771,Z3778⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3972,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2267,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z620 u5 5),Z4099,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1582,Z2457,Z3321⟩,⟨Z807,Z1839,(R u60 Z2656 60),Z3615⟩,⟨Z1082,(R u57 Z2074 57),Z2796,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3875,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z2843⟩,⟨⟨Z441,Z3997,Z441,Z441⟩,Z1468,Z2335,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z713 7),Z4129,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1634,(R u57 Z2503 57),Z3382⟩,⟨Z921,(R u101 Z1892 101),Z2689,Z3666⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3931,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1182,(R Z2221 u123 123),Z2901⟩,⟨⟨(R Z519 u27 27),Z4053,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1510,Z2367,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R Z1734 u2 2),Z2586,Z3446⟩,⟨Z986,(R u101 Z1940 101),(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨Z288,Z3956,Z288,Z288⟩,Z1219,(R u60 Z2240 60),(R u57 Z2924 57)⟩,⟨⟨Z576,Z4071,Z576,Z576⟩,Z1542,Z2406,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z795,Z1787,(R Z2641 u123 123),Z3534⟩,⟨(R Z1020 u92 92),Z2051,Z2780,Z3784⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3976,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2275 u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z652,Z4106,Z652,Z652⟩,(R u91 Z1586 91),Z2466,Z3325⟩,⟨Z833,Z1845,Z2660,Z3632⟩,⟨Z1092,(R u121 Z2096 121),Z2801,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3881,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1149 7),(R Z2169 u122 122),Z2858⟩,⟨⟨(R u90 Z478 90),Z4005,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1472,Z2346,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z723 7),Z4133,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1655 u92 92) u128 128),(R u121 Z2525 121),Z3388⟩,⟨(R Z943 u27 27),(R u37 Z1906 37),(R Z2699 u124 124),Z3690⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3940,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1193,(R u60 Z2226 60),(R Z2910 u128 128)⟩,⟨⟨(R u91 Z538 91),Z4057,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1520,Z2371,Z3237⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1750,(R Z2592 u122 122),Z3483⟩,⟨Z993,(R u37 (R u7 Z1971 7) 37),Z2757,Z3739⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3961,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,Z2250,(R u57 Z2928 57)⟩,⟨⟨Z594,Z4075,Z594,Z594⟩,Z1550,Z2414,(R u64 Z3278 64)⟩,⟨Z799,(R (R Z1813 u67 67) u97 97),(R Z2646 u123 123),Z3586⟩,⟨Z1028,Z2055,Z2786,Z3791⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨⟨Z675,Z4110,Z675,Z675⟩,Z1594,Z2474,Z3333⟩,⟨Z871,Z1852,(R u60 Z2664 60),Z3644⟩,⟨Z1101,Z2122,Z2805,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),Z2194,Z2886⟩,⟨⟨(R u90 Z482 90),Z4009,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1498 u89 89),Z2353,Z3183⟩,⟨⟨(R u71 Z739 71),Z4138,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3425⟩,⟨(R u91 Z961 91),(R u37 Z1913 37),(R u37 Z2716 37),Z3708⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,Z1199,Z2232,(R u57 Z2916 57)⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,(R u90 Z1532 90),Z2375,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,(R u66 Z1754 66),Z2616,Z3505⟩,⟨Z997,(R u101 (R u71 Z1997 71) 101),Z2765,Z3760⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2256,(R u121 Z2942 121)⟩,⟨⟨(R Z598 u92 92),Z4087,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1568,Z2427,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z803,Z1821,Z2651,Z3596⟩,⟨(R (R Z1072 u69 69) u81 81),Z2060,Z2792,Z3816⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨Z697,Z4115,Z697,Z697⟩,Z1606,(R Z2485 u128 128),Z3341⟩,⟨(R u90 (R u66 Z904 66) 90),Z1868,Z2674,Z3653⟩,⟨Z1113,Z2140,Z2830,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3868,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1128,Z2148,Z2837⟩,⟨⟨(R u1 Z401 1),Z3993,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1415 u26 26) u27 27),Z2325,(R u121 Z3132 121)⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,(R u64 Z1619 64),(R u57 Z2493 57),Z3359⟩,⟨(R u66 Z909 66),(R u37 Z1880 37),Z2683,Z3661⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,(R u71 Z1172 71),Z2214,Z2895⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,Z1504,Z2362,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4143,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1724,Z2566,Z3436⟩,⟨Z976,(R u101 Z1936 101),(R u101 Z2736 101),Z3716⟩⟩,⟨⟨⟨Z267,Z3953,Z267,Z267⟩,Z1213,(R u60 Z2237 60),(R u57 Z2921 57)⟩,⟨⟨Z571,Z4068,Z571,Z571⟩,(R u90 Z1539 90),Z2389,(R u64 Z3267 64)⟩,⟨⟨Z790,Z4164,Z790,Z790⟩,(R Z1759 u97 97),Z2627,Z3514⟩,⟨(R Z1017 u92 92),Z2035,Z2772,Z3780⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u90 Z1331 90),(R Z2272 u124 124),(R u57 Z2951 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4101,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1583,Z2462,Z3322⟩,⟨Z810,Z1842,Z2657,Z3616⟩,⟨Z1083,(R u57 Z2076 57),Z2797,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3876,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u7 Z1139 7),(R Z2166 u122 122),Z2847⟩,⟨⟨Z444,Z3998,Z444,Z444⟩,Z1469,Z2336,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1635,(R u57 Z2506 57),Z3384⟩,⟨Z924,(R u101 Z1901 101),Z2692,Z3668⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3935,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1183,(R Z2222 u123 123),(R Z2906 u128 128)⟩,⟨⟨(R u91 Z525 91),Z4054,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1514,Z2368,Z3211⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,(R Z1735 u2 2),(R Z2588 u122 122),Z3452⟩,⟨Z987,(R u101 Z1941 101),Z2748,Z3724⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3958,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1221,Z2241,(R u57 Z2925 57)⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,(R u90 Z1543 90),Z2409,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z796,Z1788,(R Z2642 u123 123),Z3536⟩,⟨(R Z1021 u92 92),Z2052,Z2781,Z3786⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3978,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2276,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z656,Z4107,Z656,Z656⟩,Z1588,Z2468,Z3327⟩,⟨Z864,Z1846,(R u60 Z2661 60),Z3635⟩,⟨Z1094,(R u121 Z2102 121),Z2802,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3882,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1151,Z2170,Z2859⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,Z1475,Z2347,Z3158⟩,⟨⟨(R u7 Z725 7),Z4134,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1656 u128 128),(R (R Z2537 u81 81) u97 97),Z3390⟩,⟨(R u91 Z948 91),(R u37 Z1910 37),Z2700,Z3691⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3941,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1194,Z2227,(R Z2911 u128 128)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4058,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u90 Z1527 90),Z2372,Z3251⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,(R u66 Z1751 66),(R Z2593 u122 122),Z3486⟩,⟨Z994,(R u37 (R u7 Z1973 7) 37),Z2758,Z3746⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3964,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1225,Z2251,(R u57 Z2929 57)⟩,⟨⟨(R Z595 u92 92),Z4077,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1553,Z2415,(R u64 Z3279 64)⟩,⟨Z800,(R (R Z1814 u67 67) u97 97),Z2647,Z3589⟩,⟨Z1032,Z2056,Z2788,Z3792⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2307 101),(R u60 Z3076 60)⟩,⟨⟨Z676,Z4112,Z676,Z676⟩,(R u91 Z1597 91),Z2476,Z3335⟩,⟨Z877,Z1865,(R u60 Z2665 60),Z3645⟩,⟨Z1102,Z2126,Z2806,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),Z2195,Z2888⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z4010,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R Z1499 u89 89),Z2356,Z3192⟩,⟨⟨(R u71 Z740 71),Z4139,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2562,Z3427⟩,⟨(R (R Z966 u67 67) u81 81),(R u101 Z1932 101),Z2722,Z3710⟩⟩,⟨⟨⟨Z186,Z3949,Z186,Z186⟩,Z1200,(R u60 Z2233 60),(R u57 Z2917 57)⟩,⟨⟨Z554,Z4063,Z554,Z554⟩,(R u90 Z1533 90),Z2377,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1755,Z2618,Z3506⟩,⟨Z1000,(R u101 (R u71 Z1999 71) 101),Z2766,Z3763⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3969,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1229,Z2258,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,(R Z1578 u27 27),Z2430,Z3317⟩,⟨Z804,Z1822,(R u60 Z2652 60),Z3611⟩,⟨(R (R Z1075 u69 69) u81 81),Z2064,Z2793,Z3818⟩⟩,⟨⟨⟨Z386,Z3989,Z386,Z386⟩,Z1411,(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨Z699,Z4116,Z699,Z699⟩,(R u64 Z1610 64),(R Z2486 u128 128),Z3351⟩,⟨(R u90 Z905 90),Z1869,Z2676,Z3654⟩,⟨Z1120,Z2141,Z2832,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3873,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1129,Z2150,Z2839⟩,⟨⟨Z410,Z3994,Z410,Z410⟩,Z1459,Z2329,(R u121 Z3136 121)⟩,⟨⟨Z705,Z4125,Z705,Z705⟩,(R u64 Z1624 64),(R u57 Z2497 57),Z3372⟩,⟨(R u90 (R u66 Z910 66) 90),(R u37 (R Z1888 u5 5) 37),Z2685,Z3663⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,(R u71 Z1174 71),(R Z2217 u123 123),Z2897⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,Z1508,Z2365,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4145,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1726,Z2567,Z3437⟩,⟨Z977,(R u101 Z1937 101),(R u101 Z2738 101),Z3718⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3954,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1215,Z2238,(R u57 Z2922 57)⟩,⟨⟨Z572,Z4069,Z572,Z572⟩,Z1540,Z2394,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z791,Z4167,Z791,Z791⟩,Z1765,Z2636,Z3515⟩,⟨(R Z1018 u92 92),Z2048,Z2773,Z3782⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R Z2273 u124 124),(R u57 Z2952 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4103,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u91 Z1584 91),Z2463,Z3323⟩,⟨(R u1 Z814 1),Z1843,(R u60 Z2658 60),Z3619⟩,⟨Z1088,(R u57 Z2080 57),Z2798,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3877,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u7 Z1146 7),(R Z2167 u122 122),Z2850⟩,⟨⟨Z447,Z4001,Z447,Z447⟩,Z1470,Z2339,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z720 7),Z4131,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1653 u92 92),(R u121 Z2516 121),Z3385⟩,⟨Z930,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2695 u124 124),Z3670⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3937,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1184,Z2223,(R Z2907 u128 128)⟩,⟨⟨Z526,Z4055,Z526,Z526⟩,Z1515,Z2369,(R u64 Z3219 64)⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,(R Z1737 u2 2),(R Z2589 u122 122),Z3458⟩,⟨Z989,Z1957,Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3959,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1222,(R u60 Z2242 60),(R u57 Z2926 57)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,(R u90 Z1544 90),Z2411,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z797,Z1791,(R Z2644 u123 123),Z3543⟩,⟨(R Z1022 u92 92),Z2053,Z2783,Z3787⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3979,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u37 Z2278 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z670,Z4108,Z670,Z670⟩,Z1589,Z2470,Z3328⟩,⟨Z865,Z1848,(R u60 Z2662 60),Z3639⟩,⟨Z1095,(R (R Z2112 u73 73) u97 97),Z2803,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),Z2191,Z2862⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z4007,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,(R Z1495 u89 89),Z2348,(R u64 Z3172 64)⟩,⟨⟨(R u71 Z733 71),Z4135,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1657 u92 92) u128 128),Z2541,Z3410⟩,⟨Z950,(R u37 Z1911 37),(R u37 Z2703 37),Z3696⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3944,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1195,(R u60 Z2229 60),(R u57 Z2914 57)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1528,Z2373,Z3253⟩,⟨⟨Z771,Z4154,Z771,Z771⟩,Z1752,Z2594,Z3500⟩,⟨Z995,(R u37 (R u7 Z1974 7) 37),Z2760,Z3752⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1226,Z2253,(R u121 Z2939 121)⟩,⟨⟨(R Z596 u92 92),Z4078,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1555,Z2418,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z801,(R (R Z1817 u67 67) u97 97),(R u60 Z2649 60),Z3591⟩,⟨Z1038,Z2057,Z2790,Z3801⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3985,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u101 Z2310 101),Z3105⟩,⟨⟨Z677,Z4113,Z677,Z677⟩,(R u91 Z1598 91),(R Z2482 u128 128),Z3337⟩,⟨(R u90 Z901 90),Z1866,Z2666,Z3651⟩,⟨Z1103,Z2138,Z2807,Z3859⟩⟩⟩,⟨⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u71 Z1167 71),Z2197,Z2889⟩,⟨⟨(R u66 Z484 66),Z4011,(R u66 Z484 66),(R u66 Z484 66)⟩,Z1500,Z2358,Z3193⟩,⟨⟨(R u71 Z742 71),Z4140,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2563,Z3432⟩,⟨Z970,(R u101 Z1933 101),(R u101 Z2729 101),Z3712⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,Z1206,Z2234,(R u57 Z2918 57)⟩,⟨⟨Z568,Z4064,Z568,Z568⟩,Z1536,Z2380,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,(R u66 Z1756 66),Z2619,Z3509⟩,⟨Z1002,(R u101 (R u71 Z2000 71) 101),Z2768,Z3775⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3970,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1231,Z2260,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,(R u91 Z1580 91),Z2434,Z3318⟩,⟨Z805,Z1828,Z2653,Z3613⟩,⟨Z1076,(R u57 Z2067 57),Z2794,Z3820⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 Z1412 60),(R u101 Z2317 101),(R u57 Z3118 57)⟩,⟨⟨Z700,Z4118,Z700,Z700⟩,(R u64 Z1613 64),(R Z2487 u128 128),Z3352⟩,⟨(R u66 Z906 66),Z1870,Z2677,Z3656⟩,⟨Z1123,Z2143,Z2833,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
