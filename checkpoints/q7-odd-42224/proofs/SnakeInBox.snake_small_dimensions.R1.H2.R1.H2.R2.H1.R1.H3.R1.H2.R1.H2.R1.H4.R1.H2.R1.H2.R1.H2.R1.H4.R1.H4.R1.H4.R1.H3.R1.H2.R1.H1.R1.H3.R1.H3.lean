import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2471463 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 1712209) (lf 62129722695729)) (node (node (lf 82209907429036952849055752) (lf 12214460470) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282388643) (lf 119311441666201) (lf 141304358985967)) (node (node (lf 119307817394327) (lf 15436734566) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472877) (lf 9371954918371161129118) (lf 3178761)) (node (lf 53328528793629) (lf 1630403) (lf 1974505) (lf 3342687))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (lf 1062946280693907596) (lf 1794259) (lf 9445818464106941382832)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 14967087323) (lf 70927023808577)) (node (node (lf 120407060603027) (lf 131956428636256) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705591) (lf 8302034753247350751392) (lf 3391773)) (node (lf 123705863954589) (lf 127008023060679) (lf 15772442795) (lf 3375473))) (node (node (node (lf 9739988966106397196292) (lf 105563585773596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12819226795) (lf 120960373522580) (lf 17181909208)) (node (node (lf 1286293) (lf 139650862661696) (lf 1286293) (lf 1286293)) (lf 105016045559979) (lf 123709890977949) (lf 141304359002305)) (node (lf 85837127663781805736280076) (lf 105015911309471) (lf 15571108036) (lf 3522875)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 16980517101) (lf 3219847))) (node (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 12953460911) (lf 53332287348761) (lf 139105067180253)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 53332690034775) (lf 141303419248833)) (node (lf 6375858207) (lf 96718788228421268019740704) (lf 1071983720075411622) (lf 3424585)) (node (lf 15503646887) (lf 6241787981) (lf 69826572574767) (lf 10200743943)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 1053944579064430763) (lf 62128917192777) (lf 111225898279995991730552880)) (node (node (lf 14026940553) (lf 126456051843126) (lf 14026940553) (lf 14026940553)) (lf 12685041813) (lf 15101272217) (lf 140203773386943)) (node (node (lf 119307817394313) (lf 16644694136) (lf 119307817394313) (lf 119307817394313)) (lf 9298023808194401632412) (lf 106390194929471084095537184) (lf 3244303)) (node (lf 18143888220177) (lf 42336097181701) (lf 16712081641) (lf 3473761))) (node (node (node (lf 1105927) (lf 10201194520) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14698569875) (lf 2056371)) (node (node (lf 10268876947) (lf 139650460008506) (lf 10268876947) (lf 10268876947)) (lf 104465887019158) (lf 14967070875) (lf 70926889590849)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 96114251527134608856825886) (lf 9445746396616225063072) (lf 3309867)) (node (lf 106113677893777) (lf 1646665) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 10268844169) (lf 10469629980) (lf 10268844169) (lf 10268844169)) (lf 16040583343) (lf 1540282755513507862) (lf 16980599019)) (node (node (lf 47830433718291) (lf 1695939) (lf 47830433718291) (lf 47830433718291)) (lf 7010609527555859234970) (lf 15101305037) (lf 141304358904033)) (node (lf 121508719763613) (lf 140200551833775) (lf 61029942616103) (lf 3375425)) (node (lf 15235080355) (lf 12175328519692063703106) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 66526963769417) (lf 141304224522429)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570745373) (lf 69825498701855) (lf 9482770504547611443392)) (node (lf 12819112095) (lf 141300197744829) (lf 66527500755017) (lf 3244363)) (node (lf 15570698406) (lf 14832738501) (lf 132507192090799) (lf 11543830572)))) (node (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (lf 26941055131661) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (lf 12617924756) (lf 136904298930377) (lf 1153061708313116862)) (node (node (lf 972865490711117960) (lf 17047347326) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956091) (lf 141302345490653) (lf 3457297)) (node (lf 53328528777233) (lf 1646789) (lf 7315742763) (lf 3359079))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 7449468971) (lf 14161584277) (lf 137454121795762)) (node (node (lf 86321931657349) (lf 12885549120) (lf 86321931657349) (lf 86321931657349)) (lf 66524816023607) (lf 53332555816989) (lf 70926621089889)) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691405471) (lf 15772475619) (lf 3178801)) (node (lf 123708011454617) (lf 114912455614661) (lf 68727060930605) (lf 3375481))) (node (node (node (lf 24740152582149) (lf 126454307012636) (lf 24740152582149) (lf 24740152582149)) (lf 62126769446959) (lf 999917878962176198) (lf 17114816731)) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (lf 9224218816401005428890) (lf 123709890863261) (lf 141304224751841)) (node (lf 8117414155484147122316) (lf 9371810785588483047582) (lf 1612345848116068390) (lf 3506497)) (node (lf 30239724199971) (lf 1925325) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 1433759) (lf 131952938975276) (lf 1433759) (lf 1433759)) (lf 16174817457) (lf 15101272279) (lf 1153060609606779068)) (node (node (lf 84626873552489231146975240) (lf 136352864600136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12685107357) (lf 123710025195735) (lf 3252619)) (node (lf 14966579355) (lf 869299194305052832) (lf 15638257865) (lf 3424599)) (node (lf 15570698376) (lf 663631) (lf 140203773485231) (lf 12885426183)))) (node (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 130304812916909) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 10403111059) (lf 12482895930) (lf 10403111059) (lf 10403111059)) (lf 1396149973103861798) (lf 1794139) (lf 70927023841377)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956079) (lf 141302345474265) (lf 3473689)) (node (lf 53330676293657) (lf 1613957) (lf 15906726059) (lf 3539303))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 14832672917) (lf 13872528070709319761976)) (node (node (lf 10268876933) (lf 126456722931776) (lf 10268876933) (lf 10268876933)) (lf 11584834534455803985946) (lf 68725987057693) (lf 116061638510497148659695712)) (node (node (lf 51129237069845) (lf 139654620758136) (lf 51129237069845) (lf 51129237069845)) (lf 140200686117047) (lf 15906660549) (lf 3506487)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 139104396091627) (lf 3473785))) (node (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 999917328870719638) (lf 9372081034554964132026)) (node (node (lf 100615985504407) (lf 16643981379) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026781) (lf 16980353181) (lf 141304224555201)) (node (lf 2214846487) (lf 96716463925156082222497824) (lf 1071984270166999238) (lf 3342661)) (node (lf 12282290339) (lf 1925315) (lf 69826572574827) (lf 3473791))) (node (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (lf 1532083) (lf 123709622509769) (lf 1720445434923434078)) (node (node (lf 88520954929301) (lf 14362992726) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 140202833862815) (lf 3449251)) (node (lf 8191210140627843104918) (lf 1153027620096835744) (lf 16712016103) (lf 3211615)) (node (lf 58826892337187) (lf 1712335) (lf 9372026984762365821102) (lf 13422878792))))) (node (node (node (node (node (lf 1106053) (lf 15033171975) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 53331750395977) (lf 111225898279995991999184976)) (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 12282388627) (lf 136903762043033) (lf 141304358887647)) (node (node (lf 119307280507017) (lf 16107044943) (lf 119307280507017) (lf 119307280507017)) (lf 12684992669) (lf 9371950412022486253726) (lf 3227913)) (node (lf 35736342749209) (lf 1728707) (lf 2040041) (lf 3375457))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 1062952877763674252) (lf 1728659) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 14832853203) (lf 70927023743073)) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705583) (lf 9445746397716005191840) (lf 3522845)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 16846250155) (lf 3408241))) (node (node (node (lf 9740205138888510980100) (lf 10469531676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452267) (lf 120960776175764) (lf 16712007896)) (node (node (lf 1220741) (lf 13422362691) (lf 1220741) (lf 1220741)) (lf 105016045559963) (lf 16980353243) (lf 141304358969585)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 15839543492) (lf 3277119)) (node (lf 2886000675) (lf 647245) (lf 16175177933) (lf 3375485))) (node (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 66526426882121) (lf 139105067180221)) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738221912093) (lf 69825498701915) (lf 9482770506747171700960)) (node (lf 86441664369572614550798358) (lf 96718788228420168508112928) (lf 1908841) (lf 3457353)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 69826438291503) (lf 10201653272)))) (node (node (node (node (lf 1204359) (lf 16107233392) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 53331750363153) (lf 111225898279994892218925104)) (node (node (lf 11879587985) (lf 131953610063926) (lf 11879587985) (lf 11879587985)) (lf 1540274) (lf 16711885001) (lf 1153061709118554334)) (node (node (lf 720660063086346376) (lf 16912449615) (lf 720660063086346376) (lf 720660063086346376)) (lf 1564735) (lf 106390194929471084095471648) (lf 3260687)) (node (lf 35736342732825) (lf 1459208065340948484) (lf 16175145161) (lf 3490145))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 4228259887) (lf 14564352197) (lf 1859795)) (node (node (lf 10268876947) (lf 12885450816) (lf 10268876947) (lf 10268876947)) (lf 100617260679318) (lf 9224371956933029675162) (lf 70926889525345)) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (lf 96114251527134608588390430) (lf 1892579) (lf 3391789)) (node (lf 123705863938193) (lf 99135754527527676485877828) (lf 62129722712109) (lf 3506545))) (node (node (node (lf 13490135177) (lf 13892812828) (lf 13490135177) (lf 13490135177)) (lf 1450033) (lf 1540279456911376406) (lf 16980599003)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 9224227824150620029098) (lf 16980386013) (lf 141304358904001)) (node (lf 121508719730829) (lf 140200551833759) (lf 57731273252903) (lf 3408193)) (node (lf 15235113123) (lf 1695949) (lf 16980484301) (lf 3473789))) (node (node (node (lf 1695889) (lf 117659287601196) (lf 1695889) (lf 1695889)) (lf 106114751766673) (lf 53332287234073) (lf 139104127525053)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 12953559227) (lf 69825364418591) (lf 9482761497348356702400)) (node (lf 14966595743) (lf 141300197744817) (lf 66528037642313) (lf 3260747)) (node (lf 127555161342088) (lf 15906480325) (lf 140203907735783) (lf 12214919222)))) (node (node (node (node (lf 1597603) (lf 16912539772) (lf 1597603) (lf 1597603)) (lf 59926672416811) (lf 123709085556881) (lf 132507192074417)) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (lf 1540244) (lf 136904298930329) (lf 1148555359906676926)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 35738356211759) (lf 123710025212065) (lf 3375385)) (node (lf 53330676293661) (lf 13490495621) (lf 7449960491) (lf 3424615))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 14832836805) (lf 1024121)) (node (node (lf 10537345173) (lf 13893107776) (lf 10537345173) (lf 10537345173)) (lf 66524279136281) (lf 68725718605853) (lf 70926621089857)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 140200686117051) (lf 15504007331) (lf 3359031)) (node (lf 123708011454609) (lf 119310502125705) (lf 62129722466349) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 999917878962176150) (lf 17114816699)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 9224227823600260169882) (lf 139103322218653) (lf 141304224751809)) (node (lf 8117414157133615890572) (lf 9371806279240076607646) (lf 13208364209916567142438) (lf 3522881)) (node (lf 56628540137507) (lf 1794255) (lf 9298240007368015970476) (lf 3383707))) (node (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (lf 16174686353) (lf 14564384969) (lf 1139548160517701820)) (node (node (lf 84628054252200188107210772) (lf 138551887888456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980091067) (lf 140202833862875) (lf 3285391)) (node (lf 12819095703) (lf 1153027620231151792) (lf 1908967) (lf 3473751)) (node (lf 1400875) (lf 647239) (lf 140203773452463) (lf 12886007872)))) (node (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (lf 130304812884109) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 12013723795) (lf 13893058618) (lf 12013723795) (lf 12013723795)) (lf 1396149973103861782) (lf 6376104027) (lf 70927023841345)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956063) (lf 141302345474257) (lf 3490073)) (node (lf 53330676293649) (lf 1630279) (lf 16040943843) (lf 3441003))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 120960776290500) (lf 141303956185305)) (node (node (lf 1253525) (lf 131954281152576) (lf 1253525) (lf 1253525)) (lf 1414164371881812010) (lf 68725718491165) (lf 141304359002361)) (node (node (lf 51129237020685) (lf 139654889193596) (lf 51129237020685) (lf 51129237020685)) (lf 140200686117039) (lf 15906709701) (lf 3522871)) (node (lf 8265006124671624741008) (lf 8560226109437932765320) (lf 16980484331) (lf 3506553))) (node (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124826914795126800) (lf 1777753) (lf 2072701)) (node (node (lf 118208171548823) (lf 16644595832) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311931) (lf 139103053652125) (lf 141303956250849)) (node (lf 4228128799) (lf 96718788228421268288241712) (lf 1071984270166999206) (lf 3342663)) (node (lf 15503515811) (lf 1925339) (lf 62129856929839) (lf 3506559))) (node (node (node (lf 5435957257) (lf 105565330604086) (lf 5435957257) (lf 5435957257)) (lf 1466531) (lf 136904298930391) (lf 1720445434923434046)) (node (node (lf 84122774184073) (lf 15033172047) (lf 84122774184073) (lf 84122774184073)) (lf 12953559213) (lf 140202699612375) (lf 3522821)) (node (lf 1318945) (lf 565315) (lf 15638257865) (lf 3244383)) (node (lf 58827831877675) (lf 1695943) (lf 9372022478413690945710) (lf 1105999))))) (node (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 62127843418185) (lf 111225898279995991999184944)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 12550824099) (lf 15101272265) (lf 141304358887615)) (node (node (lf 88520954912905) (lf 16107823216) (lf 88520954912905) (lf 88520954912905)) (lf 16980091053) (lf 1843297) (lf 3162383)) (node (lf 53328528793625) (lf 1859779) (lf 1908937) (lf 3408225))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 1062952877965025420) (lf 14698602707) (lf 2056419)) (node (node (lf 15944596496403) (lf 136351925076026) (lf 15944596496403) (lf 15944596496403)) (lf 855784546461073558) (lf 14832853147) (lf 70927023743041)) (node (node (lf 120407194820755) (lf 138553498501216) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672815) (lf 9445746397716005126304) (lf 3490079)) (node (lf 123708011454623) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 3441009))) (node (node (node (lf 9731907717) (lf 13087506460) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 1761367) (lf 140754200363224)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 138001528627387) (lf 14832853149) (lf 141304358969569)) (node (lf 103914654638235) (lf 140200551866543) (lf 15839592644) (lf 3326271)) (node (lf 11476983971) (lf 745551) (lf 16175177901) (lf 3391869))) (node (node (node (lf 1187975) (lf 109962706092076) (lf 1187975) (lf 1187975)) (lf 12953460909) (lf 48934106505241) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 13422420040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311917) (lf 69825498701911) (lf 9482770506747171569856)) (node (lf 10805829787) (lf 106115691421873) (lf 66528037642343) (lf 3490121)) (node (lf 15637815463) (lf 14832771277) (lf 110620845065368920025317422) (lf 10469212167)))) (node (node (node (node (lf 1335431) (lf 16643981319) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 62127843385361) (lf 141303419363565)) (node (node (lf 14027071633) (lf 136351656640566) (lf 14027071633) (lf 14027071633)) (lf 12617924756) (lf 14564270233) (lf 1153061709118554302)) (node (node (lf 972865490711134356) (lf 16913129596) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356244535) (lf 106390194929471083827036192) (lf 3293455)) (node (lf 53328528777241) (lf 13758963909) (lf 16712016073) (lf 3514795))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 7449485359) (lf 14832787653) (lf 1859763)) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 1810525) (lf 70926889525313)) (node (node (lf 981886983952629915) (lf 138553901154406) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405495) (lf 1925347) (lf 3457327)) (node (lf 123708011454621) (lf 99135754527523827993837576) (lf 68726792478765) (lf 3539313))) (node (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416622125) (lf 12617996333166656798742) (lf 16980598971)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029082) (lf 15101304989) (lf 141304358772929)) (node (lf 8117414157133615939732) (lf 7084410014100092207262) (lf 1612349146718330950) (lf 3440961)) (node (lf 1017911383730471075) (lf 1679555) (lf 16980484269) (lf 3506557))) (node (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (lf 132504104607917) (lf 66526963769369) (lf 1153060609606910172)) (node (node (lf 18143619768329) (lf 126457259802696) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472891) (lf 105784551419033653416149022) (lf 3195139)) (node (lf 10671579287) (lf 141300197728433) (lf 16175145191) (lf 3342667)) (node (lf 15570616456) (lf 15906611405) (lf 140203907735727) (lf 12482723847)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307602444) (lf 132506252353737) (lf 141303419363505)) (node (node (lf 10403094675) (lf 13087752250) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 136903761928345) (lf 2105473)) (node (node (lf 32437673631771) (lf 126458199326806) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211743) (lf 141302345490649) (lf 3408153)) (node (lf 35736342700049) (lf 1679557) (lf 1630363545496281130) (lf 3457383))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 91277957943850287122169894) (lf 14832836757) (lf 2039929)) (node (node (lf 10537345173) (lf 117660629778496) (lf 10537345173) (lf 10537345173)) (lf 66524816023577) (lf 68725987057741) (lf 70926620958785)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (lf 106115691372719) (lf 15772442787) (lf 3408183)) (node (lf 7084274890716363292816) (lf 119310502109321) (lf 68726792233005) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 972895731106496662) (lf 16846250171)) (node (node (lf 100615582834835) (lf 15436636262) (lf 100615582834835) (lf 100615582834835)) (lf 1548349) (lf 16980353229) (lf 141304224686305)) (node (lf 1302559) (lf 1581121) (lf 128108608413863) (lf 3547567)) (node (lf 56628540203047) (lf 1925327) (lf 1957999) (lf 3408255))) (node (node (node (lf 1695919) (lf 138550008840236) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 16711885015) (lf 1153060608667254972)) (node (node (lf 84628054252200188107210760) (lf 139651399532616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399599773) (lf 140202833862871) (lf 3293443)) (node (lf 14966579351) (lf 1153027620231151776) (lf 132506789404873) (lf 3490135)) (node (lf 32438747504683) (lf 778319) (lf 9372026984762366017742) (lf 1597447)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 846773498580123788) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 117660227125306) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 6241869851) (lf 70927023808625)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148527) (lf 141302345375905) (lf 3522841)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 16846282987) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 100066027552796) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 120960776290452) (lf 140754200363224)) (node (node (lf 10537312389) (lf 136352327729216) (lf 10537312389) (lf 10537312389)) (lf 1414164371881811994) (lf 15101305051) (lf 141304359002353)) (node (lf 85835946946058649289785356) (lf 140200686117023) (lf 129757943185604) (lf 3359035)) (node (lf 8265006124671490523280) (lf 8560262138234951729288) (lf 15906726061) (lf 3539321))) (node (node (node (lf 647185) (lf 102266124582956) (lf 647185) (lf 647185)) (lf 11879702701) (lf 53332287348809) (lf 14020102025498287898684)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 33539064438813) (lf 9298167940976811278492) (lf 141303956250817)) (node (lf 6375612447) (lf 96718788228421268288241696) (lf 1044962122311188646) (lf 3375433)) (node (lf 12282355879) (lf 1053962173398220994) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 1466515) (lf 123709622509721) (lf 1720445434923302974)) (node (node (lf 119307280507029) (lf 15034081376) (lf 119307280507029) (lf 119307280507029)) (lf 12953559197) (lf 140202699579551) (lf 3547567)) (node (lf 18144022470681) (lf 581699) (lf 16712081641) (lf 3277151)) (node (lf 10994736874783114616866) (lf 1827023) (lf 1974385) (lf 1695879))))) (node (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 62128917192781) (lf 111225898279995991998988336)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 12550824083) (lf 16711950553) (lf 140204578693311)) (node (node (lf 119307280490633) (lf 16643981391) (lf 119307280490633) (lf 119307280490633)) (lf 16980091037) (lf 106390194929471084095537232) (lf 3211535)) (node (lf 53330676293663) (lf 1613893) (lf 136905372803273) (lf 3440993))) (node (node (node (lf 882786900221427845) (lf 109961363914776) (lf 882786900221427845) (lf 882786900221427845)) (lf 3288719403) (lf 14430134419) (lf 2056403)) (node (node (lf 15944596496389) (lf 138550948364346) (lf 15944596496389) (lf 15944596496389)) (lf 104465887019174) (lf 16846151899) (lf 70927023611969)) (node (node (lf 120409073868947) (lf 139653010145376) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 9445746397715736690848) (lf 3178785)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 1941613) (lf 3457393))) (node (node (node (lf 10268778629) (lf 109961632350236) (lf 10268778629) (lf 10268778629)) (lf 16040452263) (lf 1540282755513507910) (lf 17114833147)) (node (node (lf 30238247673875) (lf 1597519) (lf 30238247673875) (lf 30238247673875)) (lf 103916399583387) (lf 139103053766813) (lf 141304358969537)) (node (lf 121506572230805) (lf 140200551866527) (lf 1892455) (lf 3350935)) (node (lf 12013854883) (lf 876623) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 66526426882073) (lf 141304224653501)) (node (node (lf 7896026205551489900678) (lf 13893173320) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723839311901) (lf 53332690001951) (lf 9482770506746634698944)) (node (lf 10805829783) (lf 106115691421857) (lf 62129454243913) (lf 3195211)) (node (lf 11812520072) (lf 15906513101) (lf 140203907735787) (lf 10470088732)))) (node (node (node (node (lf 1335443) (lf 16644104312) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 1458324) (lf 16711884953) (lf 1153061709118423230)) (node (node (lf 972861642219094152) (lf 17046683727) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356244511) (lf 106390194929469984315408416) (lf 3326223)) (node (lf 35736342732817) (lf 13758963909) (lf 1925227) (lf 3539297))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 3154468903) (lf 14832787605) (lf 1728691)) (node (node (lf 1220755) (lf 109964048269376) (lf 1220755) (lf 1220755)) (lf 35737953558553) (lf 68725987057755) (lf 70926889394241)) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405487) (lf 1859747) (lf 3522863)) (node (lf 106113677861009) (lf 99135754527527676485877768) (lf 68727060930637) (lf 3252619))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 122610110881943) (lf 17114816747)) (node (node (lf 47832447000599) (lf 15033172035) (lf 47832447000599) (lf 47832447000599)) (lf 9224227824150619963546) (lf 139103322218701) (lf 141304224751857)) (node (lf 8117414157133615939724) (lf 9371810785588751483038) (lf 1612349146718330918) (lf 3473729)) (node (lf 1368103) (lf 1794253) (lf 15906480301) (lf 3539325))) (node (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 12953460881) (lf 66526426767385) (lf 1153060609606910140)) (node (node (lf 31337759301641) (lf 131954818023496) (lf 31337759301641) (lf 31337759301641)) (lf 12685107373) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 12819095707) (lf 141300197728417) (lf 16712016103) (lf 3359063)) (node (lf 127555161342088) (lf 15906480269) (lf 140203773485287) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 103915728511147) (lf 132506252353681) (lf 141303419347121)) (node (node (lf 12013707411) (lf 109963645616186) (lf 12013707411) (lf 12013707411)) (lf 31339772698647) (lf 9150593986187843141784) (lf 70927023841393)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956087) (lf 123710025179297) (lf 3424537)) (node (lf 53328528744465) (lf 13758931077) (lf 16040960235) (lf 3506535))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 14564237461) (lf 8121032761)) (node (node (lf 10268876933) (lf 123158187999296) (lf 10268876933) (lf 10268876933)) (lf 1531963) (lf 53332555702301) (lf 70926084087873)) (node (node (lf 51129505521691) (lf 138555109113976) (lf 51129505521691) (lf 51129505521691)) (lf 106115691372703) (lf 15638225093) (lf 3424567)) (node (lf 8265006124671624773784) (lf 128107668906121) (lf 16175177963) (lf 3449251))) (node (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672337) (lf 999917878962077846) (lf 16846119099)) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026797) (lf 14832738461) (lf 141304224686273)) (node (lf 2214846491) (lf 70922862583841) (lf 131407143526599) (lf 3227973)) (node (lf 11745419427) (lf 1794243) (lf 62129856929895) (lf 3441023))) (node (node (node (lf 927837191354318982) (lf 139649520484396) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499315) (lf 14564384921) (lf 2089087)) (node (node (lf 84628054252200188107194376) (lf 14362001487) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139100906021037) (lf 123710025162911) (lf 3350935)) (node (lf 14966841503) (lf 1153027620231053472) (lf 16175145191) (lf 3539287)) (node (lf 32438613270563) (lf 909391) (lf 8855513644349823500462) (lf 1597575)))) (node (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (lf 1062952877965025450) (lf 1761491) (lf 9445818464107209818288)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 6376087579) (lf 70927023808609)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 34638576148511) (lf 9445746397716005191888) (lf 3326235)) (node (lf 106113677910173) (lf 98530627489893313900199942) (lf 16040943787) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 102265050841116) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 118761350267028) (lf 17181909224)) (node (node (lf 10537312389) (lf 138551351017536) (lf 10537312389) (lf 10537312389)) (lf 1414164371814563866) (lf 139103322218715) (lf 141304359002337)) (node (lf 85837127663781805736280084) (lf 105015911309487) (lf 15839592674) (lf 3391803)) (node (lf 1335331) (lf 8560262142083443769480) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 66526963769431) (lf 141304224768189)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860077) (lf 1826911) (lf 141303956119745)) (node (lf 6375596055) (lf 96718788228421268288176160) (lf 1071984270166769830) (lf 3408201)) (node (lf 15503581351) (lf 1679437) (lf 62129856897071) (lf 3244417))) (node (node (node (lf 5436219409) (lf 109963377180726) (lf 5436219409) (lf 5436219409)) (lf 12550856883) (lf 136903762043081) (lf 14093889002892771967038)) (node (node (lf 88520954929289) (lf 15435874383) (lf 88520954929289) (lf 88520954929289)) (lf 16980123837) (lf 8265145767599913156766) (lf 3383707)) (node (lf 35736342749213) (lf 1614019) (lf 16175145161) (lf 3318163)) (node (lf 102816082665643) (lf 1958095) (lf 62129856946225) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2471463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa4426846708c628f640c88470ae228f2554c52b083e18c421d86490c960e541ee4aa787321502552c3670ce12a8e278842508a12a8618b835a953f108421d4a9d8b3a18c254dc26300ed2a662db8a978a5a14f2545c0b9087d29b629981db0ab929463238a509493022c11e8076825305bc09441bd8cea19c42dc85c714d906de0db8067037901ee1d6807b075514760b3851c86830c8414d41b1836229220ffc1ff00ee04741a082cc83ff07fc5454a95872214f2549c5dd0c052a463128672951f1b044f94a8d8a5e14fa3b3c76707912a2e19f82ca95131aec3384a878916190a542c2d7114d0d161a2834700ed2a0e35f8a8189ea1a3a53fc20105a129f605a8a7b89b2107c21e43318c9a194c49d432f865e0cc253cc4e50cf929de12e807694eb1abc49b4a7386860aa23e8c6ff0fa219f250fc58d143d29c6185835e94df1924536c64b07b929ae4e087c2940b0cec19e80768f2328143c84a698b1a190a533c1dd00ed2996100821e94c709a40f84a618a5614f252fc305052129762e6853e8e431f1c3904a5b872229662e0854494af170429f4a5583c207b250dc3050515124e2498a1a94a7191c3364a518bd61a32527c65305a529361d084548a3b14740dc4a4b8c6620da524c6d906f1291e1c88540948b076414082aa83af075c0f34a4383b2079a1f7c21d043e0fbc02d4331866201da520c1dd066a0ab2152c1d905020a9251fc23b02d201da391c6fd0e4528f61c88a190a8128ee130807694730ba416e88a6946f09ec1454a35884210f2519c50f0df31be43c34a198c5614bc50c843e946313d42294a2f87221512516c3a10ab91cae3e3872a945702bc50b4a2984fa02a41464a2784ca079a055c48d0156043a512c6290ce5288e2b181ec944309e41454a1f892a191250ec6cf0c89286e36886448a5310542944a198156005250bc4230141225644a87ef0029285635f88b6942702ec1494a11817612340874a0f8b0a07b24f0c9e106b528364e08782941718b42a04a098a5e1502503c4750c811cee39d84490dfa1dda502c7d30f41280e190867c94031e4c4c849ff81e61cce39987d30e2527f603183c90e0e1f043b349fb854e0aac0b980e4885718ac215854093f30d744b7829a93ef133421e463d8afa18f24fac4d90ce127ce323866e93e3132c21e49ef8ade18fa4f6c27d015e0a3a4f5c50913d31d443c5c78d0f15277624786428f8b1f143e387849343107c22a4793918a1fe43c988f30c6623c44d0828f015e030c00a852f13ba279e2a089e5886e190a4eec79311e618cc4ee49af93821e824d0c62d0c5e09f413d80150732030c2a0863b087d1e4e3fc88c50f2622bc17f89a0931309f4057828c8f271e4c47a86bb11e226bc41382b50d7e23ac23681990d7a23bc34a87f9118a26242b186390f6a1be43a689e513430a2c149827d04f626824f2c2d5060a0d8c12a88648f271fe44628793131326244f2862d0cce0a2a4f2c9890a8a18b42978399051e02bc00a47938f2616044774793935e209c3c9818b108e277e183897581820a4a3c9c563135e209c4ef88f1056a25d434a87f9118a15cc47685dd0cf61f443eb86ff0df21d243c9836106ba153c12582d5039e079c1458293003e26b24efc58313c925d64ba89de93cb1fe446289890c5a277c4d788270da223ac0cc86cf11de1a543fc88c50516262416a83050a562194476825513c717741af89e1931e19ea4efc311112e267e179828a931f263c3e8475389ca1d4c4cf867c93bb160c47849db8f6e1e4a4bac27704f225d443f49af8ff2231405d828f052618bc13e827b0cd226ba4ecc0bb13af0bfc14949d58176132c4e9c48913a310f44e7c62f051d273624189c293971bf439d49c98c5e271e05d828e938b123c4e1c5830c8527063e987d0937f030c14949bd8f261edc3eb49bb8c9a18c24dcc363136f259c31c49b58f6e1ed24d9c7490e9a1bfc37c87330fa21ed414c867b0a9218e2216c9610a5a150c1cc842d135a18c24d8c52b0ae6156a4d7c441073200524d6c27d04f600524d5c16d0132038a4d4c6ff0ede11224d3c5dd0c0926962728508934702bc4d0c0c30029267e37e87dc933b136433949898a8214fc333828b052609f413d898893370abc18b80cf0cfa0a6c4ccc7d70e6f1edc39b49978fae26563db87709327108431849918b0618fa4c7c7d30e91263623388e89317107c2284989804a00524c3c17b130b00ec07a404380c6010c38287bf0e01260e06082908e1f073c2a746f780c61bdc3874981897214224bfc1c503c525f62e2853e92f71d2c4bcc7c70f8925de247864092eb0c3444b49738b8219b24b8c7d30f2125be3a4896d8fa61cca4b5c5890c7d25a61ae89678f6a25963db874c8de3000403186ed0f821c1a377c0010de21bba4b1c6fd0ea5258626184d507b9257e22c895d818a0a6a4adc4bf099e0f724acc06700d20d324abc00107921bbc3d7876892ab132c336495385fe19ba4a8c08903d51cc6399829a84b7018c12d87050f7e1cc20d5c63311e506860d581a100ed253e2bb81e103dd0f661ec8014929b07542ef854e9297101c25b850e929312c42708508928f251c22f846911d1251e489846311d5251622f846d1059250e1c8843a9283221422f8886927f2294439893105ae0c3412a835a927b1fac3f982b1101d) (q (ReplayFast.packedGroup 6 0x218c00a4765918a00523b1c8c900291d8646380148e8f1fd400a43d787ae00521c0c38100290e0e1c18014879b0f3400a437f86fe00521c2c38500291d163a387448e3f1d1c38f40638efe018a000c77f00011d563e087668ddb1f0437646fb8f7e1bea11ac755046900763aa801c8e7f1edc3b0472f8f8e1cfa0b1c78d02c51cb63c687748e4b1e343b247058f521c12040c7a901011c463d487a68e1b1ea43ca47098f521d8a2cac79b0b2908d639782348e0b1cb411a41638e4a058a040c7110101018e38680628df71c1403146f58e12018a00ec6fb0039000637a8000805b00b457b41ff84fe07fa519c56b14652b961718ae4837b0dfc0de4a19870a2862021c02b0085256e1c2895a961710845854abd8b7e2af228ec08d0a392ca613d8a5e94c716045314a0f8096283a2f2c3f70bc913be1fa84ee89db0fd4276438b86f60e2a020c02b00810e7e018839e859f0fe41674a4987fe29224bfc27b14350136019804c88370fe420d441987f2106220ec3f90839039601a80e481d300d407440e3806a038a073c03501cd08fe11f897e8bef0ffc2fb41e3806e078a280c3fd0a0117d61ff85f48bf30ffc2fc450387fa140a27fc3fd09fd0e9e1c083a687470e041d145fb87fe17ea1d2c38107492abe1218b28820b00cc0824147828e2aba4d5c03513552d864508569112d0f961f280628ddb1bb400047d3808a079a3a0c7550e811cf63e9873c947f022c51f4a7784ce29da5afc52f0399037e06f82a88fa3137c3e84b5d89ea105423c851e96b708041654b598caa0b2a5abc26700ed2d564e087b096a703841544b2d91362cb25a8c27f0caa080c16540b181622d3e023810a969b01240854b4b82560b325a4c5810c451e7613283788e87073c0f7472780c61c143df87268e1717142a2432986521d0c03143e58f3a1c2a167c3e508390b26167862905912d1e06b8452968b07ec15d4b43804215025a0c3ff07f6157a533c2a9054e03645334b3f8b02151259ec1dd054d2cee2b2856b11d9128e25184a108a12ce60628448966f0cdc19a8076966b00dc01c855e947709bc51d434b86920d2c03b4179818a05e2599c3ff07f218822f9c4090c15077e0ef85f30ab52cc62958558965f03142294b218a562c82596c7ef00ed2cae06284df08a52ca62cf8206964f080410e4b2584020732591c4e1088d1ebe34c867c8eaf1ebc3ab47b58f6a1edc3d247038f5e1c0a590c5eb0ab12c7e1d584470ee32ac43ae46f98df21dc2082c085003e0414026476f8fa61dbc2254a1d8b12287258ec4d90edb1104221841f092d0f263b683c8963718cc49c4b198b1a2a1a58bcaf112de0d7258ac27905de0a42589c0f512ca0d8a588c5a70ce52c3e26c843c961b107c239843c9617130c2554b0988160eba583c63312752c163178290960718ac2b04b0184ee0a3a57fc28f0c5e10fa519c6b1081218e451987b495fb0bf41494afb85e20a2a57cc2af061a0d644b78af095ef032c06386f095eb1b7c23d864088ff11fc5344af38dba25aa578c0cf05352bbe2c1854095db07644fd425f84d6097c03b4aeb831a143a574c46b15a51c7624386df0c811c5e3db87168dfb1bf438e4ae184aa0ad45704ae7890e1902383c70700c52b9623682b504aa2b72537c6471222238c53786250b961daa571c0bb05191cc618389828dff1bfc067873095c31acc4dc4237846e082256fc1e1054d2b7635a819313712b6e369863e95b318a41454ad78ada14fa56ac6d1124d2b4e204850e95a30b6456747698ed20f22567c18b06b92b362c684950c85120e2418640959715cc29f4ac981ba0aa2563c0ff03cd2b160ec82a68ed70e542a146f387921bcc3b54ac3847e07141054ac18c7203cc3dd871b8f1a1c6a4adc6250a5a256c3364abf85560a9c062830b01e60d644b2c9650e2d2af617b820304452aee06e82aa957311bc31c4ab58ae607a2559c02d005e0a720dec1bd0cde0fa45374aa989862aa2558c7d30edd2abe04a8a3d894a04aa4d6c2eb14411d0e385879d0e85268e2c181ec92c30e5421d442d947a21443198857109621142168391072a211c2b48a6f135a268c2e085bb10a60f742108961155d26b651e8851085a0e4442385690fce21141cc89ad0c66215c2658439109e0a4423482ff0c721ad442049a3908a212c3198857072a29bc51e88510722211c2b4866d0d2a18e42318961083e21324b0c45b08de10f405d8818885b18cc42b884b108a1f9c4b085430c4a18ac297842d134611024b0ca3d10a218cc42b884b108a17042dd85cb10a60f744b085650842192c21d845b155f18e434a86b3156128f63198857109621142958a3d0732030c2a185bb0b960f744b08aa98842110251ec52b0c66215c4258845155e28f45548639156a0e5455c853f0b8216ec5594ab98c66215c2b6853b10a61acc34e884110b22ade17f8a8e956b14ac3198857109621142a085430ada16ec2e58ab390a60f744b086b30c962ac64208aad85fe19c2555c52b072215c42a04aa98a5618cc42b884b108a2aa42658961109e16ec2348aab0a8528f62958aaf108a1f9c34a8aad109e18e422d846908da28f2557c63310ae158c2a0853f07221704423856b10a52ab634a852b0c66215c36a84cb10a62aa431c85630ad61504555c391108d2aa63f38845135a18cc42b884b08b6) (ReplayFast.packedGroup 6 0x22944e980bb103e161444b846f0ae622842b18633114e02bc06188950a5e30b445180c1107e028c3f787ed113222741ce8aed10f2033c159844b0eee1dcc37e89cb0e1a03cc578854d129a062c0c4817d0bba0ca2576c27b15d9279e2c189e6989b072432181e903da122c043804c9897191c3184c49831a03ca4f3c9d3015e030c44a852f13cd27964f28544988f270453c41bd8b8219bc0de86250a7931161f4854498871cb43cb4c418d761a3261fc6bb0c811e263848788986330941b14c29913616ec2e58b6695ff0a3c57f827d04f630a24e9c9d3114a0a3c316827d04f622541cc8aee985f14ac2ae49d38c66229c4e983071861274e31988a7107e30bc4498c3105aa0c1442e89d3051e18b43fb866b0a85274e1c8889716c2274c158828f04ee21e24e9c9d304aa228c61ecc2d186f18b414749d393a630cc44f49d38996274c61b4b61912e15ac5b088a3187714ac6164c398c5e10f261bc81f031611bc4dc8ae10d2a1a844518c3594de25ca619c46915b930c644d87ef052230ac13e827b0b76172c44a8b6707322aa2617c63313ae229a616c58114ad30ae148862d04fa09ec2a18c2987320dfa0c3c315030e0d7260ac2db1829309e1af860b184b1c443a74c0591260b8416f8841180a217a611c4751315308612282470d192d6e1428b5a953709cc54d4bdd8d4e2f7260fc27905de0a2a04dc09b01d13076140828306fd306e1c88c170a81306627a898a982f18ac21f49af8cf226bc3014c1585aa0b9c5e9cbd3107d304e2ea854c9823139433c4c0f8a5e25f2135c2fb04d5303657b829c95eb247c57a8914981720ec394876697c3214405e8be0981320f405e87a6980f211c05e8764880f0c0c2034b7787e20fcc5df8b77075d30161818b82980709f413d87a898030c8453c899915e10c7e363863e863b0c7c18e86f497ff10a413e863097c32144056878c940b14ac4be426b86ea0de41358a0482af0c3c1ae81570579032e0658be097fb179c327868a97f71f9442189fc97db13d45f6415380ae054a5e9c28b052609f413d8bd297f309ec3db4bf7864219ea15fc321057d2fd619c82a897e70bf417d883a97e30fc41fa850697df09f43d34bed88f2148a5f5c4250c612fa60c58ae097cf00fc07b4be58a5e150a5f1c18306b92f8618f829a97bf2434009800900221efa5eec19906b92da63258649105600245b44bdb96e2171c45d4bd9882214925eac5c90ba22f525ebc5c10b962f5648280130012004400a43278b8221c2192c327064a1c1a5e9c0bd11292da641586490c962da25e8c1910a1d2f3e16c819306b92f3605680bd0f6d2f2e37686ef0e0e176c3b44bc985fe0c1c4204bc784ee0a325e2c6c10db2249a50aca1511812f0e5e089350daa249a5e0c6bf0d7a24825dfc3f107ee18225dec305060e20ea5ddc9b50c712ee61c183850c612ede1f883f50a192ed648786c111612ece47d86d512052ec65d888c10d7a22ea5d8c6c10dae24d25d7c5cd0ce52eb60c1815f01e52eae1fb83f50cf12a465488542975317542ad4ba786222de25d2c5dd0cf12e8e06280f29743242433a86710b72171c3258b62973f044c26f84aa973b17745bc8b9b935e18125ccc6490b7619ca5cbc31115a12e56183867096e322cc5b84b6580122d92070c0e108a92e4e0fd89fc97230c4453c4b8f8b2e17da5c6c2a7055605cc5c5c09301c92e260cc818b109d2e1e4418013001200443d340e181c214042284b858a5615bc29f4b8384ee0a2a5c0ca7911092dfe2ac855d048e17e24cbc997088d2df6188835b131e2de25bdc40b080613a25bcc5dd0cf52dde39f87a496cf00245b34b6380122d8a274c4e309d227f2581cb0308b12dd643488710b8e2dae0048b6a96e71b4c35d88c096e3004c00880090f352dbe05e80ad0f512db613d87be8e331c2438c472984fa101e056828c83fb101c4fe400180021ca40fe4b6b8022004c3b34b69802600443db4b678026004444a4b65802600443bf44ed8efa13b25b1c01300221ea2585c6d30da222da57bc7390e5a112a527ca4f10760b5c41f4a4f85b20b8c42e4a338972064c09f498d82da026407448e385ea015410e46f1919e23ec40186f091bf105c36486228f031bdc3c048c9884213cc46448db84ca0dc246bc20116b2004a463c8c711f923563db84670f2923463e0846d0f6d23364a2891308ce20ba464c6570955231e22f88f8918b20e423788f4915b22b44c68826915b118c237882c90fb21f4417846f11d521f62368469104d218e2968630908b09fc1a18a4e904b0a1c14283d687d70fb41f584409003195c3fa82cc8ff70a1416847f78c5e11023fac12707ad1f9e1bf844083ff0bd40ff47c788d228ca00ac80b00291f0640287c08f7f204c3df47b78fc61eda3d4c80f0f511e9e3f587a68f371fcc3cd479590021e523c6c8090f191dfe3f3877e8eeb205c3ba47678fd21d9a3b2c7f90ec91d863258b0a87bb1ff41ee47478ff61d82014c0290e8d0e0601c8380847f00dc11f43a787f60e9a1d1c3fb07450e961fd83a48ec71ff43b1439f87e60df41cf43dd8fee0f72009c01307b9002600483dc802300441ee401591ae00523e0c8d100291efe46f80148f6f209400a47a991b600523d3c87d00291e6e45680148f2b233400a478d91aa00523bfc84500291dd647180148ecf))) (q (ReplayFast.packedGroup 6 0x20bc58c88270fc6151c1d28c65105a117427289971149282e505828e9a4f22cc41582af1105329665281ec9a4b0aac0b982a69a4722e415788888b2b175c0fd85949a4322d415788849a3f221c15788b69a3b02bc0618bb8984f1adc0cc8409184d31ae1ce80cf18d6153268ac035006e0ab267dc46b08121aac68a44c1898212aa504c99116321a5435d86c70d861b145048827106e2084419882f0b0633ec67f881906060bc468e4cff9386116c2c18d0d081212e40c987c50b4e2e1467f88309a3b20ac1848d170182341c5fc828e9a1b30541728c1f10351f1625c81930f8933fe2b384090c86116c23a850f105a1e143c3839d12f21cfc32e83ab070e33fa683caa70732341c29684d7098a0022504c5831411313601a80370555282636386431a1a28243218c4d051e18b413e827b154e1e6a626c0c3015e10dc3cd8c4d0a8128261578d1b051e030c057843714121e9a68dc62d04fa09ec2a083990f4d34661498a37051618b413e8541004a1e9a68bc27d015a0a3a68ac18d09721f1628787c50cb9336616a8cd89a27223c15788be9a2322bc157887e9a1b09dc321828f015e11d406184371a1a00dc0ec8d0f870a1502686c9fb006607b2685c1e9010e09d21a4c1dd06920a9a621cc43089534262cd8630808b099c02281f0958b0a045624d07954e02fc682c62b0881340e0f082aa9a030c440cc835e81cb026407245e38632178c33d441d87ce107267fc5a70a8933f605787b699f70a4c1458a370c5a09f42a080250f6d12462c684908c8b02f414944918922191267cc2f1051933de326827905e60b3267ac83d060e3026394828b04f630241494cf390ea1aec43b4cf185fa2f1a677c8b904aa21ba676cced0dba1b4c4994ced91761b3c45f4ceb99aa230436188ba99d31b6c36f88ba99cf24a436e88b899cb22d436e891699c70c845bc4ce18f361b7400a4cdf887a10ec057837e96172c2c49249f1855e27c266ec8c1055e224266dc241040d336613e82e9051a02b442049a993521e0a66bc6bb0c7d335636386dd1269334e45b86dd1241333e3218ccf0c7d33460678321153a266453c4ccf89221b9a0e3c1c7199b09f43cd4ccb87fe0ff43454a9d86420a824f8c85b04aa222a4a7cc1f02f922963538a7882db0bcc17f88a5062222f2072c16d01c9185623889f08aaf13cc328868e892b0a041c043b38d5e1adc499408783d2021c0f6409d83c215e4666809d07660a9c156862d006a157458c83a2876715e4321849503c209242ab855d00720ecc0f6455793de07842bc8557199e332c30a81ee892b07842bc8c790ab62cd41d1862d092a27ea04ec57903c20274295855a813b078414182a7055605cc0058ccd0af2190c4f78b41013a2a6c4a783b3185d027614182a704921a14155809d199e2a742fc4ccf8c5a14c415386850bf133362bc8ca2999700cc0f08579168231e42ae86250c5a14cc15582a7177205cc124804500ed33260f08277055600d42bc864313f6040c52a43b387660e8a663c34306112d964258b6498a30e7422e84e518a12df63528b7c998b24242dd85cb16c5330e48485c70b722d8a660c64d0cae2f7a65fc8a905c22162122c241048a07325f5c65117d511f616e82bc88530f74008801307060e043ca84f508b2114423e80e2812b10a404a84aa8a5312142944cbd8606260a65dc26f04c22cdc03b8cb981b20ab265bc0dd08ee26820d8c30104ca06c265ac11102ce043a659c4f508a1294635e8a5094c315b45304a058ada2812658c27103d12f4e16a82e917a532be2dc866e995b006c1c54b218ada2c82655c4f50d921a2a654c5eb194f1a2c0bb868c84d70c7c2c686c713de099413582fb05160a4c1b9827b020a0cec0f181e6994b0a3c00f804c994711d43214ca1883e11d421e47438e860a7264fc1990d5e0d8a550c69b15413276034804c8c8b1b7c32247338e662bc264dcab1089932660678465073a303264bc27b04fa225264ac67d141a1422632c41f08ea308c4d08c6502ea10f4250850093ef03044fb4b9b973619ea649c0a50ddd3246361896a991f14ac29781e283370d6c1b181870626066c4fe49bd8bba26f2646c6c712ed1dc63b8844c991705d40744c898d8e1902643cc730a0d138627384e113f932161ce844a8bc32ac422345d98bc217644fe4c8393821eba640c01f03d931fe01081ec952710242b38a9298fb015c112821d0b32082a63dc18d130131e62bc855e98ef107c4a149bd96f226f42a94c758ace0e741d74c738df2111a638c5dd0a9931be2be8a0898db0b941ad4c6b98861132634c6730c4a14fa633c4090a19319622a845102ea024c0714c6393822de2630c9e90a19317e20f843a932f0e744cb4c5d8af2190a62dc5310c61316605c843f0042043a62bc4c308792a2e1c98a8a83fb103c0fe4c5588c22f744d487488f231e443044c538c96130c33847918f221532628c54d189f1e5c5f4c72d088d2a4e3518a9296c309bc1bc49e78c9219ba4e9c2490bed1fbe5278be882fb274c4f388a50c66229c06080bb015e030c41f881f112a09ec2978c2d11460ca4449818b056a1acc0be8a5d0a822174527839104aa225c5b0846f13710ca617f828a82fb279c4528633114e274c05780c3112a14bc194827b02fa1fb620f86308653226c325864918521dac5b3417d93ce) (q (ReplayFast.packedGroup 6 0x14fc3168d2e918f242454388b3118e0ad4158882b110630ae05d8b00918f001448283f907fe231c2c08618918f0014484890518562b5c48083cb07a60f54319890d060e2d94179889b150e22cc34a86bd0daa244447e8311179e1d344da85810a8a0e4446388e70ad218e2615c9090c66243400289050ffa35ec3398581185610e42a24d7b921218cc48689050c4a30b2543c9090c66243448286d7150d231e1fd83fd08b6262c4634d2b861a2f3a0a3c27900e60b340a3829099e30bcc1464bd7818233c2599c4cb0a3d2c9605d8afe800b2414002890907a60f545eb86330e4d001659289050b12161c03a800503c609ec637828f086e270a2c3c3fb07fe2cc2002c5891322076430b81f11a561d8c002806b1386161c247804c964b24145998b25121932c62c08cb09af31d5412682530e0d2c9659284d29ae71a444884b5787220ee2599c3d307aa2f5a595c18b15f12c9e2658670964b15f40f4861713212a1e2c082711665134e3198908835b1b640d684d30a4929fe360869094ef0be451b48e38d82332a46bcd1111651fee6288b1911cd1dae1ff83fd12221aec345435199462a1c1d1434592ca03c214fc96d053d0bd635686971181053e595867c823b076c5924059840200340038a7f05ea053c46b82c900b204740068a77164d08ee32689f483ff173c3b5414f801a07fc4718a3f0476053c0b78b56829f0804006800714fe0bd40a787fb09ae004a197c5bd1ae507fe100800d000e29fc17a828500b20154009832f068a14d43fd865502de07fc122835091c70804006800714fe0bd41428b2711c6016400985350ff609140b780769aef22dc45d88af1182314445c4d758ba216fc0094d738b9e004a5c0cb81110d35c618b89e09adf1aec3238d6d8cde0fb43384a25944a0a426b5c8c10d8a22da6b4c93912461b244984d6786420a6253fc2f50246195c4128a7e981304cc6044d6587321fda6b1c62107ce186a6b0c241043935666ac888e97df09ec5f747fb8caa1fea6afc5b70a7d357632b812305992d662cc8b58968f109c5a34d5b818211026acc6331119320e5ee8c830e91355e25c819309ca117464a4d559a4a0a9c0e68241069d19665dc83d907ae19622c3c587150d1c9e2e185b717bd0676393819c9aa71ca451b86450f7d3546185830d0d1e194c0be4b25850a14cc5924ba9839e2ea26a7ca6f1a9b130c3364d1b84ee346a3f7c20d0fdd1c6601f87188f8b1abc3e247d380161f4a30ac41f0c29352e329864f0ca22d9a6a4c6a316f12f2e1fb8bca98ab139462a47ef82661fba38cc46b0e3131ae2328c6a96f70fd45bd45d987ee17620fec3f103f913861fa84e089d30fd42744d238c56348a66cc2e519b11f1617387c498fb001c63e4bfb90922fea46bc28511ad2bb60068aec97a716145234a3385be2f4a400c2e714651f4e32b88008c23099c3e942198c2208624f6c0eb13d92b5e2958ad6980b3054602440784fa101a5c8c6a717212e9e3528ba6919312f44644b7597aa2dd2669cce919a529862e08a60979b02cc5e64bd58b7e2f525e2c5bb17ad28565e28a14864f17341934b6b90d22daa5b3c89b16cd2d8e4848b62998319546604c9784f2325a1d3c039074d0e9601c83a49a7724440048d3a837b0bfc0de47338e6603ca4d1c0471346351e0f8823903c5351605b828e8c7b24d4675863c8e33102c0cb83af0e3203d2074cc59196a03a228ec391087d0efe0258111077e14740874d438b7e19ba6a0c6ab0cb931260678461189134fe2048567075534f62d3865c9a77244400980110ee9336e20f89189003049c143800f000a0f6c4008cdb05a134e61ce876e9a6f0a0c3d44d3584de1f4a196c32d04fe0a9a699c5850a792a5e1c88585152d34c60f08c2f8ae630ba696c5bb0cdd27ee62689fa874700e41d14b53966e2d4c03b4087810e01340f6433f84fe077419f82a69a4710ec21e802501260e12690c4e518cd347e31784509a23160c56d4c738b06328a4f6c8a514122c646888cdd18e627b44f78d2315ce347c6288a071a4131462b385dd18a1346621b854093db27b42c18ce11a030a3c3168aa6843308642cb85d299c3001c00f8c81004a07c42a082390a56078a4f6c8a5141227b463d86e693e3030414749ed914a28244f88ce113da1e6a670ca370cce33262c18a8c93e3337463d86e713e2347a652c2f3146d27c6157869518e6160c68c82d50cce0c141798b8513e205f46918ba7131e340263dc583090e190a639c88b055e22ea452ca09163217f42c48af312d61b3c36d88a518e6344466e8d131a3e11ac6518d2109ca31ec67080c11a2e0a3c316827b154e329263dc69518f61e144bc84b91a5a332432e862d0b4e34be4f2828e9a5b0b54170828b04f205f2670c83d055e2102664c4b918f61e144bc865d0b4e14fa652c7a7055e3382576c00f15d931ce69688a512d616245048b19194a31943678c730f7e02bc5804be9873a2fa2639c5890c86116c36d8b010d2a02bc060877519921e543e087650efe1e342728c7b073a31ca696c5891945329613b81d9010e3292695cb01003e07c2694c40b0a191be637c844c914b22943f185890c862c0423a80af01862bb43db4c6581862c02452c96b16321f8c45288310b12190c5c2852b0c1a156423a83a2914b282441c881d15e6208418b896b0db6) (ReplayFast.packedGroup 6 0x147c24484851056239c0a6869d0d66244453788b3154a026a0a6c073121200142b5806b013303ec4868ab900eb0ad415981ad116501ce07d890d07f20ff403988fd0da2121c5994073813224040398131105501ce04c89011b02220c03a8461019e01ca098c57913b901ce03980991202360444183fb07fe31e40e78075020e103c54e889a820f139439d409980ea01cc3fd800480eb0fec1fe809880d701ac207889a80d701ac48480fb121a01d446b4099984623e203ac06b121201cc3d889c112da03ec486800507f60ff41ff83550d4a0c445d3867d1202360463c85791106073c2ac8d67054218ac69380c508b2124c47c84e511f901ce07d890d1222191c3b5406b8f7a258c3d8896d01f6243400283f907fa026445986b300d60a1c44182b1081e226c1868299039e134c434830500e6092c03a884b05b22f3c1ae88fd02f61484083829280eb03ec486830500ea101c63e876304f632f2039c0050f7a258c04c88b300d60a1c441840f1136134c43480fb121a0c1418682b10d660f4c039814706c20b640bd884b080e04c4060814c89a71acc12a842785ae051a207c0fb121a0f2e1798a20850f03ec4868277050e267c44d4287800a22cc07d890d04ee286c43482550f7a258c3d889c1056e0b5c1e582871222191c66586bf11fa064c0cc884b10560f561838a868797226c459800500ea01cc33b8ba7069e134c480414785620c341ad406b81321ef44b180fb121a001445986b307961364265884b11fa064c207806b19820bcc0a3406b909603ec486800500ea01ac1ea83cb11360b64143824b04aa21a41828225043e016c003820a881f03ec48684d9109622cc26588fd032600143598665081e226c16c828704aa21a42138bcf0562286c240c2771105109e1fe83ff06160c446b94287800a1acc07d890d050e0d7a207c0fb121a198433584d9109622cc26588fd032600140a3cc1f10d2051c12a82e314e10ede0028565155624021a9c19915c10bb61ce8d3e85930fec1fe8cc8850f0c2c18889a71221026607d890d0132244432388e2838b103c5e841b185662bc204cc0990cee06c2083c06b03ce07a400f83b7020e01320d8c07500e606c44d68352836303ec0d3890c835b220c0d3c2ff1705038e5d1845681630314156409b81f624341fe83ff14fd02663dc871101f624341fd807507aa0ff41e583ff0e1e3464581889b1afe3304176891101c6026404d82cd059218b431782850ac211641038901035a23e204dc0fb121a0bb41e58cc107a601cc04d82cb050a0a1c0958763034e02c204dc0050d3a03ec48682ed0f761e2c03a83d5013623e42138b410af60714473820708c6236c0d8817b1a4223f2213c0fb121a0f4c03a807307aa24040d68207001e29dc09541ad800a177434e87b1138203ec48681b1182223f204dc0fb121a0bb41fd83d300ea01cc1ea83fd08b2109c0958a77034e236c103409981f6243417683cb19820f4c03a807307aa0fe41fe809b131a026409581ad034e23f446d8371049612041658a77040d1206002869d07f60ff41ff862d0c5e15842288901090215942ee88e70812182204dc0fb121a0bb41e58cc107f601d403983d507fa0b34164862f050a026c22882070202236a071c7b10e1e2c0c44d8d7f122235f44158ab101c623e42338b271af623f2593cb0301f6243444d82ed0db203ec1e58cc1164e24326bec82b1106033c07188f89607346438788830f6227044b680fb121a00141fd83fd07fe35f46c3882b05662bc414d88f9018a1164581862712021a4c488869d16f1361e07d8d871219346638787b112da03ec4868d191b0f0bfc51b8a290b0e1d8a68cc1cf110620ac1598d191136038c47c8ccf819e0a72071cccf01c5346607d890d1afa0a62071c0fb121a0fec03983fd0796330417682cd0c5e0a1c0718458999f0fec1fe89ab1993107c22c470f800a03ec48689a71222134c48085dd0aca1ec44b8870f16af09dc15344d387f60ffc0f082a70c5a158207dc0fb09a515be2448b24876b0fec1fc858516ad085e23b8b2481f703ec4598217076a1c7447e43b5800a0ed41fd83f90ade23e462888e70b1a122c5ab456f87f60ff461143b58ade240210bc0fb11662444363899081f70d5432d80050bfa01d4039806b07fa0ffc269858301f6085c67086431992307c1a68d1903da041c0268ccf076a1a4c31285409a33160c321856f00ea078c0e48d18999315bc2c180050bfa01d41ea83cb0ba6342c66481e2842f134c2c1828f0c5a09ec13e8aa70ec503ee13b828f000a0f541e983cb01f62d9c60f865b0bfa174c31989090b06279207dc65b056e09dc14780fb03b202bc061876281f70d5407d8277051e0a2c03a83d50556024c10b8303017a08245af8762842f09dc147828b06aa0c240618277051601ac3b1852f039a2f4c10b8d85809a079a07dc277051e0a2c05b80b301520c243b181d90a5e0734155821701f6079a6c1c39d088d36060f08579168107060e0829c82a302f402b8150897716bc25d865c9aff0f541e983cb16ce0ff41ff8d4b06661a4a581c3fb07fa0ffc5814d7d87fa0ffc185832114fe24426bdc4e5089107161fd83ff039607142b04a8781662f1a4d3c3fd07fe191c34949058176123c57f48c78ac6269a2c3c0b7052515be2b78586800b241446380050afa)))) (q (q (ReplayFast.packedGroup 6 0x2e0427288790fb6012c508872d16712e4e3f58216913b1a9c615845b08ee123443c8317113a139467a81931b023624158890711b220344788db1060a0bcc439817d172232543ee87db096e12c44b187410f160d7c23e82bb1a52093408a8b929b13064c3a94d8185aa284a67acc2b08b611dc246887914ae360415880bb1b2a35d252bc0b51b391d4e18b86a70ea60d7244ec45b1afe23a41588dad109a064c44e835d0e9a26d431c85630ad615a448b8a57122922764268d8905b209e444e48798d4e221443f8dab09ca33d443c819317221f6c4cb878b1112319c61d888a9b832224445888518a221fa6dfc5890dcd32d60888cb5011606e26dec63310a936ee56a864294af14ac52b4db98a5a16ec29f4db7946e28a42c3879a9b6b07ec5bd4db398060a3a6d8ca371ad60a4a6d7c2550ff627a41af4dad860e02cc1494dab85e609e451b8cf11a8a02a43d34da98326369e171835c9b4b0c141494da392da2572095c2cb02560b426d0cb9916d5367e13d837e9b33064c173835c931f1a9c4c740dd860e037426c8627084236645ca4d9d860e13646cb4d9b90ea0b6c42e4107820e0a6a095c16f025526666b389990cf933e6059827919f136663398cc30dd12cbe3178b2f053528ee2618a3a9b2f35f45cc86270c9626342204d9584f233c2693c6a70d3e22f24ddc27913752f462e68bd09a2b0c5c1888878961f015c60147098e121ee2058c1d9061602c2160c1d9158a14bc6aa82c1039929562b98a54869f012c1c885850779043e019810e81bb02d458740ab8096037452280dd083e02ac6934073806a00dc036806f1a2a01cc1a74d9390a2214c62888469b2321ac4328c5110e11856261861481c303844a489fc87730e442bf83b896ab1a9c22f8b9116aa18e26c7c1e704ba099c03b4c718ace31c26c6c35d06b601f4126819c8fcf0e0c3f34d8b8c66215a6bac42d16aa35d26c4c2d515c5361e201850697a319345e84d81891e21526bfc48f123135f633986710b821ba2694c1911a5135ee17b8bae9aeb21345c8883e8b9317243384d7392362e4445345c98ce617243744d6b815202dc3d4498f979e263c5c84d3b83c209dc2998d549a6f192462d4a7b818229ea693c0dd08ee32dc62c8380850718b458182829a4713545efc00900262f7a690c6a90d6a249268cc64f0ca2004a683c6a90d6624ca665c0890c3915d635e8574999316f42a1440783c2101a660c3990a85068e0d781a300ed32ee2e185b716c531de32884fb0d15318614386729883173c2de8b62982311dc53e4bdf80221eda5edc31304a20d6a5e8c2f70cdd0ffe00483fe9747191c6204b5389922d8a2bacb210b8229841d183b10ae92d062e68542966f19444c64b338a86173c2de8b63097a2a7a1a5cc4d06960eda593c86313192c964f48362960715cc5534ad58af216341d248b39166037c3d44ad38c8e1afc3454aa58d5a24c254dc5bf16c52a1e38d80f294ff17441034a77898e136c5c34a738b76150a538c5c316c5299e3278862949b15cc2958aa7050618c251fc6bd0ce128ee26a899e850707841418c2e945b026404d49a78ca226342a0406b80d628b224ac4d5098634ea141c2830929149e238898d18bd11e623c85269213133c484414d8996107c2388631029a317a4cfc0110012004c3e0498d87320e544adc3dd0022004c1bf49118022004c004878c921b1354484c5cb14a52406297863091fb0e542e7854489af131426b8b6291f319c46b684c316c5239e2f58caa91c709fc53948db88f2132c63b45758bd615d430c48d78ca609fc31848b3850234da44dc8bb0b722f6a441c6bd12e521a62108b62909700d401c8454905717b403b47fd94de27d23fdc6b715a51dae3b58d6a8b470e1c2d1476b8dbe1b1c49347638ec62b5449d47638d761b14492473b8d5a2482387c6af06b9198612a81990d6e0d8a30ac4d516e1168e25684428adf23b423289148ac30664630835c8a43169c5c24493895a3282240c50f093613ba214c5a3039906b620f81ac800b001451d41bd800a06f2207c0051ae90cbe002832e80b3001402c4407800a32ea1ffc00508510ff60028b5287f70014683426b800a09aa1fcc00515350026002800880230014008425f800a097a009c00500250f860028b3687a7001451f434b800a0d2a1dbc00514cd0ed6002895a80ef001403b41a1800a0682164c52b072a18c432a865716c508ee17c823a855710ec012843c850f130c26a8b62835b11cc4a1414d887a009460e40fb8722110a07cc85509b224da070c50907c2143204dc85709ae13145ef409989b2130c26a8b6480eb328448d407384fe0aaa035c5330c560e842398a4d1316038401a84a11a45001603a800511ce12141da400581f6243403a84cb00e6242400283f907fa15ac035845b08de118c290882b11f20b2407c861480d703ec486807501361b64459869500e6242403587fd0c720ad42b7882a80eb01cc484800511fa1ac404c882b00ea0534473407580ea0ed204cc0750ffa2c9203ac0731212001447e86b100d6116c03a882b091a239c2b586391b0e02ec459828f0562120203ac0731212001447e86b100d601d447c847311ce15ac04c407581d6116c0398909000a23f4358806b01f624342228497076e01d431c409b81f624340398909000a0fe41fe84cb0a4a) (q (ReplayFast.packedGroup 6 0x35664c480c30f7d355e1558cde8f1314343c483ae9aab0c5c0678c549aa70c5c68a883d15f709e457d4d47818602bc3c64d29818602bc00a4d2788d611944894d1f860625d2680c52d1abd2d4e25e8b5280970e442c28a470096306a67cc64d1af5320636a897285930b241d24537887614dc31846558c4e195432b8bf9931a10ea4a3c65700250fa62e38b688337066c4a3867706aa007424480bb07d1251e4e2819a914b09e41474753957a1d4a0cdccf9106a270c40e831708b6121c23a848b105e20b441386a709ca2fe441b819b1032064c1e5881f131e2e444a388a497f3121c417848b104e11d44168c81103203042c183fb051e345c5fc4b05818213641838b05087933e66158cf9106933f6628882c99f3270c13b847515da33d61478cb5818633f2017c031005e154202cc05910e52dbe51b8b6f0525326e5bc892a87130c441c44abd8796345202dc00900262ee2011cabd0046016a5c0cdb1106905762b98b8080fb0d741ad807d02b9320634c8d56932f118c4cb45958b5616520dec6d7037931fe35b8dae85830a0416043d18502355202dc3d100b5279e36a89e698af1abc6cc498f8622263a605c00d1b1d2c0e2958b0296570b6459540dd8a560372545c48d151529961778a64947f191c51f415186060542604c2fd18112fbe34c8a78969b06bc5a641ff8a5e07fa51dc4cb1475242635f8908979b0bfc51b4ba985f60a4a393c5c10e4d2e4e13b8bee970314ac52e40a9816e02a43df4b5585ce21cc0be805980b22c525a5c6d113212d1e2c1808714da340259cc5cb16d505760ae819c94fb065401f8b1293c71a9418882d913c529ce0ec81e891672b144594a6d9902021a52bc4cf0cd9279e5d084cf097e2d8c66189e6914b229441943b58daa0ed250fcd4718fd2876158888e94370124088418f85c6063c129835e94330df42a643b58b820ed46164a1187b619545a549a3909e2e246d34999839e359a4b4c96d1382359c5d4867a928f283463343bf946e0efc42b489d90f20f2c0be4879906e0ad449b405990e6016442a4753862e223a308c2f11aa5178e16a828a8b1f28dc60545558b8a188a02cc05916dd0efe05e87be871305f41798b82841f09dc50d41b98b8e19d20cdc30705260c1c51b8bcc830f160c6dc41378e921d344b68717053203dc0e7803b03d503fe067810681d314b429f401d803a03a407f81b9127104d60c38d79033503fe00e8b0701d3007440b8905003a30ac44888c1124e24e435a82b101a20c1c179885911520c345e787490e9a25b44da8299039e02ec40b8a0f051e085c4a383a30c5a18e46168c2f167624d2068ca371452161c3ba40b9830e034c2738c9b0e91012e05c8a18808b15e4536401d9856012c00e8925017601143198923091e034414740db800e04da00ec04b003a2714491401d9856012c44388b7003a03fc4e380d18176273c13e827b0f82011c074401d85621a846d680db01763694527886d109e227c22d8477091a244c475801d123e30ec49084d30ad626da00ec2b10d420c5c40188cf11f615a431c87b10f7a25b439e89c112c6359c1a082bb08fa055c2f1867b06b60d740e980c501a2164c108820f023204d4129817b02161bc44fe803b071200720c8c27d01520a3a0a4ca370b0e28a43e041378b06268a070c52d14e5036e1798279146e28a46a287c08097036c02588bf0c6606e445e404b81b636dc16a80bb139e30ac43d8bc91b2a0c14449885f0642038407f8203087a22d425684d516e2163c0258131143a36ec0a48d76809713943f888ab1162349c45e8a7908be1f743ed8c950e821e2c0bd8181032211f415d8507022204640fa804b13fa100c45740e18fe222ac458845b091e11dc2468d27116a22bc2728a790fba1f6c3a0878b08fa0aec6948115023207d40fd80e113fa04dc6c342f78c6622fa101c42118ad03762b9854080b716fc17b8203157a087c133805a81b730ac06e804501b606e64bb8dbf13b9052650f804b0b1a0efc0a4811081b702ec06b8d590372036c31983e9901e2bfa0dcc3170176035c353845b091a036c3198d7f11e2139453c87db051e1cb43168c03088e2a9c1ce85731255036e18b86a7126e246c15884e50ea6064c42b8cf91ae6229c3ee8b551332258c2b181cf028e092c0f440d785aa0a4a022c0bb08ee107c21f843d01ae0fa4149814909ba12845a389c704f209ec68f845306120e0406d8a8b03720e9430885550089212e22e8d828abf328c6df8a0681bb271406e41ef9b26213206ec6a7185622746c080bb10f20c5c07f8d950abe0ac448388d9101a037448c88551b6205f42728193060a2e4443987dd0fb6258c4e587410f160d7c15d82bd0496094c12a824d03f6045449880e108ba23c40258a110b1603140f781cf1539157e05d889d1856360443c83170d4e157c0258a11022203140bd89f88abf02ec6ca889d01fe30ac6c08879062e295c425855f1232263c0be455f8d4e0c5c0c9835d0e9a26d43a489c112da0e8c4a386391b12158c474867b053215a42ea81cf0abe2452425cd7510a903fe05d841f14fa10fc21e84c301ae25a45a389c704f6347c229884b06fe03fc5458cb503ce0e942aa81f092d305ac280494190aa0ac44b4842c81af02ec088810d0066011c4e380d71b3d21e6353888d1b5634545c988851282) (ReplayFast.packedGroup 6 0x1aec4c08ba28f031e042774999861a223a2cfc59f048617da4adc3dd12b526061838b950cde165c53b495b8022016a3ffc8f70ffd232e46c880d120e2d8c1ef89fc90571b24347868d09f220aa3ffc8cb0ffe27f2463c2b5055e357c44648858c8a20ea352c5c10cdd1a6e6cd82e515090fa6686883683370fa433a414d8016000c3db406380c605341c6878500c605341c8838d035a2464083869b1245041e0a686a5111a0c5c0cd82af020d1e162618287198a2a5a367c66b152d1a960a688848d371214367894308423314699455f88c2269203cc64d05e619ca021c079049a010a1c6c14d00c6066c49b86a51246185c2af888d055e355448c8cdb08e60e322afc063029a203c13b859304ee053449b819b0d4a248c0cc869b00c6116c239891909ca157c64a84b913e221522afc14d06160c440be855f10e61e1457d88548f0b0534352892300c611cc48c84e508b60e4449b86170336066434d84b913021e144bc865d0b4e16c4498857f0a891a960a68063090a0e4436786a5166621ca352c19b029a231c44682af00c61a9c49889370c2e121434d825515421d2c3a789790e221a92463c14d00c6121440782770b251a9e3678485082a15fc1dc8a950d4e16dc5a946cf890a18ac2968b5312851a9e0d68aab074d1a962d8865d095a250c3158aab148e231c4954593872216142a08c1b0c4a14bc68e438d862e320c5ee84df0e92368c2294107819e11840834389855610ec1c6895a82db18ac2998d56829b2c64031407393ce24c2031c38900e623c440688d900c6066c33b8355029a248c0cc86a708d605b4367841f1706223418b86a5133205f416c8b970e921d444b6873d1382053c3c58d6705760af433e867b045e044c26f859316f61d842878cc5095a289421b8a909333193413c8d7d05220a1c38ac43901c11a9632d885501f21a92367c6cf033505b60cd807311e20534491846b0d4e066403183890cee0bcc0b68305060e05f44398855083e1c546d487490e9a25b44e08717133622346b383410cfa19ec0e780c509be17544cc471586aa0abc44687151601266e58080a3018602bc07987a90ac30314522414d80c60e242228073101e066c075856119b6132c2388d5708762e642f2852f131a053427887611356114a2b0c06300e627dc0398063060e2154179817d02da0e24222880f0336266c568874919b6132c2388d570bca14bc0a685609337018c1c48073101e066c33b8355055e223413b82c11602347426584710bc915860a7888c871327941c4817d0cee01cc48c80630cb60d542b08923131e215407c83070d4b03046cb456180c601cc4cd84cb0ac221cc2e68baf144a2a4421b85e48ac301cc031899b13ce24c435289e5071205f4188891903360b5c12a835b0e921bfc2b0499b80c601cc4cd89f78d4a0ed4498499b833601cc031830710aa062c16a89e5071205f418883a312320d743a489c10dfe0ed44cd49e5871205f403183a300e6066c157888d1a6209dc1078731051e24ac4398855018602bc0c587a90a5e30b449889df84aa278a4cdc88d126234c464d46cf855e1586145827711190e261e58062830f10242b0407398e6018c5a58073033603ac33b83550746160c4c88b470d2a1b3c0e78037030e0f2c4ef817d1aea27b41c4852b16fd0e261c48d6712da1d2456881ef109d22ce1798d95086a19c23a9cca51a5236522f2c6270c92192c5fc43899b82221a039c0630cb60e243a9406380e622cc4468063088a336c18b819b055e24dc30b869b0bca1d244b689c10cfa19ec26f85d505360a6406281cf133326c41d28458928f11643cfc9ab095517960cd8bdd06ba248c0c5885508e227da031c0731166223418b819b055e24dc30b869b11e224640678c551246018c43986ff0e920d740bd818b10aa13ae2668153818232f418181531805018e0cd8907062e185c15780cf08ca1a6c406899b15e213ac39a873912da1cdc397872d0e921f5c225835d06b619ec1ce818b032a0954126885500c62bec3cf817d168a1792459c073110b19dc1aa827705160a3c38ac2c10cab030c05787a88c2f0b6c30b40ff81fe22ca30bc2e516a90b262da85ad07910a7e238841f18be0b2414f455f962a0bbc06180af16a21ea40ff894716b503fe061828e80e7066c0398c7b0cee0d542af88f3124a11ac1aa891b0c2e223c68980fe8c2f204c0758d748a4f0e740678af705350a7e32a852680e7066c33b835518f60a7c0be8c1500e6157c1aa89ed062203ac30b8bdd19061d24272896d110a26645a3461786aa27b418885830d36244c4438af112da1d245cb884f07f6030468b828f04f61f0214fc67706aa157c1aa807313da160c34d80eb0cee2a8c14f819913222d1c13c85e318de1b9c01b8aff014627942d3861703e200ec07b87150e2e25e43a6865d17ba12e46a940ff862e03fa637c58313222d1c13c86e7006e0a3c21b8ce1015e15046378384853f0d544f6869b01d6244c4438317019e2d1c6bb81cf053e1d226bbc279183e0a2c43682f1134501ce075867706aa157c0398d7595da35ce2c18643160210dc06180af1a1d14f62e1853c9a4f030c05787c09547349c4758d2708c223a2293c41f1546218c2934d5f86aa27b2018c4df184500ae018802b075d053e4e0896d029e0d026acca371ab1253e5d3894f10e9))) (q (q (ReplayFast.packedGroup 6 0x23e028808f053e04ec0d083fb082221d224ec3ed0ba5104617186610e9225b444780eb1632160c5a38ca3039e333c48d43fb85ce12e41be819906aa03ac58c886508d61fec67d87830f1e169c4b88963193e2d1c5c286010bfe073c2a78cee86fb16c4330897b1a81068635b885710760b942d882550cc21d3c3888b19108e102430586070ac6159c2ea83511662214209dc37d0276295c492413b834204ec52b886c827716c435682e7031609541b1874b12f219743a4896d1632295c47588cf11f6200c2c18ca312262a8c067829b06260c5409d437d94ae213a14fc08f0b0601441aa8c910c8610ac14f830906b328dc6948292853f194c13c8631051e14bc694421588ea244a109c5eb101e13d463b8bfd08222d8a0e0c4f50d922ff45a941359232336c2388cb2811f0144439885505c6062c49b888d11b2241c407880d06aa07042d385b10b5a16d449883590b02340456b86af0a8a2a3429f892b073226343d4862d0932023c057837d0ed204d414887490e9a0c244b687170fea285c06280f3053a029c0e986ee838321cc171818b111a2364483880f101a084c356825506c61d243a5896d12f2197425684b91246279414d8313062a0c340be827907f623c409d8465053e246209dc18b05c60d8c3a687170e961cac3a4896d162603cc53e803d014a04ec38386ed038208521fdc4850b25084e43982e303162234498858106b21abc25c865d0f9e1f344b1878b18ae0c2c186817d04f20df428484df1aa209e46808357101e084c3498aaf0c1a0b4c2a283990fea26321bec80f08b611ac2c988f086b324c42c08d0106ae19dc4918d6903d50d5e31289a684e7073c60641eb8d4e0d5c49585811a0209cc109830b03d50d5e59088e7074507ae478888d13ca151c1d289a51232119437f87130e9203d41ac803b049607ac61081e2842709ec546852f0b8621a431841fd8d762642040c37d06f6230c69f88d280a3014403ac27713e10146028864700ea1aec0404195873a2bda040c4d9172901d6028887300ea0b5c04041838c8e220a03ac07512460664099865b01f222343238b9501820c1c35e86731262169c12a8afb02fa260457c891919b629ec220847311e2309c2b183fb198a14e46018bea80eb04cc32d80f9111a191c1aa86bf13ea08ec4aa83e705aa05f448c830d15e21cd439782bd02263314279876080a3014403a80c10b06346c147407580a2060c0cc819500ea21d43578afb182a07f203ac1950332084c30880c1192205f434d8b19126623cc12a846b18fe2be42568074842706540cc86af05ca07f61ae874912da2bc4060858319460fec68b828f04f61e520cac30d01032bec0be4051830621cc446893715f605f418682e50d5e06641ae874912da2bc448c873d057a044c15d81f503ee07ec66d874b12f21d3c46c8907101a065449885b104aa350425684b5095e032c14d81ad03fa1da44fe80c711e21bbc01f805101010656060880f0b0234041fd88df180618c4297838512ba285a0c1c18315f605f434d81950343295c443419581d6295c492886d061a324458c89210d5a0954540835a83070684439892304262bec2668133018224dc0be888d0d2a05ec4f3852911e20d5c4f282e5032a060c2c08d0111be13042228af108ca0e8c39a873916421cbc396892b05760af41ce81fb03ea044c226849f1195084e446892313ca24dc43982e5099a06840ca818315f605f4186829b0e6a25b439789790e920aec15e835b127e07ec0fa82130226197424e80c11197160468088df1196108427984aa934b11c460c41a194ea068452b89250d5a324449041a194ea2bec49b89e7124616040d044c18d2a13044d241a18182279c3538d010342237e31286270ca214fc1f58b62834323c4446817d061a27944f3869502660d5413981a109820e8c578846516421ce4495882b8e5a3212139c80f0d1a155c41585e704e629c446f4a7595f605f434d8a750d3603ac58c8a571336221c1ae8a818e9225b414c8a77839e2d1a53ac88d12460c344f289f894af1b145734a318616354434684df0baa31aa4fbc58103d9279606280cf1232336c2388a30817b02f4056877484872794121868c93d70cbc2a149e580ae358463e424380ae31f4121821c92cb2f545ba85b910e111e65b78854884b109427d845287ff129c28143b38316223c48d83b3189225941ae412993d60d72092c67114a6330c63b842509f617b4255868f058604a4092834c87cf0f9c5294347950613d4569824917fa239c4f2834713ee0d3423c8173074a1164317842512b50d1e4f284f517fa2a0c222834707fe12fc21284ab058619c24f2c5c714ad18661d2841a882310442f585771ac61a4430c83d313c90f9e54184f507ce05a45698a2584920d321f3ca8309ea2fb44ac8ad30a4a183c1f349478832187a20dc42509f6251a1f3c3e7083527de0b4834c830f1adc0c346c98d922d7223cc6c9082a13d423c49e78d522a9239dc6af0e750a9e1a182a6834313d440781a089a309dc62644c186aa1aa4356880f10aa246449884f5034332ac2f38249069a06840b784d116c6109426049e587da1492268c4d117b126964d2891b0d5224624d2ca81134a29d4491478198ce00fc3c049a58d2a2a046904981861605f418689811119266e44f830d110d01ce03989229303) (ReplayFast.packedGroup 6 0x233448c80f1106905463278c5a8287194425541398b0207c209bc39d0ad21542097c471134a08441d2412b83a60a7208ecaa70f7d03a618a8be281cb0c340d840d7862609346364023819e008a000c04f03fa0002048c1990e1d023e2bc81e115be18b42ae40738b7a03a2027c00101d60394027405189a235ca027c00100a20244039817d18e6028c6488d1f01ae295c58c808f111e24cc492885712360c3435b804e811f2a8c5c4873b011e0474186835d0e921d444b6873d0f162bc415e884d122e23a409c87fa823b160c08e4091800201440488813111e324460f8d1f14ae2c64499821302fa215c49288f305b211ac1d981871946137c56a8c2281230004028807302fa30546398a571922347c58c8b8915461cec4c889c30c76024408e830d06ba1d243a8896d0f162bc4426891711d212e43fd411d907a222c43f8cfb0b4e346c6974091910e08544cd8af906ba092c09b408f910e266c58b891280e7307c0284059871e256a027caf112de2b42011c30d13f1000603980010d7e191c32d805106aa03ac1078305111a090c01180a3162a0a443168c0304fa013c02c817d0d2a1afc4918bcf0e921cf44b6835501d604cc0db82d90c8e130c1438665025e023c0f982ba811f203c2d2821f0d061a142f8826700ee05e414d40598c8e2eba027c85501f2054c0a88165037601a41338c7c80470144000820f111a191c12180730d7e248c0cc80231232033c23087328047008c028800101d6013c0be82d900b1013e20f820f0c8e203c58a81eb02c604744d584a5011d008e0288001041e22343238243060a01cc35f892303321a541ae87490e961d344b6873d0e421c5c011817d15e2246402c8647057a0aec08981f3012204ac3398223095a013c0a1412b8ba22a6a08ec305018602bc60187a90c62103c29a8c60812313ec3b04059860a11e2011c20f111a0c14323820d01d62c5457d805904f2030c057802318921ea41438919023a0804168812b1356023e212841b08e60e92000c05100e61a540008b8304ee32f4177828f10aa05f405180c3015e062c3d481d9148a2b1469280c50616302c568803b06890006028808f03ee0002047c17b0316066442a84eb124500060398051011e223449b869506aa185c1ae87490e961d344b6873d0e4225e438b81c112461bac134800101222464067846101e5024620f81ca80032364406820d01462c540be82bd057602440f9829f10aa12e4053865d053216440e1822f0001072e0e5817d057607cc14f88550972050c32e804f0b4e088214fc303197a2c3c10e41cb901e083402c8163022620020e0c6950c2e0d743a4896d111a279414d888c82c70bbc13c8b150c620b440e58d1c811f2234121805080e70144039820f011e24da078c4611245023e028807301d62e0c13b861706060a3c42a80a3018602bc0c587a903b22bb45228ac51a4a03141858c0b007603c438b874d06ba315c4f3808f124501ce02880730c8e0c146a188f880e701440b180730381090e185830d02fa0bbc58a8b5b0ca9070649b861713ce223448c80cf101e07040c589f904270c2c186817d0ca60bbc13c8b1516b634720f5c65304f22c5408e8d1c81ff162c1c8870a80e7014449b861704d203fc0fb81eb031601ca0b1c16300a107de31286510c9e31040e8c98d0a85058e49b888d02c624c44f38617101e07040c581d1124607dc47884730423164c0fcc5850c5a291a0fbc4b90316185c4078cfb08d6169c3fd878f12c6327c62b824b061a05f43298279162a299468e41d193ca13d46a889f88383347c42a4163811e03fe1348a050b8a16042a2861b11fa2a3431183910bda078c4a8841880e7083442a8059060632f4314824318050146028807301d6039663980c789a235d2028c073018e0144323880f01d609dc57680fe80a3031c028807306aa03ac4078b8304ee2bb4184833f11c6194c0728d1d108a273c10385a111ad04d64c6853c818f014403980c70c8e107c40782770c6214bc07f412581460a3a07fcd1d051d031e1aa8b8304ee0c241a180fe811f111409a81c104260e92039c08f03fa023c028887310aa01cc1718125124619843a6871704aa062c4468163024a191c06381a18f0a06b2063c41f088a0b8c49186610ea21e2c3a687170e9e1adc0c5888d11b2241c406867701d623c423587fb129612b425880c701461db41ca8399180618c4431852b0c322d8a063c6b708d6319c12a80f701e62eb43c0803d018e13bc189877b0ef21bbc3aa81d103f2176c38241639232312457c80a31b2a05f209dc3150535049612a81250d7e191c265867112aa331446482c30aad049626586bf111a191c1aa817d07ce2cac48c40739262215403981250275055665788f8827b139c08a81628277060c6808286824b141442a888d06aa03ac2b185770b1624ac4788125092e2464067839d0e3232640e981d50a0a1af446c8907101a191c51886ff0e26312405180a7014a080c3778cc30dea294c0aa828709fe2ff2092c6bd101e191c09284d509860a1c66185e717fa19bc34684fd05e625641fc894680e724c435e888d11b22034323865b0cee0d54491807313ca255426583471986246421084f30956044c09d82f302f904ee0c582e316560c3414d873512da1c84397874905720d740fb82110d7204f43ef80a71925)) (q (ReplayFast.packedGroup 6 0x18d4031892f120a155200bc809002e24ac482812f1172005c031892f0aaa24aa033c52d1859005e4508017123e04bc45c8067111218cc49682b109960bac4ea88310a620f7c31c856f090a2cec1da89288adf132c40485e5190224a459d89430c5e164a29ec0bb022d0f7e3de89630f6225b409788b900ce2224319892d05620c340d88ad1122a21442388a7a85d71a5435086b3186a24a208bc9c90879005e00b845b08da117c2348831122a23b405d841f0a39005e09788b90d6a019c44488a10c6624b4158830d11fe234c40382eb05b22f3c3a4874d12da1cf44da829b053218e406281cf0ac60aec15e81f30386044c08b8119092208c4182853d10de07ec5af878d002e0e64061895701c22aa41ef89108a7b18b413d854107321e32248c27d14550bae319857b10a104be097892f092208c417f892d0c663234495412f825e14f4494823105f621bc17f892d05fa214417588a100ce2224190858b123e13ac5358bee892304bc222823105fe24b44188633125615f4230856f0922247a2bec53d125208c417f892d106215f4497869700ce222417588a1064204bc17e88510b16247c25c84e5031a32522c5c23105fe24b4319871d125515f611882ff125a18cc495857d123e1b34573457d84620bec43782ff125a14f449485b105fa214416a8cfb11da0d2c2458c88825f24542be892f025e24ac3638a068afb245411882fb10de0bfc496853d12520bac450806711120bf442883210afa13ac3e189c10f5e137c1a58c2308fe0e922bec63315ea24aa097c12f046114f611882ff125a2bcc1a5442f92da257a19bc115057908c64c48a37137e1e32107c6d909962ab20e5c37906ea0cdc002406780ce09dc2d68329125904be17f85a080cf083c0e5891f00ce132c35f86471212060c33685bb04622442033c20f00ea072c48f8809160204bc0338aed1a8d109621084310a79072e0e58677041f2c0406180af0f1a0b0451b41cb917224bc2c881cb185629bc418819900ea083c1e5886f149e109449482550b15109641883cb00ea083c52781990afa24ac23682b50d6a09dc2e08a6f125e19b46a784ad09aa10bc4888bfd084a137c18581288b5b15f41a5c6331255072e2be85a11255019e13b834b0092019c1458d4503221e3456281cb198d16462be892b0b221686319892c8b2322e403a88510326083c35e864710de24a41718cef0b172c042be892b04ee202405180bb1a3a20c40ec82b508da2afa2bec8091856270c23a8d748af704cc496830705260a2c13d8be08aef1ec431c457197320e6455480088aaf16dc2e180088aab18d41178830865f0cbc5f2453d8c56108c4f583828a6311b4233846f123e245446d88ec8a5309ec4c144fd8a562b2a275c4b90d560cfa260c399186e150a0aacba102aa1924143413186aa04c44bb8ce70dba33b466984c1139a3392260c355091e323431e84e517de1f6c3968acd109623ba258c647151101ae0358830885f10bc4e744258c9e3424346441184aa1acc31c87b50c15103e1ee8013001200441bf838308750fee000891d140e24e20a7c321029d0f9e12085a4876725b414e41f783ee25ac45d438f84f60a420fbcce911761b0c00e8821071e07dc6758cd30d2a307c1cb8892874326243cd41f799da217c0fb82e910820b5451b864519b21e6a0fbcce911761b0c00e8821071e21ec4f68ce911761b0c00e8821074209e46698ced0d2a15f457d8841051e028c1d987cf19461bf40fb43b38182030c05788410f3612e469e8a8c8743224c1c7869519a633ac4e28821072f0e5c63988b4872f21ec4f68c00871f22ec2be89c50fe6328c6ba43479352157a1a2c27d04f61e6a10cc397043207c219fc5b105d21972161c0eb045f2824000406b80c601ac22d87e30c6620dc265852b0bca088455588ac8443107c318827b1aad01ae11080630cee08bc158857b103a09dc56f81e11a0605cc0358b8b160108be110882f00c61a841178323106e0c1c1798819103e263c188882d179e11cc1d087490fa2262a117c06314960884031863506aa19dc295857107222a5453085cb0b761ba45b482b90ce10886031863506aa19dc1178323106e088418285c916d2174433a8a050dd1088640d833f064620dc031887d104e20bc35082c3103a2af4110830705e6206440f8da90e921d344da852b0c72158c4b44221844209ec65a8292858709dc398881905c614ac110819300c61a84179881f0622263c1ae882d0e9a107c4da86310c720b0c2b58832867f0c8c41b806306aa19dc158881d04ee08841798d3b196a2c02110ca37044108be031887d105e08bc191c63300c508be256882700c61a8441b84d9057220640c98323103e0c4464a84e5105a107c69b827d04f61edc65a822e864720dc0318635056e22740c9853100c61f1c6168832846308c44e98556858716045b486250c92192c09a42b98986348a14fc5d70a99090e0c982e306c508c62798ad2845f0e640708aa917be172c26a82239a0a150a110ccb50519084e2c185448423123c61f420186460aec118867a83ef312445a41eb899610ea0e5c1d9181507062c085548377018c43986d310bd037e13b80de836f098c61081e68043008450f410f806a043a0c3c6330f7d05e644382b1116d058e2208a67166e18c20a9c69b117e217c16f889281e3) (ReplayFast.packedGroup 6 0xc3ba83d9001a1f9c03f809905aa0b6464b8290801b03ac005877501460304014877f001a0adc16c8065006500360058039001a1f0203fc003079a0f5c1ec87e700ca2d9c64b8cf080cb000c1ec8a3b03321ad404c84ad0c8e03ac0058383070201943ca8bb917260c3469581290e92137c217406581d6002c032402980061d1c1ec87bd00de048c51d86b5033212b43dd878b0a12258c071835d02c200a41b1822b0a1e01fc1f2877d01321c8c09f849f00ca13ba091c0030eea0e0c1c289bb0065038e0018383070a0f341eb83d901320b640a6406f8d42061c0378123095a038a091c0030f7a258c1c18385079a0f5c1ec87e7018207ac3bf40e380060b543dd878b0f7a1bf44b183d9070228ec04c81990a12157c5cb84df0f2a325c14880a3086a038a037c003030e1a843de896307060e141e683d707b201bc09187e7013207ae5cb814d93762d9a091c0030e46258c1e683d707b2028c060877f03162e5c09f835d16ce044c1858cf680df000c3508963079a0f5c1ec84ad0fce03043bf8b9707962d9a032c003056a0e0c1c283d91376225403287b10f7a25b44e0896301ca2e4c5dc86470eea1a845c88b9714761dfc06087e680cb000c15a83d900b61dd40198a3b001b1ad4006405b8d42003201cc00300721dd41e683d707b2352c001805a80731dd401c8c970f36030400183810f6e26943ca80a3079a0f5c1ec877f031609dc5c988c7061a033c52b829b16c61ce446a8a868073000c3148775079a0f5c1ec820f14ae1efc3198b62806f14142448a3b081d00ce00188950c8e0e0c1c283cd07ae0f64036879b19be1f9c22d80c10efe00cc5b182b500b62e4c144830d0ce21a54568874d136a00360068638806b039406789fe8067312c14484b0801b000c2b1837f1a1d002e001837f0706116c0f588d0800700e4019800d0016000c03287b705a21e6c0a687c10b1a1d941da8037006a09d43ca40658066123c0324039801a002c0018039006605343e083b5059e1dd401b806f0eca3144651879480df2c640194039801a000c00582f8806f048c0068003001600cc0378039006e156c2c585310b3617e416782f98f360be416887b6806b00cc01c803508ea2682019c033101d13f62a3859e802f13f400b415182a2005a010c547004117be2a38b8e8103151c040408f811e005a0b6c16d002d17ae68180168bb734c400b415d82ba005a06ec0dd002d0116022801683df151c0f745d79876005a06dc54701b5174652a80168b9334ec00b4407880e005a2e1c9b1002d0a0e14180168a43148400b45b7949a005a2bac575002d16d658180168b5b30bc00b409d813a005a2d0cb7f002d164652880168b1731e400b457d9952005a2bdcc5d002d15e65c2801683bf077c00b45739556005a2b7cab5002d076e0ed80168adb17bc00b45338a66005a0f0c1e1002d15762b980168ab715e400b423f8a8e08fa2acc5470bed078e2a381e28aab156c00b45318aba005a295c559002d13462a385f488ef17ac00b441d8a56005a1d3c547074d0f7e2a385fa874b151c1d243dd8ada005a1dec9ef002d09d6019880f001a000c0058c5104ea1dd21dac12310150be601989dd101d0b460068003001600cc0318775101e11dc14a8d5f00010b3e019831f101d09d6363803309a10536019880f001a000c005814d0f36018c52b8774829b00cc38e880e80670f7c0a685bb04ea053432480330d2a19b2165c5b90cd909d613a84cb100909d60a68033001a000c00586b50d621a7c3f9880b0eea16e455b414d829a130c298414d80661a5413a88170d3a1a8440587f3155a0bfc325814d0ce909d601986950c8e060c40586b3155a1fca121c271169105362e383dc821f14b4664406d8d822ab2019c2f900da090c019863908b60534032c0bb021d00ce0328633102600e4019856304ea0e441dd83bd090a0b2c167841d18d10b2e2b18a5884eb18cc40987f90ad615a44058c3b10110536006814d0c66204c001800b11a2235423788db0ff1090e319881305fe01940378305024609d401b803303cd048e01b803313ed01b617c8633102611dc006800300161ef44b182cb0aaa1e6c03682f3060a0c1c44a87e90efe0c342698bcf10160ed4402406d801a002c001863310260194037806d05f20b2c2aa879b14de1dd43de896308ee15bc51f8baf173219cc338880b0fd2081c2e586bf09a609541ee87c1165a325c12182d102461dfa2b7c2f90c66204c0068003001612b426c84d50996130c3bf87c107ba064c2dd866f0d7a202c3e38a970ff11556537800d0006002c3ba82ff0d822a3c3388d6d0b76130c1ee42f98c66204c31a8477052a0acc49e89d90fc50b2e3d889c10c66204c2b787f305fe15ec40482cb0cf617542aa42cb88ee01bc0368065001a000c005830b06422cb464b864d19ee0be450882cb147a2ebc103457b938218cc4098477006e000c1948cb1192e338c405456f8f62270423b803700660c5c33d85d50aaa005c5bc89f7101515562b98b348a6313541ee44d19322203a23bc4d10fd50be6037800d05f226741658d5d16b229fc1ee43df8c66204a105c01304150d3e219843902210d2e35b8b250ff504060d1810114810c06246834e85d70c045d74231808e07c2097c41f08ee10f200bc017025e24b41798230825f0d2c09788b91012))))) (q (q (q (ReplayFast.packedGroup 6 0x168448786470d2a35b433786710996130c358857d0b72240a340c881185620a22d0c57311ca175c00b89030b4e16844838063077a1b4c45845a187ea0fdc1f8869d0ad626ba078c0f105fe107414582930aba2f340d3827d19c2038c2d0465984aa05744334643817604bc101850109950f561ea88488373192c2be84cf037118f63388d6d097e15f230cc55f079f132c33840378d8e00da09ac3cf02690df6172837c871312141c443d388d60f4a074c2af01d1157e242855e8c27160438545058a0a1b9a308c5050dc5181e28286e489bb141426e44978a0a125a300c5050dd1149628286ea8833141420c45018a0a140227fc50509fd0076292801c8a47148c00e451f8a3e00720d9c1b3003906960d2801c89e313c400e44bf897e007225ec4bd0039145e28b801c88e311c400e451b8a360072209c4130039105e20b801c882b105400e45138a26007227bc4f7003913e627c801c89e713cc00e44f589ea0072288c51100391326264801c899f133c00e44cd899a007228ac515003917ee370801c8a33146400e45f98db60072244c4890039132e265801c8bef1b5400e45f58d7e00722f8c6df00391796366801c88f711ec00e4487890e00722cfc6d100391676362801c8b371b6400e4485890a00721f6c3ed1889164e2dd8a948b1b0fd41fb86470cf2243a2bec013002200243a3455f8c4e192432583888a8f1c241d545298c6a14a400e8695156226543c187d7176e2eac0cc890f0d8e22c2294c9070d8a1b7c48780631161142662783dc885f00745a58906884b11b40cc86b5176d100e2318d8287bb0fcc1fb854c87b3100c25a850e84cf119463a425d84ce097402d4361834607745638a40854f099417d837284a30bec5c1422f8afe291a06dc27b051d007606d801c835f06bc50d40db81b618cc491421984fe0a9a0efcbeb131904a62978128836f0e4460d81498856110206dc1b7105e05240db882f01b609ec4e340db836e20bc0c887c11a8a02dc580862d003a196c0ef89cd01b6160c0238aef0746005c10c852a83bf06dc566882e836f270c23a848b0746077c2ad841d0a560ef4117842b0c622a9c0db422f8c6a1a042ce8927006e018c45b4215886e0a3a0efc9c3042a122c475839d08ea03ac4c880c7168e1a5444381cf03be22dc3b58cd3135a159c0be83211379077e075863500c608bc49341b784f609f43e0401d803a0f644914179860e1ff20bbc17706e903c61ee81bc814f09dc6a2401d814e271c053892503220524182886d05e6227c21288b70c5a18a4317827704f6221c0bc899b0f82011c00e80f10d66134c3a4874d151625b44da88eb053615ac062863908b63162078c921178206dc0ef81e303ce07b41078613194d029e21785fd084a22dc4178635124a03c40538a3b035a23ac43e856b04a221b41b080c1060e260c58e852904fa0e643e04361909e2e240954251860a173433a8baf0c8e1ba2095c2e315c1029e21288b7105e03c420f842f0d660ad4492864901c216ec1c8801711d621f41d285650c72151c3d887bd09b210e4219896d12c6213c5c48b01110e142412880a7018a1152053c6390f7a1bf43d8896d158203d405380a5007e04ac378425184a20c4c1b04509862a032c4d1889f162a21b2078c425116e10bc359882f056a18d4492891301e214242b1855d0b0a18e447584970f620e74558855f0c9203842dd854708722c0444380cf0895157e2b18925147617942a385cb0a762a7c4cf4547924a19cc03c8305060e21b43f7884e8a1318d4417850901e21acc15a89250a82291c52e853f072a23ac24b886d0b76267c2b58255040603044278b8905c626e2284c9250c4a18ac316852d0a5e0b3c51d837f08820e4424b442f9242249421784ef8a5e30b2217c921124a349c61e41df87ba16442be81df0699109649282ff179a26244df87c0871328ec1c4440783c215ba1fec5bb152d0dc61b8866906ed012e246804a815702ac1d28cb687f301fc1bb415f82be19f21f2c36b197200121f0c0d900b50f661ec8063161626421ecc763132108e62c1823887af15345f4879687a700fc58442398c7e03141e68239122d0f3623a8ca315aa268211ccb19088a08e44e280c6847318d411c88bb00c624d41dbc9c5045e20ca11cc69506aa335466989c51116245c4198b47135a073c66888a281170dd411c81670116016a1daca290029072e31989308007000c0e54101800604021c2c0030849088600182208707000c2c9416d800605b2025c00300950dfe0018d5685f3000c3f342d18006101a0d1c00303450b3e0018d1c842f000c10b427580061962135c00307f9097e001826a8457000c60e420f80060fe20f5c00315fd061e00187f482c3000c412414d8006097a09fc00306fd04a600183848247000c1eb40e380060f6205ac0030705026600183cc80ff000c1f0407780060f4a037c003076d01960018a4880b7000c03b400580060012027c633126500e620e855b0a8100de36e863b0b4100ce00183d90efe28b405a87e68053000c1aa800d0f6e19dc00e83cd07ae0f6401b400d80060f341eb83d901d600a43df803300722d8c005800d00de016a01cc0330c6a018c00087748067000c01487bf07060e1415782b51726018c6258774805303ac31987a900c61dd450486330cb6018c0278774801b) (q (ReplayFast.packedGroup 6 0xb8c567435386e60dd40d2800485af0b5c1a9447b89ea114212fc2fb1706097a217c30513e50906112821f010605a60b48240884b04141bc43f7834a06cc02d43f5815625ca1f9c5f5079d0fc617f80ab0d490906120805a87bb108425e894287ab09dc31842218aca2b920bbc75702ed01b6323806c82db05b4110400180c60954000887687931bbc0b5405d8baa14aa021c05d00850b2602e82c880fb017403e425b80ba096a1e3c05d1b19067602e819c863b017418e432580ba0c921e2c05d13f90f0e02e86f2871b01743aa42cb80ba0f22108c05d0ded077e02e87068373017437d417780ba1da20b5c05d0de900b602e802c82cf07842e1415196e200440098009005102ae324864b131a18942a1866315b102362c08c0e80c3177c127860880bb0174485808d00c2241c05586990d56243c6488902815702ac4728061120e05440b3816b0c7e23dc41483f507e6023422e8061120e14a422680cf018e22020b5c06102d5059e04680ab11ca054447b845d00c2241c1fa83f307e2123c05d89dd0ac62c7c2d18c8682a3018463989068157018458c8906811b0174485808d0c6602aa083c41f02a210740ef40ab80ba241c2f8859d11620e34487408d80ba242c2c88633120d018602e86331215017e291808d0a3d01760bb88b107ba02ac2658177116202ac083806109ea243c35084f109ee01745d9890300be084420f8c5f0aea190c1c38829037223942b4816683730e242af82ca82cf0fcc1f88ab908de151a030c0ab00ba2ecc481805f02ee041c10885230a3e023420a83a508ae059c20f8a7b087a02ec0da405f815611c4083405d842205dc45880ab020e0fdc1f983f10bfa1acc2b2805d121e191c2fa84f50d1e1a2c12485ef0cde0c1443382550f2101760558107083e132c238837f146e05dc45883c700ba018402f83c3078a0844055810708e229ec5fd84cb083e10f405d882903160c14179886713be22620bbc2110156166c0dc8903084a041c21789070d3a05dc1fa83d5174910be23d8640837302ac2cd82ff085e19240dc442f8156166c17f8caf0c791096055859b05fe041c4878a6f156e13d431e85970d1502ae05588b1179a0bfc21289890e8d109605588b107ff0bfc4df40ab87ba1ad405543dd820e241c031890f0d760b0c24188288157041c10883dd05620ad444080ab10510f761ee83ff0f761e2c5db8425032620a46d6884887ff0ffc1ee8211020e18e42b481ad11c90ffe1ee8211095a2fc43c389b509aa130c31c857d0ac615a4296859311c90f760838211078e0f141e1806100be01741fa83f108da20a460880bb015615d45fd812f110236540c984ad1132142c4f48d2a87ab08441ee87d8820f041c1ea816b8b06241a083c8f702d60f544838cd7121e041c56d88b087ab08441ea85630ad215944728a5b12050f560b583ff11621ad447b845f0ba215dc3c182b1056a2edc440882903260f521ffc8f702d6117c10883f507e614240bbc2110aca140c481416b91ee05ac0bb88b1085e0ffc48345038ac606f21ffc59b05fe132c1ff8aad0cea19243258a6f0afa1a742e38902885f23dc0b58177090e22c42cd864082ef05dc217417b8b3e16420bbc21107ee0fc426581770a2a148c2ba817b0b1a0ffc16a83050a06219c4878a6f14a6169c29e89030aca095461886028a7b132c29e851e8b1b132c28f86a10d66243c537890314a614f6307868a8a2b05dc265821108b6121424488e5105215a415a85770d421acc48789030a23170452941778996084434a8bb30aca14f422d84890aee0ad4414416b91ee08440bb816b0d2a166c2888bb30a2a22c42b2853d8aea15dc233853d105115de2e885768aeb0ac415a868082d705dc2ba890f11ee05ac45886a107fe140e3508211078e0f141e1806100be01741fa83f7060e0bcc5fd889909960c4433f87dd132e258c472848501f602ec41482b5172d0ffe265821107ea186433888e5132e16320b5c57502d505de2ba890f120e018c2cf88b102d70bfc281867107fe05ac0bb4503897e144c0bb85028aeb17d42ba89070b23121c320457589e613e42fa821111ee0fd41f9857511ca16442d085088ba30fd41f985e08b43116c2338829099614f22c8c2110ac615944818bc5041e10543114575842215a42ba877307bb1c341ee4575842223dc23183f51b0508461e383c50786018402f805d0ae623942d0890f0c8e084448186bd08ee196434589070aea11a423184f50ffd15d62b988e50b42243c10889030cb2241c2c8830b0d7a191c23b868b0d0620a42e882f311320f1c02e806100be0f0c1e2830717f60bfc458857509ea064c35a8bb70f061e3c5588963179e0ac42f545758b42243c10885751205084634188290ae623942e882f311320bfc458830510ce0b542d0890f0d360844483469b84aa15ac3598bbf0f421eb45588963028e17ae440827707ea0fcc0f085eb1576031447b846308991a0e1e3805d00c2017c1e183c50ae623942e8830717f60bfc458830510ce0b540c5868308de175c481856b15c11a0e2e882ff1162168448782c3120d174634185d1120d1a0e2d0890f0cb31aec1de45d18b42243c32385d11ada19bc33884c30b7615f22e8c6830ae623942d0890f0d7a240c2b585f508d22ed432c8bbf16ee1e9401d89b50c720ac42e888808d07) (ReplayFast.packedGroup 6 0x217a0d7ca370caa0a4a0b6c1af02d9082e1e08473074d07762fd83f706ed05b60b681dd185609dc1968b5715da0cd41288b5f0412107c0f7c535085218c20eecc2b117a018c49c827700ea2e0c1a481af04322c045c68655083e07741848a670a5e2d7c0ff8beb0415077620f8647120106be13b81d90caa0a3a0b6c65516010456238816c821b199c18382f305aa0ac434a8017021a045442988a31a561d344da86390ac615a45178792822b0ac42b282550205043618282f305622ef442e88711a5615944db41038c721ef44b1814715ba20fa080cbbd10ad03f61cc802681ab046408a83c48133038c091809909ba103a03fc5f10c8101be0f78858800703f406a800305920ddc03f82a301762d32001c0d501fa000c13b826f06ca01ba07ec26106c103661ce8463188604da06ac0d903ba035405d81a3035e0f8408640d987ca079c024807f04ee01ba06ac48d01aa036403f836b0092079c0f881d9054618ec6b58b4c81b3035413b82d1159203f40e78101018a0364081800503e218ec478845b000a07c431d8919073a310c00281f10c7624641ce85630aa1040613b82a881fb0f94156810303cd035613b828b06d20db413b80d503e2012403740d584ee0da415483010b0209dc1b48ac906da18d408082d101aa036408180fd03ce290c0ee848906820d3c2a183c306e2189429686110ab21a4a1e1c4a109fd0d0611182f88603160413b8667060203f414743018c6a2fd41804331804a08aa168c1e105a215ba180c61109110b260f3836100920fe2160c471083e11ea129c585036d088e1cc8222816b108c05a40598ac602ac5e282530a7e15142b4862d0a5a016447742978d4224d4683869514de0d540ab8a250d15055e34a86a114de1a3c49a40bd88460e4c05a407d839e158c2ea8549017900a66c580291032033c159842d0f6225b41a0883f01e20bcc326807d108202de2cd83ce80fb00a440c82b3085a1ec418b86fe805303c40758d8b052e210435082b1085a1ec43de896d0e7a27044b18157062e03ac3f283cb032220fc0148d6714062fdc05b823305260b5403e4157862e1f9451b83cb05aa2ef441f8157078d0a5e6c582ff14522f343bf80b713ad03c60de80f106420c5c319817d135a22fa130c261034509ae061857084a7107429f41bd81e20c8418b817d023a09e43268d95146e0b3a078c4e508be1a7c222825305620acc07883a70c6e29e43ed87d9132e1cb43868449052e153c2ee81bd04d50a0e36b83f0837b0a0c4108827106616140de428381760c044eb88ae84d718cc41b830111e5047617982ff112503c612982b30562139422f869f0c6629e43ed872d088e0e6c07888370b5a10742ae819103b60472078c67701e2208420e855d032202ec55380db0f35094e34f82530f62117c53c87dd13960a640e7863909ca1f6c39684470736152c2d64263860e24ca12ec5c10ce5094e34f8c46847b30ac40c4231815e030c04c420f946e03a20bcc3c309d904961e1877c81d326244df877e81af302441e40d18d5617ca05ec41d0aa9029e0f081670aba101c1418d25047a083c12e8d0a806b2f4467c86010995000600080a7107200d406883551602030c05782c1001900d646080bd1182035c49d89ad0069035e0bc88c0806b21644608cbf006a18cc49c876b132100ee03f8b3d04d500d6000803b006a094443b403b926a2c6c66a896a806b029c41c85b119f623d458c8b1a8003029c41c80350462000446080bd01a2216416a82fb10ee2c6c3b58cd5163216c467d88f4800308c431980a71072231c1318231006a1a5444888e1102a24e458c8c7301a223d448e82d508ca033c01188a915f609e460f885910ee049406b80e906c6092c0008253126a08442c485f9097200ec3e487870cba2524164403b8e2e1cdc07a803b0e8504960538839112231cc48e80cf163223d423282630e9a1c5c09280f284c708c4053883904c6216406080bd1182066426686331272121c4e84263846200d405388390316063446085f1163508c649d80a7107205e466e88c1006a1a5444880d107960c1c3348667115221641868ad10e921d344b689b51122029c41c8af1123a00d434a8017035a23d414d80c5079a24e40f6c569157105e617f80d0806b00d4068817905fe24ea0bcc991163503464c48a37137e1dd201ac8c1132224e4053883901a205e44548b1b12762c1442c818b006a07b424a871503d500d644880a710720acc20f89cf123a028c233803483db23040688991163624ec5378b0510b205e445489391122029c21e80a303da1acc4b9893483db20e40c5830d05662b443a4874d12da1c5c4da80e5053224740e781ed01ee18e401d8a2283db06b4462417987962c6c49d40d1932224e406881ed11510346053883911220344238891d019e116c4c8893905660c34072873912da1c6c3a48633127605e442c818b15a22cac07a86b3049600ec09c893481a3116c44880a71072264449c82b30d6a06640f688a9061a03443a4874d12da26d407282990c7224740e7856308e623d42b485b5010d07b6319893b066222ca068c30d1a560d7442c82db02f224ea05ec2fd146e02f457e40a78322034405d81eb051e123c13d89390eea13041cc87f70cd62c1a003c007008e08c405381ed04c6078a281c4cb0cd913de267866c8907))) (q (q (ReplayFast.packedGroup 6 0xbfc0de83db098601720dec06710be21c436b89650cde19d432482ac832b12e4575407f80da2194033885f0062065403f82ff0b36132c3248670832b0b4402e406d80ea216c018806d10ee0654242847301e221aa0cac03100da065403f803110ee01d442d80f110d6107c0c1806710be0bfc5e689890ecd0656033885f037621d417f859b0c3101b6018806d00fd060e1c980c3087d05c6254817109fd01b6033885f156e01b426182c880cf00c4033807e82c7107c238843c82c312141ee40e592e22532033c0e510ba058443882f30c9a097426184d500ce2daa0b0c0e510ba193417981610ce62e6416485cb00ba1f4c135886504a21d9a0b0c1631036058403a885b00620ac425684c309961354332819916d61f1c54b886482c7039442e827905e62b8a0b0c0e510ba19340b1850300ea216c01882b102c208ec41d81930cda12b43e388650986135454b8b6a82c70b24072885d0c9a130c179867082c30c9c072885d0c9a0bcc33740e5806218cc43a82b701ca058452740e581ca00c4319887502c6039400b4163859216ec261805d0ae62192072c0310c6621d407286950d6a1acc3508a6f064e140a072c07510b60c3401882b101ca1d244b6863310ea0a6c062874d136a1cf415e81130922058c2b2863908b60c0443281f90705058e4388327167e13bc1cc876681cb00c403f807510b600c415880e5012e20ec0b0c4d9060e03045cc805d04a62192072c4cb01ca189c324864b00ba0e2443240e581ca21c408bc5f707e90396072809f0ce6219424283dd0591039601886b300ea216c18682b1177a2b4440d80bb022d027e5cc805c812f1ad4695407b807a00fc016405d80ea216c02e881b00f6025c42e816110ee0c8404f886b083e0a8c22080310d3e01d442d82b3043203943de89630182030c057883b0ece2e5c13d832910bd058603a885b012e217403d803100ba206c1598219030601b4438885f0d660c3407287b10f7a25b44b18af115a221ac41d841f1ab504362fa890c820f14bc1428630812f28840dd82f310e901ee4c6809710ee10841cc838700ba206c1808107037621d405586310a7219cc179807b10b9041e018862902c2217403f807b806201ec34a869d07ea21c203dc07510b60c8404f886b00620acc43080e50f621eec4b6873d13821c9414d8d670cf619f4062807d0466137c255845902260e6c15f807b075a070c01e802c81cb01d442d803105662ae42b585690bae21c204fc07510b600c41598af112da1ec43198875065a21c42b5869d1571025e21083990ca2027c21b80e50c62025c08640e5884214bc1bf409f873228d4083807510b6017440d8a3508e221ac0678651084213cc2558301037a1d9c0c3809f10ba058c0728195083906f6297827b02c5039603a885b006206c4072830b10be179434741078ca210841cc8075006201741d48635092e13ec255841b074a041c04f810d84f61d9a02ec03100fe017405d8aa908820b24315854280bb02ac018834710e215ac1d48335074621ac180807510b60e1c1ca810d013a36843398695037a03c420488770d82217c15886390f761ee4392871107560e7402e41bd891202ec101410d80620cd4435807510b602ec0868877037a045e2448116821b02ec1a48031068e0c0403a885b08420b24529810d0be90d261c38031068e21c42b583a9066a0e8c435830100ea216c21e848908121ac41a487bb0f721c9438883ab073a0174529810d8d82043442f405d8b4e14ec29c805d0c050d2603a885b006218e415882ff10bd0d1e19a886b04320cb603a885b00620fd40c185f701e221da180c30106590cd605d812e865b00c4231886b083e11bc40d845b017610f2180c03108d2132c10c42d1899212f45b5409d815619c2045c08b06e501d603a8031013a0bfc03f428185022402151c47118bd01d6018807500fd098631381c880eb02ac03a81c9883e09dc14780bb15da0b3a03ac1c910be00c4130807510ee1a8443282b508de16dc2b486390f7a258c1518b00855b13545b542a380620ad435080c110762e5c1e5885c80eb01d40e4cc2b103501d601880750c6a03ac007849715da09dc167843f04062c9a007c2770c62132c2fa8503001e0b3c29c8440801f09dc00781c913f501d643285b7074a32dc40d807508e211ea03ac0751076062c018846f056a15a413b86b51602028c16785611581098642f8c2b04c102f605e844284c32c0440d80af01860034128c52f17a5086643a81bb8c6600c204eca3705a22f1a03fc63310e900c643982a3055a00c43638250806306ec156821900fe14140188bf30b1e06ec156807f043214140188bf3110900c604e885b10ee0ab40dd807f0432141434a8875054612e40c6803110d6118406784e5068d00c643982ad043221c434a807f054611fc23a88650af62ba45068030813b0a8c1288bd710e60ab410c88710d2a06ec43a807f054620ec25c818d06022194574878313820274018c2ad10e61b1c43b821910e21a5403f8261074a00c45d24301963221ca168c98901861d9a0ddc65b03760ab64c8887280ff21cc24382ad00fe21ca164c5bb16710ab6151825184a2217a151c2a3103506ee4398875037633ca10cc21910e50a8e439858313ba21ca130c6dd0d8e364443b425190e6018c161887684331b0c36e887700c6) (ReplayFast.packedGroup 6 0x228c16c80c712620c240f6888b043a24d45e184cb14a6228c44582b501d62f142798761084226ac11c89170046055c0b78296847311c4229421d861a031c498818f10a6062c15a82d90d422b440118749025e245a0f6c18f061207b449a86470393072458082811a5107b645d818f10a6031c49882b5114619dc350831115a21d344da8b011a52172412881ed11dd063e0638931031e18cc1314131946e0ed2063c0c7117618d41db8346818f031c4d6817c818f31cc098888b0006031a098c355026233ac4c8413184720c84098821d05d62a7458c8a7685d70c8463989170e6e1f5c5f782c8843b24cc0cdcbcd1a52275a0c7c729146e191400a417f983e00c20bdc21d0061057e51487be82bb0cbc01841438902143208ccbcd196a275a035c06b1041040e182803080ff0bac018407980f2069c410407980d601fa01ac079006a207203cc17b106a040c17f882105e6207c158830d00f100d601a807f94de057203cc07f106601e4018811902060bfc410825502f620d435982f3103e0b5401a8a6f10720d6c3a4873d0996140c15e81130b9616ec5ef84f30842050a081c119020501e608c803514de20e421783050b7e01e43384035823200d441082ff020504662fa859b107200d4410406d84ae01b2081c09d038601e203fc07f107200d441084cb0bee2ab417f819a80ff132c2fb851080f312fc2678bde80d70c8c41b803506ca040a01ac063149602ac2658117106600d403186a106aa1f8441180790b4e16ec2e685cb0062054412a849908420584413856b00d610741ea881d05620c5c31c841117361ec4202840d12da27042ec815f053501ae32d803500c61a842ee8b9d0c0a0c443d289b500d618e203cc4cb022e20cc03186a10fc2208c1a7807905aa0c14183881f00622064188825500fe1f743ec89630e821c4400b835f031e0af415d85dd0aca05fc08c81fb03ea18245cd83e30789045e2fb897280d7018c31a889c806b018c01a883300d6045c15c85b9099611a454b8826822f116c0318117128a11a462f8391104d045e0358035022e20ca1a0c97f0061043e0878030806b00d4035ca4b00c500d6031806b0bfa1a8401a881f06222de43ee8963020602ac265815d103a134c0188305175d059e5d7803082bb2c040e48281196900d6326806300d615942fe86350d4219dc1aa8103006a132c018825505e60574588881d062e2e720aec27f099619342b2845b069e2e642d385cb173a05441858341059a22b41d284a90465040e08185d500c618d433b83550c0220cc055816705aa0db420e815d0aba00c4553825506e20dec40e85b70bb6107c05a825107450dee03186a11ae10dc603183550562029c40e436d86da02ac32d810300c618d433b83550c0220cc35084d10b7619b454b84ad09b2209c40c84090326143c3e3878313822e9c44e436d8206018c33b806b08d213441fe88268207018c52580630c6a19dc1aa860102ce040c22d894508d2107c41389430d9e0ae20b3c09d03860ae2081c103060e2062081c833032604cc16a80630d420c141798031103e09544f181670ae6207441382b10ad6040a1b2cc2d09de18b467a407f80c61a8433d80ab00fe140c2fb88330bba005a03fc0630d4219f426f8a79105a107c00b8b79106630b42c084ef0a5a151465a898d07222c043b083a500fd0d86410836106ca20ca1b5c5c500610d9631a8063192220e21b0c3611632209a1b0c8210d5e33fa1a7c4cb0ce508b6305822d0c050d261d78cad07550d1e49a806303ed0d062108942866b004c004801107010cb64be8030864f18846b18419011207c2180c9c30b0610d42198a0a82d32714410414d942626243db800d0f35026617d8a37029a17c44c4829312ea02620a6c2fb12ea0bec180814d06e6262451b8ba9018602640d9816907dd053617d814d034a067c4c48a3705260266061843501310c0617d879c85f30c8415d42d18996317c27a85f513160ec428f42c98be2164215fc5970a550ade37c8c66855b033c415426d84da00c2151cbdb01ca1d22142c13f0a8103a61aa8bcd179203a2097c41f025d05de1bd8177071508ee17983ce846711c44c542198432143a111c4e30cf1086624d850c825f11c40a740e3825e02ac10c812f0cd2038a10cc05d0cd904be33585bb0b962dc4210812f015602bc061828912021e6a097c5bb0b962dc42108441073204ba0fccc430a9904be0fc828e81c702ac33686150a5a150c055866d087210cc0f5405d8cce197c33482d5023a017405780c305121e6c5468be5086e10c429b405d8d2a038c45d8bb10bee2c0443d80f1116a2c3420f812f115e1104410839900ba07e613d827d05f10176159841f185a1074593856915721ec439e89c100b9038e31a8b01044621ec1298017074a07e44608a15139e10f4071849703220a3c13d834081c71104097841b164e263413d827d01c507e62b285fd0d2a18d433b83210c022de43eb89b503d6116c2448639056620820e1c6491a5906ee24389c2813f11ac234883480cf1104033844280ff26ac22c407582da2232036c40d0c15019e20f849680bb0c8415e8b9f140500c6033885f00ea216c018806d10ca01fc0dd887505fe017404f84ad09b220ec0de8a13103506f6159818d0f8d027e0368865037621d4033885f05fe027a02ec06710be)) (q (ReplayFast.packedGroup 6 0x67620f84730a3905761c8816102b905fe4798c511235059e04c8014829f16bc25a8d40822f02ac0b3410d899a003a080c45d05d903a661280d0816f16c41748cfa814f20dc578891a80df09ec480400f80de21546c580e9001d023617f80b6805b2bb40a34029858211c416883a4801f01bc42a800f0052044c6c5402980522104016800f0186051c181827b0a5e0402014c06f10aa2104046883d056210b43d8802d001e083c42c819d0052213420f854302fe10dc0a7883e811b00b4007884100de2154053811710b204340a3842d0f6227040bf883f174e0234429419d805a05644204117805a003c420811702b314bc0a341179982051c13b8303020307fc68c8630805b003c03788550c66215c080822505d6044c4c4877f0c5a3302007c84100de2154086842d0f7a258c08b883d001e0a4c452828f107e04c431684d3185a214a007c117107a01bc42a8841021a10b43de86fd0f62003c0538843014602ec0a38819037e0664236863304a203dc0798857108e13bc2b4803d007e214c072802c822f01bc42a8841021a10b43de86fd001e2c0405180bb028e20640cc846d0ac203ca086c06f10aa0ad41588819185620f2007c25b1082083c053806f10aa02ac265811710a6159412a800f10b21774086883d02b210b43d887b913821c445d38605107e0bcc588415980de215415a823c821b029c420806f10aa0ac418b842d18c61ec2007c06f10aa029c05584cb022e214c2b28841041e067408685f507e616ec5b2823b05aa10840b0883f108e0e94160884d08c6003c41e82b1061a0a8c2938158801f0e9416080ab1856003a107c06f10aa1a5435486b50d661a8442b8853099630d20cec5f50a05051e05d80af0186003465a40a780de2154107825f041e029c0a388530bae04c20a3c06f10aa18cc08040a7908201bc42a86b3041e0b540ce885702020f2c12a883f014e20f4158814712ce10b212fc2f31b15096e42b819d80de36f20acc06f10aa1acc158842d0f7a258c3d8896d0fca0c340a3829b128209640ac819c80df096c164825b0b060c7c04c8ca306a200dc58c806e806f10742bd83bd006e0afc2bc425b8b0618d4420806310b20b0c4ee8818842b030c660862d0521029606480a501e5081e01f825a827708542a040998bfa026457981f68133324404c40d381a604ea009c2df00410046009801083a3160468041bb8ce235b40e184bf16e105363558014807318b45774031915e1b4c47940218376008401c82d50206013c06388bf03ee05a44208031163222bc67d85a7051e13041a240318072013c0108031115e122c0108039009e00c453488ae8063008401c804f018602bc3cd8289018e21040b481f7020622fc16a8031037633ec2d3852f0606074201cc293015e030c0108039146e1e6a01cc25f006300e40188103068226fc0a6403980621b4c01c8641086a09a201cc0310da602ac556403182fe06ec0be82070072013c018807312ea26245098293041e18bc0618cb5031a0dfc3ba87bf1726116c23a869909720c8464a84e50f2900e61038021037605a40be88c103ee22fc17a803904ee0e5a01cc039051d081e01081bb04f601cc0fb85fd0a0a2642039c04f0515008631a80630042000201cc0c3015e09d2010c99100e609ec13e862f040e0cbc061827700720c0461c87f70c760082103c0bb091e0c42039c9c7037618d4039820706aa0b0c41b83611031081e063898283a3081c318864f03a100460088009065d081e328899280e7040c32386bb060a12c46b784c3040e256a01cc30100e600e4317827d06fe123c1a3c32f01863592197c00d0f6d00e620e803880e709ec29980398072156c039898d06ae264a011c2db00450c8e05d8cb4817b02f421e4311860210f204cc63500c60002018c09900610c2658a8030860b10bc018425f84be00c2120c241006102360468030854f0a9c0184303870a00c217dcb4100610836106849c838307040184153841a054a039c07300610bbe309803081ff03fc01842eb94be00c214bc8fd006109a65d4803084cb2d6c01841ff83fe00c2131c70b006108e61068aae846f083411b4225965200c210fca6300610876513803080ab0154018421b841a174a104c21b0061081e2df8030840b16f4018405780ae00c20f6c2650061075e106820683930834102419b841a08220c7c5cf006105be10f803082af08940184131841a0c22089c5cd00610426177803081e309a401840c7860600c2027c2fb006100560638931009e1d4c00a80c71262066c027407d87ee04140eb40598492156200ac0c7126222ec0ab86b51146063c429807d01e2222c158830d1a561d243a6896d136a0a6c14c80c5039e016441981310322283c05d88ef051e07ac23480150212288c31c4059831e214c078888b018e24c435a82b11a561d344da87490e7a0c340c982d908da18cc01186391266245c02c82bd09f6044c3b040f1818e24c40e48647009d01f645d8157114624d403e888b160234a40ec852f07a101f618880c712621ad40c78853056203c469589170e921d344b689c1136a0a6433e867b09be01f431c845b08da2cbc4e3883282af055c1ac41318b0e04c200ac27b05122d3c00a4157818e24c40b7883302ae0c14027416f818e24c424480bb139e10f4265804e82af22ec0c788530316) (ReplayFast.packedGroup 6 0x8241194171897a0c12024c249074e07c4024805a82d7122405d81ea82d3287445f405b867a0cec02d414d85ea208440e82b11069046e319811a826718840f884170099046e43c88be81df00445b840ed926e05f448c82d10d323342064c41f08e20824229405185be0162022c09d1469004e4e18169091611d42478487074622d44108013008a033c028887a808b11d424583a30026156c20e8531039e14ac2ea804503ee121c457840902d222fc0a6848f10421484028860310f60bd41d987a0808b004c247882108ea122c1d1848702d201442d6887b05ea073c022873705390116009847509160e8c02288af083a158c553879b0b5a07dc243840902d222fc0a6848f1042116c3c38195015a071c147408f8b2e0832028c099077a078404783af06b6162a009c1f7090e122c457840902d222fc0a68475116a116c2b3839d00a2084c009405180a207dc243848b115e1024247882108ea22d422d80ef023631d2009c45b091622bc23a88b5002634e43ae401383ee116c243848b115e11d445a848f104205a445f814d073a03242b383d300250326066817080a30eac23a88b5091622bc1ce81f70ace121c204848f104222ac3f88133019a0324076811b07a6099c0b5803d0dde06fc028411b88ea22d424588af073a07dc2b3875d12e2304c0fb8487091622bc204848f104205a445f814d08b61cfc3c381950ace11d445a839d0eba25c414f8ab116461cf407680c9019a0eac14a8c5111561fc411483c5059600fc0cb871f0e8a1e2408d832b09be06144498c05057908a639f87870ebe25e40a684b5029e141c60284df030b0b741a1800081db11d445a848b115e0e740fb8567090e10240b488bf029a03b42ef875d0e7e25c43d2855304521822076c475116a122c457839d03ee159c243840902d222fc0a6848f1042116c0808267070e006c07681850f421eac55889710f162c8c14f83d902ed06160c2822c826711d445a848b115e0e740fb8567090e10240b488bf029a123c410845b02e204cc109c76f0eba1e84080822d070e06162d3821282e3061427382b68267121c247882103ee122c457856708ea22d41ce8719002704cc3f882110eb20eac2438475116a07dc24588af18a20e742b3840902d222fc0a6845b11561e5c3e687ab053e004c44982dd04fe0d0c1a485af029e180c16a85d5059a05c40004349869213843b84013829a004c0a784e1078a12bc64343ab88ea22d424588af091e208443d82f514ee32620b4c3ab03ee05a44e180ab091611d424388af116a0e8c3518c510ab61074215853113760f540e7889319a221ea1d5cb73132105d622a8175075506ae1da81aa80b30e6c02c8396835706ac5b843b986c2187a099c461105504c60998130836b04cc26e412d826606d2063c1330259003e063800e833f067c007405580aa003a0a5c14b001d015e02b800e817f02fc00741a98352003a1dbc4d9001d0c1e183800e85fb0bf400740ad815a003a059c0b3001d0ed626d800e828b0514007411f823e003a090c121001d0ec633b8610875f19dc28243ad8cee181a1d5c6770a010e9e33b83de80031a4c000439b8d1600021cbc68f00010e4e346800087171a44000438989f200021c2c5e500010e062ce800086f715b4000433d867a000219dc33b00010dc627d800086670ccc0004339867200021b6c68700010d962f6800086c3179c000435f88ee00021adc68500010d66344800086870d0c00043578d9600021a6c6bd00010d16360800086831aec00043378d8e000218fc65100010c46327800085bb194c00040d585ba03520ddc0ab0375008e157802285af11b416b412b831604aa176c2c513c10b6616c82ec806f156c01b40978562025a003c581000d090603183fa80ef01dc120430f818613020e0c0f10381055604c8154845714b411542c1897e0b02182c099197501fe055807e8607013c2c343018132330a17ac8c705e9009e0108026801711bc005414d81320532162c6a100c50446314828b017602bc06188210f360bd408882c485eb21ec4f682b311790b1631281d9158a0b141e841118c8e2824088423184620faa0fec1fd00010bc6478809911dd0bb6187833685d703ac1028cc085bf13cc0004205831e081400842d1906a026441942c38bea0002045c27716ae022c15442c18b36192c55641d783ae0b4a14cc30d05310afe178800e826b05842428391082a15fc1dc8a99066a04d4315825a841313d4000417b809e07b40bd4027804e02ec1cc8db2804f02ec6d8828f0c5a300c2a180470412009a122c24506990a6e6018b5f0f51082e10583ba8513135c00742758a5e291a12fcbd7001d08ae1028cc0843b2f1439389328357131c0074115846e23ca04ec4c5001d025610e81ed158605ea005c00b035500a60ec8a6c801703ac456841f08da116c2658163055610ec055802910fe08ac1408b27001613c404a402988da03ac456845b0996097c20f837f0566003c05584cb046e23bc08a802900021a745e688af03160c5c631874906ba0b543c9809c84bf03ac456845b14f5096e264896083ff02642fe85fb03fe35a211ec321036108de2fb84cb07e907960f28237051e0734118423b8bd20f9a06ac2bb08fa07d406a411185ee22f2085c0470222042c2278c8a841f18b45a141ff80c622f2060c0c1001d)))) (q (q (ReplayFast.packedGroup 6 0x8ea144c0ab0ce62e642e58bde850f091c1d3428584a22f4c312862d059e0a3a105c9850415094e19b899081f7121408680c101f508ae671801683970c7c037418f8c4a18b4296895a816b11043fb862b0c4e108405a8cc10456063c4ad408584a202141448252815b09f4056828c83570c1c05581ab039509962cd80ab058233144a9421b8156172c27b40a9946e02a414941ab838606aa05fc0ab017d05462e585bb02a1037616f84bd0a4502fe2e585bb12b500de1cc80bf00cd005e01b80ab083a1574553801701ba16ec4c6842117fe086a091c1131982048c17d408d81560232112c0c1060e0a42091c1130156040c4c48673027e10e411241078b020052022c0b5063e02740228123092e04841b884aa810f002c04f88268073195c08340378072156c4ee80210c6a00dc0098063010d086e037813e806f156c1a88036827b030c09e41db931a03bc0c78542827b02bc1324087883a1574553821b0a8209f409e40398072021c05d841d0aba2a9c0c881a581b60a12043c573083a1574553808703b60c8c3db827d051d00e60d28038843710742ae821b0a8215cc1d1839500221fb201cc0eb083a15745538541007215cc043828f0276076c218843906fd09fe6b2803881372624060838f05221efc115809b1ac9086e20e855d002e1504295839506be0dec10d426f8c620c7c04a898d0462150a134c5b119f50696075841d0c6615745538c030ae60a3c0d280868393030417e8292822b0454477406380c60722053c0a7111d06be01081ae810b02b4042426798720cc462f423d90f608f44494265828e1e6a124c04f1ab209a20bac4a3025f05d42284031806223c2053c8a712da20dc1598321025e029a08ec89304f20474148423d92da08f409788b484532f3417f898907fe1e9a10ec8f305fe2f344c489bf0ec9083617e847882f70bf46d8415f871a0c9204ac31f0419021605f87a881070c0c0278a3702bd01de0f6804f054e0de4199805b00ee020c042817b0b320252101c339158906a6250805882830cdc1a28936813324dc04c893280a7014c0a0419f8b2a276c14f415585fa0554137800500b6067c1ba415585fa0dcc1bc81a900b502ce17e80b2827b09ec09f40798c6a0ad403c814c8087196c1718193002a059c10e82d100ea05b4157815504820bcc2228461019e05f457c830d04962bc439c871b01ea312400c80a3027a010c1d482290492080c180424994de19b4124828712b20d841c9424994de19b426a828708320ee211dc7f7052108e60f880e082af2aa43fb895a80af1abc25c82e70cb901560ab816f00aa015c11f8d8484670e3c6668290845b19bc629889a844f0c2c000421d86820d344984213911a02644454065870a060c02d8a6f070a0dd4032838b0a2619c20d2c1db0ca901961ba8373034a01920d7c04f035d032606280cf01922462106c31116c5081e0108027106900b60168b0083ff062c17380cf00422034232809102fa2cac1868af10e6a1ce4397871b05b20aec07a8227040d024623280cf01220c24051873283ef003c0608290816702cc1494011863e0c4400841e9870235a201ac035106d072e18386708393004c45e41c7882600720dbc64b1a9906ce1ac801c81170ce4045418383662d820b8c3810b21024618583170121054e1aa8153160205a20a9c183052605c44538153057d060e22d845f08d2246c479828f083e060c01c417182e22c0444741718d6a05c431c8569009623ca0b8c6b50f621ef44b689630532109c26981cf049624cc2c081e882a70a4c1aa88a50261025e479830b106e002404b888f01c20c5c16e809104a216140a381b707da084c0da84a509420b4c11c800082130244070809796022b140a3409185ba04240fb403984fa2db2004c097001208cc075827b04fa0cbc31683990a8615042b180390996130c1db8ae5178900e6075827b04fa0cbc3168355073215042b18543012e08cc048862f001200e431a827902a62b840b884bd032e072c10e417184f609f4197862d0732150c106809d0aae005204bc62f01d609ec13e832f001200e41198277118e09e4316839919820bac17d854106d6027425e85631a0e18cc31c88a7111e1ef44b1809681c3266445340918332071a01cc45b0306002a004c233095a09dc46380eb04f609f419782790c5a05f407080090042223449b830d05b600e435780910e9625e432e85a7198100e6004823301d609ec13e832f0c5a12f41754009846603ac13d827d065e051c01c80090c5e14641cc843e801309e413d823300c600e426480eb04fa0cbc25e800902e204340be8277118e08b42c8888c82e318a4316817103fe0d841c985a50476072207cc249126d00e60708233095a09dc46380eb04f609f4197862d073208342a1809d0aae00e407c824986fa24c201cc27b01d609f419783990071083613d862f0c5a0e642a18541046206d41ed85810419038611980eb04f609f419784d5098600241cc80e0846703ac13d827d068d08b600a824104aa2caa114c099126e125c11b40e984aa03a43304117876e2ef408b421384a62f4c2968a2c83ef07dc1844209862e018c16289b283ef09940a3407b8146051c07b80f3037e01ea0f8c2bf052107860cb861b0a36187206ac32101a9071e0c5810c832f17f40cb84bd0439065e3198170830b) (q (ReplayFast.packedGroup 6 0x32c4138813916020a2c0ec801f06d2037c3df4001800205ac0024025891207aa000c001004a00c4129888c8063015401282530002001401380eb050a05ec478880d135a05f4024891908ba00c449886ab09d61f343c580408093085c0024031804a00142fe8048800b00041428005111a035c109887f103a0084114888f016e0b22002c055004a013c1c2899100620194012804f070a26b403b8a3300da001202cc4bd0955001600088351232033c14288f108ca0094027807f070a0014185833d00b60cec1b380e700b202541b684c9038d016600b8285000223c41ce89ad02fa00941c28051018e124402c84df089a1ddc4e5874105420aec0e781f31a6a0a6a02cc017000200941cd80590bde14b4187854318062c9c218828e80a3005c1ed8050800b00941c28077135a000414280050c4a18a43138311012a0c7c147826f131a15040f2807d06ed001600b89ad004a0e14000839707260b7c1c484fd000a039c063837709220fdc28b824703d6030c14d406d802e009414283a5030900c6012804f0bfa00c2032c04f000203b2027c04f00ab00040128141132224dc055828312a6088c556404f8002009414289ad02fa0724170804f132201dc41a88f104d200540838017196200941428271064e0d940f181d10002068c18f842100dd013e00089ad02fa0b840128285066e0d5c41a893111e233ec2d881ae800300040b5804e8003013c0128633000227640598191027e17f405d80db139e0a3c3df862904fe0c3c0d4823103690006319804f004a0d14054836906de020c0c8813f0bfa02ec06d828f0f7e18a413f830f0216023c000404f804a18cc027888f01560d1417f8283155a070c6b681a9170d013e012804f00ca005c0128633009e01b402a8035050a06241d28185002e1594159891b073a033c64c81cf010e0c2c04085d503f1021e0678af7036102061c2838b09be0e2422680050eee079c1bb86fd130d01fe1c283530306016a036c28511e6019617f806480ab00c400a404f8c66013c08c8836809f18cc027809f004a01540558345155a12b40de815480ab005c02786b1050a18d40438565056618e43dd8633013e10243928081055a1e2c3d8896d136a00944d688a7019609242ca8055031a08644a581250285015617e80ad077e0a4a027c0170c660094142801506ae041c6588271064e0d9464781e30a7e150406d87270862072a018c357050a041c1388139006207741bb8069020a067c026403186ae09c409c803106ce0602018c285084a0a4a012c025013201b40b589d9002e0a1410b817e804b01b40278025111a34444474025809e01b401282c904ca24da012c01700da013c01889ad02fa0264351822b0fb21c4454985a700aa02ac5e6832913ae254c316827d0da6150c01287a880ab01b40278285126e160c651817480630a141aa8031132223c2027c04f00da08a4447404f802e02642b2869d00da0a14027803500160acc31c87b1138208ac03f80550156166c1608953135a30a203fc285135a225a027c09900da027c0278055002e159434e85dd02320acc55c87b10f7225b44b889c10e222acc50c815e80ab005c2b2869d106e26b41598ab9114e1ec44e0822a809f01b404c809f0266005c03f84ad0226013c14281ed00aa06f408c413380da092204fc2850439026609f806d0266027c04c8283002904ce4458283111d027e036809e81ab0a14479828311dd027e00b8285002a0a0c47988370ad226b408381d1196209c400582b3114e073c0ca8d67193225b448d87b10c721a5434f8471083e04cc0f082aa80db027c0b5801702de027c14281b90d2e18cc4d682c902fa23c4446880d11b20b8411585670fba1f543ec874112f21c4417c84bb035e16c40fd806d01a906e604f8285002a17ec08381d1196209c409c81950266007c0cfc20f051d0656143801682df027c31980ed8592083204fc01703721a6404f81c9097204fc076804f142504fe00b8191002a041c00381290a8204fc05d81eb04f604ea04fc01703721a640e484b9013e07d4076c33f0b62067a04fc1c90372059c00a816f0c66084c16880170c662364406818d013e12e434c865b050a0e944d681071962073c0be80ed0642325426f8195153a031422b842b08b106560c6869909720c8464a82e90e6a1ce439b872f0f161f5c17c82011b6a06520b7c017009e0dac136816f047e32c20dcc28510fe0a140e281b9050a26b444b869904561f544bc84eb03eb18cc0d741c58c660bc20dcc2fd050a0a4c51b80ad180d06ce00b839d07ad05d600b817f013104be611841f08ea328c0978175094e099c29b419f8f961c445494197923608dc48b4189802e0e940c288ac830309c41c2805b082e090c3108197036501860c48be68083005c2b3839d033e1024392872d18ea0404591801b02ee12dc4a581c503020104380870303720c7412781f50bbe01840ea82350f59088e0d48cc483470c140adc98d0a8901261ab8285020e09c4024832706ca068a024c01706ae0a14083827106ee0c9c1b080488057005c2ee822308122a4c015860900c216cc2d582571a920f14274815b18cd085600b82ef043e0dac0e88399009a0e9c665415f802e17741118409152618242d985ab04ae057c6a441a9802e0f6c0d441238226048c4c48215025108ee1c883b70182) (ReplayFast.packedGroup 6 0xde052801980320f22018c017007600a401c863311e6000c1d2818512360e740c48013003e062c016888f012200c200fc0170026002401480030182043407d801f044a058c0c4863311e6246c1ce8b010063223c07080868053005c01b8633106e004c014804d05c6000c02788270ad230cc12a883303a20ae4018404f8156004c1c88bd304a200ac1fe862b028e08c415c8156809b00dc01d8a4a808b000401d8013000603fc1c88bd304a200ac2928625028e02d40d48204806f00a40098003006e011400a810703a201341a685c11a9e056a026c017002600a42368037008a18cc083828505c6064c35a88dd11e615a455c8c330f7a092c12686fd009a051c03d8a73111d01360098009051d012600182dd00ce0e644c68421146a125c1b8806f030e12aa022c221002d00de00980090bc6005c00986b5007600a4319803711e615a455c87bd12c6064c001835d0616042201bc03b0052004c319846d0012064c1d480ff126600dc16a829104a2051a01bc01700261ad42b286390f7a258c04b835c805318d400180c1005218cc41b83b7060e08941448d6504760e3c0224029802e00a406080130d6a00240cc82250c66012447980371266159416b802f114d012600b8013001215a455c87bd12c6012416a82908093004c1ae8b01047100de06083910afe2a6413a8a2d029202f2002c0010006004c1ca8011020e074400280ef0a72264a018c34d07e900ae1c885850a89004e000801300562082009c0010062004c45e803705ed01062428382807300041c88161090a0574087813d182e076a01bc0010006285400988bd01c606ea018c001104200c401b80170002063400988bd08da159435886390f761e2c3d98979007213ac45f80ab050a22bc57484ad00822c0413b8c6504c202bc09486308083005c0008013117a0a1445780ab08da159435886390f7621ec07182ad0ce622d42e5841f04d601bc1d040398002004c02488bc806f000400988bd006e06ac17b40378002030401885fd002622f4292805d076e0a1401b82328063000400988bd00060bdc0008013117a02ac5d880e3045900be13c8040800b03040018a8d0a8a0e64022898c8007000400b806300d60014018804d00060ad4162818b05c600542ee856504aa2b84572836308de119c17687490e961d3c18c831b12e227043908711143200bc2a68ba50c1218141cf83e30b561d6c0bc82110936127c0294003800201ac001802b85ea2c04130813d02220a02001c0170002018c00288bb0aca1a740358285001618e40008003117e02ac0158b0104c20a0409e402b8002005c02680051176000c45f80630d3a1eec3c587250f6227043dc8711115615940358285001622bc01580ab10f6038c11e822b069e04740a8813d084200e2026c001002e01ac02682c500c60ad40048005002a1594001804f0c72116c1c1800a809f005c01d87b11382253a026c00100c6012601d82f68063000400b8031000a01ac03180150092002415a82550182010414882d5060e18cc5be88a6809300040608003117e0c1c1db82911aca08ca018c00100c600a608b800f0c66026a00fc0090081001600b800100620b14031806b056a007c09a800b046e17f40838003022a15a431c87b10f7a258c002802900020b14031806b056a002444780a7062e120c020c0c103e100a658080290279007e000806b000600c4000801700c60ad4004846d0d3e17f408381d1003e01242e0804109de151409e8391131a2c0414881b705e634546d487930e9a15a45dd40498002005c03182b5033211b434f88dd0092028c09e80c104ea0b8c47985690c722b0461987bd018a09344b186fd1b5201ec18582a5111d0126000801700c60ad4004846d16020a4444782d5062e08245ee401f8002018c31a803b075a007a018c0010006018c01888be808302ac18383b704b900ee08181228063000405581d10c2a097402e83f4803f005c2fe810706d6070417780f101fe0e540e8861b083201a41d340058bfa041c17780f1043e03fc1cc8c9d0429000e000863300c500060008003000a007c1c28001006200ec0208b01040602bc3df4031800a000413b80ab12a60b0405f401f802e00ec0028035000209dc03982850592023412f893711e6002c020801f126626b458088a7147202bc09487bf03b207340f9803112360e7463887990f2e1d0439682bb0162112a018c03b006101066328000803f001400f403b800a0b2401d401f8bf6007a002c00504a60014000803b008224dc0a082ff01150106002803b000209dc19c82a90082022c17f8b010406024c63287be8083005c002800104ee0ce415480c516ae073c142834511e60364018891a8077000414a863300e900160028003000100160008285000a18d401d8041034e281c0ba4041802e00ec002863500020a141d286d3025e05d201dc017000a18d40008285074a04bc01d804119fa0b42020c1c9000209dc03982e904d2059a01dc28514020016000816d000a18cc00f8015002e000414281a702fe00c60008277007601a458089ad034e01cc20f8c65015e1efc0ec81ef03362d7a00fc001050a074465882710b0204e45808195003e1884044804c800b000413b8633000a0ca41d84005802e17f414180d5000a246c27284030ee61c3409b81cf19610016141800104ee))) (q (q (ReplayFast.packedGroup 5 0x102400986b70022095417285b101a21f143d087a30f4a03044b889790e7e053c32e84ad095e3284416839d18ea040414f801b02ed00160098009001a0014230846b0022002c009801f11e224640d0819d035a1954256852f045e03e2002c01300120014006c0131386160c14781590275001600080170016006447883a50026004400282e3003e23640cc8009000605b403a800d126e02ac02182550d6e19842b3834b0e921d343a880e5095a1c5c3c582ad00f6319c48c8cdb00ce137c22c8b2713561d82006c00b003223c4002801f0022004c001865b097202dc07c810703a2068c18f8421001a01bc32a400d8002005c0058013003e196c0088005097203e40e8801911e202dc08381a30842000c18f86af00ea05b41d282e311b220340cc8009052204c402484a1094a00841cc8433131624641ce80cf017200340df8a8d0b4e015c3e287c30f9e102c37f86fd01ea0c4c01b8c48801b004c0048011001a0284073807102e6075a010c0010016004c00f865b002212e407c81d111e202dc08381a300120a44098804909421084001831f0d5e0b8c0cc8545087e169c24b8057088a1f3c12089630c1a089c1ae40198026004400282e3003e002c00c89310cc21d2c4bc84eb126e0e4400580130056094466281471551006600080170016004c2bf8275028e067448c85fd0722001400f81990022000c015804300ea169c49b80cf00ae1f143e784010dfa082a002c017003e004c0048011001608940028019126e24c447886170b62159c074401f8002002c0b6814c8033002c042852d17a500160098009003217f4060800b03a2160400281a3013a019a00cc00b072215fc54c80848023002c10380210022011400c846b11e1004600080170016081c010816d05ea004c00481f7031601d401d8937000601041d288f1002206143568919004602440be4019802e0004005802100ea081c0b682f5002600240fb818b007624dc30b88d9101a1abc02284b911e200442fe8567069633ec29282a304b217fc2d785a9048213840d940118002005c010800b11e20e94103816d05ea01d4009800903ee00ec49b80031262041c0ff8263065a0a5c48c8cdb0c4a063c1b8898b08b210cc3cf400b800218d4005801300f2046a005c029001618cc01a400b800200a40098003001218cc00c845b0016119c0b08011123602ac161821b0a0616ec07740118026000c20f818504b60cd400888628033005c009801f006200e4319818b001200a40018041074a06140168015022a065c11b839d1022237444780cf1932112c0e981d50eee1bf44e580a501ea03cc069803f003100e600b85650255) (ReplayFast.packedGroup 4 0x341d288f1030a119448c4009800a002c00180090021004e0018005001600460b88834801300140018171002e004400982e5000a002c001880d11b2007c00683a511e2061448c801904aa1ab42d885670012028c32a80c1037e062c1b1874b0e9a1d3c4bc87170e2212ec19f80f3014a018407b86050966033401e8bca8013005c005800d11e200642b380130d5a004412a8003000a0e940c28919003e2364406800905ca01d40648c9905460a440e9801b062a0c340be82bf03162c4c1b1803f007a1d340ef8717014a1bb200dc01100261bfc3a48c6c8033005c005800d11e2000c00283a5030a24641ce865b00020014001800b03d224c400f8013001201d408381d10192068c18f842105be12f402c80190caa03042978541086e037402f816502590066000800b020e24c40e881a308420014001831f05be016425e807500220a442208399003204c409382c704e60a6a00cc0010016041c49881d10346108400284bd08820e641488003063e0b7c02c816d03d200bc090811f028a04a43d4801d0a7e0914307838a801b004c0048041000b005c008800b0026001441a82d11632095435b88270ace006441b83e90b620034068845d0f4620b44bc84eb0cba03042494019801620d400181fc801b005c005800505a220d458c88270ace)) (q (ReplayFast.packedGroup 3 0x3c003803b0002095400682e30aca02ec56e845b03d500060018001000e038c6db40078006000400680bb0016002445f89370326001c0258b0111e605a414787c7095a09fa006c00b0012004449b800300160024008800d0176000400b800302a622fa008c0030176002c0048225076e09ec13e8d650065003e09f8002801b002c004803b001e026a005c9c50005002632d86330002000c01380bb1426229414781311806011c6b2814b01f9001e00b8003002a0644003810702520692002c0eb000700140018171000a00240058003126e02ac16182370a0601446624009802600140018171002e0024002800b0006) (ReplayFast.packedGroup 1 0x30176009400280030002001c05d800b17020a3c0068c028003000c000800701760024158828f05262e4c006c30f0cd63592004c0170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471463 : (runProg 6 (evenMask 217) (s2471463,get4 s2471463 0) p2471463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h84 h90 h92 h106 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u114 (R u90 (R u84 Z905 84) 90) 114)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471463 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,Z2011,Z2872⟩,⟨⟨Z360,Z4039,Z360,Z360⟩,(R u121 Z1276 121),Z2258,Z3239⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,Z1541,Z2432,Z3351⟩,⟨Z762,(R u101 (R u65 Z1698 65) 101),(R u114 (R u84 Z2686 84) 114),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1125 u82 82),(R u121 (R u106 Z2096 106) 121),Z2910⟩,⟨⟨Z436,Z4060,Z436,Z436⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2304 101),Z3271⟩,⟨⟨Z632,Z4149,Z632,Z632⟩,Z1566,Z2483,Z3452⟩,⟨Z788,Z1799,(R u101 Z2745 101),Z3826⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3965,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1169 71),(R (R u106 Z2168 106) u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4078,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1475,Z2359,Z3294⟩,⟨Z676,Z1591,(R (R u114 (R Z2591 u82 82) 114) u122 122),Z3596⟩,⟨(R u1 Z814 1),Z1870,(R u114 Z2790 114),Z3868⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1213 84),Z2230,Z3192⟩,⟨⟨Z538,Z4101,Z538,Z538⟩,Z1510,Z2383,Z3310⟩,⟨(R u7 Z725 7),Z1631,(R Z2646 u123 123),Z3654⟩,⟨(R u84 Z952 84),(R u37 Z1907 37),Z2815,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1073 u69 69),Z2028,Z2884⟩,⟨⟨(R u71 Z367 71),Z4045,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1320 90),(R u106 Z2262 106),Z3257⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,Z1550,Z2458,Z3385⟩,⟨Z769,Z1725,(R u84 Z2691 84),Z3761⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u7 Z1135 7),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R u90 Z469 90),Z4064,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2317 101),Z3277⟩,⟨⟨(R Z646 u69 69),Z4158,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1577,Z2487,Z3524⟩,⟨Z798,Z1818,Z2755,Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3969,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1175 71),(R (R Z2193 u41 41) u59 59),(R u121 Z3136 121)⟩,⟨⟨Z497,Z4084,Z497,Z497⟩,Z1494,(R u106 Z2366 106),Z3298⟩,⟨Z694,Z1597,Z2601,Z3614⟩,⟨(R u65 Z853 65),(R u37 (R Z1888 u5 5) 37),Z2794,Z3876⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1221 84),Z2240,Z3200⟩,⟨⟨Z545,Z4106,Z545,Z545⟩,Z1520,Z2392,Z3315⟩,⟨(R u71 Z739 71),Z1636,Z2655,Z3665⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),(R u101 Z1936 101),Z2836,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,Z2051,Z2889⟩,⟨⟨(R u1 Z392 1),Z4049,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2266,(R Z3262 u123 123)⟩,⟨⟨(R Z598 u92 92),Z4131,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1557,Z2464,Z3395⟩,⟨Z773,(R u114 (R u106 Z1752 106) 114),(R u37 Z2710 37),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1145 7),(R u106 Z2152 106),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,Z1401,Z2333,Z3281⟩,⟨⟨(R Z651 u69 69),Z4162,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1582,(R u121 Z2525 121),Z3545⟩,⟨Z803,Z1845,Z2768,Z3858⟩⟩,⟨⟨⟨Z259,Z3975,Z259,Z259⟩,Z1191,(R Z2217 u123 123),(R u121 Z3143 121)⟩,⟨⟨Z509,Z4090,Z509,Z509⟩,Z1498,Z2370,Z3302⟩,⟨Z703,Z1604,(R (R Z2618 u49 49) u59 59),Z3618⟩,⟨Z928,(R u101 Z1892 101),Z2799,Z3880⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4013,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1226 84),(R u106 Z2250 106),(R Z3207 u122 122)⟩,⟨⟨Z567,Z4111,Z567,Z567⟩,(R u90 Z1532 90),Z2409,Z3322⟩,⟨(R u71 Z746 71),(R Z1653 u92 92),(R u114 Z2676 114),Z3719⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2847,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1117,Z2059,Z2906⟩,⟨⟨(R u65 Z424 65),Z4054,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1363 u25 25) u59 59),Z2276,Z3267⟩,⟨⟨Z609,Z4144,Z609,Z609⟩,Z1562,Z2473,Z3436⟩,⟨Z777,(R u114 (R u106 Z1758 106) 114),(R u101 Z2736 101),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1161 71),(R u106 Z2161 106),(R Z3077 u59 59)⟩,⟨⟨(R u106 Z481 106),Z4074,(R u106 Z481 106),(R u106 Z481 106)⟩,(R Z1468 u25 25),Z2345,Z3285⟩,⟨⟨Z659,Z4166,Z659,Z659⟩,Z1586,(R u114 Z2573 114),Z3578⟩,⟨Z808,Z1865,Z2781,Z3862⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,Z1202,(R Z2222 u123 123),Z3155⟩,⟨⟨Z525,Z4097,Z525,Z525⟩,Z1503,(R u106 Z2374 106),Z3306⟩,⟨(R u7 Z710 7),Z1627,(R Z2641 u123 123),Z3641⟩,⟨(R u84 Z945 84),(R u101 Z1899 101),Z2808,Z3884⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4034,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2254,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z573,Z4117,Z573,Z573⟩,Z1536,Z2418,Z3333⟩,⟨Z754,(R Z1658 u92 92),(R u84 Z2682 84),Z3752⟩,⟨Z1030,(R u101 (R u71 Z1988 71) 101),Z2856,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3925,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,Z2022,Z2880⟩,⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1277 121),Z2259,Z3245⟩,⟨⟨Z581,Z4124,Z581,Z581⟩,(R u90 Z1543 90),Z2434,Z3353⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),(R u114 (R u84 Z2688 84) 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1127 u82 82),(R u121 (R u106 Z2100 106) 121),Z2911⟩,⟨⟨Z440,Z4061,Z440,Z440⟩,Z1384,(R u101 Z2307 101),Z3272⟩,⟨⟨Z635,Z4150,Z635,Z635⟩,Z1568,Z2484,Z3458⟩,⟨Z790,Z1813,(R u101 Z2746 101),Z3827⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3966,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1171 71),(R (R u106 Z2169 106) u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4079,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1476,(R u106 Z2361 106),Z3295⟩,⟨Z678,Z1592,(R (R u114 (R Z2592 u82 82) 114) u122 122),Z3610⟩,⟨(R u1 Z823 1),(R u37 Z1873 37),(R u114 Z2791 114),Z3873⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1215 84),Z2231,Z3193⟩,⟨⟨Z540,Z4102,Z540,Z540⟩,Z1514,Z2385,Z3311⟩,⟨Z728,Z1632,Z2647,Z3656⟩,⟨Z969,(R u37 Z1908 37),Z2824,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2029,Z2885⟩,⟨⟨(R u71 Z368 71),Z4046,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R u106 Z2263 106),(R Z3258 u123 123)⟩,⟨⟨(R Z593 u92 92),Z4128,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1553,Z2459,Z3386⟩,⟨Z770,(R (R Z1737 u42 42) u50 50),(R u84 Z2692 84),Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1137 7),(R u106 Z2145 106),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z470 106),Z4065,(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1391 u92 92) u123 123),Z2325,Z3278⟩,⟨⟨(R Z647 u69 69),Z4159,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1578,(R u121 (R u114 Z2516 114) 121),Z3528⟩,⟨Z799,Z1839,Z2757,Z3831⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3970,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1182,(R (R Z2194 u41 41) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,Z1495,(R u106 Z2367 106),Z3299⟩,⟨Z698,Z1598,Z2604,Z3615⟩,⟨(R u65 Z856 65),(R u101 Z1889 101),(R u114 Z2796 114),Z3877⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4009,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1222,Z2241,Z3204⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R u90 Z1527 90),Z2401,Z3316⟩,⟨(R u71 Z740 71),Z1641,Z2664,Z3666⟩,⟨(R u84 (R Z1019 u82 82) 84),(R u101 Z1937 101),Z2837,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3936,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1080,Z2052,Z2892⟩,⟨⟨(R u65 Z415 65),Z4050,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z2268,(R Z3263 u123 123)⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,Z1558,Z2465,Z3432⟩,⟨Z774,(R u106 Z1753 106),(R u37 Z2716 37),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1148 7),(R u106 Z2154 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u90 Z478 90),Z4069,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1404,Z2339,Z3282⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,Z1583,(R u121 Z2529 121),Z3572⟩,⟨Z804,Z1853,Z2769,Z3859⟩⟩,⟨⟨⟨Z261,Z3976,Z261,Z261⟩,Z1196,(R Z2219 u123 123),(R u121 Z3144 121)⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1499,Z2371,Z3303⟩,⟨Z704,Z1605,(R Z2619 u59 59),Z3619⟩,⟨Z932,(R u101 Z1895 101),Z2803,Z3881⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4014,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1227 84),(R u106 Z2251 106),(R Z3209 u122 122)⟩,⟨⟨Z569,Z4112,Z569,Z569⟩,(R u90 Z1533 90),Z2411,Z3324⟩,⟨(R u71 Z748 71),(R Z1654 u92 92),(R u114 (R u84 Z2677 84) 114),Z3721⟩,⟨Z1023,(R u37 (R u7 Z1971 7) 37),Z2850,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1122,Z2060,Z2907⟩,⟨⟨(R u65 Z427 65),Z4055,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1364 u25 25) u59 59),(R u37 Z2278 37),Z3268⟩,⟨⟨(R Z621 u5 5),Z4145,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1563,Z2475,Z3437⟩,⟨Z778,Z1765,(R u101 Z2738 101),Z3805⟩⟩,⟨⟨⟨Z141,Z3961,Z141,Z141⟩,(R u71 Z1163 71),(R (R u106 Z2164 106) u122 122),Z3095⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4075,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,(R (R Z1469 u25 25) u61 61),Z2349,Z3291⟩,⟨⟨Z670,Z4167,Z670,Z670⟩,Z1588,(R u114 Z2579 114),Z3579⟩,⟨Z809,Z1867,(R u114 Z2784 114),Z3863⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4000,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1205 u20 20),Z2223,Z3158⟩,⟨⟨Z526,Z4098,Z526,Z526⟩,Z1504,Z2375,Z3307⟩,⟨(R u7 Z713 7),Z1628,(R Z2642 u123 123),Z3651⟩,⟨(R u84 Z947 84),(R u101 Z1901 101),Z2810,Z3885⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4035,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2255,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R u90 Z1537 90),Z2420,Z3338⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u84 Z2683 84),Z3753⟩,⟨Z1032,(R u101 (R u71 Z1997 71) 101),Z2858,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3926,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),Z2023,Z2881⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1279 121),(R u106 Z2260 106),Z3246⟩,⟨⟨Z583,Z4125,Z583,Z583⟩,(R u90 Z1544 90),Z2435,Z3382⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),(R u114 (R u84 Z2689 84) 114),Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1128 u82 82),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z441,Z4062,Z441,Z441⟩,(R Z1388 u92 92),(R u101 Z2311 101),Z3273⟩,⟨⟨Z638,Z4151,Z638,Z638⟩,Z1571,Z2485,Z3465⟩,⟨Z794,Z1814,Z2748,Z3828⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3967,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1172 71),Z2170,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1477,(R u106 Z2362 106),Z3296⟩,⟨Z681,Z1594,(R (R u114 (R Z2593 u82 82) 114) u122 122),Z3612⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),(R u114 Z2792 114),Z3874⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4005,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1219 84),Z2232,Z3198⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,Z1515,Z2388,Z3313⟩,⟨(R u71 Z733 71),Z1634,Z2652,Z3658⟩,⟨(R u84 Z1003 84),(R u101 Z1933 101),Z2829,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2030,Z2887⟩,⟨⟨(R u71 Z369 71),Z4047,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R u106 Z2264 106),(R Z3259 u123 123)⟩,⟨⟨(R Z595 u92 92),Z4129,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1554,Z2460,Z3388⟩,⟨Z771,(R u106 Z1749 106),(R u84 Z2693 84),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),(R u106 Z2148 106),(R u121 Z2943 121)⟩,⟨⟨(R u90 Z472 90),Z4066,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1392 u92 92) u123 123),Z2329,Z3279⟩,⟨⟨(R Z649 u69 69),Z4160,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1580,(R u121 (R u114 Z2519 114) 121),Z3540⟩,⟨Z800,Z1842,Z2762,Z3832⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,Z1184,(R Z2195 u59 59),(R u121 Z3138 121)⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,Z1496,(R u106 Z2368 106),Z3300⟩,⟨Z701,Z1600,(R (R Z2615 u49 49) u59 59),Z3616⟩,⟨(R Z859 u82 82),(R u101 Z1890 101),(R u114 Z2797 114),Z3878⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4010,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1223,Z2242,(R Z3205 u122 122)⟩,⟨⟨Z551,Z4109,Z551,Z551⟩,Z1530,Z2404,Z3319⟩,⟨(R u71 Z742 71),Z1647,(R u114 Z2674 114),Z3670⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R u101 Z1939 101),Z2841,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1102,Z2054,Z2894⟩,⟨⟨(R u65 Z418 65),Z4052,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,Z2269,Z3264⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,Z1559,Z2467,Z3433⟩,⟨Z775,(R u114 (R u106 Z1755 106) 114),(R (R Z2722 u49 49) u61 61),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1151,(R u106 Z2156 106),Z3052⟩,⟨⟨(R u106 Z479 106),Z4071,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1413,Z2343,Z3283⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,Z1584,(R u121 Z2532 121),Z3574⟩,⟨Z805,Z1859,Z2773,Z3860⟩⟩,⟨⟨⟨Z287,Z3977,Z287,Z287⟩,Z1197,(R Z2220 u123 123),(R u121 Z3149 121)⟩,⟨⟨Z522,Z4094,Z522,Z522⟩,Z1500,(R u106 Z2372 106),Z3304⟩,⟨Z705,Z1606,Z2630,Z3620⟩,⟨Z935,(R u101 Z1896 101),Z2806,Z3882⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4015,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1232,(R u106 Z2252 106),(R Z3210 u122 122)⟩,⟨⟨Z571,Z4113,Z571,Z571⟩,Z1534,Z2414,Z3325⟩,⟨(R u71 Z749 71),(R Z1655 u92 92),Z2679,Z3722⟩,⟨Z1025,(R u37 (R u7 Z1973 7) 37),Z2853,Z3912⟩⟩⟩,⟨⟨⟨⟨Z61,Z3943,Z61,Z61⟩,(R Z1123 u82 82),Z2061,Z2908⟩,⟨⟨(R u65 Z428 65),Z4057,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1365 u25 25) u59 59),(R u37 Z2285 37),Z3269⟩,⟨⟨Z628,Z4146,Z628,Z628⟩,Z1564,Z2481,Z3439⟩,⟨Z780,Z1773,(R u101 Z2740 101),Z3823⟩⟩,⟨⟨⟨Z156,Z3963,Z156,Z156⟩,(R u71 Z1165 71),(R (R u106 Z2166 106) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u90 Z483 90),Z4076,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1470 u25 25) u61 61),(R u106 Z2356 106),Z3292⟩,⟨Z673,Z1589,(R (R u114 Z2588 114) u122 122),Z3589⟩,⟨Z810,Z1868,(R u114 Z2786 114),Z3864⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4001,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1209 84),Z2228,(R Z3182 u61 61)⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,Z1508,Z2379,Z3308⟩,⟨(R u7 Z714 7),Z1629,(R Z2644 u123 123),Z3652⟩,⟨(R u84 Z948 84),(R u101 (R Z1904 u69 69) 101),Z2811,Z3886⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2256,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z576,Z4119,Z576,Z576⟩,(R u90 Z1538 90),Z2427,Z3339⟩,⟨Z759,(R u37 (R u1 Z1672 1) 37),(R u114 Z2684 114),Z3754⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2859,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1072 u69 69),Z2025,Z2883⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1280 121),(R u106 Z2261 106),Z3253⟩,⟨⟨Z587,Z4126,Z587,Z587⟩,(R u90 Z1545 90),Z2456,Z3384⟩,⟨Z768,Z1712,Z2690,Z3760⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3948,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u7 Z1132 7),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z451,Z4063,Z451,Z451⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2316 101),Z3274⟩,⟨⟨Z644,Z4152,Z644,Z644⟩,Z1572,Z2486,Z3469⟩,⟨Z796,Z1817,Z2753,Z3829⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3968,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1174 71),(R (R Z2191 u41 41) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,Z1481,Z2365,Z3297⟩,⟨Z685,Z1595,Z2594,Z3613⟩,⟨(R u65 Z851 65),(R u37 Z1880 37),Z2793,Z3875⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1220 84),Z2233,Z3199⟩,⟨⟨Z544,Z4104,Z544,Z544⟩,Z1516,Z2389,Z3314⟩,⟨(R u71 Z736 71),Z1635,Z2653,Z3663⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),(R u101 Z1934 101),Z2834,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,Z2031,Z2888⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R u106 Z2265 106),(R Z3260 u123 123)⟩,⟨⟨(R Z596 u92 92),Z4130,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1556,Z2461,Z3390⟩,⟨Z772,(R u114 Z1750 114),Z2700,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1141 7),(R u106 Z2150 106),(R u121 Z2944 121)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4067,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,Z1400,Z2332,Z3280⟩,⟨⟨(R Z650 u69 69),Z4161,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1581,(R u121 (R u114 Z2523 114) 121),Z3543⟩,⟨Z801,Z1843,Z2767,Z3854⟩⟩,⟨⟨⟨Z247,Z3973,Z247,Z247⟩,Z1186,Z2203,(R u121 Z3142 121)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,Z1497,Z2369,Z3301⟩,⟨Z702,Z1603,(R (R Z2616 u49 49) u59 59),Z3617⟩,⟨Z917,(R u101 Z1891 101),(R u114 Z2798 114),Z3879⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1225 84),Z2243,(R Z3206 u122 122)⟩,⟨⟨Z554,Z4110,Z554,Z554⟩,(R u90 Z1531 90),Z2408,Z3321⟩,⟨(R u71 Z745 71),Z1648,(R u114 Z2675 114),Z3716⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1941 101),Z2843,Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z1104,Z2057,Z2900⟩,⟨⟨(R u65 Z421 65),Z4053,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1349,Z2274,Z3266⟩,⟨⟨Z605,Z4143,Z605,Z605⟩,Z1560,Z2468,Z3434⟩,⟨Z776,(R u114 Z1757 114),(R u101 Z2729 101),Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1158 71),(R u106 Z2158 106),(R u58 Z3067 58)⟩,⟨⟨(R u90 Z480 90),Z4072,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1447,Z2344,Z3284⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,Z1585,(R u114 Z2570 114),Z3575⟩,⟨Z807,Z1864,(R u114 Z2780 114),Z3861⟩⟩,⟨⟨⟨Z290,Z3978,Z290,Z290⟩,Z1198,(R Z2221 u123 123),(R u121 Z3150 121)⟩,⟨⟨Z523,Z4096,Z523,Z523⟩,Z1502,(R u106 Z2373 106),Z3305⟩,⟨(R u7 Z707 7),Z1616,Z2632,Z3635⟩,⟨(R u84 Z944 84),(R u101 Z1898 101),Z2807,Z3883⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4016,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 (R u90 Z1265 90) 121),(R u106 Z2253 106),Z3211⟩,⟨⟨Z572,Z4116,Z572,Z572⟩,Z1535,Z2415,Z3328⟩,⟨(R u71 Z751 71),(R Z1657 u92 92),(R u84 Z2680 84),Z3724⟩,⟨Z1028,(R u37 (R u7 Z1974 7) 37),Z2855,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1124 u82 82),(R u121 (R u106 Z2093 106) 121),Z2909⟩,⟨⟨(R u65 Z430 65),Z4058,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1366 u59 59),(R u37 Z2291 37),Z3270⟩,⟨⟨Z629,Z4148,Z629,Z629⟩,Z1565,Z2482,Z3449⟩,⟨Z787,Z1787,(R u101 Z2742 101),Z3824⟩⟩,⟨⟨⟨Z159,Z3964,Z159,Z159⟩,(R u71 Z1167 71),(R (R u106 Z2167 106) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u106 Z484 106),Z4077,(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1473 u25 25) u61 61),Z2358,Z3293⟩,⟨Z675,Z1590,(R (R u114 (R Z2589 u82 82) 114) u122 122),Z3591⟩,⟨Z811,Z1869,Z2788,Z3866⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,Z2229,Z3188⟩,⟨⟨Z535,Z4100,Z535,Z535⟩,Z1509,Z2382,Z3309⟩,⟨(R u7 Z723 7),Z1630,(R Z2645 u123 123),Z3653⟩,⟨(R u84 Z950 84),Z1905,Z2813,Z3889⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4038,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1274 121),Z2257,(R Z3236 u59 59)⟩,⟨⟨Z577,Z4122,Z577,Z577⟩,(R u90 Z1539 90),Z2430,Z3341⟩,⟨Z761,(R u101 (R u65 Z1692 65) 101),(R u114 Z2685 114),Z3756⟩,⟨Z1051,(R u101 (R u71 Z2000 71) 101),Z2863,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471463 ok2471463)
