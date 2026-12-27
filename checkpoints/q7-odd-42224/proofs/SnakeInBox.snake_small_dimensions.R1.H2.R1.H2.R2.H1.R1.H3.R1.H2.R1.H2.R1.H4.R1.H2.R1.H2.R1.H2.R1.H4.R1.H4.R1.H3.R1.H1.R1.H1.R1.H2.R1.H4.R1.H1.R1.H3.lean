import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2375948 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16980484325) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 16912842796) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348809)) (node (node (lf 1237127) (lf 129757943038128) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 1597575) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 15302344762) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9150562459341049888920)) (node (node (lf 10134659219) (lf 16980599003) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 123155503644696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053962173398220994) (lf 15436636262) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1062977070778040484)) (node (node (lf 88520954912905) (lf 3490073) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688361) (lf 102265856147496) (lf 16711688361) (lf 16711688361)) (node (lf 14698586323) (lf 2031828) (lf 14698586323) (lf 14698586323)) (lf 136904835915945))) (node (node (node (lf 1597587) (lf 16980484269) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 3514795) (lf 3020234789) (lf 3020234789)) (node (lf 4228341815) (lf 14228570166) (lf 4228341815) (lf 4228341815)) (lf 123709622509781)) (node (node (lf 110512261111941) (lf 2023603) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766245) (lf 15436144742) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 13087801408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1843297)) (node (node (lf 117108525670547) (lf 16980590828) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 16912678936) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 123158724870216) (lf 15906480269) (lf 15906480269)) (lf 1892455)) (node (node (lf 18143888236565) (lf 3506473) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371881812010) (lf 13892911144) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 118761551708356) (lf 126458199326806) (lf 118761551708356) (lf 118761551708356)) (lf 136904835899593))) (node (node (node (lf 11074084997) (lf 139104127393965) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 3187075) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559201) (lf 16912924726) (lf 12953559201) (lf 12953559201)) (lf 123709622493385)) (node (node (lf 918820095555379332) (lf 1126035161941164210) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879653513) (lf 100065759117336) (lf 11879653513) (lf 11879653513)) (node (lf 99135754527527676485877768) (lf 117660629778496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 123709555343520)) (node (node (lf 702645114753925252) (lf 909407) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824099) (lf 109961632350236) (lf 12550824099) (lf 12550824099)) (node (lf 1827023) (lf 1867855) (lf 1827023) (lf 1827023)) (lf 9076870068535266394310)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 4094124077) (lf 15302197288) (lf 4094124077) (lf 4094124077)) (node (lf 118761551593620) (lf 16644833376) (lf 118761551593620) (lf 118761551593620)) (lf 16712016041))) (node (node (node (lf 13221666949) (lf 1076488969238724782) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 10201653272) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 13893058618) (lf 117111747322053) (lf 117111747322053)) (lf 119311307448473)) (node (node (lf 10805715081) (lf 16712130793) (lf 10805715081) (lf 10805715081)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 16644571200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772475619)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 170427993604118) (lf 15302098972) (lf 170427993604118) (lf 170427993604118)) (node (lf 15101206729) (lf 14363033686) (lf 15101206729) (lf 15101206729)) (lf 136904835916005)) (node (node (lf 53328528777241) (lf 3522871) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 1540279456911376406) (lf 2064612) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 16980484331)))) (node (node (node (node (lf 1335429) (lf 15906676941) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3375433) (lf 12013854883) (lf 12013854883)) (node (lf 139101174472861) (lf 102266795671606) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348761)) (node (node (lf 1368199) (lf 2056439) (lf 1368199) (lf 1368199)) (node (lf 10920688686960707141640) (lf 1695879) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412634141899923931268) (lf 126456320278586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1826911)) (node (node (lf 1220629) (lf 16980598971) (lf 1220629) (lf 1220629)) (node (lf 8707655931444491223180) (lf 15302066200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432133) (lf 2031811) (lf 14027432133) (lf 14027432133)) (lf 1044961022799544484)) (node (node (lf 10805780629) (lf 3178785) (lf 10805780629) (lf 10805780629)) (node (lf 16711688345) (lf 105564391079976) (lf 16711688345) (lf 16711688345)) (node (lf 14295916691) (lf 2064596) (lf 14295916691) (lf 14295916691)) (lf 16712016101))) (node (node (node (lf 1597603) (lf 139104127590605) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3359079) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (lf 136903762043093)) (node (node (lf 110511187435657) (lf 2056419) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766217) (lf 2031751) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 109964048269376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 123709958062288)) (node (node (lf 117108525703317) (lf 139105000063164) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416605737) (lf 92369446043676) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062963875027648652) (lf 15302459464) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1612349146718330950)) (node (node (lf 103914654638229) (lf 3391797) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371881811994) (lf 14228455464) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 118761551708308) (lf 16913186902) (lf 118761551708308) (lf 118761551708308)) (lf 136904835899561))) (node (node (node (lf 13221568645) (lf 9298226494919463764140) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 3416479) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (lf 136904298930389)) (node (node (lf 9961593105864873607174) (lf 16712130791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 123158187999296) (lf 128106595147973) (lf 128106595147973)) (lf 15504023779)) (node (node (lf 954846693886673028) (lf 210014103650366) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328817504276) (lf 14228357148) (lf 169328817504276) (lf 169328817504276)) (node (lf 1958095) (lf 1867983) (lf 1958095) (lf 1958095)) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 3408183) (lf 14966579351) (lf 14966579351)) (node (lf 4094124061) (lf 126455112319016) (lf 4094124061) (lf 4094124061)) (node (lf 1761367) (lf 16913268832) (lf 1761367) (lf 1761367)) (lf 15638012073))) (node (node (node (lf 13221798021) (lf 130857723298000) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377215173) (lf 14228602938) (lf 125908377215173) (lf 125908377215173)) (lf 136903762026649)) (node (node (lf 11879456905) (lf 16712016089) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511141) (lf 13892780056) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 16913006656) (lf 1925325) (lf 1925325)) (lf 15504007331)) (node (node (lf 10330573015638421454868) (lf 3162383) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711688375) (lf 126454307012636) (lf 16711688375) (lf 16711688375)) (node (lf 14027399313) (lf 15034122336) (lf 14027399313) (lf 14027399313)) (lf 128108608659625)) (node (node (lf 53330676293657) (lf 3391803) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472891) (lf 15302230060) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076798002144061571270) (lf 16644882534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104127639781)))) (node (node (node (node (lf 1597573) (lf 15906676909) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3359063) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864795044787617948) (lf 105565330604086) (lf 864795044787617948) (lf 864795044787617948)) (lf 48934106505241)) (node (node (lf 1630343) (lf 2023651) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 15033491552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8412670172895966150788) (lf 16644522042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6510338135)) (node (node (lf 1946361877) (lf 16846119099) (lf 1946361877) (lf 1946361877)) (node (lf 16040468655) (lf 126454038577176) (lf 16040468655) (lf 16040468655)) (node (lf 15906480325) (lf 14228717640) (lf 15906480325) (lf 15906480325)) (lf 1062975421309026468)) (node (node (lf 10268876937) (lf 3375401) (lf 10268876937) (lf 10268876937)) (node (lf 16711491737) (lf 13087604776) (lf 16711491737) (lf 16711491737)) (node (lf 119311307530437) (lf 123159664394326) (lf 119311307530437) (lf 119311307530437)) (lf 15638241481))) (node (node (node (lf 873787397950718084) (lf 139104127590573) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3457383) (lf 125905692565667) (lf 125905692565667)) (node (lf 11806208975238779502624) (lf 15302311990) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 136904298930391)) (node (node (lf 110512261177481) (lf 2056403) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653541) (lf 85772107743256) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 13893107776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 123709958062240)) (node (node (lf 117108257235077) (lf 16980590780) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 100066027552796) (lf 12953460909) (lf 12953460909)) (node (lf 1712335) (lf 126457259802696) (lf 1712335) (lf 1712335)) (lf 1612345848116068390)) (node (node (lf 103914386137229) (lf 3473717) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 117659019165736) (lf 1548349) (lf 1548349)) (node (lf 972894631594852500) (lf 15302656096) (lf 972894631594852500) (lf 972894631594852500)) (lf 128108474212521))) (node (node (node (lf 13221601413) (lf 1957999) (lf 13221601413) (lf 13221601413)) (node (lf 774711505958748292) (lf 3383707) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630403) (lf 13087752250) (lf 1630403) (lf 1630403)) (lf 123709622493337)) (node (node (lf 1433745) (lf 16712130775) (lf 1433745) (lf 1433745)) (node (lf 32438747504683) (lf 105563317338136) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 15302393920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772459235)) (node (node (lf 47832447000599) (lf 794689) (lf 47832447000599) (lf 47832447000599)) (node (lf 170428463505446) (lf 117658213859356) (lf 170428463505446) (lf 170428463505446)) (node (lf 1712209) (lf 2031823) (lf 1712209) (lf 1712209)) (lf 57731273269289)) (node (node (lf 1318945) (lf 3473719) (lf 1318945) (lf 1318945)) (node (lf 4362575917) (lf 16912810024) (lf 4362575917) (lf 4362575917)) (node (lf 1540282755513507910) (lf 15436906598) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 136904835670185))) (node (node (node (lf 73735) (lf 130857723297968) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 12483354682) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 117660227125306) (lf 125908377247941) (lf 125908377247941)) (lf 136904298930377)) (node (node (lf 14026940553) (lf 136905708339416) (lf 14026940553) (lf 14026940553)) (node (lf 103915460010125) (lf 14228324376) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 15033983072) (lf 1794255) (lf 1794255)) (lf 130307766132933)) (node (node (lf 10330573011789929414664) (lf 3375385) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711606441) (lf 16912711708) (lf 16711606441) (lf 16711606441)) (node (lf 8265082710607389065360) (lf 1867988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712016103)) (node (node (lf 87046200935750735069642768) (lf 3522875) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021037) (lf 126455380754476) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076770979996205891734) (lf 16913317990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 130307900350637)))) (node (node (node (node (lf 1335443) (lf 16980484301) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3490135) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (lf 53332287234073)) (node (node (lf 40134926082057) (lf 2023635) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940888539839889416) (lf 1867911) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 56630687899719) (lf 16912957498) (lf 56630687899719) (lf 56630687899719)) (lf 1004422578034032798)) (node (node (lf 117108257235091) (lf 139105067180221) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 16644243480) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 117661166649416) (lf 13758931085) (lf 13758931085)) (lf 1062977070777794724)) (node (node (lf 14563877013) (lf 3457321) (lf 14563877013) (lf 14563877013)) (node (lf 105565331456152) (lf 109962437656616) (lf 105565331456152) (lf 105565331456152)) (node (lf 119311307415701) (lf 15302574166) (lf 119311307415701) (lf 119311307415701)) (lf 15638241449))) (node (node (node (lf 10000343173) (lf 130307497500845) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559217) (lf 126456051843126) (lf 12953559217) (lf 12953559217)) (lf 136903762043081)) (node (node (lf 6198790635083801870468) (lf 1859795) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342749833) (lf 92369177608216) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 14228652096) (lf 1646665) (lf 1646665)) (lf 1013431976446263456)) (node (node (lf 117108525670533) (lf 16980476092) (lf 117108525670533) (lf 117108525670533)) (node (lf 7084346957107568115856) (lf 102265050841116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1695943) (lf 16913072200) (lf 1695943) (lf 1695943)) (lf 13208364209916567142438)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (node (lf 4362575931) (lf 123156577386536) (lf 4362575931) (lf 4362575931)) (node (lf 117112082825364) (lf 126458870415456) (lf 117112082825364) (lf 117112082825364)) (lf 16712016073))) (node (node (node (lf 11074183301) (lf 16040943847) (lf 11074183301) (lf 11074183301)) (node (lf 1026913085091496068) (lf 3539327) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (lf 136903762026697)) (node (node (lf 2214731785) (lf 16712130743) (lf 2214731785) (lf 2214731785)) (node (lf 1053944579064422562) (lf 13087473688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8560262138234951729288) (lf 126456722931776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15369789603)) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 170428463505430) (lf 123155772080156) (lf 170428463505430) (lf 170428463505430)) (node (lf 15101206733) (lf 2064591) (lf 15101206733) (lf 15101206733)) (lf 15638257893)) (node (node (lf 35736342732825) (lf 3506487) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575901) (lf 14228488236) (lf 4362575901) (lf 4362575901)) (node (lf 1540282755513507862) (lf 2031844) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 16040960235))) (node (node (node (lf 1122439) (lf 130857454665904) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 12886007872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377182341) (lf 123157785346106) (lf 125908377182341) (lf 125908377182341)) (lf 136904298930329)) (node (node (lf 11879587985) (lf 16980599019) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 117657945423896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925327) (lf 1867971) (lf 1925327) (lf 1925327)) (lf 1062977070778040516)) (node (node (lf 10330573015638421438472) (lf 3408153) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711606425) (lf 100066832859176) (lf 16711606425) (lf 16711606425)) (node (lf 14430150867) (lf 15436775526) (lf 14430150867) (lf 14430150867)) (lf 136904835915977)) (node (node (lf 7084274890716363292816) (lf 3375425) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021021) (lf 16644407340) (lf 139100906021021) (lf 139100906021021)) (node (lf 1777753) (lf 2064632) (lf 1777753) (lf 1777753)) (lf 139104127639725)))))
set_option maxRecDepth 524288 in
private def p2375948 : Prog := (q (q (ReplayFast.packedGroup 6 0x4b2095c02502550b3e111833e817f08940f480be857701540c183de82f7026c0bd41db844e0f62061c1db079502de05b80c282530094094429d8206093a140c2bd03260e4a133c22104ce087a137c0f10601099e0fb8218829308040a4824b04560712092c18902d5025e009812480030004003809681ef03dc19d422f82be06241eb421786aa081c0fc82a683af0024002805082fb075c1cc4093819a08140df81c10442024c0a1809e82f701540c282ba807306740ac81350272004c0178039079901ce0af818b046a00840b54061832e0e8a020c1ef00c100860be817b00e6010401041c782be05a20d7c1e3037e050c110821b018a08620b3c1ef00f5054602283ba8243088410d80c50241023e119819704cd022e0c583a480f708d41944077840e093a038c1ab00a701c40a84047864a011c18b81ef064e0c6c19081970236080404781be808f011c15980770635011e029822f06360134023831480ef01ec1708027064a014c1178043064e0c840f18201049e03b40d7831500920b3c0b38087012a034c080826f0626098403b83bb00be0c7c0c2808a82cf0c84192822f0382071c0b3808e835f047c00b81c680a70c9402981e30641014e117831900a60acc0d7831b00960c9c19081b7075e0804082808d038106be02982b301c60c92029c0530649016e0bb839f00b501860ce823c80a701640018007045e014c0308327045e059c19081b702f308040df406180c2085c181823d00f60b841178043046608d4191831d0136015406c83dd04ee0c5c13081a700b605dc1408075034606ba030c07b045e0a740bf8179062e0c941f08235022a0c740c1831f02b204e403081b087c308f41924217846e08f20bcc187030a0c9418f808b867a0c7203dc32500f607ac190407b864208bc02180e501ba0384159830306260c6c04581b30646023c0bf818b0326065c18e831f062e0154093807b00b60e7c0bc408f844a08f2045c31b064e03841178319042e0f84047808b062a012408283ae87c30e5c19343df80f2016a117c22f06350ebe100824b029208ac0df422f86420c9c11782ab84820cfa117c22f063204741558327047e0f7c124422f864e0c941d783df045e078c0df422f845e05ba1efc31903f6082c15543dd81360aee09382ba87b7078c0e043cb8366074a140c31d07960a021cbc1e7072d077611e81dd03de04aa1ecc04b02d5073e04d83b3039e057413a43d782d205ac1eac01902450f4e0ab81b087a3046c0e183cf845e05b2064c23303a60744011c0c900450cf611a833c879b05640ce81b085770a9406c4291848208fc15d800505210cfe100824885d308041a982070016001419f4291857608fc1208290829f0ba4002800b0012053a196c10305a50a36196828c878f022417d41df846a077a1cfc28504b90aae00282aa86870d5412781f9040e0a9c120824c86830404104824e854f0014153433f80120a1a146c00b00120014146433d831a08f20efc1df0653063c11e42e5849a093c11f82410422001215bc23304cd0a46005800905210aae005800906290aa602a805c854f002c004828e854b09dc0d3817880bb017412e838307550a8e119823506d10a860ec81b3038607040a2809e853f08cc0ee823c853708b40b54299828a05ba149c11302dd0036152800c85230a64149428f85560a42146c29f051d0a26154828c850f0a9c144414f85360a1a0a0c2a3028104560a78114825b053c0964129829e04a2095c14f0255050615081408017002c0a04005800a0502004c0090281003619e800c85270adc006429186860032147c32900190a361a0800c85130cfc006428785ca003208bc1170019044e089800c84f70a4c13d41a785120a1a0aec28f05190526089839e8243054c1e34115822a052204fc113024100be00f802e80af05340ae40218042015a011c023013d048e089812282a305440d3412d822a04b2094c115025108660a98218825704540954061803e0182140c05502ed09f602a831c814f026c0534263850209f212dc205038d00ce019825b0522098a1e5c31f034a0c72092c11302490f2604482f0878f06cc0da8218812302440e043c58446081c12440618072003c030802e8787015406b41cd83aa049c0e643bb830e0eea1e0c25f00bd0efe11683be80cf08b40b4806702dd0efe0d8814302d1099e0ef823c84af095c13343bb80f20eea1dec1e904790eee013805e8773040412743b7823a0712130c28904c10ed611582488767026c06a43b1813607540534295832605c2142c29505090ebe0b0816e842f024408f81c28373085c0dc81d0875b04640b4439f849e09340fc8207073d0eae08480d6835f05640d743a9823606fa1d3c20106690e960af816a874707bc11e43a184aa0bba1cfc24102810e76081824c873709541b84399836606fa1cbc201038101fe0d581b100e201fa1cac14504910e4e12a82c0829308cc11a812c818308940e040bf8236070a018c0bf0182052401843918412092a1c7c16102d50e36106824a8717056409c4315862a0a74006438987060992138c271052a09720b2c22f02ca070a1c3c1e3047909e60c9816a84d7090c126425984b209e212fc26b0526097a1c2c04702c605aa145c1e3040a070213fc29505150436065809b021a035413f8383852a09c21c0c29304d5) (q (ReplayFast.packedGroup 6 0x4026819303e208f4113822306390056000810b002a02040f8833c802b0004026812906ba024407a82010336006c1da80a9013e030c0e74001800200ac11a8015006f062c1c34015800200ac085824b01010006051804d0056007402c810b031a0d7401b815f024a08bc18e801902d204ec1df8145002a050c127806b00a201fc0828007000200d401f80b68057013401581290216018c040807180ea0954038407583c608cc0be81b905560472038c201049208ac11f8241039e0d4a034c22d047e09040344063813a017e0c980628057013400e834b00560bac1d081a90326028411f824100e2053a015c0a3004e0d740c9802b06ce061402f8075036206b40aa81a306ea0754093813105060a140ba405f86ba00ac1b38185004e0dd40ea81270196010c02f825d050a09fc0dd81748197064c14a829b071e0e5412481f9072501c60ab8071077d02d616a82cd02f60b6a051c25506d901f6022807c806f090c02c819301fe092418e816302c2081c0fc814103ae0014005803681430bbc0c98249063a081c0fc81fe80fb0f04069404d86fe0b841b1819303ba01341b1801d06d600ac1be80dd062201541a78185020e049c15280d6809b0d8c0c9801d00fa0774188804d05e901f61b1819306f208dc1c34065846607640d981d1004603240e081c302ca03440fb8231048a0472026c34f06d605ec015837c809705ac0b480190092044a015c193053d007600e82c70142042c032802b032a0e14051804d051e01f408b8343067e012c082823f0482033c153407d805601f4051404d823e0132051c01d06ed01360268170814300741b0407d84860cfa015c37f003b0284072801d014200ac085814d00df0a7c031837c8057028400e810b029a018c050802b003a042c032814d05ea037c188810701360ecc1398275070205741c38153044a089c0ed81f301ee034c021816d023607341a74069823a05a2031c2cf070d0076050801d01ca0bc200ec0a10216053400e829f06e90076050802b021601941bc80df061a01f407781a9029a0ecc139838104f603f402380eb01d200741048249047e090414d8063072500761d9827504ae09cc1c0809b06a20bec1e380cb021a02d406980a300de01a400e40fd8486093412480fd03f20f1c17480d300860e3a031c06307a500ae08580a100ca0d741b180e5021600aa0a6c19f00c9028605082af05020b2416181eb059e08f20a3c23303c1028608580a10502039c11b83870585045e1c7829b042e0922016c02d03c9033e0db820e8067090c0a640258606009200ac1470029007600e8032815b02b4110409783e206740ac81b5008204d41118395012d00ae0f18201076a07041cc819f004a02740ac802a818b090c07e824c8177016401c402b8272086c110802b01760314067409d8732078c100824b076a04a40e081bf0036027c09d8157035e0f14110839f0176027404a40ef81de045c1ab41f3810e0224145830082a706a40a941cf827606ba01cc19d004a00e20e5c17b061906ee12881ca8123088c11281e7040203d41ca809081eb079c10080f4836b07cc1c5419b84020ed41cb41178486011a03bc24d00ee0a4207ac1bf04560cfa060c25506b502960da81c080cb019405240918122027a052c371063e0196072806506e60a4c032830b05c60ccc1778107033606ec14f836f076609cc13a838104ae029417c820906da0e1c1cc81e3044a08d406080bb07520d9410e8349042a075409381ce814b026c065808901ea034c052836d00860754100811706910b8e032835a83770dc4032c25506760954149830503360d5418f83a300ca04241898243067e0cd2032c2e3060a0a7c19881a5066e04b41d98277034e060419581ef0376019409b811b066906060c0812702e90e8e18f8255033608d411e81e306690e7e09482a08733078c190419b8102066c1b8808103360c7a00ac01502450a8611981d9054102061aa835a8047074c0e8808100450d5612a832e854306cc06481d30006020415041ed823607b409b41e583e607920dec29b03790a4e06f835483cb056c09c40b3816602120ddc335074e045a0ccc11b03ca04d208bc1e5033100de08b8292806700dc019409d837602721c6c10107190e4e002800900160a1a1abc0ed0499027604e81d286ab0e6c19c435380120014005800c8653001404a411d823e0474193c1410012002c08942898012002c0028288862f0c5c1994325869a06141b441ff82c2053a0dec171037a092209ec13d03fd052609e814883af04f40eb4321827a0eba002c13d0009002609e800885cb04f4172400b827a002a07bc0f705b900660b4801902d50c7e12a8338863b05a40b5839507a907860f0823c863308fc12082a6862f036c185431582060d0a125c1e30679054e1b581dd06fe0dcc0c6836a81170da4045835e829b03ec125413d86a60d5409e814d02a6078c10d4013802600ba09fc08901a504f61ab813d027e0ba207fc0ff04d50c0e0ce818d02510b8612a8372841f023410783b683ff08440ff800a84bf042406a420384be034a03ec107061900ce019807c83bb07740f1837883bb08d411e41998752046c0cc83ce835f080c0d74025822a0092092c15f024900e60f78038804b00940ee41db832a076a0bec20102f90a9e1aa82a6822b009408a412d804a) (ReplayFast.packedGroup 6 0xbdc1ae80cd0036024c12d8205024208740a1802d006a015a034c0290096036c18480e105d6038c15e801d00d209a408482610636054416980ff06c500ee014809101c6038402580db06120af4175823506b2069402a8183013600ae04b80d88053012c07082eb01b60c2407182bd0052024408a8239046a0d640bd83450027023c09a81390076004a014c00d005200aa048c38706b9012e03d80e10096036c0484071805208f2025c36300960d0417b404b80f605fc06d8309012a042407182bd00960d140388359034a01541e1809784ee069c0bb404b81e2038417580e3057a009c025835c812b0c6c1b180fb07320d72048c00d00fe02141ae406981320eca025c0e105d6038c15e80690732012c196402b80560d1203fc00d005204a2031c003067d005600f823c8007000c033801500c60384197406380ce0054018806300ce04041cc4063812a08fc1208091013e025c033822b00fe018c0df8143049e043c110409f80ce027600a803081330e2400e4097847e09041744095848208fc174824f00ce08ac12383da80cf000c1b0401784be036413e82b28007005c00080030671005e0f18017047e090408e8096802f08fc120811d0456079c0bc4003847e090408e822b05d206fc0f3806700b201ac11f8241023a08b41158201038a05bc1a0801700060252034c087011201a417b4067848208fc08e809703c60b1c11f8241023a019a04bc241047e08ac0df81c304160834048c00b065100760ea801c80af06a402b400983620022047c159001101460ab800880530634004401f83260022006c19d0011001e08480288007001c001805080130dc41ad837300020ccc048800905f20db407182c101c200441a4833f045609041a9811d04160a740df82d7011e018a004c101003e0b941dc824d001a08440044091847e09240fd836c811f0004022833301c20bbc044808f004e09b412b83b1062d023e07c813e8077072401d4065839202d2007c065001d01d603a800e81170adc00740238046003a042c2a1001d0206047800e80ff07240e7407d8192003a03dc29f001d01c60ef800e80c70764007405d8466003a029c1d3001d01360e8800e808706cc0074033839204b2016c1c9043100860e4812a803b009c053400f80020cdc031837b06fa0134019836f058a0d7c06d830f00da014c191800f044e088c1518279049a01541d58043020209cc17e838101a6022407082f2801f00cc1b7835f0326038417982c5001e0d3401380db047a00740b98325061e0154036832300ba010c0168374801f00cc1b7835f01b6064c11e801d02e604b4070800f06e90076019836f06be064c1b4808b003a057c010405381da0934135824f00a60c8c10880f105f900860108133025501b612180fb0499018e071837a80670dd40318001066e0df4100806b00660b6c079832280c70dd4000833700c60b6c1be806b84020a72031c37506f6018c1a68001066e0d7c07180e10021018e000833700c60bcc070837a80c7018c1bd406982020522031c001066e078c07182c500f2000419b805f01120bf41be81010641017e0c3802700f9014e120823f051101360008336809701e403e4041834a09dc0d38180807f04041c84005845a090411f816f05320014091403d808a0aea01dc03b006a056c1334025804a0cba018c0250062020201cc07303160a7c0954031866a0cbc02f833a805f06dc145402d84f2089c0de823c805705ec1ac402984c6096406a80e9013202ca012c339066a0cec19f8025047e090408e817c804b0cfc115823f0482073c146401f849a093c120813c803b06240e3401b83fa0292004c2410011000600e8001002a0ddc00d825506e20cfc0c8822d075a0c6200ec01506c1006e1bf80158002006c0fa807b000200540478024802b0054012801f003a00040cb80290035007e1708001004a065c096801b003e07b40158197005307d411e401f804a00040cb812d003607d400a8159008206d40168135044a08a4113801f005202ac05880af0232088410f81f70432084c0638085009600c2012c3630182000400d81f5002a067411e801d8446093200dc10b003a01640738001003608dc030400f832e07a4007401b8036030200cc01902d204641934011832e07a400781150779003e08d8137026a00f40178011001e0f4200ac00102ce005400080250182028c0cb81f500710096000801d00b2042c01f8197009a07a4012823c809b095400a836c807f00540604039811e046c11e812d026e00ae05780be804b08dc07340158002007402c8015004a07a40ac8039040202b40cd40258002067400a82b7003607d419e823d025a089c0128279005601ac1e6402b8002007402c810b02b200b403f4025833a0adc0fa833d025a025a00ac001033a0d8c00a83788037007405d8000802b05640128198800300041cd801b005601340c4801500d20cfa00dc001009a09541b883430002013400a801b05fe08341da802b049208fc12082a7023a055c0e280bd029500ae00083608037006c02680150002007402c810b01720414100833f045a08fc12082a702ae00ac0d081ab00a606c2015c11d029601b40b7401b809a090c19f801586ee000600e80590002005400d818b01ba01cc0a3812a803700540268129003601c400d801500be013200dc0a3002a))) (q (ReplayFast.packedGroup 5 0x1c14b82528007006c00280e101b6013c0068011001204a4001806500ea0b72001c01b001a03840278011000a036c000801305620c1c02f80030621004e00d800d001203840278011000a036c0008013002a00641a3805f000600ea00ac00d0026006c00480e1009e004409481e3000a036c000804300de01f40bf802f00be0162009c01b0012038402780110252001406d8001002601d41644013857e0ae404d8041002e01b401d400d809e0b641618005003600340408015009e036c009800106ce006602a803d04e2012a00ac0db0619003602780db000a000400682b1060e017c0288310801b006c02780db0026001400082c306ce0d2c0228183004e017c154800d06f1004e0b38038801f003c0374009846a00da002c0e105ea038400d8009009e036c01c82ed055e0004173818705be015c002400d80b6011a002c10b000a0b2a004c00901c2013c008801a801304bc07080db05be013c157810b0002006c030816704460bb400480250792002c16580f900910026070803f05e9000600a800103de003400480350001002600981150479000604e801b009e027406d80150032000402880390059000604e8015003e00040f7801302ce00ca000c0010696036c000830d00c600c400f801500020f24004804f01360074132838300420dac03680168043008406d804f00e600a2031c01500020bc2018c01500020bc400f8001069605cc06d804f00d1007e00d8019803e01ea00ac0e10139000602781e30032000401880db01c20054019801300c600b601d82f4802b017400a802c8027013c0094009809e00241644013801a004a02fc08900f203e402f404f81c60272017c04f005d01a61b381cb058500ee188803b059101961688065055900ee1b5817b069d000e001803a80cf02e4137405b818a00ea017c02f007500fe01f803a80a30d0401d400380060e32004c001056a01dc163811100b6002402882c305220cfa02dc01f05790166168834700af011403c81a500aa016a016c02d00dd013e046803a809300f40228202804b0d3c02c801106f1006611a80708017002c18a83388017002c002803102060e7402b822d047e09041a581970031002e014832e800b00141b0800500360cba002c00502060092002c025025e002c02b824f000a0e72005c02500ae093c1ce823f04820124103800a80930124027828680af000c126403b80760c02025c09b01b100ee03182fa806b0034045402d80fe0034042402b80ce0cfa014c3610037038417580db0612012c04d80e3057a00a401d817f0036063c1ac81a500aa00aa00dc03b047600a402580e105d60d1403480870112) (q (ReplayFast.packedGroup 1 0x6c004800300d60dac00d800901c2013c0088129000601ac0f1800501b600040d2803b00ba010c007807d00a601340118047005e020c10a80670212) (ReplayFast.packedGroup 0 0x837f000200ac1bb4001813a000c085800b06f2036c001806b0622))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375948 : (runProg 5 (evenMask 217) (s2375948,get4 s2375948 0) p2375948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h58 h60 h63 h64 h90 h92 h110 h120 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u50 := (R u58 (R u57 (R u26 Z2955 26) 57) 58)
  have u42 := (R u58 (R u57 (R u26 Z2956 26) 57) 58)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2375948 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2790 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z3620,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1541,(R Z4015 u62 62),Z1541,Z1541⟩,Z2228⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u120 Z2911 120) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,Z3914,Z970,Z970⟩,⟨Z1760,(R Z4059 u50 50),Z1760,Z1760⟩,Z2273⟩,⟨⟨(R u65 Z415 65),(R u121 Z3137 121),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,Z3953,Z1124,Z1124⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4094,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2589 u122 122)⟩,⟨⟨Z583,Z3437,Z583,Z583⟩,⟨(R u92 Z1438 92),Z3983,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u121 Z2096 121),(R (R Z4137 u42 42) u60 60),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2794 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z875 26),Z3763,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u63 Z1566 63),(R Z4041 u42 42),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2250⟩,⟨⟨Z183,(R u121 Z2938 121),Z183,Z183⟩,⟨(R u92 Z998 92),Z3930,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z1813,Z4066,Z1813,Z1813⟩,Z2435⟩,⟨⟨Z473,(R (R (R Z3205 u110 110) u122 122) u128 128),Z473,Z473⟩,⟨(R u71 Z1174 71),(R Z3958 u62 62),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 Z1941 101),Z4107,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2594⟩,⟨⟨Z653,Z3514,Z653,Z653⟩,⟨(R (R Z1469 u25 25) u61 61),Z3989,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R (R Z2164 u110 110) u122 122),Z4142,(R (R Z2164 u110 110) u122 122),(R (R Z2164 u110 110) u122 122)⟩,Z2687⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z3866,Z906,Z906⟩,⟨(R u92 Z1644 92),(R Z4048 u62 62),(R u92 Z1644 92),(R u92 Z1644 92)⟩,Z2260⟩,⟨⟨(R Z295 u69 69),(R (R u121 Z2945 121) u122 122),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u92 Z1013 92),Z3943,(R u92 Z1013 92),(R u92 Z1013 92)⟩,⟨Z1843,Z4071,Z1843,Z1843⟩,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R Z487 u90 90),(R u64 (R u63 Z3219 63) 64),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1279 121),Z3968,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z4120 u50 50),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2641⟩,⟨⟨(R u71 Z740 71),Z3572,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u26 Z1505 26),(R Z3993 u50 50),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2169 u110 110) u122 122),(R Z4150 u60 60),(R (R Z2169 u110 110) u122 122),(R (R Z2169 u110 110) u122 122)⟩,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2858 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z3896,Z917,Z917⟩,⟨Z1749,Z4055,Z1749,Z1749⟩,Z2264⟩,⟨⟨(R u71 Z365 71),(R u92 Z3087 92),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1076,Z3948,Z1076,Z1076⟩,⟨Z1869,(R Z4076 u60 60),Z1869,Z1869⟩,(R u121 Z2525 121)⟩,⟨⟨Z546,Z3339,Z546,Z546⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z3974 u50 50),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u120 Z2054 120),(R Z4132 u42 42),(R u120 Z2054 120),(R u120 Z2054 120)⟩,Z2675⟩,⟨⟨Z771,Z3579,Z771,Z771⟩,⟨(R u26 Z1517 26),Z4010,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2194 u41 41) u59 59),(R (R Z4156 u50 50) u62 62),(R (R Z2194 u41 41) u59 59),(R (R Z2194 u41 41) u59 59)⟩,(R u120 Z2781 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2791 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z3652,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1542,Z4034,Z1542,Z1542⟩,Z2230⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2935 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z991 u28 28),Z3920,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1761,Z4060,Z1761,Z1761⟩,Z2382⟩,⟨⟨Z440,(R u121 Z3138 121),Z440,Z440⟩,⟨Z1125,(R Z3954 u50 50),Z1125,Z1125⟩,⟨(R u101 Z1932 101),(R Z4098 u60 60),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z2591 u122 122)⟩,⟨⟨(R u92 Z584 92),Z3469,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 Z1439 92),Z3984,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u121 Z2100 121),(R (R Z4138 u42 42) u62 62),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3784,Z894,Z894⟩,⟨Z1606,Z4043,Z1606,Z1606⟩,Z2252⟩,⟨⟨Z185,(R u121 Z2939 121),Z185,Z185⟩,⟨(R u92 Z1004 92),(R Z3934 u60 60),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z1814,Z4067,Z1814,Z1814⟩,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨Z479,(R (R Z3206 u122 122) u128 128),Z479,Z479⟩,⟨Z1193,Z3960,Z1193,Z1193⟩,⟨(R Z1957 u110 110),(R Z4108 u50 50),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z690,Z3564,Z690,Z690⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3990 u42 42),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R (R Z2166 u110 110) u122 122),(R Z4145 u62 62),(R (R Z2166 u110 110) u122 122),(R (R Z2166 u110 110) u122 122)⟩,Z2688⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2804,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z3875,Z909,Z909⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4050,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2261⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z3027 121),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1023,Z3944,Z1023,Z1023⟩,⟨Z1847,Z4072,Z1847,Z1847⟩,(R u121 Z2516 121)⟩,⟨⟨(R Z490 u90 90),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),(R Z3971 u42 42),(R (R u26 (R Z1309 u25 25) 26) u28 28),(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4121 u50 50),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2644⟩,⟨⟨(R u71 Z749 71),Z3574,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u26 Z1506 26),Z3994,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2170,(R Z4151 u62 62),Z2170,Z2170⟩,(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u120 Z2906 120) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z3900,Z926,Z926⟩,⟨Z1752,(R Z4056 u42 42),Z1752,Z1752⟩,Z2265⟩,⟨⟨(R u71 Z366 71),(R u92 Z3098 92),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1113,Z3950,Z1113,Z1113⟩,⟨(R u101 Z1892 101),(R Z4077 u62 62),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2529 121)⟩,⟨⟨(R Z569 u28 28),Z3382,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1427 92),Z3975,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u120 Z2056 120),(R Z4133 u42 42),(R u120 Z2056 120),(R u120 Z2056 120)⟩,Z2677⟩,⟨⟨Z777,Z3591,Z777,Z777⟩,⟨Z1530,(R Z4011 u50 50),Z1530,Z1530⟩,⟨Z2217,(R Z4159 u60 60),Z2217,Z2217⟩,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2792 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z3716,Z859,Z859⟩,⟨(R Z1547 u90 90),Z4035,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2232⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2936 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z992 u28 28),Z3926,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1763,(R Z4062 u60 60),Z1763,Z1763⟩,(R u63 Z2388 63)⟩,⟨⟨(R u26 Z452 26),(R u121 Z3150 121),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u71 Z1165 71),Z3955,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1937 101),(R Z4105 u42 42),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2592 u122 122)⟩,⟨⟨(R u92 Z586 92),Z3508,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1440 92),Z3986,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2145,Z4140,Z2145,Z2145⟩,(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2797,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3789,Z897,Z897⟩,⟨(R Z1627 u28 28),(R Z4044 u50 50),(R Z1627 u28 28),(R Z1627 u28 28)⟩,Z2255⟩,⟨⟨Z186,(R u121 Z2940 121),Z186,Z186⟩,⟨(R u92 Z1007 92),Z3939,(R u92 Z1007 92),(R u92 Z1007 92)⟩,⟨Z1817,Z4069,Z1817,Z1817⟩,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨Z481,(R (R (R Z3207 u110 110) u122 122) u128 128),Z481,Z481⟩,⟨(R u120 Z1223 120),Z3963,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4109,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z695,Z3568,Z695,Z695⟩,⟨Z1500,Z3991,Z1500,Z1500⟩,⟨(R Z2167 u122 122),(R Z4147 u50 50),(R Z2167 u122 122),(R Z2167 u122 122)⟩,Z2689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z911 u90 90),Z3881,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4052,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2262⟩,⟨⟨(R u71 Z321 71),(R u121 Z3028 121),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1025,Z3945,Z1025,Z1025⟩,⟨Z1865,(R Z4073 u50 50),Z1865,Z1865⟩,(R u121 Z2519 121)⟩,⟨⟨Z503,(R u64 (R u63 Z3274 63) 64),Z503,Z503⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3972,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2011,(R Z4127 u60 60),Z2011,Z2011⟩,Z2657⟩,⟨⟨Z758,Z3577,Z758,Z758⟩,⟨(R u26 Z1511 26),(R Z3997 u62 62),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R (R Z2191 u41 41) u59 59),(R Z4153 u50 50),(R (R Z2191 u41 41) u59 59),(R (R Z2191 u41 41) u59 59)⟩,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u120 Z2907 120) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z3908,Z958,Z958⟩,⟨Z1755,Z4057,Z1755,Z1755⟩,Z2266⟩,⟨⟨(R u71 Z367 71),(R (R Z3099 u122 122) u128 128),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1119,(R Z3951 u42 42),Z1119,Z1119⟩,⟨(R u101 Z1895 101),Z4090,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2579⟩,⟨⟨(R Z570 u28 28),Z3432,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1429 92),(R Z3978 u62 62),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2059,(R (R Z4134 u42 42) u50 50),Z2059,Z2059⟩,(R u120 Z2678 120)⟩,⟨⟨Z780,Z3596,Z780,Z780⟩,⟨Z1535,Z4012,Z1535,Z1535⟩,⟨Z2220,(R Z4160 u62 62),Z2220,Z2220⟩,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2793 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z3722,Z864,Z864⟩,⟨(R u63 Z1560 63),Z4038,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2241⟩,⟨⟨Z161,(R u121 Z2937 121),Z161,Z161⟩,⟨(R Z994 u28 28),(R Z3928 u50 50),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1773,(R Z4063 u62 62),Z1773,Z1773⟩,(R Z2434 u127 127)⟩,⟨⟨Z470,Z3193,Z470,Z470⟩,⟨(R u71 Z1171 71),(R Z3957 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u101 Z1938 101),Z4106,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2593 u122 122)⟩,⟨⟨(R u92 Z588 92),Z3512,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 (R Z1441 u90 90) 92),Z3987,(R u92 (R Z1441 u90 90) 92),(R u92 (R Z1441 u90 90) 92)⟩,⟨Z2158,(R Z4141 u50 50),Z2158,Z2158⟩,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2798,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z903,Z3830,Z903,Z903⟩,⟨(R u92 Z1643 92),Z4045,(R u92 Z1643 92),(R u92 Z1643 92)⟩,Z2257⟩,⟨⟨Z188,(R u121 Z2942 121),Z188,Z188⟩,⟨(R u92 Z1010 92),Z3940,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z1818,(R Z4070 u42 42),Z1818,Z1818⟩,(R Z2486 u128 128)⟩,⟨⟨Z484,(R (R (R Z3210 u110 110) u122 122) u128 128),Z484,Z484⟩,⟨Z1229,Z3964,Z1229,Z1229⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4112 u62 62),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z707 7),Z3569,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u26 Z1501 26),Z3992,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2168 u110 110) u122 122),Z4148,(R (R Z2168 u110 110) u122 122),(R (R Z2168 u110 110) u122 122)⟩,(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z2833 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z914 u90 90),Z3886,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4053,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2263⟩,⟨⟨(R u7 Z339 7),(R u121 Z3029 121),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1075 u69 69),Z3947,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1868,Z4074,Z1868,Z1868⟩,(R u121 Z2523 121)⟩,⟨⟨Z540,Z3335,Z540,Z540⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3973,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u120 Z2051 120),(R Z4129 u62 62),(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u120 Z2674 120)⟩,⟨⟨Z770,Z3578,Z770,Z770⟩,⟨(R u26 Z1512 26),(R Z4008 u42 42),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2193 u41 41) u59 59),(R (R Z4155 u50 50) u60 60),(R (R Z2193 u41 41) u59 59),(R (R Z2193 u41 41) u59 59)⟩,(R u101 Z2729 101)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u120 Z2910 120) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z3910,Z964,Z964⟩,⟨Z1758,Z4058,Z1758,Z1758⟩,Z2268⟩,⟨⟨(R u71 Z368 71),(R u121 Z3136 121),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,Z3952,Z1123,Z1123⟩,⟨(R u101 Z1896 101),(R Z4092 u50 50),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2588 u122 122)⟩,⟨⟨(R Z572 u28 28),Z3433,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1430 92),Z3982,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u121 Z2093 121),(R Z4135 u42 42),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2681⟩,⟨⟨Z805,Z3614,Z805,Z805⟩,⟨Z1536,(R Z4014 u60 60),Z1536,Z1536⟩,⟨Z2223,(R (R Z4165 u60 60) u62 62),Z2223,Z2223⟩,Z2788⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2375948 ok2375948)
