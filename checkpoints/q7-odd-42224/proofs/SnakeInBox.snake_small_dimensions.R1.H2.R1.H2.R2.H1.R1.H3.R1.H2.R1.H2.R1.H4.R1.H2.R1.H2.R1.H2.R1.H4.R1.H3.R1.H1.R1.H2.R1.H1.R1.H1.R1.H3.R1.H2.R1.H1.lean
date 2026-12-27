import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 69823216672815) (lf 9445881521099197104318) (lf 141839281831940)) (node (lf 47832446984211) (lf 14698569875) (lf 98966515908636) (lf 47832446984211)) (node (lf 123708011454617) (lf 69825498701915) (lf 123708011454617) (lf 123708011454617)) (node (lf 12282388643) (lf 974899) (lf 12282388643) (lf 12282388643))) (node (node (lf 10268778629) (lf 4362584096) (lf 3178765) (lf 10268778629)) (node (lf 119307817394327) (lf 531472590289027094) (lf 2064508) (lf 119307817394327)) (node (lf 12148121765) (lf 53332622934048) (lf 12148121765) (lf 12148121765)) (node (lf 9076653869361651925158) (lf 2007221) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1812111379) (lf 972891882010476680) (lf 3178821) (lf 1812111379)) (node (lf 2214846491) (lf 8255152219) (lf 102266795671606) (lf 2214846491)) (node (lf 486415151055323148) (lf 15973531814) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 16980123835) (lf 8523849851) (lf 16980123835) (lf 16980123835))) (node (node (lf 46732801187861) (lf 1712209) (lf 3285391) (lf 46732801187861)) (node (lf 53328528777241) (lf 105180088500219139439820828) (lf 139652339056726) (lf 53328528777241)) (node (lf 35737416622125) (lf 16980484331) (lf 35737416622125) (lf 35737416622125)) (node (lf 16979959965) (lf 68727664902236) (lf 16979959965) (lf 16979959965)))) (node (node (node (lf 1409359877) (lf 140200686117051) (lf 141304359002305) (lf 1409359877)) (node (lf 100615582834835) (lf 50583239802948) (lf 116558702215196) (lf 100615582834835)) (node (lf 6644080675) (lf 12913153249393756520478) (lf 6644080675) (lf 6644080675)) (node (lf 6863008549520194945170) (lf 549504032302579762) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 95118293082253) (lf 9445602264933327044768) (lf 3244303) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 9076770979996205891734) (lf 116559775957036) (lf 7969822186296669536392)) (node (lf 1368103) (lf 9445746397716005126304) (lf 1368103) (lf 1368103)) (node (lf 9076653868811560468630) (lf 974935) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 12013707411) (lf 15705260236) (lf 3227975) (lf 12013707411)) (node (lf 2080595991) (lf 53332555816989) (lf 116560715481146) (lf 2080595991)) (node (lf 3288719403) (lf 7315742819) (lf 3288719403) (lf 3288719403)) (node (lf 12550774941) (lf 8523833451) (lf 12550774941) (lf 12550774941))) (node (node (lf 117110136283283) (lf 123709085556881) (lf 85772107743256) (lf 117110136283283)) (node (lf 53330676293657) (lf 123709890977949) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477585) (lf 15906480301) (lf 4362477585) (lf 4362477585)) (node (lf 35738356244535) (lf 9445872513900345131228) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 2483200005) (lf 140200686117039) (lf 3162371) (lf 2483200005)) (node (lf 118209782145171) (lf 9003002018649834406084) (lf 1409068) (lf 118209782145171)) (node (lf 11476983971) (lf 123710025162911) (lf 11476983971) (lf 11476983971)) (node (lf 29140413874196) (lf 2023635) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 1433759) (lf 13758931077) (lf 3277079) (lf 1433759)) (node (lf 10404368998033204142098) (lf 119311441764505) (lf 100067638165556) (lf 10404368998033204142098)) (node (lf 100067236438178) (lf 16376496324) (lf 100067236438178) (lf 100067236438178)) (node (lf 1531963) (lf 7986667575) (lf 1531963) (lf 1531963))) (node (node (lf 29139004465171) (lf 5436448781) (lf 3244363) (lf 29139004465171)) (node (lf 12819112095) (lf 68725987057749) (lf 116561118134336) (lf 12819112095)) (node (lf 4228243499) (lf 16040943787) (lf 4228243499) (lf 4228243499)) (node (lf 12953493661) (lf 16980599019) (lf 12953493661) (lf 12953493661))) (node (node (lf 99516071190661) (lf 6107603027) (lf 100065759117336) (lf 99516071190661)) (node (lf 106113677910169) (lf 123709890928797) (lf 106113677910169) (lf 106113677910169)) (node (lf 3691421747) (lf 8523735087) (lf 3691421747) (lf 3691421747)) (node (lf 35738356211759) (lf 572024230805094462) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 11074183301) (lf 140200551833759) (lf 3285391) (lf 11074183301)) (node (lf 17593863946260) (lf 9003002017000365523092) (lf 1572928) (lf 17593863946260)) (node (lf 29140078338053) (lf 1008928926708973726) (lf 29140078338053) (lf 29140078338053)) (node (lf 1499191) (lf 1126035163149123762) (lf 1499191) (lf 1499191))) (node (node (lf 5436088337) (lf 14295801989) (lf 3178789) (lf 5436088337)) (node (lf 18143888236565) (lf 123709622493337) (lf 117659824472116) (lf 18143888236565)) (node (lf 1417261) (lf 134156257886372) (lf 1417261) (lf 1417261)) (node (lf 9224227823600260169882) (lf 2023639) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 29138736029701) (lf 6241755149) (lf 3277149) (lf 29138736029701)) (node (lf 35736342749213) (lf 68725987057693) (lf 139650862661696) (lf 35736342749213)) (node (lf 16040468655) (lf 68726792478765) (lf 16040468655) (lf 16040468655)) (node (lf 16980123805) (lf 17114816731) (lf 16980123805) (lf 16980123805))) (node (node (lf 6641530511650192507012) (lf 14698586323) (lf 123155503644696) (lf 6641530511650192507012)) (node (lf 123705863938201) (lf 139103053717709) (lf 123705863938201) (lf 123705863938201)) (node (lf 3959873587) (lf 7449747505) (lf 3959873587) (lf 3959873587)) (node (lf 69823350956063) (lf 140203773386943) (lf 69823350956063) (lf 69823350956063))))) (node (node (node (node (lf 1204357) (lf 69823216672799) (lf 9445881518900173848766) (lf 1204357)) (node (lf 47832447049751) (lf 981902380739747986) (lf 100066027552796) (lf 47832447049751)) (node (lf 123708011454609) (lf 69825498701911) (lf 123708011454609) (lf 123708011454609)) (node (lf 12282388627) (lf 1007699) (lf 12282388627) (lf 12282388627))) (node (node (lf 10268844169) (lf 35738289045536) (lf 3326221) (lf 10268844169)) (node (lf 119309428072601) (lf 9076798002144061571270) (lf 2080894) (lf 119309428072601)) (node (lf 11611185285) (lf 53332622835744) (lf 11611185285) (lf 11611185285)) (node (lf 9076653869361651925142) (lf 16443416757) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1812127763) (lf 118761216065672) (lf 3227973) (lf 1812127763)) (node (lf 2214846487) (lf 1810525) (lf 105565330604086) (lf 2214846487)) (node (lf 486415151055273996) (lf 16510402726) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 12550840493) (lf 8389615723) (lf 12550840493) (lf 12550840493))) (node (node (lf 46732801122309) (lf 6510223437) (lf 3252619) (lf 46732801122309)) (node (lf 35736342732817) (lf 105181121531399715726917660) (lf 138553498501216) (lf 35736342732817)) (node (lf 4362477615) (lf 15906726061) (lf 4362477615) (lf 4362477615)) (node (lf 1135009372759752860) (lf 8389607532) (lf 1135009372759752860) (lf 1135009372759752860)))) (node (node (node (lf 2483101701) (lf 106115691372719) (lf 141304358772929) (lf 2483101701)) (node (lf 100615985504407) (lf 50583239802900) (lf 123155772080156) (lf 100615985504407)) (node (lf 2886000675) (lf 12913288357932669026334) (lf 2886000675) (lf 2886000675)) (node (lf 1482805) (lf 2056437) (lf 1482805) (lf 1482805))) (node (node (lf 148437157003280) (lf 1613893) (lf 3260687) (lf 148437157003280)) (node (lf 7969822190145161576584) (lf 9076798002144061472918) (lf 123156845821996) (lf 7969822190145161576584)) (node (lf 161631296610338) (lf 9445746397715736690848) (lf 161631296610338) (lf 161631296610338)) (node (lf 106115288719541) (lf 974903) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 1220629) (lf 5436448837) (lf 3260743) (lf 1220629)) (node (lf 4228112407) (lf 68725718605909) (lf 123157785346106) (lf 4228112407)) (node (lf 3288719399) (lf 7449960547) (lf 3288719399) (lf 3288719399)) (node (lf 16980074669) (lf 8523833435) (lf 16980074669) (lf 16980074669))) (node (node (lf 86321931657349) (lf 15101206673) (lf 1245208) (lf 86321931657349)) (node (lf 53330676293649) (lf 139103053766869) (lf 53330676293649) (lf 53330676293649)) (node (lf 106114751783085) (lf 1135037413930401964) (lf 106114751783085) (lf 106114751783085)) (node (lf 35738356244527) (lf 2089087) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 4630683653) (lf 140200686117023) (lf 3195139) (lf 4630683653)) (node (lf 118209782210711) (lf 8117540287063797563540) (lf 1474612) (lf 118209782210711)) (node (lf 801734203301724323) (lf 140202833862815) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 3557064724) (lf 2023603) (lf 3557064724) (lf 3557064724))) (node (node (lf 11678236816) (lf 1745093) (lf 3244315) (lf 11678236816)) (node (lf 10404369013426501148690) (lf 123709622509721) (lf 102266661453876) (lf 10404369013426501148690)) (node (lf 1400875) (lf 16376496292) (lf 1400875) (lf 1400875)) (node (lf 549473243359494186) (lf 2089207) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 46732801122323) (lf 6241755205) (lf 3260747) (lf 46732801122323)) (node (lf 10671579287) (lf 53332555767837) (lf 117660629778496) (lf 10671579287)) (node (lf 7449468971) (lf 1126030764565946538) (lf 7449468971) (lf 7449468971)) (node (lf 16980123829) (lf 16980599003) (lf 16980123829) (lf 16980123829))) (node (node (lf 117108257235077) (lf 5704933395) (lf 102264782405656) (lf 117108257235077)) (node (lf 123705863954585) (lf 139103322218701) (lf 123705863954585) (lf 123705863954585)) (node (lf 3959857203) (lf 17114718443) (lf 3959857203) (lf 3959857203)) (node (lf 35738356211743) (lf 572024230804963390) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 13221666949) (lf 1581121) (lf 3326211) (lf 13221666949)) (node (lf 17593863946248) (lf 9003002018649834291348) (lf 1736788) (lf 17593863946248)) (node (lf 1315075282931302404) (lf 1144037465621479582) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 531458844581576742) (lf 2072821) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 5436219409) (lf 1630279) (lf 3227943) (lf 5436219409)) (node (lf 414348759850500116) (lf 14564368537) (lf 123157382692916) (lf 414348759850500116)) (node (lf 26941055082509) (lf 16040648871) (lf 26941055082509) (lf 26941055082509)) (node (lf 12953542837) (lf 2023607) (lf 12953542837) (lf 12953542837))) (node (node (lf 46732801155093) (lf 15906513101) (lf 3211615) (lf 46732801155093)) (node (lf 35736342749209) (lf 68725718556749) (lf 123159530176596) (lf 35736342749209)) (node (lf 11745452199) (lf 8389501005) (lf 11745452199) (lf 11745452199)) (node (lf 12148121757) (lf 17114816699) (lf 12148121757) (lf 12148121757))) (node (node (lf 7822230220957683957892) (lf 14295916691) (lf 138548666662936) (lf 7822230220957683957892)) (node (lf 123708011454621) (lf 139103053717661) (lf 123708011454621) (lf 123708011454621)) (node (lf 12282405043) (lf 892977) (lf 12282405043) (lf 12282405043)) (node (lf 34638576148511) (lf 9445881521099734106334) (lf 34638576148511) (lf 34638576148511))))) (node (node (node (node (lf 1335443) (lf 96114251522628260181950494) (lf 9408965512754617893054) (lf 1335443)) (node (lf 10256632915856673923090) (lf 1744981) (lf 102265050841116) (lf 10256632915856673923090)) (node (lf 2617548835) (lf 53332690001951) (lf 2617548835) (lf 2617548835)) (node (lf 12550824099) (lf 1007667) (lf 12550824099) (lf 12550824099))) (node (node (lf 9887797112474236461060) (lf 35738289045536) (lf 3162383) (lf 9887797112474236461060)) (node (lf 6789122479188201341064) (lf 8191327264458147414166) (lf 98967589650476) (lf 6789122479188201341064)) (node (lf 12148056197) (lf 53332488618016) (lf 12148056197) (lf 12148056197)) (node (lf 9076626847213796245654) (lf 2023543) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 3422740499) (lf 118761216049288) (lf 3342661) (lf 3422740499)) (node (lf 4228128799) (lf 53332555817045) (lf 139650191573046) (lf 4228128799)) (node (lf 11611234469) (lf 135255903748262) (lf 11611234469) (lf 11611234469)) (node (lf 12550840477) (lf 8389615707) (lf 12550840477) (lf 12550840477))) (node (node (lf 99516071190675) (lf 6510223377) (lf 3187075) (lf 99516071190675)) (node (lf 53330676293661) (lf 123709890978005) (lf 139653010145376) (lf 53330676293661)) (node (lf 35737416605713) (lf 16980484301) (lf 35737416605713) (lf 35737416605713)) (node (lf 1135012671294636188) (lf 8389607516) (lf 1135012671294636188) (lf 1135012671294636188)))) (node (node (node (lf 4630585349) (lf 106115691372703) (lf 141304224555201) (lf 4630585349)) (node (lf 118209782161559) (lf 46734747664404) (lf 138548935098396) (lf 118209782161559)) (node (lf 11208532131) (lf 140202833862875) (lf 11208532131) (lf 11208532131)) (node (lf 3557179428) (lf 2007251) (lf 3557179428) (lf 3557179428))) (node (node (lf 1302673) (lf 178125984538628) (lf 3211543) (lf 1302673)) (node (lf 7969822190145161560200) (lf 9076798001593970114710) (lf 138550008840236) (lf 7969822190145161560200)) (node (lf 12282290339) (lf 9445746396616225063072) (lf 12282290339) (lf 12282290339)) (node (lf 101717107974297) (lf 8523800663) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 29138736029715) (lf 6241787981) (lf 3162443) (lf 29138736029715)) (node (lf 6375596055) (lf 68725718605853) (lf 138550948364346) (lf 6375596055)) (node (lf 4228259887) (lf 7181459499) (lf 4228259887) (lf 4228259887)) (node (lf 16980074653) (lf 8523833403) (lf 16980074653) (lf 16980074653))) (node (node (lf 99516339658901) (lf 1728595) (lf 94568200896536) (lf 99516339658901)) (node (lf 87045020344130017658339344) (lf 123709890928845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106114751766673) (lf 1957999) (lf 106114751766673) (lf 106114751766673)) (node (lf 35738356244511) (lf 69827243663423) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 4630814725) (lf 140200551866551) (lf 3227907) (lf 4630814725)) (node (lf 819742003801809042) (lf 9003002018649834406036) (lf 1490998) (lf 819742003801809042)) (node (lf 1351717) (lf 140202699612375) (lf 1351717) (lf 1351717)) (node (lf 12148056213) (lf 2056403) (lf 12148056213) (lf 12148056213))) (node (node (lf 3288473609) (lf 1613957) (lf 3277083) (lf 3288473609)) (node (lf 981871590655615122) (lf 14564384921) (lf 105565196386356) (lf 981871590655615122)) (node (lf 129204227498147) (lf 15839297700) (lf 129204227498147) (lf 129204227498147)) (node (lf 549473243359494170) (lf 17114783959) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 29139004497941) (lf 7315497029) (lf 3342667) (lf 29139004497941)) (node (lf 14966579351) (lf 68725987057741) (lf 123158187999296) (lf 14966579351)) (node (lf 7449468967) (lf 1941613) (lf 7449468967) (lf 7449468967)) (node (lf 12953428125) (lf 16980598971) (lf 12953428125) (lf 12953428125))) (node (node (lf 117110136316053) (lf 6107619411) (lf 105563317338136) (lf 117110136316053)) (node (lf 88521223381137) (lf 123709890863261) (lf 88521223381137) (lf 88521223381137)) (node (lf 3557187619) (lf 17114718383) (lf 3557187619) (lf 3557187619)) (node (lf 69823350956087) (lf 572024230268092478) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 145136608681988) (lf 35738356162593) (lf 3178761) (lf 145136608681988)) (node (lf 17593863929864) (lf 531476438915366982) (lf 1753174) (lf 17593863929864)) (node (lf 11611185315) (lf 1843297) (lf 11611185315) (lf 11611185315)) (node (lf 531458844581576726) (lf 16980549845) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 10805715081) (lf 2670663) (lf 3277119) (lf 10805715081)) (node (lf 414348759850500108) (lf 15101272217) (lf 138550545711156) (lf 414348759850500108)) (node (lf 59926672416805) (lf 16510730438) (lf 59926672416805) (lf 59926672416805)) (node (lf 12953542829) (lf 16577650871) (lf 12953542829) (lf 12953542829))) (node (node (lf 29139004465157) (lf 15906480325) (lf 3277151) (lf 29139004465157)) (node (lf 53330676293663) (lf 68725718556701) (lf 138552693194836) (lf 53330676293663)) (node (lf 12819226791) (lf 8389500973) (lf 12819226791) (lf 12819226791)) (node (lf 16980025517) (lf 16846119099) (lf 16980025517) (lf 16980025517))) (node (node (lf 1237015) (lf 14698602707) (lf 1277980) (lf 1237015)) (node (lf 106113677861009) (lf 1826911) (lf 106113677861009) (lf 106113677861009)) (node (lf 12148170899) (lf 60480387940400) (lf 12148170899) (lf 12148170899)) (node (lf 69823216705591) (lf 9445881521099734106302) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 10872832132) (lf 106115691405495) (lf 141304359002337) (lf 10872832132)) (node (lf 10256777044239291965458) (lf 51132995624981) (lf 105563585773596) (lf 10256777044239291965458)) (node (lf 2885984291) (lf 69825498701855) (lf 2885984291) (lf 2885984291)) (node (lf 12550824083) (lf 679987) (lf 12550824083) (lf 12550824083))) (node (node (lf 9887797121270329483268) (lf 4362469408) (lf 3211535) (lf 9887797121270329483268)) (node (lf 7969822190145161576596) (lf 9076798002144061571222) (lf 102266124582956) (lf 7969822190145161576596)) (node (lf 810742502000967812) (lf 9445746397716005191840) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9076653869361651826838) (lf 1040503) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 10134659219) (lf 181426532859980) (lf 3211591) (lf 10134659219)) (node (lf 6375612447) (lf 68725987057755) (lf 105565599039546) (lf 6375612447)) (node (lf 15906218149) (lf 7449976939) (lf 15906218149) (lf 15906218149)) (node (lf 16980074677) (lf 8389615675) (lf 16980074677) (lf 16980074677))) (node (node (lf 117108257235091) (lf 14027432081) (lf 3219847) (lf 117108257235091)) (node (lf 35736342700049) (lf 139103322218715) (lf 139654889193596) (lf 35736342700049)) (node (lf 4362477613) (lf 16980484269) (lf 4362477613) (lf 4362477613)) (node (lf 1564735) (lf 8389492828) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2483134469) (lf 140200686117047) (lf 141304291885248) (lf 2483134469)) (node (lf 100615985488019) (lf 50583239688212) (lf 139648446742556) (lf 100615985488019)) (node (lf 12013838499) (lf 140202833862871) (lf 12013838499) (lf 12013838499)) (node (lf 3557179412) (lf 2056439) (lf 3557179412) (lf 3557179412))) (node (node (lf 1433745) (lf 1679557) (lf 3227927) (lf 1433745)) (node (lf 1269787) (lf 14564384981) (lf 139649520484396) (lf 1269787)) (node (lf 12282355879) (lf 194620672466978) (lf 12282355879) (lf 12282355879)) (node (lf 106115288719513) (lf 8523800631) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 46730922074131) (lf 7315529805) (lf 3195211) (lf 46730922074131)) (node (lf 6375858207) (lf 53332555767885) (lf 139650460008506) (lf 6375858207)) (node (lf 7449485359) (lf 16846266603) (lf 7449485359) (lf 7449485359)) (node (lf 12953493677) (lf 17114833147) (lf 12953493677) (lf 12953493677))) (node (node (lf 117108525703317) (lf 5839167571) (lf 98966247473176) (lf 117108525703317)) (node (lf 87046200935750735069642768) (lf 139103322218709) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97318457409680) (lf 8523735147) (lf 97318457409680) (lf 97318457409680)) (node (lf 69823350956091) (lf 572024230805094494) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 10000343173) (lf 140200551833775) (lf 3252619) (lf 10000343173)) (node (lf 1253401) (lf 9002984002601856041108) (lf 1523770) (lf 1253401)) (node (lf 29140078338083) (lf 140202699579551) (lf 29140078338083) (lf 29140078338083)) (node (lf 9002839869819446395028) (lf 1728691) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 3288604689) (lf 14295867589) (lf 3178785) (lf 3288604689)) (node (lf 1286173) (lf 15101272277) (lf 116560312827956) (lf 1286173)) (node (lf 1053937981860438178) (lf 16376168612) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 549471593488007194) (lf 17114783927) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 46731190542357) (lf 7315628109) (lf 3178845) (lf 46731190542357)) (node (lf 1318945) (lf 53332555702301) (lf 138551351017536) (lf 1318945)) (node (lf 7449600047) (lf 8389501035) (lf 7449600047) (lf 7449600047)) (node (lf 16980123821) (lf 17114816747) (lf 16980123821) (lf 16980123821))) (node (node (lf 117110136283269) (lf 14430150867) (lf 116558433779736) (lf 117110136283269)) (node (lf 106113677893785) (lf 139103322218653) (lf 106113677893785) (lf 106113677893785)) (node (lf 3557187603) (lf 909421) (lf 3557187603) (lf 3557187603)) (node (lf 69823350956079) (lf 572022031244836926) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 9731907717) (lf 4362584112) (lf 3227913) (lf 9731907717)) (node (lf 101715094462613) (lf 531476438915366934) (lf 1835104) (lf 101715094462613)) (node (lf 12148056227) (lf 53332622934096) (lf 12148056227) (lf 12148056227)) (node (lf 7010591510958326464662) (lf 2007253) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1543675923) (lf 1761479) (lf 3350935) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 6376104027) (lf 139650057355316) (lf 8117288054694580748428)) (node (lf 486415151055323172) (lf 16510730406) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 12953542813) (lf 2056315) (lf 12953542813) (lf 12953542813))) (node (node (lf 46731190509573) (lf 15906611405) (lf 3342691) (lf 46731190509573)) (node (lf 35736342732825) (lf 68725718491165) (lf 139652204838996) (lf 35736342732825)) (node (lf 16040452263) (lf 68726792233005) (lf 16040452263) (lf 16040452263)) (node (lf 16980025501) (lf 2072701) (lf 16980025501) (lf 16980025501))) (node (node (lf 47832447000599) (lf 14430134419) (lf 94568469331996) (lf 47832447000599)) (node (lf 123705863905425) (lf 53332690034775) (lf 123705863905425) (lf 123705863905425)) (node (lf 12550856883) (lf 1007735) (lf 12550856883) (lf 12550856883)) (node (lf 69823216705583) (lf 9445881521099733975230) (lf 69823216705583) (lf 69823216705583))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x87c113815d03e203ac28345558326063402c82988a8f109c1828287053201340c7435786ae151a20bc163082e141c2a3c3c307c514ce1b8836f0a0d13f613785468703038427e42a980b60e020d4c03f010902560c083bb025a06a2023c2a905460354023809486f30de413183c907e114c6137829c8a4f07dc0b18224888b0bac14a426384ca098a000c22d000211120afc1b9037e02d20aec1f302b70374110413782ba057c1fe411182b6044409b420782fe081a291c33b08a114861c283f08a2f06bc105850b8342068c09785308a0b0ef404685048a0306040c1800689f70744242433d875a0c0c1f7427f875a0a7419e83ee8123024413f851089df0b7428f40c183da088406081b489d70eec096833e89a707f41f84483809613ea233c36504911196248847d02ce1402156c3b90559118e073830488bf03a411043f787520fda22bc3ab09611156072822085c7094c171430983ba077c23f42538516094c14642e388321164171427184e200ac159845708ba0c24137850b0516094c171444f81b607b411042bf81b6033404c427184e20afc145444980b613e221fc303010d10ee0f7853c867b08ec1b6833c886f07dc0fc830488670d941b08248885f0f340f78428885703a406f848a866f049419b4429875a145a212c305067608f2139c2730515098e1318506805b00b40b74423875e066a20dc3b306e60cf220bc16306ae141a20ac39f09d50a660ba817709e5097612f825d0531104e1cf8338882305c40ce43e182e2066a000c43f00010e5e21f8422869b118c21d434988c610ba19dc46308910cbe233844e850f119c143402b88ca10940154305885200aa000c41b00010aae1d88304837b05e429040af873a14ca014c029055606f405740b18a8a0f92057c1fb090a143c05880af05a2120c247848b041e13e4205822900b606bc23441bd837a00a2159c42b00550aae0ea8028854f0e9c251428788260002123c05b031d02be1d380af0a3d00a6014847500b60a1c1238486850f016c16e82fe848f0724064c4f9098d00a612384c700520cd429180c8826b0054084c0010236104423284388053091c26380290193121c05fc2dd0a1d00a612384c7066a13540648029017e143c057c2db059605cc0c7806300a60a1c05740bf874a0e9c1d484d909a60234159830f054e0a941cb8395067606a2057c3c702e60e241f1818d02120d242774029848e131c28781e7048e131c1e380c9045600a420084d9074e0f1c0b9818f00c6014c143852707120634083834d026900a60f384c7005205cc0c7804b017e02bc0da42478392121c0fdc2dd0555032626180c9090e06de03084f081930cbc26140b1878e05c41d5818f0a1e0a1c1c484f900a6018c0b8818d0212000420a84630866106c21f8455078e0b2c16d80c9048e07ec1a680b1036d0cbe0e484c7078e05c41d5850f031e018c029828707120f8c0c6810906ae04d6000832f083610fc22f4113826a044a19ac2d10a1d03261e38171033a06cc0da84f9031a041c02180c900c602c400084170865024e1de809303450aae03082fe851f0a3c01540ed805603b4147c42508ca10da115c555055612620c8c05b03220a2c1478115070608ac1f0835506690aae24882c303aa06f4155455b80c213e2155c54f0a1e1212152c2a507220aaa230c3b9047e0aaa220c441048d10ae230842a8ab3016c234428984de0a22201c26f0515029604480a4841b079c1b683f08417083410580328803085c10c8032871f100c1c784008aaf0f941c18288854309bc15045558586154e1ae83e687030e040c7451f87820f9217fc51f031d09d613a82ff0539154623284110001110e2318442883f118c20f454f80c215062a0818e8a9b0f1c2a5c2d907c9152622a824681a306940d1815d01a10a6e02d809c85270a4c1c6829a8a8f0b44145454587060a2a2a1c171031906460c88541870e0a2a03fc07f0762067229fc16d02d600ca213c4270055114622882468a7b037c110453b811a068a29cc05b051908be11783308a6f059c11345158a2a0d9428a822f07160cc2229c23706711066123841908a50cde11a83368a6b0d74276453385d614ca21ec05b0325081601582050856118421e453384f20a62298c08b006514be0fa821e852309e4148444d80e60a5a220c22d089a1194220452d811a08fc154452b82e60632294c3c107c50fde137829e87eb0fdc1bf83f48a4f0f340d9452587020e141f9452381ee03e426a4521875e07f40ce451f870a0f9228ec2c30531146e1198330855b08fc156444f889e091a28cc17903d206d21a1c23f07720d0a17dc06f05f60e7413b82948a2f0c0c1f9451587a20f4c1244207840e068a289c3a9047e12721e7c3cf07d1112e21884610895144611f83b90551143e1e383e486770cec202450d873e08cc19b43938a1a082c0d3c393034d034606880328a1b082c0cf450b84de0a32153c3b5054d14260fe83f28a0f00ac123842708ce113a282c2770551140e16980e50641140606f822689ff0b741f2441d805600742128465083913f616c832089f708ac14644f982e6063a27bc281073113d6000802b0826119c21344f38002105e20b841489e305c40c744ef8002091c20a846308a113b61e383e2860b020c18281f3053e0e1c0ce44eb84660a42274c167043d) (ReplayFast.packedGroup 6 0x108c2ae40bb891e03940288027044d00fe0088411007e02ea075c13d06be157202ec09500ba12fc02284c509b213940ef81c7091e15d426740bd84661434040c57b052d017604a84d9008a1314040848f01d607a426781f103e613940b8818f00a201742a180bd039612ba075c45509c9020604a80f509be011426284d901d613940b8813b05f6020209dc171056202060c784e108220aac2a18081002202ea07ac09509b2139402284c502e2153c247818f02ba150c0318053017603ae0f481cd099d02f608b8287084e03ac07a40bb843e08841f08037029615fa059c39d04f21112015c0e50a6d009e1928565007609cc159802b086a108405980bb017a0174128813b004d029e053848681bb0c1c06e414f844a0c940a7837882ab03940b38222813f0a6408b818c812b127c24c8045012a057c04a809f036a127424981df08fa039418181f50abe0e141e483cb03360aac1fa832302aa098a04ac09f012a069413b849300ea055a04fc2a7008a125424e81f50606157c1c1809f053a0fd4094823b06da0d02153c045012a069413b849502ae0a5602584f084db061c27b419983be07842524095812a1262053c2d103310256022809501ca125424d81f505a6089428182c9064a0c1c1bc814b029e14840cd409588fa0254053849a812b06d40fa826d012a126a136c1b503ea124c1f08129068506d60228494834b0aec0d2415f892a1274250830302bd069624f8045093212540fa849b056a025604a849c8333073426b415f8782157a092c03702bd034615a849c814f077c1544095868e10a411e83c907960c5c22382cf065d01ce092811f000d011602284a280cf072c2524045893e12640228067035a0194036807100ea029c1534067808a012c2498067094215cc24d806f08fa0b6417f4067808a034424d806f00e6019c23e800701ca060404a81e704410346249854f008202a623e81cd092d029e04680a3834a001a022c0a3008a05ec0d6803d093a029c25083c10a9611f40e28412814f05ec0d6803d085d02460e2847c808b029c24e8303008a12841e085290a3e02442b840458926029c24e841b0606028c0cc809701520e740e6847d01ca0c8c19080850442089c01d82c303ee0acc14a843104da0112054c0a70836073415340a78926028c0208497014e12842b9851f09360b0c13b839f0529029e24981cd08fa153c053849a808313e4020852a814f0eec0bf8277036900f61de808d0152029c01e80d0836b0f541ce839882bf00ec1914157873e057a048c08502ae0242020c01102e607bc1e681b50b1e010410f4045808a0a7a0b2c489034e137207ac165044d028e24c849f09460ad407a80a3085e12840d3847c885f071c20dc49d082710bc24b43ad879a0fca07ac49f0946028c0ef82bb01ea12821cac07d07ed06a61698061080502e60b983cd03de163c27c80b90369028e0d484988143028405141a98352127a028c17700a2063a0d4c49309460aec24d8085056a066404b849d06060d1c1fb823d08960112042c1f902b501160d48085008a063a1a3c3030a610c5e1818429075a0a2418f83c9079608f4125852284e709cc0c64091858e0b541a38090834b0eec0d242a98ae6128206ec0dd06410a9e24e849b0aee11f207ac5730935028e05180f501a101de0348077000d007e1d5801f092909f604682b50155007e154827d054e0ad400f42a987521272020c041072909f6154846a8123161c283401f811a08fc29680910686118420d827d025e04b418b80070066007c1244239873e08e21c9c1af01e204bc1c942398472113207ec2390246104a078c0fd01e200ca285c1f102c6087a1d2c4010a150e5606e856c8717008c019437f8466146c0578432862b0e541c584f90a1e012c28e4237846e092217cc39f05f20d941e742a9862a0aa424d4315862a12841bf85810a350c5615383a50752144c24e8277055e0a8c18a823f04ee164c17c841b0491165e065809a826305342a3410d821a04c2133c1670ac108c613b8592803f007c11882670489165627c84968b270abc20a459184660a4a126c321049a0c8a2c7c1ef044116360b3858b83d2087a2c4c0150001161e075858582d2089a2c1c37b043d16061aa83e28aff041427a435b86b60f9a16fc35b05be0f9a2bec35d07c509ce13981928af7047c092857984f6001a2bbc3030a0514ee1de853a8aeb07a422a428f82f20a3a211c1650a0d027e0b881f5084502561dd812d012a027c0d04453823a0da4229428f83fa108a139c05d0531013e027827282af0fcc0ab83ee81df0a3c077428b80ae0a2a296c3bd0a5915ce168851e882f05a420b43ad875a15ca296c2b50a5907ae10f822703d603ac182428b85ba0a2a0afc233052d034e0dc80d302bd0df601c803706f915ce181842907060a722b8c3c107dd15be1ae852883470db41be408f8306082c019808f034515b6075821d0366041c0a484f4834b060409681a4802f029c00b80aa8ad70604003456980c2015423b41a78782152a0cfc1a7033d157e1d381f507e50b26164830106410b36166855e8acf0e141f145178776145a2a7c2d30a9d15960a68325064200ec0678304869b0d34182456387360cc2282c23f0a09146e1cf851a86b30f0c1ac83e28ac303a4113455f878a0f9212bc3e507c6095c16384508abb)) (q (ReplayFast.packedGroup 6 0x3aa012c359004a0034228413f85b2154a04dc50b05be026c0f9813e81370d5c16682df0a0e105c04d4135826a06320a8c3cd09a5053e0e28486817705fc05d414186b20f9c16a8450827f0b3410f822101b2105a084c1ff0366054c1f84083853e0a740418424819f03a419080cf064a0f9c1f2824f0786141a01dc0e905b215840a682cd07ce0f941c08325049e0f0c067803b0a0d0416039850c818b03142cb40ef83e2058410f40e784be0daa06ec451078a095a06dc2c707c9016e0828108801f016c06f800f0441016e07380db01ba016c007818f043e05cc0b380ef0909037607380db039a0784224800f01b904d60b881730981039e073848101b6003c274819881b704fc06d84bd001e016c123821f02ea05dc21e808502ce04d2066c0cd061504fe06d848d03b612b400784e881b7003c06d40e7801e13a404340dd89d2129a06dc221043e036c06e400f801e016c0c7838702ea05dc29c82530b1210f2007c00f0926077c0ee846480bb039c2c2400f89420174007849281c70da4248400f801e038c06f8535010d038e11383c706f60f8a007c00f092d029e1d48530801f038c06f80a701c6087407380db01be06c4000813f06ba08140a8800d06b200942a48397001d04fe07180e701b607c400683590a0e009616d813c801f050409f800f004904461a88110827b0d7c1f340e3844e059c05384ff07060a2a06ec00d082e027e16d835a801b0f1400640958232064a048c09f09e502161468387031d01fe0bc807e80cf0f741cc400181c6019c042805b0a7a0002042c0950925019e033809503f207dc0f7814f0965019e04a808501c6019c048800100b60372048c0e303f207dc048813c829f0244071413d812a021403380dd839a1202033c0e30a7a038c06f852703f2024407180df010a019c1134095810a025406e813d09d20c2209ec1ef03be121206ec09501c6021406f843b03ba14dc2534095838e0212000c0e3074e0374000831d010a0f7c04a4085874e0212071c3a701c503be0e681cb08fd038e077813d00020c74071821f02c6125c02783ac827b03bc071821f010a059c24b849103ba156c249404f8442087c01b804e82770e7c22940bd873e02f2095c3bb07490496157850481df038c077808480cf059c03340ef89d203ba033c1c700cd038e0f7849701c6021408dc1cd08f9042e02980eb82ee063a071c1ef092e03ac04280e300c2063c0bb8175032607e40fb84f5023203be0e5849081d707bc24b8085038e124a071c1690137038c1134095812a0fcc15f809a8123016c0c7843d070e024400a828c812305d404840dd81ce05a411240c980fa0a8205dc3bb0341029e0e281c308fd021604284a0812b0f241e5809481370fc41f9837104e102561c18094810b02141f5821b081e026c2c18528813701740f784970136059c24884ef039211f204dc46b00020af411380d70782147c16183270a520bf41bb83ee810b128424984ef08fa15bc04240918532151c01f8584810f11f4042c1db0921013e06380ee807f036c2314027821604aa006c2cb07c900260488496800300241f5821b050a000425d800d09c600fc23c81df004e0212006c00904360fac01f8479050a000425d8027009e12ac00681c50996147c16d82cb043e113c022c1610089009e0f784cb038e0714013408588560882027c1dd03b6009e00684e280130fac10d8285007e013c013846b09420b440044027807e013c23580e909420f0416883f306020374013404f810e013c04281df038e122c21d84ca812b0b8c2a24087809e02140ef81c7010e0b4c07480090441021e074858f0909013e0428001097603a4110822703de12cc0e58167094900260fc81f501d2149c1908325009e0c0c13284370692021c04d809900121072042c03f000211bc23c808503ba11b40ef815508d102160f781c708e50006000803f09a211d402d80c909aa021401f847500b61502042c2d3014d01161ac8422801b13bc2454001807e0034000847709b61374074822702ca0104264808508be14a4022813d039212a2000c00d007e000423c84e300bb016c0c78191070e05d40bb82cb05b6064c29c801505321544228843906b2046a000c05d00b60004167854080bb15cc23d4027829e0fc2006c03f001a11e426d805b0892132c0c78193070e14e400a8299039a10ac1108227013a00d421b400d807e0214013800d08ee03a422f8041044e07dc2648045039a122402a818f013a05d4028c0350016151a022c1f501d206340c9855502ea05dc02c8437050e00d4092842d087e026a006c03f0a9e0b3c000800d08d10006074829b0002091a006c03f0019009e01f80850082011402e8477091203a422f8051044e0b240fb802680bb153c2ac8540808b010402281cd0991011601f854100b6003602081cd08e500061c3817502ee14e40068000807f025427284d900ba139c02284c5007e12fc07582d905aa0b1c24781c503b6133c25780bb0b1503ae04a84d900ba139c01f84bf008a131427283e507ce0f1c1e183c5099e070c257835f0aba02ee0b080f4807f025426c8045098a139402e84e701760b6416a82c7091e05c40c7815d0a8600fc0f881e901ea133c0e484ae817713940b8818f02ba150c28783e507ce00fc26783c3078a07c407584af039202ea07ac15d06b2) (ReplayFast.packedGroup 6 0xf601e800100a701a424d403d805e00f42a684a0807b000424d850d007701640ca809480030004017c47d010e00240ef85350941000602f8001005e03d40e38497001e11ac01d858d092900ee24e817b035a00ec046803d00e20194051402f89420b742a98153005d000600080f5010e054c250802f817e125a000c001005e11f400481df066a1282017c05f0056000602984a1038e125c02f80010946055c28a83a9001e11ac00084a30a6e163406b8495035a00ba029c0530a6a002202fc49903a6074409e84a108fa014e16e855280770aec24d800102f6128c1db805308fa01b4050807302f600ea029c0d10576126c0e280e505a6089c144822108060c942b2805f0496014a01dc12b004600ea039c3a100e6065a07cc0f908f904c616182d9052601be037847c8243052423e40e9828611f2048c16508f9020602a847c809b03a423e4035809a00d40484041873e02040aa403f82ae00fa008c041079a07bc008411984ee04c2063c199018d00ee0d6803a805f04841db802f0232100409b83ff033e0bf41ca4121876e08ba08cc02f0065024608c83590122048412b40fd81fa1242016c1390059000e09c800281cf04e4073411382261242088c139022104ee09d8490831314fc2484029805212420b5c16b092105be09c836a82db0d8c248416783c212420b1c13902dd056e09c81e2828f051c2484153838612420a2c1450921052e0b684908293075424841438392124209ec1cf092104a609c81e482430d7c0488148823b0a3c1f8812902a503d60ee849081e7161c0ad81eb02c60c12077c1b503e103661b38490818f059c29b84e901ae079c0fc838f04c2068a05cc39d01e502c60908490808302e40204013801a0f941f3855701620f0c12a80130881012602481888187047424840458aa612d4061804505b60d7c12c84b702ce052c0a140c3858215f2022c4b506b203bc07a832f0832116c22c818d01860114297830b0279030e06380c301b20fdc170418d8442089c0f98044827b0d64197844707560d741f18383047a0a72077c4b5097203bc2a981ed0aa60b0c1ae852907c612fc1df83b5032204f411884b6827b059c1ae80ef043e089c1ac809f001a079c0f984050a0e0db41be40f581b603bc07a82d50279021604284908283075c248411982820f8c0488385023206320fac27b00e60cca06dc3c501b5072e1aa83e6834f03140e5415d82ae0be20a7c185073105261e183c508a1041e28a810680fb01f4156404f871609f2017c26f038a00bc011804f090602b2084c39b02ae05841e7410787360e62079c2eb05210326137830304fd02ae0e681f8809f00cc1c580ff044602ac11d80c8808305cc0f783cd074e01041f98109009d03b6065819281c303fc0798032810703fc0d881fe8073020c01c817102960632041c03902e20eac0ae810704020c0c07684dd010609bc18180a7059e0b14070823d067a111c1e4832e81c30fb4070838881db041c0fe81f5034e15cc2688489037e132201cc0390926041c0fe81f5029d03861a58523047900e6249815d020e07f40fa803905b2052201cc4930756057408381fd03ea0c0c01c8571029100e6083820306060eac1008039064203840fa80ed0402080c212414f848206ec0a7424189f6131a041c03904de020a0aec10703fa125c08381f503821262076c27501d900e601c832081db0dbc2998263049a0c7c16b80ec8293135c0dd84cc820f0c0c1d5842907ea14941c1836d03360a74094823b068100e601c831e807f0e740ae83e8802305cc0d9821f044214ac27c804d0292041c01f801109e507b616a82c701e905a60b483e882b707b40ad422f843206941ff41ab838a02341a1823f054a04bc0d541cb84f2072c20a412782f60eec1cc40958466048c057824880630ee413b8094800b08b424c400380060014093402d806200b2116c001093508961e883d3046e119c2b14079816e01e2111c1b1048106ae15a81ab00660e2c0d8824280d303140344095847e025210ec1c5020207c2041c3b1010504261e6810882a30ebc0a840a5875e0292106c31d0635081618e831883ff0cac24f41f98652127a0fbc327093d07c6196849e81ff03fc24f41038206127a079c0f3093d076e174849e839b0b9c24f41cb85ca127a080c101093d071615e849e836b09a424f41b184d6127a0d5c311093d0696189849e83330c3424f4191861e127a0bbc2ed093d05d617a849e82d30bcc24f416585e2127a07cc0f9093d058617b849e82bf0ae424f415d85de127a0abc407093d03ee205849e81d303ec24f40dd881a127a062c2b7093d01661cd8365045d00762c382c705aa03a4113845f0016037420b8059083e00740624047877208fc023415582f606ac0cb415386da0d120a5c1150a1901a60828069017904c6157851082470d8428d40eb877606041cc40cb809602ba060c39b06c20f3a04ec12d09d608340d0409985a20f9a04ac2af0545014e221822c804b063c0318053004902160918338802b018c0428015032500960488024806b016404a400b831e05d40c980e9013202741108227019600d40058130814b0f34284403b80ca029201bc03b08a9009e1e381e902f20eac2c58221033606cc060814b006e0d34013405181be015429e818f044e07e40fb81750326014404e404d809a))) (q (q (ReplayFast.packedGroup 6 0x2c24d81c1002206dc259401182f207f41e68151014a06cc1b682fd026607dc00881cd049100ae01b84950016045c02b84f1038212cc029802a801f0004007403b808a11aa007c00f092612840fd8018806b06dc24a400f892600ec01a84a10016126c24c8495001e03a424b403b8926048401ac4a10016126c24a8171004900be08e811f049100ae03684b8801300d401d802f001203d40158498806b1254005849b006a00bc004803b007a026c250403d89ae15340a984c68013125401e802f093200ec2c68008807b021c01dc02f001600e60098498805f00040174035804e1282017c02f0926002c08b80318a9e126a017c4950942124c00c81fb02e20094090402786ba026200ec5730033126c005c019001608cc15d8059024602e412440198032009c00e80310316002c0af8233016e01ba00cc01900fa002c051802f02be019c06b8063046e01bc013802d00ea0102017c4a100fa0064013802f0146002c09281af010a05fc01e805d0176081c044808b008e034a00cc019003a143408a8134803300c403e801909321284005815f092a08cc04d806e8033002c042815f0032017406b81010152018c079809101be0924019817701dd00c6250800b04660aec28d8131039500661cf8279008601a411c8006801711ac01c800b093200d428d8365007600d404b80310146018c0a08039031608cc2868003049202bc08b801900f100e60188039006b11ac00e800b0932012400e8035031600c401d80670146035c031804b0a1a0314001824901ce164412d801900f201340f8404b806200ec03380a301ae018c11b839f066100d6024801d006a1282024c01d006200ec1dd839f0942012407e850100960e64040808300ba08dc18a8496809709e42bc813b025a030c089824880930d54071816d09da092401e8496807701f401d803100fa00e601c836106ca124c0388248807300c42498515009602ca018c0310072013a01dc2330a1a0164091811501da092201cc085073e00e419b80730af2041c0be81048073143428d8233086609e405781070032043c0848048806301f4018851b034e10ca018c07d0a1a00ec018851b06c2016411981150492032c01c8193096100e601c837f052a12e2027c01d03161434056804f08e2130c08a8193026a015408d403581b600d2056c1150a8501f6250856f004d01a61ee814e804f146c0a3850c803b009c249839f0a3614340398337016215e4059801d069e05ba033c0d7010602b201ec39f04f2019a013c4a100d2000425a84b1004e00f403e4069816a01a4249813f027902d609085350216046c259406980d2124a03ec49302a6125a036c23f03fa02940de806d00f9024e04280d1067d011e1028111008d013e238800b0961005e04680170a0214ec04980c1009d024605e80d480c70214040806280ef06c410e402d81ae04040d780a3045201dc09b802d00ba05fc1038091015a022405a40bf8312037c0fb409d80a207e2049c0bf012500fe03b80fb01e600fc05e80bf0065024603b805d0122027408c81b88123017404840bb813a02ea070c0bd01c1018e06880e4801f150c007806309f102b602880ac823304440d04109830e061400340ff8146035c114409180ee024206ac08501c9033e06780c7006502ce1d08126815b01dc05180f280630abc018407d85fa01f2048c09d01c901be03780910525011e02e809d01fd00c613b81190062011c06a80b3021101ae010806b015902de05b8128826f02dc0ad407b816e01ea05ac0b7016904ae0b0847c823f05d423e411d83b611f2035c06b08f903de07b847c823706fc23e411783b211f2085c1d108f904261f5820c81ff101425140fb87f6128a079c3ff094503961fe84a281bf069425140d781f6128a068c3730945033e10984a2818f084425140c1842e128a05fc219094502f61ba84a28153082425140a3841e128a050c3f90945027610a84a2812f102425140858766128a041c3d9094502061eb84a280ef0edc251405d87b6128a02dc1810139012e1c681f4803b0e8c00e404387ba09b201fc1c5010500461e88010803b01dc12e401186c20d4a007c3c703d205c400f800f033a010c28c400f810a14d402d400b8316012c06f847d007e007408d800b0022128a005c00b001e126c0b2815702ba0424060824906aa031a00ec01d094100fe00e803e8097007429b803f8942003c24d8097044a00fa005c00b04ce007402a847d02ce128200ec04b08be036c2b0814d00ba0d5c00e80ce80a30664251404b801e126c02880c50b22012c28d818f06aa159a028c2c302ca020417f403f88d603640b3847d014200fc02884a28143015400540958936003c235401582ae128a009c49b0926005400984a0802b004c00a854f0151005624d84a1002a042c04a84f301e50256295854f08fa045c0b3408583d2066a009c49b05a2004a03fc1c5004603fc0564073823e1432038c3a304f20f4c093406782fe019a036c391079a0472032c12f067d017e11a808480af015c02a84b680a707f403f4011892e004424940458932003c24d403d8962011425e4037803e115a000c0010932074c250813d037600be29a8496800300bc000849b007a125c0e384a100a6031415d803708d5014e000849b00a601d405e4053807a125c0e384a1005e0004235803700a5) (ReplayFast.packedGroup 4 0x32402d849d000e008413e40118016025424c8005001a002c235805703821654249400d822e0012001c39b0776060c001810706660a0421940058002001400480250016004424d84930072128400f81ab093a0d5c006809f0832114422e833b047a029c06682a0800b0014008c0250012006400884a10926002c00e803100590076005849b00c2086c11581af005603c400b801d01ae03fc0e280be803b13f424e4011802200660128009003a128401580a301ee06bc00c80d701fe04840318163005e01da00cc019004e048200bc2b5002d0076250802501ee00240d78493003a071403580190ade06bc10d83bb005205ac0a58517011e15aa012c00b00760094250402b877602f40324025804a124c00c82dd001615a417f40258032124c090802502e6046c24b4011894213bc00c400980020022007c015010a14540e6805103ee038407d400580160012004c009001e0044005802b002a00dc28a839b006a04ac1f483610932092404a8051038a03e40fb40358016126c01a8492806f14541cd836502d100ae004800f002200541cd80590056033c0638103036200dc08683330866073404e4037805600540428093067e092405080aa80570054042851501e6018c02882488023002c0028009001e00ac235810100b2071424a811701ba)) (q (ReplayFast.packedGroup 2 0xa041248499045a03440a28352801b00240088005001a06bc00581410006005c08081c501ba006401181b100fe091400d807a80330eec105822902c604bc0ac833e802f050400181af0016124c00c802b01e2005c24d81a90939006600f81c10016126c24b83cd035e0eec0648019093a02341c940198776) (q (ReplayFast.packedGroup 1 0x8b40e281ab002a00ac007803f0506037c075838b0066001c0d882350489005e0068009000a0364005851507360eec02c833300be030c2808007020e) (ReplayFast.packedGroup 0 0x400b800d0012004400285150736002c00184990026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 5 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h60 h64 h84 h94 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u100 := (R (R (R Z3987 u20 20) u36 36) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u114 := (R (R (R Z3993 u20 20) u50 50) u84 84)
  have u115 := (R (R (R Z3994 u20 20) u51 51) u84 84)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1571,Z3261,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z509,(R u121 Z2109 121),Z3962,Z509⟩,⟨Z803,Z2385,Z803,Z803⟩,⟨(R u121 Z1276 121),(R u57 Z2922 57),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3372,(R u100 Z182 100)⟩,⟨Z579,(R (R Z2194 u44 44) u171 171),(R (R Z3997 u20 20) u84 84),Z579⟩,⟨(R u114 Z908 114),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1389,(R u121 (R u114 Z2981 114) 121),Z1389,Z1389⟩⟩,⟨⟨(R u1 Z392 1),(R u100 Z1866 100),Z3632,(R u1 Z392 1)⟩,⟨(R u7 Z707 7),(R u37 Z2284 37),Z4034,(R u7 Z707 7)⟩,⟨(R (R Z1100 u30 30) u150 150),(R (R u115 (R Z2643 u113 113) 115) u116 116),(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨(R u94 Z1530 94),(R u57 Z3106 57),(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨Z459,Z2011,Z3823,Z459⟩,⟨Z771,Z2351,Z4146,Z771⟩,⟨Z1184,(R u114 Z2784 114),Z1184,Z1184⟩,⟨(R u94 Z1546 94),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1583,Z3294,(R u1 Z37 1)⟩,⟨Z522,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3971,Z522⟩,⟨(R u1 Z821 1),(R Z2404 u39 39),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1282,(R (R (R u57 Z2929 57) u58 58) u185 185),Z1282,Z1282⟩⟩,⟨⟨Z287,Z1657,Z3385,Z287⟩,⟨Z596,Z2220,Z4008,Z596⟩,⟨Z917,Z2485,Z917,Z917⟩,⟨Z1393,(R u60 (R u57 Z3002 57) 60),Z1393,Z1393⟩⟩,⟨⟨(R u65 Z421 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3645,(R u65 Z421 65)⟩,⟨(R u7 Z716 7),Z2333,Z4056,(R u7 Z716 7)⟩,⟨(R u7 Z1132 7),(R u37 Z2706 37),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u94 Z1534 94),(R u57 Z3116 57),(R u94 Z1534 94),(R u94 Z1534 94)⟩⟩,⟨⟨Z476,Z2052,Z3939,Z476⟩,⟨Z777,Z2359,Z777,Z777⟩,⟨(R u56 Z1202 56),(R u114 Z2798 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1554,Z3205,Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1588,Z3317,(R u1 Z43 1)⟩,⟨Z535,Z2164,(R (R Z3980 u20 20) u84 84),Z535⟩,⟨(R u65 Z849 65),Z2415,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2937 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1751 100),Z3427,(R u71 Z330 71)⟩,⟨(R Z621 u5 5),Z2253,Z4017,(R Z621 u5 5)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R u114 (R Z2588 u113 113) 114) u116 116),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1447,(R u57 Z3015 57),Z1447,Z1447⟩⟩,⟨⟨Z446,(R u37 Z1909 37),Z3665,Z446⟩,⟨(R u71 Z739 71),Z2341,Z4070,(R u71 Z739 71)⟩,⟨(R u7 Z1143 7),(R u101 Z2742 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u94 Z1538 94),(R u121 Z3136 121),(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨Z480,(R u57 Z2070 57),Z3943,Z480⟩,⟨Z790,Z2368,Z790,Z790⟩,⟨(R u57 Z1239 57),(R u56 Z2815 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1558,(R (R Z3233 u64 64) u191 191),Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1598,Z3324,(R u65 Z69 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2168,(R (R Z3984 u20 20) u84 84),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z881,(R Z2430 u103 103),Z881,Z881⟩,⟨Z1341,(R u121 (R Z2945 u113 113) 121),Z1341,Z1341⟩⟩,⟨⟨(R u7 Z343 7),(R u114 Z1758 114),Z3488,(R u7 Z343 7)⟩,⟨Z653,Z2262,Z4026,Z653⟩,⟨Z1076,(R u114 (R Z2592 u113 113) 114),Z1076,Z1076⟩,⟨Z1499,(R u121 (R u115 Z3039 115) 121),Z1499,Z1499⟩⟩,⟨⟨Z454,(R u37 Z1914 37),Z3746,Z454⟩,⟨Z761,Z2345,Z4078,Z761⟩,⟨(R u71 Z1165 71),Z2762,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u94 Z1542 94),(R u121 Z3143 121),(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩,⟨⟨Z487,(R u121 Z2096 121),Z3953,Z487⟩,⟨Z797,Z2372,Z797,Z797⟩,⟨(R u57 Z1248 57),(R u56 Z2869 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1563,Z3257,Z1563,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1572,Z3262,(R u65 Z21 65)⟩,⟨Z512,(R Z2112 u97 97),Z3963,Z512⟩,⟨Z804,Z2388,Z804,Z804⟩,⟨(R u121 Z1277 121),(R u57 Z2924 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z1630 u30 30) u64 64) u160 160),Z3380,(R u100 Z185 100)⟩,⟨Z591,Z2217,(R (R Z3998 u20 20) u84 84),Z591⟩,⟨(R u114 Z909 114),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1390,(R u121 Z2982 121),Z1390,Z1390⟩⟩,⟨⟨(R u1 Z398 1),(R (R u100 Z1869 100) u116 116),Z3635,(R u1 Z398 1)⟩,⟨(R u7 Z710 7),Z2329,Z4035,(R u7 Z710 7)⟩,⟨(R (R Z1102 u30 30) u150 150),(R (R u115 (R Z2644 u113 113) 115) u116 116),(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩,⟨(R u94 Z1531 94),(R u57 Z3110 57),(R u94 Z1531 94),(R u94 Z1531 94)⟩⟩,⟨⟨Z460,(R u56 Z2025 56),Z3854,Z460⟩,⟨Z772,Z2353,Z4151,Z772⟩,⟨(R u56 Z1191 56),(R u114 Z2786 114),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u94 Z1551 94),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1584,Z3300,(R u1 Z38 1)⟩,⟨Z525,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3973,Z525⟩,⟨(R u1 Z823 1),(R Z2406 u39 39),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1288,(R u121 Z2931 121),Z1288,Z1288⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1712,Z3386,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z597,Z2221,Z4010,Z597⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),Z2486,(R (R (R Z940 u3 3) u20 20) u51 51),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨Z1421,(R u60 (R u57 Z3003 57) 60),Z1421,Z1421⟩⟩,⟨⟨Z440,(R u37 Z1906 37),Z3647,Z440⟩,⟨(R u7 Z722 7),Z2335,Z4058,(R u7 Z722 7)⟩,⟨(R u7 Z1135 7),(R u37 Z2712 37),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u94 Z1535 94),(R u57 Z3117 57),(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩,⟨⟨Z477,(R u100 Z2055 100),(R (R Z3940 u20 20) u84 84),Z477⟩,⟨Z778,Z2361,Z778,Z778⟩,⟨Z1210,(R Z2803 u120 120),Z1210,Z1210⟩,⟨Z1555,Z3211,Z1555,Z1555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1589,Z3319,(R u1 Z44 1)⟩,⟨Z538,Z2165,(R (R Z3981 u20 20) u84 84),Z538⟩,⟨(R Z859 u113 113),Z2418,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z2938 121),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u114 (R u100 Z1752 100) 114),Z3445,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z625 u5 5),Z2256,Z4018,(R Z625 u5 5)⟩,⟨Z1023,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z1023,Z1023⟩,⟨(R (R Z1469 u30 30) u157 157),(R u121 (R u115 Z3036 115) 121),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z450,(R u37 Z1910 37),Z3666,Z450⟩,⟨(R u71 Z742 71),Z2342,Z4071,(R u71 Z742 71)⟩,⟨(R u7 Z1145 7),(R Z2748 u113 113),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u94 Z1539 94),(R u121 Z3137 121),(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩,⟨⟨Z481,(R u57 Z2074 57),Z3944,Z481⟩,⟨Z791,Z2369,Z791,Z791⟩,⟨(R u57 Z1242 57),(R u115 Z2843 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1559,(R (R Z3234 u64 64) u191 191),Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1606,Z3327,(R u65 Z70 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2169,(R (R Z3990 u20 20) u84 84),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z2432 u103 103),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 (R u114 Z2977 114) 121),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z344 7),Z1765,Z3501,(R u7 Z344 7)⟩,⟨(R (R Z675 u30 30) u142 142),(R u100 Z2264 100),Z4027,(R (R Z675 u30 30) u142 142)⟩,⟨Z1088,(R u115 Z2639 115),Z1088,Z1088⟩,⟨(R u94 Z1527 94),(R u121 (R u115 Z3040 115) 121),(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨Z456,(R u101 Z1934 101),Z3752,Z456⟩,⟨Z764,Z2346,Z4133,Z764⟩,⟨(R u71 Z1167 71),(R u56 Z2767 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u94 Z1543 94),(R u121 Z3144 121),(R u94 Z1543 94),(R u94 Z1543 94)⟩⟩,⟨⟨Z491,(R u121 Z2100 121),Z3958,Z491⟩,⟨Z800,Z2374,Z800,Z800⟩,⟨(R u121 Z1265 121),(R u56 (R u52 Z2872 52) 56),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1565,Z3258,Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1579,Z3263,(R u65 Z31 65)⟩,⟨(R Z514 u3 3),Z2117,Z3964,(R Z514 u3 3)⟩,⟨(R u1 Z814 1),Z2389,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z1279 121),(R u57 Z2925 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3382,(R Z269 u5 5)⟩,⟨Z593,Z2218,Z3999,Z593⟩,⟨(R u114 Z910 114),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1391,Z2999,Z1391,Z1391⟩⟩,⟨⟨(R u1 Z401 1),(R (R u100 Z1870 100) u116 116),Z3641,(R u1 Z401 1)⟩,⟨(R u7 Z713 7),Z2330,Z4049,(R u7 Z713 7)⟩,⟨(R u94 Z1107 94),(R u115 (R Z2646 u113 113) 115),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u94 Z1532 94),(R u57 Z3111 57),(R u94 Z1532 94),(R u94 Z1532 94)⟩⟩,⟨⟨Z469,(R u56 Z2031 56),Z3866,Z469⟩,⟨Z774,Z2356,Z4152,Z774⟩,⟨Z1196,(R u114 Z2796 114),Z1196,Z1196⟩,⟨(R u94 Z1552 94),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u94 Z1552 94),(R u94 Z1552 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1585,Z3306,(R u1 Z39 1)⟩,⟨Z529,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3978,Z529⟩,⟨(R u65 Z840 65),Z2411,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2933 121),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1735 u33 33) u36 36) u50 50),Z3424,(R u71 Z320 71)⟩,⟨Z598,Z2222,Z4015,Z598⟩,⟨(R u115 Z958 115),Z2487,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1423,(R u57 Z3011 57),Z1423,Z1423⟩⟩,⟨⟨Z443,(R u37 Z1907 37),Z3661,Z443⟩,⟨(R u7 Z723 7),Z2339,Z4063,(R u7 Z723 7)⟩,⟨(R u7 Z1137 7),(R u37 Z2719 37),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u94 Z1536 94),(R u57 Z3118 57),(R u94 Z1536 94),(R u94 Z1536 94)⟩⟩,⟨⟨Z478,Z2064,Z3941,Z478⟩,⟨Z779,Z2366,Z779,Z779⟩,⟨Z1222,Z2806,Z1222,Z1222⟩,⟨Z1556,Z3226,Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1592,Z3321,(R u1 Z45 1)⟩,⟨(R Z540 u67 67),Z2166,(R (R Z3982 u20 20) u84 84),(R Z540 u67 67)⟩,⟨Z864,Z2420,Z864,Z864⟩,⟨(R u94 Z1331 94),(R u121 Z2940 121),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨(R u7 Z340 7),(R u114 (R u100 Z1754 100) 114),Z3446,(R u7 Z340 7)⟩,⟨(R Z647 u69 69),(R u100 Z2258 100),Z4019,(R Z647 u69 69)⟩,⟨Z1056,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z1056,Z1056⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z3037 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z452,(R u37 Z1911 37),Z3670,Z452⟩,⟨(R u71 Z749 71),Z2343,Z4072,(R u71 Z749 71)⟩,⟨(R u7 Z1148 7),Z2753,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u94 Z1540 94),(R u121 Z3138 121),(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩,⟨⟨Z482,(R u57 Z2076 57),Z3945,Z482⟩,⟨Z795,Z2370,Z795,Z795⟩,⟨(R u57 Z1244 57),(R u115 Z2850 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1560,(R (R Z3235 u64 64) u191 191),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z1614,Z3351,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z2191 u44 44) u171 171),(R (R Z3991 u20 20) u84 84),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u114 Z897 114),Z2435,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u121 Z2978 121),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39) u51 51),Z3610,(R u71 Z365 71)⟩,⟨(R (R Z676 u30 30) u142 142),(R u100 Z2267 100),Z4032,(R (R Z676 u30 30) u142 142)⟩,⟨Z1089,(R (R u115 (R Z2641 u113 113) 115) u116 116),Z1089,Z1089⟩,⟨(R u94 Z1528 94),(R u121 Z3041 121),(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨Z457,(R u101 Z1937 101),Z3754,Z457⟩,⟨Z768,Z2348,Z4138,Z768⟩,⟨(R u71 Z1172 71),(R u56 Z2768 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u94 Z1544 94),(R u121 Z3150 121),(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩,⟨⟨Z493,(R u121 Z2102 121),(R (R Z3960 u20 20) u84 84),Z493⟩,⟨Z801,Z2382,Z801,Z801⟩,⟨(R u121 Z1271 121),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1566,Z3259,Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1580,Z3293,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z519 u3 3),Z2124,Z3965,(R Z519 u3 3)⟩,⟨(R u1 Z817 1),Z2392,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z1280 121),(R u57 Z2928 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3384,(R Z270 u5 5)⟩,⟨Z595,Z2219,Z4001,Z595⟩,⟨(R Z911 u84 84),Z2484,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1392,(R u60 (R u57 Z3000 57) 60),Z1392,Z1392⟩⟩,⟨⟨(R u65 Z415 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3644,(R u65 Z415 65)⟩,⟨(R u7 Z714 7),Z2332,Z4050,(R u7 Z714 7)⟩,⟨(R u94 Z1120 94),(R u37 Z2703 37),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u94 Z1533 94),(R u57 Z3112 57),(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩,⟨⟨Z470,(R u100 Z2050 100),Z3868,Z470⟩,⟨Z775,Z2358,Z4167,Z775⟩,⟨(R u56 Z1197 56),(R u114 Z2797 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1553,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1586,(R (R Z3312 u120 120) u124 124),(R u1 Z41 1)⟩,⟨Z531,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3979,Z531⟩,⟨(R u65 Z845 65),Z2414,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2935 121),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z321 71),(R u114 (R u100 Z1750 100) 114),Z3425,(R u71 Z321 71)⟩,⟨Z599,(R u100 Z2251 100),Z4016,Z599⟩,⟨(R u115 Z961 115),(R (R (R Z2511 u33 33) u50 50) u51 51),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1426,(R u57 Z3012 57),Z1426,Z1426⟩⟩,⟨⟨Z444,(R u37 Z1908 37),Z3663,Z444⟩,⟨(R u7 Z725 7),Z2340,Z4064,(R u7 Z725 7)⟩,⟨(R u7 Z1139 7),(R u101 Z2734 101),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u94 Z1537 94),(R u121 Z3132 121),(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩,⟨⟨Z479,(R u57 Z2067 57),Z3942,Z479⟩,⟨Z780,Z2367,Z780,Z780⟩,⟨(R (R Z1231 u84 84) u120 120),(R u56 Z2808 56),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1557,(R (R Z3232 u64 64) u191 191),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1597,Z3322,(R u65 Z63 65)⟩,⟨Z546,Z2167,(R (R Z3983 u20 20) u84 84),Z546⟩,⟨Z869,Z2427,Z869,Z869⟩,⟨Z1338,(R u121 Z2944 121),Z1338,Z1338⟩⟩,⟨⟨(R u7 Z342 7),(R u114 Z1755 114),Z3469,(R u7 Z342 7)⟩,⟨Z652,(R u100 Z2260 100),Z4025,Z652⟩,⟨(R Z1072 u69 69),(R (R u114 (R Z2591 u113 113) 114) u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1472 u30 30) u157 157),(R u121 Z3038 121),(R (R Z1472 u30 30) u157 157),(R (R Z1472 u30 30) u157 157)⟩⟩,⟨⟨Z453,(R u37 Z1913 37),Z3742,Z453⟩,⟨Z758,Z2344,Z4077,Z758⟩,⟨(R u7 Z1149 7),(R u56 Z2755 56),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u94 Z1541 94),(R u121 Z3142 121),(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨Z486,(R u121 Z2093 121),Z3951,Z486⟩,⟨Z796,Z2371,Z796,Z796⟩,⟨(R u57 Z1245 57),(R u56 (R u52 Z2860 52) 56),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1562,(R (R Z3236 u64 64) u191 191),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3353,(R u100 Z180 100)⟩,⟨Z575,(R (R Z2193 u44 44) u171 171),(R (R Z3992 u20 20) u84 84),Z575⟩,⟨(R u114 Z899 114),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1388,(R u121 (R u114 Z2980 114) 121),Z1388,Z1388⟩⟩,⟨⟨(R u1 Z389 1),(R u115 (R u100 Z1799 100) 115),Z3613,(R u1 Z389 1)⟩,⟨Z700,(R u37 Z2278 37),Z4033,Z700⟩,⟨(R (R Z1098 u30 30) u150 150),(R (R u115 (R Z2642 u113 113) 115) u116 116),(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨(R u94 Z1529 94),Z3105,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨Z458,(R u101 Z1939 101),Z3774,Z458⟩,⟨Z770,Z2349,Z4139,Z770⟩,⟨(R u71 Z1174 71),Z2773,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u94 Z1545 94),Z3158,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩,⟨⟨Z503,(R u121 Z2106 121),Z3961,Z503⟩,⟨Z802,Z2383,Z802,Z802⟩,⟨(R u121 Z1274 121),(R u57 Z2919 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1568,Z3260,Z1568,Z1568⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2368967 ok2368967)
