import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (lf 86441664369572614550798358) (lf 102816351084699) (lf 139103322218715)) (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (lf 3557072931) (lf 140200551866527) (lf 9445746396616225063072)) (node (node (lf 46732801187861) (lf 3539307) (lf 46732801187861) (lf 46732801187861)) (lf 97318390292621) (lf 6241755205) (lf 202317522141232)) (node (lf 119309428007061) (lf 12148170915) (lf 1761367) (lf 1153060609606779068))) (node (node (node (lf 4630683653) (lf 3391773) (lf 4630683653) (lf 4630683653)) (lf 53330676293663) (lf 139100906021037) (lf 8265136760400524181660)) (node (node (lf 5436088337) (lf 3227975) (lf 5436088337) (lf 5436088337)) (lf 3154436131) (lf 106115691389105) (lf 7449976939)) (node (node (lf 117108525670533) (lf 3539315) (lf 117108525670533) (lf 117108525670533)) (lf 4228243499) (lf 15906480269) (lf 2056403)) (node (lf 102815008792731) (lf 101716973740181) (lf 9076770979996205891734) (lf 140204578693311))) (node (node (node (lf 1677795333) (lf 3326247) (lf 1677795333) (lf 1677795333)) (lf 123705863954589) (lf 1564735) (lf 140202833862875)) (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (lf 162730271342600) (lf 1613893) (lf 7315742765)) (node (node (lf 10256632915856673923090) (lf 3383707) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3288719405) (lf 6107603027) (lf 8523849851)) (node (lf 51129505521685) (lf 11437512784544503578646) (lf 8255135771) (lf 3187075))) (node (node (node (lf 42333143932933) (lf 3375413) (lf 42333143932933) (lf 42333143932933)) (lf 2885984291) (lf 69823216672799) (lf 12986944728738600452128)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129204227498147) (lf 180325276237892) (lf 8523735147)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (lf 105564995961004) (lf 1531270608053633044) (lf 16846250171)) (node (lf 8117288054694580748428) (lf 106115288703129) (lf 68725718605909) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (lf 10671579287) (lf 9224227824150620029082) (lf 139103053766813)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (lf 3557072901) (lf 9371810785588751483038) (lf 1941669)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 130304812884109) (lf 6241755149) (lf 974931)) (node (lf 6789122479188201341064) (lf 12282388627) (lf 12618104422856248672326) (lf 69826975227999))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (lf 35736342732817) (lf 139101174472885) (lf 53332690034775)) (node (node (lf 10805715085) (lf 3424585) (lf 10805715085) (lf 10805715085)) (lf 100617059360931) (lf 141300197728441) (lf 8255299691)) (node (node (lf 7822122132367603810436) (lf 3342711) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 663629) (lf 2023543)) (node (lf 120409073885339) (lf 846777897163571364) (lf 119311441764505) (lf 9445881521099197104318))) (node (node (node (lf 1677860873) (lf 3457321) (lf 1677860873) (lf 1677860873)) (lf 88521223381137) (lf 69823350956091) (lf 140202833862815)) (node (node (lf 3422740499) (lf 3490133) (lf 3422740499) (lf 3422740499)) (lf 25841543503907) (lf 1459212463857246212) (lf 7315497005)) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 4362477615) (lf 12470404365078758055954) (lf 8523833451)) (node (lf 10478164982626875818004) (lf 105015777091735) (lf 16846135515) (lf 3260675))) (node (node (node (lf 9887797121270329483268) (lf 3506485) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3422904355) (lf 106115691405487) (lf 123710025179345)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 129205167022243) (lf 180325276221448) (lf 17114718443)) (node (node (lf 1261021641035644936) (lf 1572928) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1466419) (lf 119311307530437) (lf 208915598884972)) (node (lf 8117414157133615890572) (lf 105565532881048) (lf 68725987057749) (lf 3162383)))) (node (node (node (node (lf 872488965) (lf 3473689) (lf 872488965) (lf 872488965)) (lf 14966579351) (lf 106115557187765) (lf 139103322218701)) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (lf 11611185315) (lf 1441187619047604256) (lf 2023663)) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 8707709974640019669132) (lf 14832771277) (lf 1007667)) (node (lf 7969822190145161576584) (lf 1387137825643986964) (lf 119311441748119) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3277089) (lf 11074117765) (lf 11074117765)) (lf 53328528744465) (lf 103915996946589) (lf 69825498701855)) (node (node (lf 11879456905) (lf 3162443) (lf 11879456905) (lf 11879456905)) (lf 100067236438178) (lf 141300197695649) (lf 16040960235)) (node (node (lf 30238247673875) (lf 3375485) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 663569) (lf 1684415537855774774)) (node (lf 837756402579759250) (lf 846777897163456660) (lf 119311374647448) (lf 141304359002305))) (node (node (node (lf 9664798852) (lf 3244331) (lf 9664798852) (lf 9664798852)) (lf 123705863938193) (lf 69823350956079) (lf 1144037465621479582)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 32438747488291) (lf 14295801989) (lf 15906726061)) (node (node (lf 118209782161559) (lf 1277980) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 14698602707) (lf 8255135803)) (node (lf 88521223397517) (lf 9076653869361651925158) (lf 14967070875) (lf 3350935))) (node (node (node (lf 112710479126669) (lf 3424567) (lf 112710479126669) (lf 112710479126669)) (lf 11476967587) (lf 106115691372703) (lf 141302345474265)) (node (node (lf 15944596496389) (lf 3473761) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064422562) (lf 181426532859980) (lf 7449976913)) (node (node (lf 101715094462613) (lf 1835104) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 121510599237829) (lf 208915598770268)) (node (lf 4228128799) (lf 11585104751532957909034) (lf 68725987057693) (lf 3293455)))) (node (node (node (node (lf 1409392645) (lf 3195163) (lf 1409392645) (lf 1409392645)) (lf 35736342749213) (lf 103916399665325) (lf 121510330736797)) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (lf 11611185285) (lf 1441187619047604256) (lf 1630375)) (node (node (lf 99516071190661) (lf 3539313) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 15906480325) (lf 13651140118577370775602)) (node (lf 32437539397651) (lf 1387137825643986964) (lf 122609976533143) (lf 14093884494345342271550))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (lf 87046200935750735069642768) (lf 7084401006900703232156) (lf 12913288357932669026334)) (node (node (lf 14027202705) (lf 3293515) (lf 14027202705) (lf 14027202705)) (lf 3288637449) (lf 9445602264933595545760) (lf 16846250155)) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (lf 12819226791) (lf 14027423888) (lf 2023639)) (node (lf 1286173) (lf 65425170161703) (lf 6376104027) (lf 141304291885248))) (node (node (node (lf 24740152582149) (lf 3391789) (lf 24740152582149) (lf 24740152582149)) (lf 123708011454617) (lf 69823216705591) (lf 53332689952801)) (node (node (lf 12013723795) (lf 3359067) (lf 12013723795) (lf 12013723795)) (lf 96218878664867) (lf 1753287) (lf 15906480301)) (node (node (lf 963857191877664914) (lf 105564659515436) (lf 963857191877664914) (lf 963857191877664914)) (lf 401425) (lf 1744981) (lf 16980598971)) (node (lf 121506572230805) (lf 9076653868811560468630) (lf 1810525) (lf 3457285))) (node (node (node (lf 112711552966797) (lf 3359035) (lf 112711552966797) (lf 112711552966797)) (lf 12013887651) (lf 105015911309487) (lf 8302034753247350751392)) (node (node (lf 46730922074117) (lf 3228003) (lf 46730922074117) (lf 46730922074117)) (lf 90673421184014633310388236) (lf 15705260236) (lf 202317522370640)) (node (lf 101715094462601) (lf 3959840803) (lf 990910679573217428) (lf 139105067049149)) (node (lf 6375596059) (lf 94905178124557991190806554) (lf 68725718491165) (lf 3490065))))) (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (lf 10805829783) (lf 138001260044443) (lf 123709890977949)) (node (node (lf 385041) (lf 3244351) (lf 385041) (lf 385041)) (lf 29140078338083) (lf 140200551833775) (lf 7181459491)) (node (node (lf 46732801122309) (lf 3178861) (lf 46732801122309) (lf 46732801122309)) (lf 95119232770189) (lf 7315497029) (lf 202317387923504)) (node (lf 119307817394313) (lf 12148170899) (lf 65427317907527) (lf 1139548160517701820))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (lf 18143888220177) (lf 139100906021021) (lf 9298167940976811278492)) (node (node (lf 5436219409) (lf 3342663) (lf 5436219409) (lf 5436219409)) (lf 3691307043) (lf 141300197744825) (lf 7315742819)) (node (node (lf 117110136348821) (lf 3211639) (lf 117110136348821) (lf 117110136348821)) (lf 7449468971) (lf 8707854109071898083468) (lf 2056371)) (node (lf 120407194837147) (lf 103915996995733) (lf 9076798002144061472918) (lf 9445881521099734106334))) (node (node (node (lf 1677795333) (lf 3375401) (lf 1677795333) (lf 1677795333)) (lf 106113677910169) (lf 35738356244535) (lf 123710025195679)) (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (lf 162730942447624) (lf 5704884293) (lf 68726792478765)) (node (node (lf 10256777031044749778962) (lf 3408255) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622125) (lf 5704933395) (lf 8389615723)) (node (lf 51129505521677) (lf 11437512780695877238806) (lf 104576584825608357357961242) (lf 3195139))) (node (node (node (lf 42334217674757) (lf 3391797) (lf 42334217674757) (lf 42334217674757)) (lf 6644080675) (lf 96114251527134608856825886) (lf 1585320401457250336)) (node (node (lf 1220629) (lf 3244383) (lf 1220629) (lf 1220629)) (lf 129205167038635) (lf 1477224662940811272) (lf 7449960495)) (node (node (lf 13745439023113) (lf 1490998) (lf 13745439023113) (lf 13745439023113)) (lf 97318457409680) (lf 12544200348022960848916) (lf 16846119099)) (node (lf 8117414157133615939732) (lf 105565532897460) (lf 51133398294557) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (lf 12819095707) (lf 9224227824150619963546) (lf 123709890928845)) (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (lf 29140078338053) (lf 9371810785588483047582) (lf 1613989)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 6936768500368374268044) (lf 7315496973) (lf 974899)) (node (lf 7969714099905612644488) (lf 12550824099) (lf 12618104422856248672278) (lf 69826975227967))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (lf 53328528777233) (lf 106115557073053) (lf 69825498701915)) (node (node (lf 11879456909) (lf 3457353) (lf 11879456909) (lf 11879456909)) (lf 11745419427) (lf 141300197728417) (lf 7449960491)) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702699) (lf 6510223437) (lf 8523800663)) (node (lf 102815008776339) (lf 846777897163571348) (lf 123709622509721) (lf 9445881518900173848766))) (node (node (node (lf 139273) (lf 3506473) (lf 139273) (lf 139273)) (lf 106113677893785) (lf 35738356211759) (lf 140202699612375)) (node (node (lf 5570224147) (lf 3539285) (lf 5570224147) (lf 5570224147)) (lf 32438747504683) (lf 14295867589) (lf 68726792233005)) (node (node (lf 118207768879251) (lf 1245208) (lf 118207768879251) (lf 118207768879251)) (lf 4362477613) (lf 14430150867) (lf 8523833435)) (node (lf 10478164982626875817996) (lf 105015642841239) (lf 14832853147) (lf 3285391))) (node (node (node (lf 86321394720901) (lf 3522869) (lf 86321394720901) (lf 86321394720901)) (lf 6644129827) (lf 106115691405471) (lf 141302345490649)) (node (node (lf 29139004465171) (lf 3375457) (lf 29139004465171) (lf 29139004465171)) (lf 837765199746654370) (lf 745549) (lf 16040943791)) (node (node (lf 1261025489527685128) (lf 123159530176596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3691421747) (lf 119311307530389) (lf 208915598884956)) (node (lf 1302559) (lf 1531963) (lf 53332555767837) (lf 3211535)))) (node (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (lf 8191210140627843104918) (lf 106115557187757) (lf 123709890863261)) (node (node (lf 1140957193) (lf 3506497) (lf 1140957193) (lf 1140957193)) (lf 12148056227) (lf 175926223028272) (lf 1958087)) (node (node (lf 86321931657349) (lf 3457393) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 15906513101) (lf 811091)) (node (lf 7969822190145161560200) (lf 169328347856932) (lf 122610110881991) (lf 14093884496544902529086))) (node (node (node (lf 13221601413) (lf 3326241) (lf 13221601413) (lf 13221601413)) (lf 53330676293657) (lf 139100905971885) (lf 69825364451415)) (node (node (lf 14026940553) (lf 3195211) (lf 14026940553) (lf 14026940553)) (lf 3288653861) (lf 141300197630113) (lf 15906726059)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 11745452199) (lf 6510223377) (lf 2089207)) (node (lf 981871590655615122) (lf 1499191) (lf 123159866687640) (lf 141304358772929))) (node (node (node (lf 10201669764) (lf 3309867) (lf 10201669764) (lf 10201669764)) (lf 123708011454621) (lf 69823350956063) (lf 1144036915530088606)) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (lf 58827831894059) (lf 116561924366468) (lf 139104127639725)) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (lf 4362477613) (lf 14430134419) (lf 17114833147)) (node (lf 103914654638235) (lf 9076653869361651925142) (lf 14698569883) (lf 3391749))) (node (node (node (lf 112711552868493) (lf 3473719) (lf 112711552868493) (lf 112711552868493)) (lf 12013838499) (lf 140200686117047) (lf 141302345441489)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 1794253) (lf 7449976881)) (node (node (lf 119307280507029) (lf 139653010145376) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 119311307415701) (lf 141304224768237)) (node (lf 6375612447) (lf 11585104751532957909018) (lf 68725718556749) (lf 3326223)))) (node (node (node (node (lf 2483134469) (lf 3244315) (lf 2483134469) (lf 2483134469)) (lf 53328528793629) (lf 103916399665309) (lf 139103053717661)) (node (node (lf 3288473609) (lf 3227973) (lf 3288473609) (lf 3288473609)) (lf 12148056197) (lf 175926222913568) (lf 16040648871)) (node (node (lf 117108257235077) (lf 3359091) (lf 117108257235077) (lf 117108257235077)) (lf 4228259887) (lf 13758931085) (lf 2056439)) (node (lf 50031738724379) (lf 169328347742228) (lf 9076798002144061571270) (lf 141304358985919))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 87046201075363972919820304) (lf 9298023808194401632412) (lf 12913288357932668993566)) (node (node (lf 7674638256168252833928) (lf 3342667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1333091880531165192) (lf 9445602264933595480224) (lf 1126030764565946538)) (node (node (lf 30238650327059) (lf 3506557) (lf 30238650327059) (lf 30238650327059)) (lf 16040583343) (lf 15034097808) (lf 2023607)) (node (lf 18143888236565) (lf 65424633159703) (lf 6241869907) (lf 141304291655872))) (node (node (node (lf 24740957921293) (lf 3440941) (lf 24740957921293) (lf 24740957921293)) (lf 123708011454609) (lf 69823216705583) (lf 1585320401457348688)) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (lf 102816082665643) (lf 5436399685) (lf 139104127393965)) (node (node (lf 963870386419859607) (lf 1409068) (lf 963870386419859607) (lf 963870386419859607)) (lf 4362477585) (lf 51132995510293) (lf 17114816747)) (node (lf 121506572230797) (lf 106115288719541) (lf 53332555817045) (lf 3482023))) (node (node (node (lf 918820095555379332) (lf 3391803) (lf 918820095555379332) (lf 918820095555379332)) (lf 801734203301724323) (lf 105015911309471) (lf 9445746397716005191840)) (node (node (lf 46732801155093) (lf 3309923) (lf 46732801155093) (lf 46732801155093)) (lf 11068532859376786292748) (lf 1679437) (lf 202317522370608)) (node (lf 119307280507017) (lf 3959840787) (lf 972894631594852500) (lf 141304224653533)) (node (lf 4228112407) (lf 105016045559979) (lf 105180088500219139439820828) (lf 3358995))))) (node (node (node (node (node (lf 141839281831940) (lf 3227927) (lf 141839281831940) (lf 141839281831940)) (lf 12819112095) (lf 7010609527555859234970) (lf 139103053766869)) (node (node (lf 385055) (lf 3277119) (lf 385055) (lf 385055)) (lf 3557138469) (lf 140200551833759) (lf 194620672466978)) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130303739125901) (lf 5167947789) (lf 1007735)) (node (lf 119309428072601) (lf 12550856883) (lf 65427317907479) (lf 1153060608667254972))) (node (node (node (lf 78582687194285503361908741) (lf 3490077) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35736342732825) (lf 106115557138605) (lf 9298154428528259072156)) (node (node (lf 82209907429036952849055752) (lf 3375433) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691372583) (lf 141300197744817) (lf 7315742763)) (node (node (lf 117110136283269) (lf 3228023) (lf 117110136283269) (lf 117110136283269)) (lf 4228243495) (lf 1712209) (lf 1728691)) (node (lf 102814874558611) (lf 101716973625493) (lf 9076798001593970114710) (lf 9445881521099734106302))) (node (node (node (lf 73733) (lf 3408169) (lf 73733) (lf 73733)) (lf 123705863954585) (lf 35738356244527) (lf 140202833862871)) (node (node (lf 5570207763) (lf 3424597) (lf 5570207763) (lf 5570207763)) (lf 162730942431240) (lf 5704818693) (lf 8389501005)) (node (node (lf 10256777044239291965458) (lf 3441023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4362477615) (lf 6107619411) (lf 8389615707)) (node (lf 51129237020685) (lf 11437512784544503480342) (lf 14967087323) (lf 3227907))) (node (node (node (lf 42334217805837) (lf 3424565) (lf 42334217805837) (lf 42334217805837)) (lf 2886000675) (lf 96114251522628260181950494) (lf 1585320401323032608)) (node (node (lf 15944596496403) (lf 3277151) (lf 15944596496403) (lf 15944596496403)) (lf 102816082649251) (lf 180324605132808) (lf 8523735087)) (node (node (lf 10330320810210796666888) (lf 123157785346106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105564995960976) (lf 1531274456545656852) (lf 2072701)) (node (lf 8117414157133615939724) (lf 101717040857240) (lf 68725718605853) (lf 3244301)))) (node (node (node (node (lf 10872832132) (lf 3408153) (lf 10872832132) (lf 10872832132)) (lf 14966579355) (lf 9224218816401005428890) (lf 139103322218709)) (node (node (lf 1433759) (lf 3408193) (lf 1433759) (lf 1433759)) (lf 10773132750418740527108) (lf 1581121) (lf 15906414757)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 100344827939109294114897932) (lf 1007715)) (node (lf 7969822190145161576596) (lf 12550824083) (lf 12618104419007622332438) (lf 69826975096895))) (node (node (node (lf 13221568645) (lf 3211553) (lf 13221568645) (lf 13221568645)) (lf 53330676293661) (lf 139101174472877) (lf 69825498701911)) (node (node (lf 14026940557) (lf 3490121) (lf 14026940557) (lf 14026940557)) (lf 12282290339) (lf 106115288670369) (lf 7181459499)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 794705) (lf 8523800631)) (node (lf 120409073901723) (lf 828761849185206420) (lf 123709622493337) (lf 9408965512754617893054))) (node (node (node (lf 204809) (lf 3522857) (lf 204809) (lf 204809)) (lf 123705863938201) (lf 35738356211743) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438613270563) (lf 117111747289221) (lf 13429788191944845393964)) (node (node (lf 100615985504407) (lf 94568469331996) (lf 100615985504407) (lf 100615985504407)) (lf 3288702993) (lf 14698586323) (lf 8523833403)) (node (lf 10478164980977407000588) (lf 100617327796375) (lf 14967070931) (lf 3293443))) (node (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (lf 87650737709102135901454371) (lf 140200686117051) (lf 123710025179297)) (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (lf 1053937981860438178) (lf 876621) (lf 17114718383)) (node (node (lf 1261025489527668744) (lf 1736788) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959857203) (lf 121510330785989) (lf 1711436586065690716)) (node (lf 2214846491) (lf 34638576050203) (lf 68725987057741) (lf 3244303)))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (lf 1318945) (lf 106115557187741) (lf 139103322218653)) (node (node (lf 2214731789) (lf 3522881) (lf 2214731789) (lf 2214731789)) (lf 99517413499013) (lf 175926223028256) (lf 1958055)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 14027432077) (lf 811059)) (node (lf 1269787) (lf 169328347856916) (lf 122610110881943) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3359011) (lf 11074183301) (lf 11074183301)) (lf 53330676293649) (lf 139100905971869) (lf 69825364418591)) (node (node (lf 11879587985) (lf 3244363) (lf 11879587985) (lf 11879587985)) (lf 2617548809) (lf 7121298999747529801888) (lf 16846282987)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 123709085556881) (lf 17114783959)) (node (lf 981886983952629915) (lf 34638307680279) (lf 123159866671256) (lf 141304224555201))) (node (node (node (lf 10201727113) (lf 3326251) (lf 10201727113) (lf 10201727113)) (lf 106113677861009) (lf 34638576148527) (lf 1843297)) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (lf 10994736874783114616866) (lf 1630279) (lf 16980484301)) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (lf 4362477585) (lf 14698569875) (lf 16980599019)) (node (lf 121506840682651) (lf 9076626847213796245654) (lf 16846119067) (lf 3424517))) (node (node (node (lf 95118293049477) (lf 3506487) (lf 95118293049477) (lf 95118293049477)) (lf 11476983971) (lf 140200686117039) (lf 141302345441441)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (lf 11068262641749675245580) (lf 1925325) (lf 7449747505)) (node (node (lf 101715631349911) (lf 2064508) (lf 101715631349911) (lf 101715631349911)) (lf 3691405347) (lf 121510330671253) (lf 141304224768221)) (node (lf 2080595991) (lf 11585104751532957843482) (lf 51132995575837) (lf 3375377)))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (lf 35736342749209) (lf 139100906021045) (lf 139103053652125)) (node (node (lf 5435957257) (lf 3342661) (lf 5435957257) (lf 5435957257)) (lf 810742502000967812) (lf 106115691421881) (lf 135255903748262)) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 7449485359) (lf 15906611405) (lf 2023635)) (node (lf 10404368998033204142098) (lf 103916265447603) (lf 8191327264458147414166) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (lf 88521357631641) (lf 9298010295745849426076) (lf 12913288357382577635358)) (node (node (lf 1204243) (lf 3440973) (lf 1204243) (lf 1204243)) (lf 162730942447652) (lf 9445602264933327044768) (lf 1941613)) (node (node (lf 47832446984211) (lf 3539325) (lf 47832446984211) (lf 47832446984211)) (lf 8781505959783715651750) (lf 1728595) (lf 16577650871)) (node (lf 15944730714125) (lf 11437260579116744491030) (lf 6241869851) (lf 141304157438144))) (node (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (lf 1335331) (lf 69823216705567) (lf 12986944728738600452128)) (node (node (lf 12013756563) (lf 3277149) (lf 12013756563) (lf 12013756563)) (lf 129204361732267) (lf 4765294601) (lf 1135037413930401964)) (node (node (lf 963870386419851410) (lf 139649520484396) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751783085) (lf 1531274456545771588) (lf 17114816731)) (node (lf 121508719730837) (lf 101717107974297) (lf 68725987057755) (lf 3514795))) (node (node (node (lf 918828891648401540) (lf 3440955) (lf 918828891648401540) (lf 918828891648401540)) (lf 1351717) (lf 140200551866551) (lf 9445746397716005126304)) (node (node (lf 29139004465157) (lf 3342691) (lf 29139004465157) (lf 29139004465157)) (lf 11068532859376786243596) (lf 6241787981) (lf 1657385143260282928)) (node (lf 119309428007063) (lf 12282405043) (lf 990909030104334484) (lf 1153060609606910172)) (node (lf 6375596055) (lf 105016045559963) (lf 105181121531399715726917660) (lf 3424531))))) (node (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (lf 14966595743) (lf 9224227824150620029098) (lf 121510733455517)) (node (node (lf 148437157003280) (lf 3326271) (lf 148437157003280) (lf 148437157003280)) (lf 3020201989) (lf 7084410014100092207262) (lf 1941701)) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (lf 130303739076749) (lf 7315628109) (lf 974947)) (node (lf 119309428007049) (lf 12282388643) (lf 65426780905495) (lf 2089087))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (lf 53328528777241) (lf 106115557138589) (lf 1826911)) (node (node (lf 9731940489) (lf 3408201) (lf 9731940489) (lf 9731940489)) (lf 1324087980348203042) (lf 141300197744801) (lf 7449960547)) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 6510223437) (lf 137455463973042)) (node (lf 120407060603027) (lf 103915996881045) (lf 123709622509781) (lf 9445881521099733975230))) (node (node (node (lf 1677860873) (lf 3424553) (lf 1677860873) (lf 1677860873)) (lf 123708011454623) (lf 35738356244511) (lf 123710025162911)) (node (node (lf 1812127763) (lf 3473749) (lf 1812127763) (lf 1812127763)) (lf 1400875) (lf 46734412128261) (lf 8389500973)) (node (node (lf 87421443301523) (lf 3506559) (lf 87421443301523) (lf 87421443301523)) (lf 401455) (lf 5839151123) (lf 8389615675)) (node (lf 10477894764999764770828) (lf 105015777091751) (lf 14832853203) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 3473717) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6644097059) (lf 106115691405495) (lf 123710025212121)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 129205167055019) (lf 180325276237832) (lf 1648386740300103726)) (node (node (lf 1261025489527685140) (lf 1523770) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105564995944592) (lf 121510599237843) (lf 1711436586065690716)) (node (lf 8117414155484147122316) (lf 105565532897432) (lf 53332555767885) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3424537) (lf 1089541) (lf 1089541)) (lf 12819095703) (lf 9224227823600260169882) (lf 123709890928797)) (node (node (lf 11678236816) (lf 3440961) (lf 11678236816) (lf 11678236816)) (lf 99517413499043) (lf 35738356162593) (lf 15839297700)) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486540) (lf 14027432133) (lf 1007699)) (node (lf 7969822186296669536392) (lf 1482805) (lf 119311441748167) (lf 69826438225983))) (node (node (node (lf 10000375941) (lf 3244321) (lf 10000375941) (lf 10000375941)) (lf 35736342700049) (lf 139101174472861) (lf 53332690001951)) (node (node (lf 10805715081) (lf 3539273) (lf 10805715081) (lf 10805715081)) (lf 12282355879) (lf 141300197695665) (lf 109412288176133265261609002)) (node (node (lf 17044108140563) (lf 3219847) (lf 17044108140563) (lf 17044108140563)) (lf 12819243183) (lf 6510223377) (lf 7986667575)) (node (lf 120409073868947) (lf 846776247694688404) (lf 123159866687700) (lf 141304359002337))) (node (node (node (lf 84122371432581) (lf 3195179) (lf 84122371432581) (lf 84122371432581)) (lf 106113677893777) (lf 69823350956087) (lf 1008928926708973726)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 58827831877675) (lf 13758931077) (lf 16980484331)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (lf 401453) (lf 14295916691) (lf 8255266875)) (node (lf 10478164982626875768844) (lf 7010591510958326464662) (lf 16846151899) (lf 3326211))) (node (node (node (lf 95118293082253) (lf 3408183) (lf 95118293082253) (lf 95118293082253)) (lf 11208532131) (lf 106115691372719) (lf 141302345490593)) (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064430763) (lf 876635) (lf 139654017663150)) (node (node (lf 88520954929301) (lf 1753174) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 117112149942421) (lf 1711436586065690716)) (node (lf 2214846487) (lf 11584834533905444192282) (lf 53332555702301) (lf 3260687)))) (node (node (node (node (lf 4630585349) (lf 3162395) (lf 4630585349) (lf 4630585349)) (lf 18144022470681) (lf 139101174472891) (lf 139103053717709)) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (lf 12148121765) (lf 1441187619047604256) (lf 2023591)) (node (node (lf 117108525703317) (lf 3506545) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 14832738501) (lf 679987)) (node (lf 32437673631771) (lf 1387137825643986964) (lf 122609976631447) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3457315) (lf 13221666949) (lf 13221666949)) (lf 87045020344130017658339344) (lf 139100905906333) (lf 12913153249393756520478)) (node (node (lf 14027071633) (lf 3260747) (lf 14027071633) (lf 14027071633)) (lf 3288653833) (lf 9445602264933595545776) (lf 16040943787)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 16040452267) (lf 15034097868) (lf 17114783927)) (node (lf 981886983952621714) (lf 34638307581975) (lf 1794139) (lf 141304291885280))) (node (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (lf 123705863905425) (lf 34638576148511) (lf 53332690051105)) (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 21878194247) (lf 16980484269)) (node (node (lf 819742003801809042) (lf 102266124582956) (lf 819742003801809042) (lf 819742003801809042)) (lf 532529) (lf 981902380739747986) (lf 16980599003)) (node (lf 103914386186389) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 3449251))) (node (node (node (lf 112710479093893) (lf 3522871) (lf 112710479093893) (lf 112710479093893)) (lf 12013854883) (lf 140200686117023) (lf 9445746397716005191888)) (node (node (lf 29138736029701) (lf 3539297) (lf 29138736029701) (lf 29138736029701)) (lf 11068532859376786292772) (lf 1925339) (lf 7315529777)) (node (node (lf 119307817394327) (lf 2080894) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 990910679573217476) (lf 141304224768189)) (node (lf 4228112411) (lf 11585104749883086422042) (lf 68725718556701) (lf 3457297)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (lf 53328528793625) (lf 103916399599773) (lf 9298167940976811344076)) (node (node (lf 3288604689) (lf 3211591) (lf 3288604689) (lf 3288604689)) (lf 1368103) (lf 141300197744829) (lf 1925227)) (node (node (lf 99516339626117) (lf 3424627) (lf 99516339626117) (lf 99516339626117)) (lf 3154468903) (lf 14832738445) (lf 2023603)) (node (lf 87421711769747) (lf 101716973740197) (lf 9076798002144061571222) (lf 140204578824415))) (node (node (node (lf 1140924421) (lf 3309863) (lf 1140924421) (lf 1140924421)) (lf 106113677910173) (lf 9298023808193998979228) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3227987) (lf 1543675923) (lf 1543675923)) (lf 1333091880531165192) (lf 9445602263833815416992) (lf 8389501035)) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (lf 1450033) (lf 5839167571) (lf 2056315)) (node (lf 51129237069845) (lf 11437512784544503578662) (lf 6376087579) (lf 3162371))) (node (node (node (lf 24740957888517) (lf 3522861) (lf 24740957888517) (lf 24740957888517)) (lf 2617548835) (lf 69823216672815) (lf 1585320401457348640)) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (lf 102815948431523) (lf 5436383241) (lf 1957999)) (node (node (lf 1253401) (lf 1474612) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 1531274456545771540) (lf 17114816699)) (node (lf 6936696433977169445004) (lf 106115288719513) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 918828892453707908) (lf 3473723) (lf 918828892453707908) (lf 918828892453707908)) (lf 3020202019) (lf 140200551866543) (lf 9445746397715736690848)) (node (node (lf 46731190509573) (lf 3359083) (lf 46731190509573) (lf 46731190509573)) (lf 97318390292645) (lf 7315529805) (lf 1657385143260282928)) (node (lf 119307817394325) (lf 12550840499) (lf 990910679573102740) (lf 1153060609606910140)) (node (lf 6375858207) (lf 105015911211163) (lf 123709890978005) (lf 3490067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19924bcc3530925 0xf024bdc52b0bde 0x11344bec58b0e2e 0x23a4bfc13f0c5e) (w 0xc3a4c0c2510482 0x218a4c1c41f07fe 0x1d1c3b44985926a 0x26263eb8864930f)) (q (w 0x1df24c5c4290efd 0x249c45a498d8c1a 0x263e00284f10f8a 0x2646044808b090d) (w 0x13e24c9c9351185 0x22524cac6050c2e 0xdac1ca49978fbe 0x1f163e387c49333))) (q (q (w 0x24bc3f547c7800a 0x266e00280870f86 0x17c4cec199032e 0x223a4cfc1cf0392) (w 0x250443649a19256 0x1c9a4d2c88b1347 0x24d449949a78aaa 0x1dac4d5c88d1353)) (q (w 0x22324d7c495135b 0x26ac24a49b1926a 0x26be11989ae9367 0xc4c187827105e1) (w 0x26de1b68394936b 0x24da4dcc7dd1191 0x1dbc1ca89bb9312 0x96c04749bd86da)))) (q (q (q (w 0xa141c949bf848e 0x21c3e887f29383 0x1d9a4e1c8a30fe7 0x48c1d749c58bb2) (w 0x272648d8718938f 0x1daa4e5c257011d 0x153c2bc49cd8bee 0x26e443449cf8216)) (q (w 0x274e4a0893093a3 0x246e38c876b1236 0x218c4eac9351019 0x21aa4ebc16910c7) (w 0x27661ca886b8fbe 0x23424edc9411115 0x277e4a289dd9256 0x2514438c92b10e1))) (q (q (w 0x278e30d878293c3 0x126a4f2c7df1291 0x35c0ab49e7844a 0x1ce439349e98412) (w 0x27b63ac872693d7 0xfca4f7c941127d 0x134434749f1832a 0x17ac116865e93e7)) (q (w 0x21de3ef887693eb 0x225644a89e50f29 0x1e4c49fc9db127d 0xe0c08883aa93b7) (w 0x27de4f7890c93cb 0x16824fcc9a9121d 0x24d447649fb8a96 0x197c499c93313fb))))) (q (q (q (q (w 0x23ce47a88f293ff 0x26ac24d4a019126 0x281630685789407 0x1e02503c7530efd) (w 0x183c2bc4a098c36 0xf5410781589417 0x13dc3114a0d87a2 0x1fac49788b28c47)) (q (w 0x202a507c08709e2 0x59c436c86d1282 0x284e22c87949423 0x23aa50ac9a31085) (w 0x28663c88a1793de 0x124a50dc93f092d 0x153c0704a1d93b6 0x26c64d88820943f))) (q (q (w 0x213a510c7230f05 0x26144464a23925e 0x289e36b877e944b 0x216a4fec9fd1185) (w 0x4241d5485b9256 0x287a515c3831453 0x216c4324a2d8222 0x216649a885890b7)) (q (w 0x200c517c92f1031 0x28ce39a859e9463 0x23ba51ac53f0ac1 0x15342bc4a378fae) (w 0x28ee1c083a89473 0x28f617e8859121d 0x24e442ec91510b9 0x209e3ef8826947f)))) (q (q (q (w 0x23141cc87170ac5 0x73c41187d710ca 0x1f6c43347d78bd6 0x290623783ce9047) (w 0xcbc521c205011d 0x291e47a893a948b 0x11bc1ebc71f07ad 0x11ac0474a419482)) (q (w 0x11cc39b87a49493 0x29361b583969497 0x28fe17e8a3f0ed1 0x1c3c3b54a4f8d8e) (w 0x294e3a3876a94a3 0xea252ac7530ef9 0x12141e94a578866 0x28941cd4a598e6e))) (q (q (w 0x208252ec49b14b7 0xa3c52b4821926a 0x297e14783ae94af 0x289424d4a618866) (w 0x299619a808e94c7 0x1582533c9d10731 0x119c1e94a6993a2 0x29b62f4866494d7)) (q (w 0x29be23a8477011d 0x29c63ca89ef1261 0x29ce30d842f0f01 0x29d63aa875709f1) (w 0xbd417e86a505ad 0x29e623e83d294ef 0x299253dc4230f01 0x10242068a65840a)))))) (q (q (q (q (q (w 0x29fe316879494fb 0x22ea524c4691491 0x202427887d18fa2 0x186c2a585789013) (w 0xb7c2064a81822e 0x191439a87a69507 0x23a543c7af150b 0x2092544c47f0902)) (q (w 0x11e420347dd8fba 0x2a2e20c8408904b 0x2a361b9844307e5 0x287a459c8b309e1) (w 0x1ec45034a8f834a 0x209616d8824940f 0x2a460d0847b0811 0x20964128a93811e))) (q (q (w 0xf0254ac7110ed5 0x231254bc72d08b2 0x2a6649b88c59256 0x1e5254dc9ab092d) (w 0xfc254ec70b0e22 0x1c143cb4a9f8e9a 0x1c5c2b047978f32 0x162a3ccc0fb072a)) (q (w 0x17443284aa18a7e 0x24ac49b4aa3841a 0x2a9e4dd8768954b 0x1da2554c36d0732) (w 0x24bc3e14aab8e82 0x2abe1b68392955b 0x22c63e088b109e1 0xcc605a8331011d)))) (q (q (q (w 0x15da558c11b0af5 0x274c43c4ab38a9a 0x2ad6227849293a7 0x23a55bc27d0725) (w 0x15442cd4ab9829a 0x10a43c04abb8c7e 0x2afe2a6857c957b 0x2002560c4cb0aed)) (q (w 0x1408287bf125a 0x1fbc4848884820b 0x221604384651003 0x1f04415804d0471) (w 0xb1419280870fd2 0xea23e0c0a1057a 0xf84561c41106fe 0x3442e581b2958b))) (q (q (w 0xe142338408958f 0x23364a088cc9593 0x2afa565c0fb0735 0x280c3b44abf8c0a) (w 0x8240d94acd8466 0x2b3e393840f0a9a 0x2876388870b1439 0x134a568c70d0ed1)) (q (w 0x26ac2494ad38ade 0x1d1c221876915ab 0x1cb4538876895af 0x2b5a538c74708b2) (w 0xf5256cc3530d8e 0x14b42734adb82a2 0x272e12289ca95bb 0xc4256fc36d1381))))) (q (q (q (q (w 0x1a72570c42105c6 0x1c0427086df09aa 0x2b964d0880e95c7 0x6da409c8f51025) (w 0x9d41784ae78412 0x11541df4ae98666 0x1e41894aeb854a 0x13c43e588b695db)) (q (w 0xb1245bc8dd0f97 0x132c3474aef850e 0x2bce28d868e95e3 0xbf4220833f0969) (w 0x13043474af587e6 0x2be603881e495ef 0x79257dc0fb0ac1 0x7a257ec195042a))) (q (q (w 0x1340b64aff8496 0x2c0e26085649603 0xf4a582c2271601 0x35c5734b0782a2) (w 0x2c26119816695cf 0x1682585c65702cd 0x27544614b0d82a2 0x212448a88109187)) (q (w 0xd5c02682c502da 0x2c3e112849493ab 0xf5245ac8b509e1 0x14b43324b1182a6) (w 0x2c564d088a89627 0x19924d0c9a1108d 0x3d45824b179402 0x2c6e14b83ae9633)))) (q (q (q (w 0xb12423c92b108d 0x1d4c4bb49a19342 0x2c7e19582ee963b 0x2122590c14b01c1) (w 0x1e418847db8fb6 0x2c9610681b69647 0x1c842bb81810af9 0x2ca609183aa964f)) (q (w 0x5b2595c11d0755 0x26144534b2d90c6 0x1fae3f58086965f 0x203a3efc7df1029) (w 0x10941d448159256 0x24ac4778b129663 0x89c332480f901e 0xd7c1ae808e9667))) (q (q (w 0x4e439783c0966b 0x2ce64fc8702966f 0x2a642af4b3b8ed2 0x212259fc76f167b) (w 0x1c5c2af48239046 0x1a3a5a0c3971093 0x4c44cd4b438d7a 0xdac1c94b45826a)) (q (w 0x2d26387855e968f 0x12445a5c9a5166d 0x157a5a6c44306e6 0x1c942bd4b4f8bd2) (w 0xf625a9c3ad16a3 0x1c941d74b558882 0x2a643b54b578af6 0x154c0704b59969e))))))) (q (q (q (q (q (q (w 0xf4c19c8a4296b7 0x14bc2734a4387aa 0x2d7e30285d696bb 0xf0a5b0c61b0af1) (w 0x1af43c14b6386d6 0x5b4431839496cb 0x2da6176840e96cf 0x2dae0b58ae50935)) (q (w 0xeba5b6c29f07b1 0x2d9a5b7c37f0832 0x269424a4b7181f6 0xe54431816496e7) (w 0x22ee45d84f096eb 0x1daa5bbc0f316cd 0x2dee3a38b798be2 0x15f42bf854b0b65))) (q (q (w 0x27464e8855e96fb 0x147c30f4b7f872a 0x2e060f181df0b8e 0x197c468ca3711a1) (w 0x2e0e3998726946f 0x5a25c2c13102d1 0x40411b4b878272 0x249c44d4b8981f6)) (q (w 0x24b43df80049137 0x1bc12481e88f7f 0x2e363a087949717 0x78a5c7c36d0731) (w 0xb7c13d4b91834a 0x2e5635b82ec9727 0x2e5e09686270b3d 0x21964328aa50ed5)))) (q (q (q (w 0x4b42cf4aa58e0a 0x2e6e43283949733 0x2e76385870916fd 0x1daa5cfc03d0575) (w 0x14b43814ba18e0a 0x2e9627b861e9747 0x157a2c6c53f0b19 0x1c3c2ae4ba78e12)) (q (w 0x291c3b84ba98ed6 0x105420448c99192 0x1c6c3d44a47870a 0x38c1ca47a98f56) (w 0x120c242808e8f57 0x2eb61b589c09757 0x2ebe238846f011d 0x2ec62e385c50b35))) (q (q (w 0x21925d9c20f011d 0x5240c448658e82 0x2ede29f855e976b 0x167a5dcc1510b3d) (w 0x208c15e4bbb8296 0x6e43124bbd872e 0x17242e58408977f 0x102c39184049783)) (q (w 0x14cc1ac8700880b 0x1fbe48487ee8817 0xd642318801010d 0xf40c54463868e) (w 0x2f0e01b868e9003 0x168a5e2c7410ed5 0x2e6a2cec59d0e3a 0x1ba43d245a38202))))) (q (q (q (q (w 0x1fa4496882a978f 0x2f2e36f869c9793 0x16225e6c7390d39 0x21a5e7c65b09b6) (w 0x1f444194bc99792 0x18cc5074bd189e2 0x1ce42cf4bd38c6a 0x2f5e13b872697ab)) (q (w 0x101a34dc69b0b49 0xe145ecc76105c6 0x2f7637487ac97b7 0x2f7e1c2841f17b1) (w 0x1daa5f0cae70319 0x19143d64b3d967a 0x2f964dd839a97c7 0x147e28e851f061d))) (q (q (w 0x1e9a5f3c8490729 0xf4a5f4c5c90b8a 0x2fb61c28beb8e76 0xf4a5f7c7230f4d) (w 0xb525f8c73d02aa 0x2064427819d0006 0x1f4442a4003925e 0x206a40cc2d509e2)) (q (w 0x1f160ce80050f8a 0x101a40dc2e104f5 0xb7c203484f8ec2 0x2fce077899a90ab) (w 0x1a143e7888911f9 0x16ac32948fd800a 0x27225fac6810cfa 0x54c1e949c99282)))) (q (q (q (w 0x2fe649b876e97ef 0x21e2522c0b51489 0xfcc43088799282 0x13c43e8884097f7) (w 0xfc4163830c8fa3 0x220644b888097fb 0x1eb25ffc9370ed1 0xb841864c018c4e)) (q (w 0x1b841ac8a0e9807 0x1c9a602c6f90e06 0x1f0c0024c078e76 0xdbc14487c68f87) (w 0x1d7c3d64c0986e2 0x17dc2d14c0b8e6e 0x1455688028b47 0x21a606c143155b))) (q (q (w 0x4e42c547ef8fde 0x191433d4c0f8a7e 0x2d243b54c118f66 0x2b1e0ec8ac69827) (w 0x295a5cac3371729 0x11f46054a578702 0x2a5e1b98a969817 0x2b82530c38114c1)) (q (w 0x15345af4ae18da6 0x291e2338a4696bf 0x1f5a4bfc72f12fd 0xe1441247d78202) (w 0x118e1ab8462904b 0x123e7c7cf0009 0x1f3400247c98f92 0x1f363e98024800b)))))) (q (q (q (q (q (w 0x923e9c7d90049 0x1fb404340258faa 0x1f663f480868fab 0x292043c7f1010d) (w 0x1fe405247e98fea 0x2963fb80a48fdb 0x3323f8c7ff0199 0x1fec06647f58ffa)) (q (w 0x8064148200819b 0x9b23fbc83704d9 0x22e4278426d906a 0x143645e850c89e3) (w 0x170a2a4c8bf0a91 0x23642e147f991b6 0x1fee47c86848b87 0x1aba342c8fb0d09))) (q (q (w 0x23fc35747fd9202 0x1ffe48e87188d5f 0x1c62414c91f0e31 0x248c39847199242) (w 0x20de4948730906b 0x332398c9250e61 0x250410040cd9282 0x9b64a0826c8403)) (q (w 0x1aba2e1c9410b85 0x245445546af9282 0x22e648a89129157 0x2923e9c9150fa5) (w 0x24543fb40a5922a 0x22b647a88ac8fef 0x1fb245ec8f511a9 0x23d43f847ed91ea)))) (q (q (q (w 0x1fe647a87f88fe3 0x1f3243dc93510f5 0x24d43ff47cd926a 0x22a649588a88fff) (w 0x1fd2012c92b0049 0x24ac41447f59256 0x217e44b885e9053 0x205a426c8971099)) (q (w 0x24b43ec4817925a 0x1f8e49787e28fb3 0x22ca3e1c92f0f85 0x249c4504897925e) (w 0x201649388049143 0x152241ec9271079 0x249c3fd4549924e 0x1cc649387308ff7))) (q (q (w 0x123e4c9090f91 0x239c043400591ce 0x13c647384f0810f 0x207a3f3c8890fcd) (w 0x2224419481f9112 0x210644488409067 0x1f3a443c889110d 0xdc56947cf9112)) (q (w 0x22ce3ab8b5e9113 0x2aa245fc72f181d 0x107c41248d58e8e 0x1f060f887c0904b) (w 0x3203dc03300f5 0x6bc00648d98716 0x239e1b583be91b7 0x15f247ac36b0781))))) (q (q (q (q (w 0x1c842bd48f98e4a 0x23fe1c5840c91f7 0x153c0a381ab01c1 0xe3450f4147871a) (w 0x11f43af84069203 0x236c2044909870a 0x14642be48db8ec6 0xdc43e349138a3a)) (q (w 0x1d8c523491586de 0xe3446c491d8352 0x6bc31f85d691b3 0x1294187491f8ec6) (w 0x175a490c41307fe 0x261443749238ec6 0xdac47a8395124b 0xe345ec84f8924f))) (q (q (w 0xb7c42784f89253 0x2cd40a68bec9257 0x119c20983df096a 0x24be37486ba925b) (w 0x24d61a486bf141d 0x5724a0c7210af1 0xfc250fc20901ae 0xa9416583bf0e0a)) (q (w 0x1cb41df4a4786e6 0x16c29787ec9553 0x2b4e04483628fdb 0x2d7e44788151601) (w 0x2b940b64bd9892a 0x303e026849b17db 0x2f6422189570696 0x157c2fa88ba92af)))) (q (q (q (w 0xfc42e0870f0e9e 0x1f3c5a282cb07de 0x170609880f506e6 0xb024e1c9c309ad) (w 0x17025ecc2a304fe 0xb0a2e0cb4508aa 0xd065a282a50682 0x305638188471221)) (q (w 0x159260bc34f0e05 0x21b454b4c19898a 0xa8c5a24c1b82d2 0x21e41df8a47183b) (w 0x11c02083731346 0x3086165899a983f 0x73c151805b133d 0x21e441083bf148e))) (q (q (w 0xdcc405880d1346 0x308e2df87c4933f 0x3072612c455148d 0xa1c3e64c1d854a) (w 0x3fc02f84c5008a 0x309e0268adc8f9b 0x30a64b98c1d1551 0x17ac60e8ba7077d)) (q (w 0x59c02080471852 0x13e25d3c0f502da 0x1e143aa87570db6 0x2d7c5874c298f02) (w 0x110c5afc0f5044a 0x25b44a5896712a2 0x20660cd88189857 0x30741df4c2d8546)))))))) (q (q (q (q (q (q (q (w 0x11643968373152e 0x17ac4078b18985f 0x21ec4464b19844e 0xd2c24983f31863) (w 0x29429986369867 0x1fbc4708047045e 0x67402b881d145e 0x30cc0ca85bf03ca)) (q (w 0x30ce3a681b90696 0x2c04274855b0cc9 0x50a61ac04d0a5a 0x30de063819d1462) (w 0x1e5409881351865 0x2cdc396874d152e 0x30ce2218a4706e6 0x2c7261ac2331869))) (q (q (w 0x268c44887811866 0x25e444589ef10f2 0x214c16a4c398886 0x30f63558c3b800a) (w 0xeaa61fc52b141d 0x2042620c383021a 0xa3c1d44c439156 0x189c33d4c458702)) (q (w 0x312658a84e8988f 0x2702625c0fb0729 0x32626c88d130a 0x1e0a627c11f021a) (w 0xec40f48723060e 0x295c2198c4f0756 0x12341f38c2b18a3 0x30ae4ba895f0766)))) (q (q (q (w 0x2d1438282cd07e1 0x5b40208047183e 0x268c52383731612 0x314e11988790886) (w 0x3741c080310019 0xeac1d881e303d2 0x1ebc4b88c5301c6 0x10d461c8c3312ee)) (q (w 0x27bc43c89a31122 0x25e444788151116 0x3d44ab4c338886 0x256c6198951044a) (w 0x25b44ba895f1856 0xecc24683e71296 0xd5c249495792ce 0x30ce4c2888d1857))) (q (q (w 0x110c4ab80fb136e 0x255e4b6894b12ce 0x1b941df89e10f25 0x263a61cc72d054a) (w 0x27dc3814c538dc2 0x315e2a1855e98ab 0x2e9e32a8227174d 0xd361a6805b05f9)) (q (w 0x23d4382899d07e5 0x16c02f82cd168a 0x218443c82fd05ee 0x3cc1c8886710ba) (w 0x4c4066439186e6 0x70c0b340cd8a86 0x267629f81390abe 0x17041f6871304d9))))) (q (q (q (q (w 0x157c0208047076e 0x17ac5b881670392 0x218443c80fb044e 0x21a44dc87dd1026) (w 0xfb614283731896 0xf0c0b482b705f9 0x17063978139133a 0x5b40b380471689)) (q (w 0x316e36b895a98b3 0x13e262ecaed09f1 0xe9462fc1e900f2 0x1d5462884af18ba) (w 0xe9621487830eae 0x1b843188533141d 0x21c431589450f26 0x2e9c4bd865f0cca))) (q (q (w 0x1cb440588c111d6 0x2e9e2f582271872 0x316c1d28b1912a1 0x257c3da897112b6) (w 0x13416243a592d2 0x1c0a630c84318a3 0x21c44a287950cb2 0x9fc62c8231185e)) (q (w 0x30e43968c61050e 0x202c1a783730e9a 0x8c40524659921a 0x22ec3ea852b008e) (w 0x25143ca862b0c62 0x1fa2439c87310e2 0x30bc0b081630a66 0x1f1c4394c61952e)))) (q (q (q (w 0xfe416682cf0f9e 0x654630886f10f6 0x3e40f481e300ae 0x1cb432c80e301d2) (w 0xd3c1b9874d1872 0x131c012850c8cb3 0x22ec29585e700c6 0x4d461787f30082)) (q (w 0x1644c74025952e 0x5b440880a500ba 0xd3c02382310a66 0x30bc143802480bb) (w 0x9654b813100ba 0x2942f388f10cc9 0x1f3c02b85331176 0x5840b181e9185e))) (q (q (w 0x1b8401280e301f2 0x1e4c09882a30c56 0x27bc54b83bf0f2a 0x30e439686591346) (w 0x961a783730e9a 0x267c0b38c1f02d9 0x3d411385eb174e 0x1763a6872d06e6)) (q (w 0x18e023823102d9 0x58e3158631141d 0x4d402089c315b9 0x21dc59b8a97185e) (w 0x1cb40b187951292 0x19661b9874d1872 0x1fa4071805703d1 0x11c118853300c6)))))) (q (q (q (q (q (w 0x196640588a50cb2 0x4b431385b50b3d 0x2cdc54b879512de 0x1c6c32c89a313de) (w 0x1b0436487830e42 0x1744a880250d7a 0x257c21483a5069e 0x25dc3a6872d06e6)) (q (w 0x25a43da89710f62 0x2c0a1d2c96d1296 0x25143ca868f0cae 0x30bc62c86d710e2) (w 0xe5c13e82810512 0x202c43088c100c6 0x3ec3a6872d06e6 0xb540ce83f88caf))) (q (q (w 0x21c3f78853103a 0x204445c87028cb3 0x1fa61ac853300c6 0x18426382270fad) (w 0x30bc0b186590512 0x4d4098874d06e6 0x1cb447382a3152e 0x6c4c740618c56)) (q (w 0x261405283970a16 0x18c3f4880d1022 0x11c1ac82310a66 0xa8c31586e100c2) (w 0x239c3ca87930262 0x268c43c89ef152e 0x30e4396895b0cae 0x18607d83730e9a)))) (q (q (q (w 0x1b243ca806302c5 0x944f788130d82 0x25444308869085e 0x3ec030805d15be) (w 0x1cb43a68c39074a 0x1ec43da897712e2 0x252c4b6896906e6 0x1762168c28804b)) (q (w 0x1d5c030c6d509f1 0x4c63c280a58eaa 0x131e21483a58f02 0x219c60f87db0589) (w 0xa1456f892710c2 0xd3c263895f01f6 0x252c4b6805d12b6 0x1af43be44c78e5a))) (q (q (w 0x21e452383910caf 0xa1456f88611346 0x10a4217895f12a2 0x256c4a5834f0f02) (w 0x942638b1d00ba 0x140c45d402592d2 0x1fcc19f82f50d4a 0x157c0b385e30446)) (q (w 0x4e44ce85c115f6 0x2174542896f0a7e 0x25c44d188131372 0xfb4430886910ce) (w 0x3ec1428adf097a 0x10bc4af83e512a2 0x1744ad87810852 0x11544bb8b1d0f62))))) (q (q (q (q (w 0x94220845908ae 0xdcc4b4896d1296 0x964b389570766 0xe4645f8b0b0abd) (w 0x2b7410f82a51385 0x18c0268b010582 0x219c40988ad0fb6 0xfb607d839710d2)) (q (w 0xe42263c8a91221 0x21a446688131372 0xe4609c853f10c2 0x29fa012c02512e9) (w 0x1b8444b45c18e56 0x14bc29381628cb3 0xa041448bf28a4f 0x1b7c37d47d7846a))) (q (q (w 0x176c2f388ba8fd3 0x7a2439c7cf1023 0x205461a48f1885e 0x224c479888f1152) (w 0x26763a685c092af 0x3d44cfc5eb0abd 0x29fe4798916948f 0x1262405c8cd1015)) (q (w 0x2c0e1ab823312ae 0x2c2e071812d02d1 0x2e9e3a684490b81 0x2fce36a86cf09f1) (w 0x307e22884530fa9 0x125261ac28514b9 0x298c4db4c59944a 0x74282806694c7)))) (q (q (q (w 0x112462c4c6195f6 0x218c5804c59936e 0x4bc3f84c639596 0x1f1c3f985430332) (w 0xb2c16788b51176 0x4be07d836d059a 0xa7c632c12d07b1 0x12e42388b3498cf)) (q (w 0x22c43f04c69897e 0xbf417b8067059e 0x19402f812e98d7 0x21a41a682fd05ee) (w 0xa14565886710ba 0x31b621a8780825f 0x31be22086df0f49 0xe4a638c449161d))) (q (q (w 0x7940944c73944a 0xd940058089036e 0xc44189832b05e2 0x1a3c27c80370a36) (w 0xebc3c187550eae 0x31d621982970dae 0x25dc63bc7af12e1 0x126c224823318f3)) (q (w 0x211c6284c7b92f2 0x31f61ab8c7b111e 0x1e0a63fc2c705f5 0x25c2640c7550d9e) (w 0x16c44ab8c838cf2 0x15442e6894b12da 0x1c0c39384f90a4a 0xd5c35e87730daa))))))) (q (q (q (q (q (q (w 0x1bba642c8911172 0x4b41ec869d0676 0xb0c0b484d5053e 0x1a3c260804d09ca) (w 0x320464287830ea6 0x20541be83af01c6 0x1cec44788a9108e 0x2c02642c94b06ae)) (q (w 0x2544643c22501ea 0x31f413e8c85086a 0x256c63d888f102a 0xdf44b3896d18ea) (w 0x31d61ab894b091a 0xd924fbc9f70df5 0x25ba63dc08d0112 0x31d44b14c7d8e56))) (q (q (w 0x1304292852298eb 0x73c2b2866500ae 0x322614b83a8990b 0x322e1be842907b6) (w 0x1c9a646c293189d 0xdf4646812901aa 0xea41d5873b006a 0x2b9c57c4c8d86fa)) (q (w 0x9bc1e883d5175e 0x2be61ed837d189e 0xafc33288f31095 0xf5414f804d0a5a) (w 0x4a411385eb019e 0x1d5c27c8af912a2 0xd3c646871b0eaa 0x9f401a8c8b12b6)))) (q (q (q (w 0x1ed41d583a912e2 0x31d44b4842907b6 0x258c1be894b12da 0x25a41ab8c0e95f3) (w 0x25444b4822501ea 0x31d63c08429086a 0x25b44a58af90262 0x322e2248b5e8263)) (q (w 0x10d44b48c8d92a2 0x31d458e81310852 0x2be44b3894b12da 0x1ebc22489768263) (w 0x8cc44689710926 0xd5c4db8a63130a 0x1f1c2a18c6095f3 0x3c3ec87d50fc2))) (q (q (w 0x3441f9812b08ba 0xb2c0f481e5032a 0xbf417b8057059a 0x26e442e895100c6) (w 0x219c09788791026 0x2b7c2db886110d2 0x256c27c8285069e 0x3ec64086d70daa)) (q (w 0x252c3a6895f06da 0x1e5263ac6bd12da 0x31d43c14c8f88ba 0xf5425183d898eb) (w 0x15042ed855e9923 0x198c37a87969927 0x59c0968c90992b 0x32663ed8c50992f))))) (q (q (q (q (w 0x32761cb8c9b90ce 0x7a40f280d10255 0x9f4347851b099e 0x3ec1138951193a) (w 0x327e4a5896d12be 0x21a414f8813192d 0x79264bc397177a 0x2cd44a883d30412)) (q (w 0xc4c58c84a5095e 0xa14347895b0a36 0x327c64b4ca184fa 0x252c4af8ca101f6) (w 0x3440064c9792da 0xa6414881e903ca 0x321264fcaed00f2 0x327c4a882270bd6))) (q (q (w 0x325c19f834f12b6 0x21a43ee89b911e6 0x1dcc27c8ca1072e 0x1c8c38d87550eae) (w 0x1ec44bb836d18ea 0x2be44b487b512e2 0x252c4b1895f01f6 0x1b04404477392da)) (q (w 0x66429f812f028a 0x7242af8c93032e 0x26e4479897b02ce 0x89c2f588130fba) (w 0x256c4a88869069e 0x1dcc216842f072a 0x2be44b487b512e2 0xdb44a5896d01f6)))) (q (q (q (w 0x1744ad477392be 0xa1464c405d869e 0xe544ad87dd90ce 0x3ec1d2842d12f7) (w 0x25b402e895f06da 0x219a02ec7731296 0x195c17e4af99172 0x1f8c4b7853f18c2)) (q (w 0x2c743f58285150a 0x1124222895b12ee 0x254424984370882 0x21744468971074a) (w 0x87411782251372 0x21a443389850466 0x25a41ab89b714c6 0x25b44af80fb00ba))) (q (q (w 0x254202ec7731296 0x4c402e4657886e 0xa9a012c02512ce 0x255c24d405d907a) (w 0x25d2098c3570466 0x10b46344025804a 0x255e31889c28ee7 0xec2630c0fb18b1)) (q (w 0xa7c5e54c75852a 0x3216260803a9797 0x1e4a64bc6550b69 0x1d3422d8c998dca) (w 0x1bec2958658993f 0x18c464746598e06 0xa9c1614ca18e9a 0x7c40f987949947)))))) (q (q (q (q (q (w 0x1d340fe8c8e994b 0x150c5568144991f 0x18ac2e14aad8a7e 0x26da653c5410bb6) (w 0x19543dd4ca981f6 0x15042dc855e9957 0x8740fe8166995b 0x32946478166995f)) (q (w 0x1b5c3c14cb18e9a 0xd1422284929967 0x8742238494996b 0x32e66568636996f) (w 0x66c2f18cad0b85 0x23742fe45c38a82 0x14042b045fd8f96 0x237644b85018abe))) (q (q (w 0xf9a351c6a30df5 0x32ee1d783b106fa 0x32f61be83db0755 0x197a65fc90b0dcd) (w 0x11244bc4cc18bb6 0x1fac37188b49987 0x32371c7c30f8e 0x541614cc5823e)) (q (w 0x14042fe4cc7857a 0x332611684948bfb 0x1c0c32c85330fd5 0x332e11586648cb3) (w 0x5b2666c6d70d1d 0x307a667c047045e 0x11045b64cd18f8e 0xdf41ed83a896db)))) (q (q (q (w 0x335648a88b499a7 0x335e230845f0fd5 0x25661a7835712b1 0x3366023822302d9) (w 0x125266dc4491855 0x189c3ca4cdd8466 0x3386074898e99bf 0xb0a671c4570781)) (q (w 0xdcc1f94c6798ce 0xb1412f82c299cb 0x1d4428088ba99cf 0x19f2674c70f0e9e) (w 0x319c0b54ceb8c8a 0x33be11787d499db 0xf02146c8390519 0xaf241cc3bf183a))) (q (q (w 0x2bba678c27f0546 0x33c43e38aef8082 0x33d62a8872699e7 0x255219ec2d90679) (w 0xda41b983af052e 0x33de362876692ab 0x7d41f94cf98be6 0x22de45b85fa99f7)) (q (w 0x5aa67ec6e10f25 0x126a67fc21f026a 0x340e1aa8d01845e 0x341607182971975) (w 0x1e4a1fcc45907f1 0xa043e14d0788b2 0xfe2685c7eb1a13 0xab41e843f986e6))))) (q (q (q (q (w 0x343e14d83b09a1b 0x3312598c2971661 0xea41d883830702 0xd1422884929a23) (w 0x8742298494868b 0x78a689c345141e 0x32645074d15832a 0xa9a64cc89719ae)) (q (w 0xa3268bc087107e 0x1b9c37c428d8f7e 0xdcc09a8ce29a33 0x2bae1b98aea9a37) (w 0xfca68ec1ef02d1 0xcc26941ed83da 0x34863a389cc9a3f 0x348e193831d0579))) (q (q (w 0x1252692c5250d01 0x197a0f6c44703da 0xec2693c1ef03fa 0x189c5c64d2987ce) (w 0x344e6818d129a57 0x1572696c5430ac1 0x7a2697c937118a 0x66c6534d318a36)) (q (w 0x15541c18726994f 0x115c22a87d49a67 0x115e2f489ae88ab 0x196c1a3835912ad) (w 0x22e44798add0e06 0x24dc49c893b1152 0x2cda4abc52d0ece 0x11641b9899d13c2)))) (q (q (q (w 0x33ae3d98cea935f 0x34d60cb82170391 0x29b269bc6a71391 0x3269cc5330462) (w 0x279a69dc3830702 0x22ac46349e786ae 0xe0414d800c9a7b 0xeac1d88d3f8706)) (q (w 0x286650c865a9a83 0x2cea6a1c8bd10e9 0x1daa6a2c6c7069e 0x351e2a085e11a5e) (w 0x1a940ce881f1175 0x31c40fc3f107e6 0x230c0b44d4987e6 0x352e4dd8a529187))) (q (q (w 0x130c5074d4d9952 0xe4a6a7c5651926 0x27e437c4d519376 0x18b43c84d538ed2) (w 0x20544774d558e56 0x35664fc86fa9aaf 0x280c3b84d5b9556 0x28de51b88be9abb)) (q (w 0x357e1ba83770f85 0x4de09b81331335 0x35861c383890019 0xf526b1c2e904f5) (w 0x2ae26b2c37d07ba 0x2ae61e883d3055e 0x1e4a6b3c3df175e 0x3c40b64d698e22))))))))) (q (q (q (q (q (q (q (q (w 0x145c4a040418082 0x3640ae40f191f6 0x35b610181569ad7 0x7dc03487e30fd5) (w 0xe5a034c1c9039e 0xa246854d6f94d2 0x29ae1c28a6a9a17 0x1e664c289930f31)) (q (w 0x35c61b5844f0781 0x22fa6b9c27505d9 0x10226a1cb371a86 0x21526bac38d034a) (w 0x5c6b748558716 0x8c57d4017802a 0x20344c28993072e 0x5e07b801702da))) (q (q (w 0x2fb26b7c3331ae5 0x3dc52e849b002a 0x12545128ca8802b 0x35de4d587689ae7) (w 0x2dc26bcc8b91121 0x201c0a14b718466 0xf0c1df87c903f6 0x35ee11084948f93)) (q (w 0x10540d94d7d889a 0x1bfa6bfc40f080e 0x323b6c76d13f2 0x1a343c14d8189a2) (w 0x1d543934d838afa 0x361e39285789b0b 0x2f524d0c9a10935 0x36026c4c12d0c4e)))) (q (q (q (w 0xeb45a983830702 0xa4414c800c96a7 0x36361ab8c509b17 0x29fe3328a7f0e05) (w 0x59a6c7c9a50931 0x29fa405c58b1016 0x29fe2f5852d045a 0x249a6c8c3571569)) (q (w 0xd3c6284d9381f6 0x365e4c988ce9b2b 0x21b61e1886d02d1 0x12626ccc7550efd) (w 0x28941ca4d9b8466 0x8b4080849b1b3b 0x368629687009b3f 0x269624c89a511e9))) (q (q (w 0x368e2c5870f0b81 0x337444588cd13de 0x369e0798b049b4b 0x162a631c0fb18c5) (w 0x36a609c8b370e2e 0x15e261fc533187d 0xb40c74dab8c0a 0x283a6d6c11b0af6)) (q (w 0x152c2bb4daf8e96 0x32606481409b63 0x36ba6d9c53f0b11 0x27f42ae4daf8e92) (w 0x1f643f0806693fb 0x22f44a28da29b6b 0x126a6d1c87510e2 0x23d26dbc8f7132e))))) (q (q (q (q (w 0x14b43314a119422 0x1cec15683d89b73 0x2fbc1e94dbb870e 0x36f62ec876a97df) (w 0x1761618ce700b9 0x36fe08e829716a5 0x196a2c4c8d10b11 0x370e3b38dc19266)) (q (w 0x36326e2c0bf0281 0x34f42744dc784fa 0x12226e4c5651a7b 0x5aa6e5c79d0676) (w 0x2e326e6c49515ca 0x27fc3b54dcf93de 0x14fc2f48b589ba3 0xe6c604839496b3))) (q (q (w 0x1b943708a0e9ba7 0x375e3a187689bab 0x24d61a48935141e 0x27426ebc6bf1bad) (w 0x2a543b58c4b0e1e 0x23145f349d181f6 0x274449e893710d6 0x2ce43b849d181f6)) (q (w 0x80c1038bee9673 0x2454073839497df 0x37663f587d50f86 0xe6c1c980f71229) (w 0x38c2ec85789bb7 0x2cb6596839a9bbb 0x2ce26efc0f3044a 0x18a45074de1869e)))) (q (q (q (w 0x162432d46298c5e 0xd5411a849a8b13 0x112c11a8a0e8c5f 0x378e249849b1afa) (w 0x17742f68743132e 0x1c0c59c8b3b1232 0xefc15983929bcb 0x141c2ee88b49bcf)) (q (w 0x1daa6f4c76b0ed2 0x37b62ee8deb8e8a 0x124a6f7c9a91089 0x265c43588771bce) (w 0x24f43b54de786d6 0x357c1e14df19bce 0x1c0c26384e89be7 0x37d62f08a0e898f))) (q (q (w 0x37de07480f90f85 0x28541e24df982d2 0x27dc3c94a158586 0x37ee0918a0a93ef) (w 0x37f63ca8a170cbd 0x8cc6ffc5e90cbd 0x380e26285609c03 0x37761ca8ddd0ed5)) (q (w 0x381615282a31335 0x22da703c93f19b9 0x1e4c2dc85070d42 0x2514555876b171a) (w 0x21bc43880f31352 0x1d0409c8b37124e 0x34aa704c36b0e5a 0x29445a74d2b93de)))))) (q (q (q (q (q (w 0x29464d489930bd2 0x1da2705c2330935 0xcc2706c7430d86 0x1cdc25c84b717de) (w 0x187427c4bef88e6 0x384611f808e9c1f 0x3842707c6091c1d 0x3ac1ca4e11849e)) (q (w 0x28c0ff87d49c27 0x28e18d86650cbe 0x385637684750f49 0x196a6b3c73b1acd) (w 0x1da270bc5df0c56 0x17946f54e198e22 0x38563998e149bd7 0x196a70dc0e30731))) (q (q (w 0x10c44e34e1d8a5a 0x38865a487669c3f 0xebc1d6842507cd 0x155406885d69c47) (w 0xe0c1f08a288aab 0x28ee1498a3a9453 0x33d2579c52115e5 0x9ea67ac75d0e6a)) (q (w 0x13e219cc3350672 0xf5c1e74e258ec6 0xf5e4fe865a879f 0x2c424fec37f1515) (w 0x1d045bc4a8b8712 0x2de62f88dd09623 0x304a713c5f7176d 0x21a44c489b9126e)))) (q (q (q (w 0x38a62f4876a9827 0x38ae0c680290321 0xf52716c0510321 0x38c61c38e2f855a) (w 0x1942719c38507a5 0x1d743d34e3588e2 0x169c5024e378c82 0x22d416987d4940b)) (q (w 0x38e6021816c85a7 0x8240ac4e3b81ee 0x38fe1198b009c7b 0x10a44b3844912d1) (w 0x1dc0f04e41883a 0x1d3c1f94e438226 0x1fbc40e8a0f033a 0x98418b899a903b))) (q (q (w 0x391611a848f07e2 0x196a723c4310761 0x26a447987670dee 0x370a724c943128e) (w 0x39246aa86f50de6 0xbb237ac7410c5a 0xcd41764e498d66 0x39362138cbc9c97)) (q (w 0x1d641bf841d0811 0x17dc464855e9c9f 0x106c1d548c981ea 0x394e36f86fe9ca3) (w 0x355272ac4591339 0x25143b3865b0de2 0x18b43a0893711de 0x35c71e4e578bd2))))) (q (q (q (q (w 0x38f63638aaa81af 0x15f272cc06f03c9 0x1dc272dc54f019e 0x89c2f886651266) (w 0x24060d289009267 0x2ea64c989a91751 0x24ca72ec6030bad 0x19a405d4e5f8a5a)) (q (w 0x155c39346698cda 0x398601b84d28cdb 0x398e1ea820f07a1 0x399620f81a503cd) (w 0x198a042c08505a9 0x8d43324e678a5e 0x18743c2452f8a5e 0x26a44e24e69885e))) (q (q (w 0x34f669e855c938b 0x2fc65d78bf1011d 0x1dfa735c86b11ed 0xe141e84e6d8d9e) (w 0x4840064e6f88ce 0x39ce36b83129ce3 0x1bfa73ac10f12a1 0x103237fc0a1013e)) (q (w 0x1c27b88db1c96 0x6be0d7838d0016 0x11a4206827105d9 0x103c1048d7e91b7) (w 0x25b42a5896e8413 0x392e28785389aff 0x274273bc88f0931 0x2bc0284e798bd2)))) (q (q (q (w 0x1c0a73dc18d031e 0x2b940b34af995f2 0x2dce5b988e69cfb 0x41273fc6d30efd) (w 0xb8c2064e818026 0xf4071818e9d07 0x208c1c94e85825a 0x2cdc43b87189d0f)) (q (w 0x3a2e11a87d49d13 0x3a36249849b088a 0x78c03a81a50019 0x1a3a747c41f03d2) (w 0xa446014e918062 0x1ee28d807a9807 0x51a749c7611c49 0x1d6c49741478216))) (q (q (w 0x2a2e39e8a8a925f 0x358a48fc553123d 0x1cf45864d638716 0x6be3b181ae961b) (w 0x332601c6d11805 0x1d4465340cd86ee 0x351e3a28d46994f 0x1fb2495c38b1255)) (q (w 0x1d442e147ed8456 0x36a63978da88b87 0x36924bec72f12f9 0xdac1f64da58c5a) (w 0x24d61ad893487db 0xd861b0808b06cd 0x157449d88f3179d 0x1cac3168937118a))))))) (q (q (q (q (q (q (w 0x1dac49888cd0a7e 0x13e21b3c5e90e82 0x152c5024bcf8eba 0x33607480cc940b) (w 0x32626d2c72b1b49 0x18143be4c998e5a 0x6a44914e95963a 0x1d84359840e9d2f)) (q (w 0x40429f8b7e9d33 0x1cb46b84e9b8bd6 0x3a76349859a9ae3 0x3a7e39187250f46) (w 0x19ea5e4cbc90471 0xf4a750c6450b56 0xa043e34ea387be 0x4547284ea58512))) (q (q (w 0x9ec19a84889ca3 0x2cf2753ce6307a2 0x37f2754c5f70a7e 0x3aae2f8822d0c5a) (w 0x222a756c5ed0ee1 0x5126e7ccdd1b9e 0x2e42757c7ef100e 0x2e46084841b049a)) (q (w 0x19145ddc5531775 0x19fc0598a6e9d63 0x2c45d94eb38c8a 0x2ece25f84b9065e) (w 0x1022427c6b3109d 0x3ade3b18eb58352 0x1d1c5c789bb0edd 0x23fe3b088fe9d73)))) (q (q (q (w 0x38825a0c9931681 0xb1275dc9931352 0xb9c2034ebd909a 0xeba234c76108d2) (w 0x6a40f24ebf8526 0x3b0e17488fe9d83 0x387a762c9151bd1 0x134447c4e1f852e)) (q (w 0x185458e87809d8f 0x3b2e41d82a69d93 0x157a766c0e918ad 0x23645414ecf81f6) (w 0x2a0e20f81a90ec6 0x10dc36b87570f05 0x3b4e07e89149da3 0xe52311c4f50c45))) (q (q (w 0x3b564c289a9152a 0x2aa25d2c4f51749 0x12c5ae4aa988b2 0x3b5e382876896bb) (w 0x1e02510ca21075d 0x13e276cc77f0a3a 0x144c29b4edb8db2 0x1b6c36984f89dbb)) (q (w 0xcec18386ba9dbf 0x82c412848b0672 0x292454488ff0ec2 0xe2c03c806f09f2) (w 0xb7c0048a83083e 0x23fe1b58b368673 0x170276dc6d11db5 0x1b645784ee18e82))))) (q (q (q (q (w 0xf2450f4af18522 0x23c058818b0326 0xcbe1058a45065e 0x3b8e1488edb0621) (w 0x24aa772c7591411 0x2a0c20f80790672 0x2a0c16f8ee30012 0x252a19cc41f0012)) (q (w 0x3bc3e1492b81f6 0x2e5e5cb87949507 0x187a431c86302cd 0x5c41e84ee38a3e) (w 0x3b9e39d82ad1b76 0x36ec1e8817502b1 0x5d639d82ad0016 0x276e3a089db1855))) (q (q (w 0xef61e2870b0779 0x4aa1e2ca251331 0x3ba6004800b02e2 0x21ba775c60909f1) (w 0x26ac5554eed90f6 0xa1417b4eef956a 0xd445074ef18696 0x3bce05f83c286a3)) (q (w 0x1da277ac355092d 0x48c7264ef79352 0x2aa61b98aa89c9b 0x1fca77cc68b0af9) (w 0xa5c5b74efb846a 0x3bfe20e83aa9dfb 0xeaa583c73d160d 0xe6a780c37d07ba)))) (q (q (q (w 0xf741d64f03850a 0x30245654f0586fa 0x2dde1138b769813 0x3b2e3e186e51d95) (w 0x3bc2783cd790e01 0x31342494f098d92 0x16f44c74f0b943a 0x39c7524f0d8d8a)) (q (w 0x9d41584f0f9bd2 0x3c4e54c87669e23 0x2ca278ac27d1341 0x3a9445a4f1786fe) (w 0x3c6e6db8db89e33 0x3c7e1198f1d86ae 0xe6a790c1151e01 0xf845954ed39da6))) (q (q (w 0x236e46d84089657 0xf0a791c6c70ed1 0x17e43b84f259c0a 0x10c47904f278d8a) (w 0x3cae2578d409e53 0x3cb608f807503cd 0x3ab2797c6c50ee1 0x4e46c94f318d8a)) (q (w 0x332e2998cca9b27 0x3c82799c101136d 0x10843c14f35886a 0x3ce6261855c9e6f) (w 0x368a783cf070931 0xe141ea4da38c5a 0x3cf622484949e77 0x3cfe21187bb1411)))))) (q (q (q (q (q (w 0x18647a0c60709f1 0x197c27e86629e87 0x254430d897489fb 0x31cc24d4f4592da) (w 0x3c1a7a3c70b18e7 0x3c7c296878d0f12 0x35823c6c3570466 0x3b3a7a4c579006e)) (q (w 0x230e38480fb1186 0x1c2c0798d9d13cd 0x3d2e3c689709b3b 0x3a1e3858e870589) (w 0x25d430a8d9d12a1 0xe145aa4f4b9e96 0x94615829f16ab 0x5a409683570586))) (q (q (w 0x85440987db111e 0x2d9c43488671312 0x25b407d804d1896 0x57c38587290b4e) (w 0x25bc3c689711e96 0x3d3639689630e56 0x32cc1e88c811add 0x1d641c28423080e)) (q (w 0x30ac4a889670882 0xfa43948d9d19b6 0x258c0af848d071e 0x312c4c4888f0e5a) (w 0x13e27a7cf4b0e16 0x3d4e3ab8f518996 0xe1c3938f558eaa 0x12227abc037001a)))) (q (q (q (w 0xf4c157864713da 0xe240a98a8b17aa 0x35fc50285771eae 0x258c7a68f4f12da) (w 0x1ca44b8896f07d2 0x1cb43c3815f071e 0x3d2c3c6848d0e56 0x1784689464792ea)) (q (w 0x24dc5e28dd719f2 0x1c2c6258989111e 0x259a545c6470e0a 0xf443b0844107e6) (w 0x13e41c382ad0e4e 0x1344265810f001a 0x1c2c3948db10af2 0x16dc2de854b0e0a))) (q (q (w 0x1fcc4a888df0bf6 0xe3c1f4821d044a 0x1cb44b1815f091a 0x1e344b885a70ab2) (w 0x218443c872b12de 0x26244478d03068a 0x11040968e329a27 0x316424a816512ce)) (q (w 0xe3c1f487291a26 0x1cb44b1815f091a 0x262444788691026 0x15e2689c70b072a) (w 0x1346898e3381c6 0x152c3238aab0a0e 0x25bc3c689710b4e 0x38cc1ca4d138e56))))) (q (q (q (q (w 0x344c5e24e338e16 0x191c7198989126e 0x1e344b885a70a96 0x2762689c72b12de) (w 0x1dac4a8893d01e6 0x344c2ec860f1e97 0x25c432387050e16 0x2a2c4b646478f1a)) (q (w 0x28427346478c8e 0x20cc44f823b09ae 0x7bc6eb88bb112e 0x191c0268b0102d2) (w 0x2d3c45688130e56 0x1c2407d88691372 0x2aac28387050b46 0x262449b8bc50bc2))) (q (q (w 0x5123c6c70b1896 0x20ce063819d1462 0x1f7c4268c6702d1 0x23c05581e89463) (w 0x39bc1ec8ee9095a 0x187459a8d6f05da 0x2b2448e81a109f2 0xe143ac84070656)) (q (w 0x2c12256c467082e 0x254452388cb0fbe 0xe3c3848729095a 0x25b43c6897501f6) (w 0x1cb44b1864712d2 0x3b3c2ec8c80895b 0xa141cb88691372 0x119c2568bdb12b6)))) (q (q (q (w 0x25a4384870b082e 0x3ec39689630c8e 0x12b64b6878d12ea 0xcfc1428c9b15bd) (w 0x947088950923b 0xd744b685d90bd6 0x1342968d3c9517 0x9f436b868f0982)) (q (w 0x3b3c465886b072e 0x259c48e895b1516 0x57c384870b095a 0x25d407d864712d2) (w 0x39fa256c96d0f1a 0x180427c891d8eaa 0x10b4545cc290c22 0x25c44bd87b51593))) (q (q (w 0x25a4385833f095a 0x1e344ba80fb0c8e 0xd3c3ee44ad92da 0x25ee14283970fbb) (w 0x256a689c0fb0e16 0x25a43da8d131592 0x2b263c689750c8e 0x54c12784b11485)) (q (w 0x1c8c3ac800d004a 0x1a3c65982990522 0x17642608c290dae 0x291c7678afb12a2) (w 0x1ca41cb88691372 0x25bc0af87090e16 0x3ec39689630e56 0x25d42168ac912e2)))))))) (q (q (q (q (q (q (q (w 0x191c4b4896d0f1a 0xcc57984d2948f 0x1b5c34783131593 0x25a42168a4704fa) (w 0x25b43c689750c8e 0x25ec4ad44ad895a 0x1c2c4b680fb095a 0x1e362a88e96895b)) (q (w 0xb024bdc5d90f05 0x291e14f88670fb6 0x2d9a689c81302d1 0xe4a737c70b044e) (w 0x256c096828513ae 0x43c0068af11b76 0x13473789510242 0x15f42d380e312e2))) (q (q (w 0x275e265870b0aee 0x275c2ec86191e95 0x1d843b1897509f2 0x119c1c287270eb2) (w 0x25a4382870b0e52 0x1cb44b1896f0c8e 0x1cac25685591afe 0x39fe1a78e8693af)) (q (w 0x2544582c8131609 0x341cb810f10d2 0x1a3c071803504fa 0x13e42658af10afa) (w 0x1b5c6598c810eae 0x39fa774c70b085a 0x134774895b050a 0x15646bf864712d2)))) (q (q (q (w 0x1df273fc72b095a 0x36c4265868714ea 0x39fc4b885a70f6a 0x25bc3238969095a) (w 0x2c144344e7f8e56 0x3d144b880f3072a 0x1c2c4ba8e7f0c1a 0xf4a582c4ad0ab2)) (q (w 0x325273fc4b1094e 0x283c4f788f3043e 0x1b94498893b06b2 0x17743c4878b0dc2) (w 0x354c5558b3b0bda 0x134395870512ae 0x39d400649578a5a 0x38c14882991cde))) (q (q (w 0xe4a64ac57d0d1e 0x21ac4d489b71e1e 0x130427488af114e 0x255c35e86bf192a) (w 0x1c2c2968d4512b6 0x275c4b38b050e0a 0x1cac2ac8d7f009a 0x116c68b4957895a)) (q (w 0xb0c313879708ba 0x1bc437b867919ce 0x206a37bc5250a62 0x13e46b0800d055a) (w 0x169c4fd8abb02a6 0x2dd42378c649a2f 0x358437b8215137e 0x345c26a869909c6))))) (q (q (q (q (w 0x1da4363895b0d16 0x25a4382870b0e52 0x13439689630c8e 0x36c426584d10982) (w 0x21844f7857901c6 0x219c3ed8869115a 0x169c7198989126e 0x2c144b7895712e2)) (q (w 0x15646bf89d712ce 0x309a323c4ad0e56 0x183c44f897109ae 0x39c14089510f86) (w 0x26dc1c980f701e6 0x24f449b886b1152 0x12b4395870b14a6 0x17644eb8967160a))) (q (q (w 0x21941c944ad8c8e 0x1bde3848ece8c8f 0x15e2432c38513d9 0x12fa4abc577006e) (w 0x3a4c39349d7885e 0x282c4a84b058996 0x2c225bac0e301e6 0x2f0427c4c6581f6)) (q (w 0x484266857e9a2f 0x3b3e551859e9cdf 0x77c0f485cb036d 0x1d7c1c58b829dd3) (w 0x1ae635c827a9e1f 0x18f27a5c42d144d 0x327a6c6650b72 0x15b43474f4f871a)))) (q (q (q (w 0x1c0463784929eaf 0x219c4c488b9111e 0x26144d48ddc98df 0x15fa7acc7050e16) (w 0x10dc5134f5b8bb2 0x3d7e02682c29ebb 0x283a7b0ca0f064a 0x2fcc52a4f63863e)) (q (w 0xa141a58e869ecb 0x3da61a98e0a9ecf 0x1e9a7b5c26f0561 0x3db63a98781093a) (w 0x3d967b6864b1ec9 0x10227b6c7310fa9 0x310c6134f6f81ae 0x1342c2858302d6))) (q (q (w 0x310e35e8d528b0b 0x253e4b58615129d 0x292a4b5c70b16ed 0x12b44bb4b7797de) (w 0x354e2a684f897df 0x8cc4b785851e3d 0x14b46248e0a8b0b 0x1304624c04d06ae)) (q (w 0x25ac0718f450afa 0x1c2c2c2854b16ce 0x13411987650ab2 0x32ca2c2c96912e2) (w 0x9f43474f1f886e 0x13047b9c6bd1ee3 0xd5c6248acd1e8e 0x25d44b482330e0a)))))) (q (q (q (q (q (w 0x1c9a2c2c58512e2 0x270c2724acd870a 0x2b363af8acc9893 0x2dc27bac2e3125d) (w 0x25c44b6870b009a 0x259a2c2c58512d2 0x6541fe89c117f6 0x1904459895b0882)) (q (w 0x1e045f986d71c6e 0x1c2c394860d131a 0xff63d787530e0a 0x2544635842312cd) (w 0xbf4248801d0386 0x38dc4ad8441050a 0x2fcc36b83570b6e 0x333c57d85010d7a))) (q (q (w 0x2e742ec878114aa 0x1ebc3a987090e52 0x21a44dc881301f6 0x2624447886710ba) (w 0x1c2c1fe896d1896 0x762c28bef12d2 0x70e308860109f1 0x1bec0f680e70dc5)) (q (w 0x21ac45c8967072a 0x190474b8879132e 0x14a429885b70a9a 0x13e4498893d1272) (w 0x1b6436887691676 0x183c382870b0d7a 0x161c19289c2931b 0x5a427282c31856)))) (q (q (q (w 0x204c45687db111e 0x219c4c4822f043a 0x1c2c1ca8b6710d2 0x2dd257dc04d06ae) (w 0x25b44b78d7f0b4e 0x28361568a0c96e3 0x3584393854f001a 0x2dc42c0872f12c6)) (q (w 0x1a3c26084d115f6 0x3a1c13e815f0e52 0x2bee4b68357009a 0x2dc63ad875d1ea1) (w 0xa044c68afb0d1e 0x3a1c4ad827d0512 0x36744a8804d1ece 0xe3c1f4896d06ae))) (q (q (w 0x25d42c28bef02be 0x3d822c2c969003a 0x30ac6eb849b03e2 0x2e742f085f306ae) (w 0x24dc44788670fb6 0x3ec4098ccf1312 0x16143858c4b10d2 0x764b4801d12ea)) (q (w 0x13e22c2c38514f1 0x26363c08ed90c0a 0xa141a78c9b1381 0x1ba44c6842d12b6) (w 0x1c2c3d887531496 0x25dc00e872f12c6 0x1864737498d895a 0x5a42c38c2694f3))))) (q (q (q (q (w 0xe544348813115a 0x354a57dc04d0e16 0x3d0c5be85790996 0x35847ab872696eb) (w 0x77c0f180750606 0x1eb43278207041a 0x13dc36886e9125e 0x10ac57d80e316ea)) (q (w 0x25ac6a2895112b6 0x258c23987050e52 0x12b44bb896f0e5e 0x14b4026815f0b66) (w 0x38c57d4b7592e2 0x1d6c3ae84f901e2 0x25c45ba84ad12ee 0x25d40af85b312de))) (q (q (w 0x263600e896f131a 0x281c57dc60517e5 0x281e3a987b10f02 0x10bc5bac96b12a1) (w 0x31ac5048b7498d7 0x12b44bb87b10ea6 0x27ec585857a9413 0x309c27484d50982)) (q (w 0x1ca47ac880d114e 0x2c2e296804d0a96 0x3406e8e1103c5 0xb7417084d10ae6) (w 0x25dc368892f192a 0x32525bac42b095a 0x270a635c4cb0db2 0xfdc1f98c270642)))) (q (q (q (w 0x8c410f8879115a 0xe545b3886110d2 0x87e02687050e16 0x26a43e38dd71bd1) (w 0x13a400688a704ba 0x39c47c84c109a2 0x259c10f80e301ee 0x175c74b8195034e)) (q (w 0x2dd463584f90c96 0x25442c084ad12ee 0x1c146a2895b12d6 0x28244ba8b0b0a5a) (w 0x1ca42a58727009a 0x21ac55b868e843f 0x1dac27c893d0da2 0x176430c86070ae2))) (q (q (w 0x25ac4a8870b043e 0x14b43828d4512b6 0x13450489751616 0x25c400e896d131a) (w 0x256c30c8c6a843f 0x13e44b58d4512a2 0x14b410f875b0eba 0x152c25689770e0a)) (q (w 0x26340268a0912ea 0x87e00e897112da 0x1e044b5c42f12a1 0x2e742ec85eb131b) (w 0x17a45bf4a098f62 0x1c24385875312ea 0x189c2ce896e956f 0x309c32d84d50b0e))))))) (q (q (q (q (q (q (w 0x4b445588ef0a5a 0x2d3c46188c7118a 0x13450489750bd2 0x156407d8ab70b6a) (w 0x1c244bb8971043e 0x87e00e84ad02be 0x292a2dac7b114e5 0x1b5452a48c38dd2)) (q (w 0x2dfa55bc61714e7 0x10bc7644b0b8bee 0x259c1a7812e96eb 0x1af436b841712b6) (w 0x17642f18a550f02 0x12b44bb8753173a 0x25b45ba895101f6 0x25dc4ba87b307fa))) (q (q (w 0x3d246d8412f895a 0x18342a585a70e4e 0x29ce3088a72895b 0x23c0aa869507b1) (w 0x4bc00e4b758a6a 0xabc047412f843e 0x1c243858b0a98d7 0x1a0429a808e992b)) (q (w 0x10540db4d538c16 0x23c03881e903c2 0x35822b5c54f0ad6 0x15ac393857d0242) (w 0x15ae30582531aa6 0x226419f8ce70f7d 0xbc04784c90cd2 0x358447c800f0052)))) (q (q (q (w 0x4cc272869507b2 0x1340b4812d0b0e 0x1cbc4b187291aa6 0x26fc4b6860b09f6) (w 0x219c40988ad0fb6 0x2544079839510d2 0x192427c8f510ad6 0x292c70a87a70dd2)) (q (w 0x11cc71b896d0e16 0x1ecc394872f12c6 0xa041a381368053 0x14c416082c30512) (w 0x161c1ec84e7053e 0x22b43ed8169025a 0x13443488671026 0x182c2be80e3136e))) (q (q (w 0x1d6c4b384f91ea2 0xa439187210ebe 0x1cbc4b184731c6e 0xa64b687b30e52) (w 0x11dc0ab80d90e4d 0x28cc3d98a8508e6 0x36c21a3c5a70c8a 0x1d7427c8f510c16)) (q (w 0x35fc2d383470eb6 0x1ca44b6802912de 0x16c4340402982be 0x23c27c86130a6a) (w 0x38543748951137e 0x1e9c3d28649192a 0x57c3948a851c6e 0xa407d85590f66))))) (q (q (q (q (w 0x13e42a885d6868f 0x15ae3228ceb0a6a 0x6542b585d90ded 0x26e43d183f30dd2) (w 0x2184434864510f2 0x26fc39789b712de 0x11d4537896312ce 0xd1c220847308da)) (q (w 0x1ecc382870b0e52 0x1a721a3c02901f6 0x1e7c29a84d918d6 0x16c433d86810c92) (w 0x32542ec895104a6 0x25bc3978bb712c6 0x15643d9815f0e52 0x26e43ad875d09f2))) (q (q (w 0x1d7c4b389b710d2 0x2fbc01480fb068e 0x15ae097801d043e 0x5a413e83bb0581) (w 0x2dd4026868f12c6 0x1ca467585130a1e 0x19143d486ed137e 0x17645bf43bb8f66)) (q (w 0x1c2c2b583bb0b0f 0x1d7427c87230e12 0x1f6c43488130eb6 0x1d7c4b389b710ce) (w 0x2fbc01480fb068e 0xeee097801d043e 0x26fc29a85870cf9 0xeec3d0847514de)))) (q (q (q (w 0xd1c3ad875d09f2 0x1c24385802901f6 0x87c5f787b3025e 0x1d6c461401d803a) (w 0x4be2a987268053 0x1c9a10fc4230811 0x1d6c39343479ac2 0x15ae367868e8777)) (q (w 0x1a722c3c1f51065 0x43c73846698dd2 0x1e7e37484f88def 0x1e863a987af0f45) (w 0x1d74537853509f1 0x1ecc3d187a90eb6 0x35845fb800c8f7f 0x307c0778ea49067))) (q (q (w 0x30ac31783950726 0x2266385889110ce 0x256a461cb8b1049 0x108c21b89671986) (w 0x3d140dd8660937f 0xfcc71983950bb2 0x224c43c898511e6 0x112466d888b111a)) (q (w 0x21942cf89670c4e 0x1c2c39485590a96 0x1cac4b781510e0a 0x14b43b2801d1296) (w 0xa04077887290cb 0xe4c1ca865b0512 0x2234449898511e6 0x1e243c586e11856)))))) (q (q (q (q (q (w 0x1e2644c88b91b42 0x1c2c296886512da 0x21961ab897712e2 0x16a44b6852d0f11) (w 0x744a5870b10ca 0x25dc4b8872b12de 0x36823c4c96906ae 0x22344878c2b0f16)) (q (w 0x35fc7ac486586ae 0x26a45e285e912da 0x25dc4b8872b10ca 0x17a44d48bc490e7) (w 0x21cc2d4896d10ca 0x1cac4b7801d1296 0x2542432c97712e2 0x17c42bc8873822e))) (q (q (w 0x21944ba48998bb2 0x36c23c4c9690f12 0x219630684ad1eaa 0x30ac14f8b5512cd) (w 0x1f6c44782bd19b6 0x1ca41c988671312 0x345a5aac3570e16 0x10845ed87830c22)) (q (w 0x259c2208759070a 0x317a5baccdb1856 0x185421b8ed11902 0x38c0808951049a) (w 0x2dd44468985072a 0x2d54142895b0dae 0x1c2c394886512da 0x1cac4b785ab02a2)))) (q (q (q (w 0x2dd64bb801d1296 0x1cac4b7815116a9 0x1a3a5aac01d1296 0x356c1c286bd160a) (w 0x30ac66d878b12ce 0x1ca42a58f59111a 0x2fbe1ab872b12de 0x1e2c2ec8d250e01)) (q (w 0x223c49b8c2b178a 0xd5c43389891172 0x1af4287868e8f17 0x14940598b3b0a72) (w 0xb42694bf78e0a 0x13e43688c5f8d1e 0x2fdc34086130c06 0x1e2c1ca80e30316))) (q (q (w 0x25b42d18951049a 0x544382870b17de 0x252c395896f0b56 0x256c13e8357003a) (w 0x25dc3dc8b55050a 0x25a43c48b7512ea 0x124c5b682ba8f13 0x231c45584e08f17)) (q (w 0x2db6396896296ab 0x36823c4c78912ee 0x35643b44b7586ae 0x32561108e4497df) (w 0x64a55ccbab1571 0x85478d4ceb809e 0x13a42c1803d0326 0x342268bc52d09c2))))) (q (q (q (q (w 0xe541c9801f01de 0x14b46374d098e16 0x190427c4c6f86ae 0x1b7c37387ad0d3e) (w 0x7c411c80830dfe 0x265c615849b0882 0x1c143948769127a 0xd5c4b88787003a)) (q (w 0x8e237fc905105a 0x12c0f885e117a2 0x126c67c8dd70ed6 0x223c49b82c31856) (w 0x7443389890fb6 0xd5c382870b0b46 0x1d7c20f88c2920b 0xaf45e58b749187))) (q (q (w 0xe4c43387db1172 0x2f2e1ab870b0e52 0x13e400682ad0cd1 0x3584393854d0a9e) (w 0x1eb25e8c4d10996 0x1ba43348627078e 0x32cc2ec8e0f07ae 0x25b474d8951086e)) (q (w 0x1b5c34784c117a2 0x2f2c13e828512b6 0x195429687bd0ea6 0x25bc384870b0e52) (w 0x8e2692c78912d2 0x1fbc50788311bd6 0x375c19281f10d8a 0x24dc15e8c2b0ed2)))) (q (q (q (w 0x262402587db111e 0xe4c7438f4710ce 0xd5c00e87050e16 0x13e42ff8ab29aa7) (w 0x2ace34786d90da2 0x2acc5b8cb7117a1 0x1f441534bd18b5a 0x1dac67c83250bc2)) (q (w 0x223c49b8c2b1bae 0x1f463828989120a 0x1b643b489f90dfd 0x22d237fc7050d7a) (w 0x36763828dd719f2 0xa9c3f580990585 0x1c143858cb503da 0x213449888791076))) (q (w 0x384649e89970936 0x38442ec88c312cd 0x367449b88c50aba 0xd5c1d987091a8e) (w 0x1187 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,7971249444725963217195511197171739),(2,222653386473476),(10,2398315446752919101445),(11,25692699171557228517990405),(14,7986389017),(18,8117522257818525302908),(20,1153061708111552695),(32,1261025489796145157),(46,14648047889705121202184),(48,139104127631578),(49,1261061223655571473),(52,386576056485756745253679241136164585996292),(61,108312365498509),(66,10994736873683535806495),(67,222654191878160),(81,119696643086575925438324768),(82,16980599021),(100,10256632927401948676119),(102,15237393441090730926099),(107,117658147291287),(120,1130522268021661844),(130,25388696716618210033680388),(151,1126035161202704531),(152,53332018733081),(155,26295833830209098598187012),(163,959369535638675603),(177,38387305919409498479771664),(186,64684541936387269760131230),(215,986391685037916307),(225,139103926231261),(246,96725650673923516201844767),(256,124825059142337090847719446),(260,5071142201107727433211534411751570),(271,76473782318448895560229018),(310,124825206662251983023669283),(326,1918659562392644632580),(361,119686976898087566174306320),(407,65289890325938369132175508),(408,131403519107230),(412,102815948365981),(414,71938096822548198820462755),(416,6003729429686885799182851891068932),(418,175930383802415),(419,1126035160867201156),(422,11068532857726914764817),(424,262470491963639807555798409246),(432,12886352044),(435,572025878663061589),(456,93393098625440303915671572),(466,140754468700348),(477,1148553160681996466),(478,1396149973036613654),(482,176475307679764),(487,855785096552431766),(491,29319919527918515348176964),(502,29319624348471643982823449),(508,94905362862214706264096794),(510,9408979012006949347381),(514,855787295844155546),(517,202317522280465),(554,1783460091014864912),(555,37783433305407044301864985),(561,567488191557672990),(564,8670839012738215592111),(598,76473782570671367897391287),(611,486432744784920584),(632,222658218901580),(638,1585320401457225760),(640,1531270608053706772),(646,126941195970631135958433804),(655,8154384221869138354346),(659,4685950429615417335854),(663,1585320401322909713),(676,14647120165776485146642),(682,9224371956933029175443),(693,139103993102500),(706,9408947465916891193494),(707,3320801272524366372887),(708,292183169190877664491053121606),(710,12618104419007823659030),(718,999917878962077846),(721,4612235504314728464413),(730,9408979025750845300893),(736,14093884496543493054526),(737,124834135071054884078067732),(766,56494705102122083385215507311068676116),(785,1135036313747824796),(788,32040113316027771239383056),(791,175928370536465),(803,4686035995256739479588),(811,139100905906204),(812,911162256293746265368415289374),(820,1148553160681898150),(822,75566940505900969258008722),(834,222108463161378),(845,74357756449884256280567958),(849,1657385143193329712),(855,124826092376219787239112746),(860,9261323968782303264931),(881,274849892356353988269101416452),(890,4686035998008136097841),(891,117108861280405),(895,533605125545586391686212989872449769611292),(908,15938536383717355175986),(920,1787998329285296182),(950,37783433363966485653487664),(953,77380587377133459648913568),(964,139650862604341),(965,53175124033761130062968701254761742344),(966,8191345281056015605917),(971,1720444884026638398),(972,1878047778421514265),(975,140203773345996),(976,9408979023553500029150),(980,1153061708313116862),(981,169334790332466),(991,77078097870497296259096769),(992,732889520465272166948641447964),(993,216056316706820),(994,27202085455049552476389380),(995,218255339962372),(996,51509978373941032304083220645420351492),(997,220459195646028),(998,1878047776877813765),(999,224852409729028),(1000,6267574088507272797307501688561698),(1001,128450877253388956818538501),(1002,217706389553168),(1003,1967604201007890676565079566303253),(1004,213858098855952),(1005,3481897),(1006,169878103629849),(1007,3547417),(1009,3219725),(1011,3350797),(1012,202326179414064),(1013,215507366297616),(1014,129660873038216801711955976),(1015,220455168622608),(1016,129660319644891343849947155),(1017,224853215133712),(1018,127242468005662085500534803),(1019,128451984121095870547787811),(1020,129661795582611912733114394),(1021,218260172464162),(1022,130568490019389275818967082),(1023,15385134061506068627506),(1024,7969714099905612644361),(1026,3252503),(1028,153388986351692),(1029,292182262238213470250569220116),(1031,154487894016032),(1032,1837526928593756245),(1033,3514649),(1034,3449113),(1035,3186971),(1036,2150123602706401580692780295102491),(1037,8670771450496058425507),(1038,427409608209267942689467735043036311339024),(1039,427414925790639929054041969334664504246290),(1040,3416349),(1041,2531625),(1042,9224214310602019152016),(1043,3547421),(1044,15532708014095745040434),(1049,74356870862036485904023684),(1050,1765480331148443702),(1051,1837537925186371638),(1052,767558489956258392607069175812),(1054,3252519),(1056,3350823),(1059,3449129),(1060,1531274456545517588),(1062,3547433),(1063,8744815141316982169778),(1066,9224227824150619988131),(1068,3416365),(1069,2531629),(1070,3481901),(1071,3547437),(1073,1391629878721429524),(1074,76473634902138238243872951),(1077,3547445),(1078,292170473846215003929512673288),(1080,3449143),(1081,117108257234972),(1083,3547447),(1084,3383611),(1085,3416379),(1088,3547451),(1090,38083487868852574695440400),(1091,3350847),(1092,116012168552597),(1098,11843381719552337100862),(1099,216061149134924),(1100,65289853518005418479853661),(1101,3252549),(1104,3252551),(1108,3449161),(1109,3481929),(1110,3514697),(1112,213862125879372),(1113,1139532766214004890),(1114,217710416576588),(1115,32040076413534074370097180),(1116,3481969),(1117,224307486343244),(1118,3514711),(1119,12617996332616766644249),(1121,296358189605823963846110200993318586386053664107667490),(1122,3449173),(1124,4612172453921891262489),(1126,3383639),(1128,2892119),(1130,4612172439626294001684),(1132,12550824068),(1133,5071181815188910778404036479852698),(1134,118789506040538483139428372),(1139,11437512784544503603238),(1144,76472675527300427052908684),(1145,3514721),(1146,11437512784544503603222),(1148,990909029164671124),(1149,1130522268021588116),(1150,477435988608696324),(1151,11437373172956055117849),(1152,7859155234852317593747),(1154,765084727600985448890075881510),(1156,1148521271623344298),(1161,1067470223769706644),(1162,218256615301124),(1165,37783433399989785114329138),(1166,1153060608599883949),(1167,8302025745498272915603),(1168,636372513937346227216120504460),(1169,8191345281055680061594),(1170,2548021),(1171,4353710854812477866004),(1172,65893984296366659362726035),(1173,83568588398613),(1174,7121285486199130292377),(1175,140203572158634),(1177,4612172460518826811417),(1178,114852564954773951252668446),(1183,3137857),(1184,1130524467246309524),(1191,9335047913369357680668),(1194,56826228951963301862334508),(1195,990910679573217413),(1196,12886310961),(1205,139101174472732),(1212,175926223028269),(1213,1139548160517439581),(1214,103374594981762692249214998),(1215,103374594995273491332653087),(1216,123706736386205),(1217,584365431650461100515561529484),(1218,3416373),(1219,208915598770235),(1220,3449141),(1221,9445872513899807908021),(1222,9445872513898734166044),(1223,3911115109376611991556),(1224,864796144299327633),(1225,3416405),(1226,139103926198485),(1227,3547457),(1228,169328482099220),(1229,1697253593662491852804),(1230,14093884482798926413883),(1231,12544222866021097381908),(1232,292760366474330120),(1233,3383607),(1234,292173496603562474860051693590),(1235,1126035161471139987),(1236,3416445),(1237,3121473),(1238,176480005865564),(1239,4685909891718796730393),(1240,2629917),(1241,209461327675424),(1242,584378427639960483573290868876),(1243,169328750534676),(1244,3514709),(1245,3121461),(1246,37783433354950488090910740),(1247,11807055721794223726657),(1248,169328347856941),(1249,387348603703902224),(1250,1878122549037973612),(1251,7859159751647963676829),(1252,15237560108916392214578),(1253,123706736386201),(1254,1711436586065502237),(1255,990910679572750483),(1256,563000536660877337),(1257,3121467),(1258,292753769136070676),(1259,77380587377133459179045021),(1260,238047824592916),(1261,4686036009554215968830),(1262,3449175),(1263,3137879),(1264,3137847),(1265,9335178530960543547549),(1266,959370087072440467),(1267,175926222757913),(1268,100065961246871),(1269,137453383598258),(1270,1139545959749345458),(1271,3383679),(1272,11585253403306211369010),(1273,129756667609221),(1274,12986944728738130567197),(1275,38387896309803697845026864),(1276,3121521),(1277,9076770979996407218326),(1278,9224227823600461521050),(1279,1715924790651093024),(1280,2892097),(1281,209461327560736),(1282,1139534415213011092),(1283,1148557007496159420),(1284,5172640922156039065634111016574996),(1285,8302007727800892760212),(1286,609131183648982553635614556306),(1287,3911115109377417396240),(1288,292172589650934328110566522900),(1289,115457101795695840444506167),(1290,35665599322621070972993544),(1291,3137889),(1292,314473646569911886701293961296),(1293,1724914395571945504),(1294,4685968426419525935152),(1295,117659959255191),(1296,76473265944723370471096468),(1297,3219755),(1298,2629941),(1299,1153060609606516909),(1300,869298094323474579),(1301,846777897163366547),(1302,7859128224799693914259),(1303,3219739),(1304,8782892482311230442357397299298312),(1305,9408839395470833500310),(1306,1531271707766587412),(1307,240188780772717486579109855257),(1308,990912329042010260),(1309,103366442524835),(1310,13614183541548704366604),(1311,37783433354926297895436300),(1312,7121271975400382447766),(1313,74355727132375418508853392),(1314,12819243169),(1315,169885753966600),(1316,106115691405456),(1317,9445881521099196866743),(1318,1387138925356941332),(1319,4612235483973226364940),(1320,1878069770600488980),(1321,208915598639163),(1322,1153061709319864540),(1323,1139511872942612643),(1324,9408668240540568117398),(1325,176475173322772),(1326,2398315446753187594260),(1327,6936791021115491508372),(1328,1139510223138218132),(1329,2398342471100536193044),(1330,105014837387408),(1331,1535756613347213332),(1332,1391659019605147668),(1333,9076667381809868628118),(1334,12987070831176964505632),(1335,140200686117008),(1336,4686036004055584038967),(1337,1153061709319774413),(1338,16980598988),(1339,6085460710890110692861538700902412),(1340,972894631258988677),(1341,9445872513898734117021),(1342,75564800543957035869487248),(1343,3984933615818724737053),(1344,9335025397028340605081),(1345,14499523677043374071812),(1346,9445881521098324631742),(1347,9408979025751650787518),(1348,140200551866512),(1349,1153060607928795309),(1350,11585104753182225391642),(1351,64382199778489626327679123),(1352,75564800543959785789448349),(1353,619026846056118565188167508112),(1354,208915598639155),(1355,1396185707433091094),(1356,3121493),(1357,1715907196317204512),(1358,1720444882952634419),(1359,11585127269531094761514),(1360,12618104422856248696854),(1361,139653010940059),(1362,169882936074332),(1363,169882936098924),(1364,1396185707433091110),(1365,208915733127276),(1366,25692736069540179337207812),(1367,169328750534692),(1368,7969952822025031721093),(1369,8302007727799953367204),(1370,1441221704109449264),(1371,1153061709319676109),(1372,77078097627279823683657872),(1373,9076811514592278274246),(1374,9445872513898734166197),(1375,1139531116543770772),(1376,990910679573217485),(1377,869297544769216676),(1378,869297544567750809),(1379,121506639339669),(1380,116561454334093),(1381,1387155418031357977),(1382,1148553159004086455),(1383,41543364868461006951055971420405424274),(1384,208915598770275),(1385,97318457409695),(1386,209461327675440),(1387,4612172442925231693872),(1388,562985691509088301),(1389,74356870835014338048475289),(1390,180326417088520),(1391,169328750534701),(1392,9335110950025413558412),(1393,111233277576635010706341936),(1394,2629913),(1395,119859250946199),(1396,128655344099495),(1397,1396180759630766127),(1398,71334187369106840803901597),(1399,1333091881000837125),(1400,117111747092643),(1401,13758660749),(1402,234990100538392389357105391839128193584800517106909196),(1403,15839035461),(1404,169881794904112),(1405,139104127525077),(1406,8117414155483206656027),(1407,66498041368780108373065868),(1408,153933775577108),(1409,436895897461702681),(1410,9076757466447672205490),(1411,7932955736791659724953),(1412,10330613566177009647636),(1413,37782068178774002191540244),(1414,7969961829224420925593),(1415,1441187619047448601),(1416,1711437685778554909),(1417,193520556802080),(1418,2695489),(1419,1445708812874547232),(1420,53332018438169),(1421,846776247694762132),(1422,16980598910),(1423,1053944579265757355),(1424,64987511238522682488291475),(1425,71334187369105191335133341),(1426,1004422576154566802),(1427,9261256434031359631513),(1428,7859159753297432559773),(1429,7859182273494592667801),(1430,1955517018993661739016),(1431,2695477),(1432,869295895300423853),(1433,12986944727638283100185),(1434,106114751766686),(1435,11437373172956055093273),(1436,563009333223882800),(1437,563017030879019056),(1438,4612235508165166907412),(1439,37783433354950489835978772),(1440,126041880303552395066245140),(1441,13154680941),(1442,16624427273292065200537604),(1443,169328482099236),(1444,1531291499445788692),(1445,11843201542577665228825),(1446,26296534919090384597680153),(1447,12544348973407935283220),(1448,972894630655189140),(1449,7969952807730374017172),(1450,187472101818436),(1451,65289853454974268908798100),(1452,4612235510914080219156),(1453,7932901677101242024083),(1454,180326417088529),(1455,382841706615382041),(1456,9335025395928627650708),(1457,11437512780696078565398),(1458,1139548159443697773),(1459,1955580069388444925960),(1460,5071181814282179479670321510105242),(1461,2398292919958219440136),(1462,12214853751),(1463,842272647731773588),(1464,9408947480211481993399),(1465,35665710034614559919357984),(1466,202317522280513),(1467,77380661420819881385197751),(1468,4612235510914549547037),(1469,1711436584387567645),(1470,8265132254051043573908),(1471,3394583760614417907732),(1472,5111721881338674609537015235166356),(1473,140204511477938),(1474,10330424393002091962376),(1475,10330568524683177787400),(1476,713079154663467799570886598672),(1477,66497856833785376866992273),(1478,14093884498194169839678),(1479,1387141124380196884),(1480,68010194762987969937875091),(1481,6899884019419941470371),(1482,131403183644834),(1483,63475626806347315724374178415581315095),(1484,9076798002144061571095),(1485,4612235508163019161620),(1486,535978938896654356),(1487,1333140809469706276),(1488,208915598860380),(1489,202317388062768),(1490,1135036313747824852),(1491,14093884482798926438459),(1492,1878069770264944708),(1493,140200551833744),(1494,169328482099245),(1495,106115691372688),(1496,9076793500193768792262),(1497,77378373745326614822183049),(1498,55617339931263982684496008),(1499,1531274456680013844),(1500,74357129233564152391721113),(1501,9076798002144061104275),(1502,1955580078185410494484),(1503,9298154428528259072029),(1504,8154447273364238590130),(1505,129753379152005),(1506,208915733127260),(1507,9445881521099734081726),(1508,29015916919841163728584720),(1509,7305446634875315986468),(1510,130856313733286),(1511,140204578783436),(1512,5172623583440440923313433937739929),(1513,38387305910397901178519568),(1514,999917878962176150),(1515,1126035160867070115),(1516,1333095729291616264),(1517,8670825501939333521581),(1518,9408965512754416566462),(1519,8670825501389309190301),(1520,539807145985702535554175017108),(1521,77078245480485829981429950),(1522,209460522156052),(1523,12545173129390964776980),(1524,9445881518899032973502),(1525,855785096552530070),(1526,1445673074249859080),(1527,563017031013466160),(1528,64986884076261718724296848),(1529,16980484314),(1530,5192925800084979504324547079028889),(1531,7711477688474417422384),(1532,1891580571160510556),(1533,11400637310795862392858),(1534,52176985948743063696372612629828952114),(1535,230905831440492),(1536,9408965512754617630815),(1537,1058449278337654947),(1538,911162256293714734675344605214),(1539,137453047832754),(1540,14648101949943415463961),(1541,1148548761762881719),(1542,25993159635432724009992196),(1543,292760366205837332),(1544,77077323026176458893041824),(1545,1391681010508931092),(1546,163284725137456),(1547,202317387923501),(1548,1531274456545263621),(1549,38385571736276898901295112),(1550,2029317502238957109252),(1551,1783495275789672464),(1552,146090526637718666236546646020),(1553,28713242729567838944772100),(1554,11585951426613367660589),(1555,180326417088537),(1556,1153060607593250989),(1557,21475369022),(1558,17613812553373561905920873936061702171),(1559,93696436758871099528314884),(1560,2629947),(1561,20737171518),(1562,2398315446753791574036),(1563,27204003916433218269806615),(1564,4686022467965317169199),(1565,32038231518424479794610180),(1566,33549388792942766262992900),(1567,3911146642273739325470),(1568,846777897163399315),(1569,1067421839351726160),(1570,846777897163530403),(1571,9445746396616224669791),(1572,99135090354650335810813960),(1573,1387155418031472665),(1574,176475173437485),(1575,99516675235989),(1576,162730942431257),(1577,38387490355314590004428804),(1578,210563725131824),(1579,1531274456545263635),(1580,4685765761137155244052),(1581,16980484140),(1582,584378428746774135195051524253),(1583,1062966073983533193),(1584,38386531012023421849829401),(1585,382835107800809497),(1586,84628386424216047893815318),(1587,732934859205438427035720671240),(1588,77378373745326616365867168),(1589,100616522416272),(1590,9445872513898734067869),(1591,93398965446751203479003201),(1592,11806488200064876650521),(1593,2398315447853504561184),(1594,6936804533563640938629),(1595,141304359002208),(1596,141304223744096),(1597,12886352031),(1598,14362337399),(1599,11068816619138860818444),(1600,139103993299132),(1601,8191345279406278180960),(1602,6051198665896525602885),(1603,1261054629270233113),(1604,846777897163571373),(1605,4685855836428640165913),(1606,5755956154883662897177),(1607,14093884494341919203351),(1608,77682560577619534917451926),(1609,1531277205727518740),(1610,427414925547189111669880154970466612822020),(1611,119311239938145),(1612,7748194942241065201893242218725392),(1613,169877768011801),(1614,1955580078185276186644),(1615,1720444884563222575),(1616,14093884494344469569567),(1617,89471357580218671388966920),(1618,14093884496544901898271),(1619,124826276785104381853261853),(1620,1387155418434150425),(1621,141304291393633),(1622,1531276106215890964),(1623,10330604558978157584404),(1624,945870819507408005981089767444),(1625,1139548159443697837),(1626,175926223003695),(1627,1441187618846138393),(1628,866660789736636187310775582740),(1629,7084396500551222886548),(1630,869298094457921684),(1631,1837537924649664558),(1632,12986944728738533384224),(1633,1441221704109482029),(1634,815240603533222034),(1635,162730942447621),(1636,1441205211435089949),(1637,1585320401322614801),(1638,139101375668388),(1639,1261043631469527057),(1640,38385793133239527968735236),(1641,869298094457921700),(1642,3911115109377887330308),(1643,1765480877145907216),(1644,1261023840260227089),(1645,175930383802427),(1646,1441205211435089945),(1647,14094316844858177667134),(1648,262470492295730732230724722692),(1649,93696104717477774434230294),(1650,11585104751532957949978),(1651,162730942423048),(1652,15054074455645969932308),(1653,65288783381669163501232261),(1654,49187115527854839822308354698695090184),(1655,14610114065644726239257),(1656,1333095729493024803),(1657,119996808316967952448692242),(1658,140202431144114),(1659,1711436586065559629),(1660,1711436586065502285),(1661,94905178124557991190716439),(1662,14093884496544902504510),(1663,10330613560679854186504),(1664,1441187618107891729),(1665,175926222725137),(1666,7084396500551826866197),(1667,115457101795695841518247991),(1668,1770083986333933621),(1669,1955562057739050041360),(1670,9076653869361651925155),(1671,846777897163325573),(1672,846777897163456669),(1673,1932057985513848840),(1674,8117414157133615890459),(1675,446486358288499678251090659839340343468080),(1676,111234678988720773255528494),(1677,11437512782895235981337),(1678,10330325317109160247304),(1679,116561924366477),(1680,1711436583582261277),(1681,162735170379812),(1682,5213109166324205895627093385682997),(1683,1585320401322631191),(1684,58035376137028564168147092),(1685,15238014977428371193918),(1686,1531270607113715731),(1687,1715922041267961924),(1688,66498484131187316948705428),(1689,1126035161471164563),(1690,85837127659277656353087508),(1691,124826092412250233525387314),(1692,12987070831176964055057),(1693,12148170884),(1694,3394583760616229994504),(1695,12148170917),(1696,103366442524820),(1697,28412966877252667945926681),(1698,68727664672813),(1700,427414925790639929054041969334664504246295),(1701,169882935853115),(1702,4612100396326310027289),(1703,6896281737849742154155923203063824),(1704,209460522270756),(1705,4612221999563965636644),(1706,14093884496544365551703),(1707,2892057),(1708,209464347951152),(1709,572025879535648816),(1710,4612172457769041264672),(1711,216057726263300),(1712,12282388612),(1713,1058448727910678691),(1714,9076622342513851834518),(1715,869295345343078544),(1716,14093884494345342009395),(1717,963870387829194903),(1718,819743653069250706),(1719,128654404575399),(1720,11437553318590417379350),(1721,25692072022796068251238425),(1722,9224227824150619857043),(1723,176480005865580),(1724,3023169),(1725,1441205211435089951),(1726,1441205211435032607),(1727,14160674900),(1728,117111210131602),(1729,626473225859655108036547354772),(1730,1139545961427255474),(1731,990910679572963476),(1732,972895731105652759),(1733,11611185298),(1734,162732083281945),(1735,1400655222401269792),(1736,175930383802423),(1737,35666521794940442994188313),(1738,162730741104665),(1739,2810197),(1740,1153060608667377852),(1741,11806353092076257017881),(1743,29319587364910404303454237),(1744,202317522280496),(1745,93998668479510228742160406),(1746,38386973832963681820024854),(1747,1261061225534693401),(1748,103374594981762692249215001),(1749,9335038908376978964628),(1750,65289853518022462789566597),(1751,4686026979260921790480),(1752,990910679707459780),(1753,12618104422856248696902),(1754,22971287808256118655918084),(1755,194068164771872),(1756,193520556818464),(1757,104465886896278),(1758,208922041360506),(1759,7969952807730374090905),(1760,1715924790651093072),(1761,37783433354953239219109968),(1762,10256632915856673923093),(1763,162738794405913),(1764,3394583759515912667144),(1765,9482702919763586662558),(1766,2398355970353002627080),(1767,314474553264218049226805329945),(1768,4612235510914550038560),(1769,218273728077844),(1770,4685972943763988004880),(1771,25502392427),(1772,762587084164157736837386993668),(1773,1788098380413829145),(1774,7708078285741688073339318464585778),(1775,2398315440155648008200),(1776,563009333223882797),(1777,792313665255936879660489957424),(1778,37782916796570231655292976),(1779,15975411828326790520885),(1780,14611532742964030554209),(1781,208915598630941),(1782,208915598680155),(1783,3121449),(1784,309521886412689283214070964277),(1785,118788399289918011486683140),(1786,309517049787042101860742971408),(1787,1769961385082691605),(1788,118787292336643255465852936),(1789,8302007727800892956829),(1790,314473646569853338256736239648),(1791,12987070831177568526368),(1792,106390084249006641368277017),(1793,1531270608053239813),(1794,2029317504987400634372),(1795,1724931987959431193),(1796,2576175533691013271466408600313881),(1797,1441205211434975257),(1798,208915598762029),(1799,139103926198429),(1800,970660145374674284907673813026),(1801,1387137825643929619),(1802,1153061709118185647),(1803,12987079838376621899805),(1804,208915598770227),(1805,1387190602403561508),(1806,193520556818524),(1807,959366238379024541),(1808,114860497212369227316109332),(1809,55012803315556162741665940),(1810,138004414431419),(1811,12544348967910376710164),(1812,1711436586065600597),(1813,7969822190145161576581),(1814,65288783381669163635441796),(1815,9076626847213796221078),(1816,1107986675685154966),(1817,93095405650613510249308213),(1818,76775054691296551097589943),(1819,9445881518899301408958),(1820,1261025489527668741),(1821,1261037034869563397),(1822,208915733127213),(1823,1261061226339966996),(1824,1139514621721305151),(1825,66498483964537087903080581),(1827,6789217065776431997076),(1828,1067448780742549666),(1829,14027366544),(1830,959372835784401053),(1831,1139515171880214682),(1832,6899911045416557453465),(1833,1657456061760274480),(1834,14093884482798926389303),(1835,15495837047794686419029),(1836,66497856833787026402918545),(1837,990909029164441747),(1838,75566165760667020611002522),(1839,563009333559009305),(1840,116561924366485),(1841,9076626847213796245663),(1842,66497819940297229112336524),(1843,1585320401456857105),(1844,9445872506201146138781),(1845,2892085),(1846,1153060609606901948),(1849,9334899274795613192332),(1850,117107988783132),(1851,1891547581784653856),(1852,563003285439946777),(1853,7969822186296669536388),(1854,1445673074249875476),(1855,77682560577619534917410966),(1856,25388696716618210033680393),(1857,75566534542408513138040986),(1858,7969822186288145670153),(1859,535957495936745480),(1860,2474746155116667824822939088732185),(1861,14610258191279034998814),(1862,119695462494940364351602718),(1863,66497819940299978696794260),(1864,129755526570117),(1865,16845996219),(1866,9445872506202085826686),(1867,8191345281055680061597),(1868,8744815141316914987162),(1869,3579060210200035606557),(1870,9076874566636328902866),(1871,77380661402821427673620659),(1872,77380661308244735919653017),(1873,74356059205296692592320662),(1874,218256615186450),(1875,42207978814358774201044346730204922019),(1876,4612235505416387403796),(1877,2576175541550174855654607950430237),(1878,1711436585126076493),(1879,25993897577256564964868112),(1880,77078097811945552830734483),(1881,5192928275964910487613464061935753),(1882,75565944255605904046964893),(1883,8080529691580627828893),(1884,37782916774040687840886804),(1885,15385147566806989971476),(1886,238047488933896),(1887,846776247694680212),(1888,66499000599488434414002316),(1889,1058449279075770522),(1890,940872213290234954960546979844),(1891,990909028023566469),(1892,9445872500152691040382),(1893,38387490193164662453977092),(1894,1531274456545304595),(1895,628947897159993720095984803990),(1896,1139531666702049437),(1897,14648101932351095078941),(1898,1878069770264682516),(1899,208915598860396),(1900,1153060609606656188),(1901,15906586797),(1902,15906635985),(1903,139104127500461),(1904,14093884498192760496190),(1905,5111721884059016066188748306882730),(1906,9445872493555621519517),(1907,7010587004608913285269),(1908,465521675725584822268471689356),(1909,1139539363417915549),(1910,2580791),(1911,4686036004053637849136),(1912,11068532868723172024362),(1913,93696104699460626340290579),(1914,1441187619047473169),(1915,229256563998828),(1916,990909030104080532),(1917,15089873537195483340830),(1918,102816485318804),(1919,9334894775594569318548),(1920,846777347407552660),(1921,169328347815956),(1922,824258248618221716),(1923,4058644019924580040736),(1924,11068393257134723538986),(1925,38387453349228756594982957),(1926,309517956961058164455071956996),(1927,140201826934947),(1928,100067236470951),(1929,1535796200598241372),(1930,743129675865522184),(1931,7859159754946901352605),(1932,3911115109377887215634),(1933,436900845263912992),(1934,53332622712864),(1935,1139548159443574941),(1936,846777347407585433),(1937,208915598884909),(1938,6287839147605864010397130856464388),(1939,208915598516253),(1940,824258249222234265),(1941,9482495751981033201812),(1942,66497856869822970247463045),(1943,208915598639181),(1944,208915598680141),(1945,1387155418434150429),(1946,1139511323186667673),(1947,9335178530961013301421),(1948,1531274456545771597),(1949,9076640358562769715350),(1950,1441221704109482016),(1951,628950013739444765226236862621),(1952,1053963823135424669),(1954,121504357056540),(1955,4390617852658932023328),(1957,1153060609606557869),(1958,7140274776597630169522229465055262),(1959,102816351010948),(1960,128657491927237),(1961,1139548710139240645),(1964,126038486647647111729831989),(1965,972894630654935133),(1966,1153060609606394013),(1967,162730942447641),(1969,32039854976018154646650896),(1970,633902378470275641124314423481),(1972,1441205211434950681),(1973,100067236438181),(1974,38085554030289619731595280),(1975,619034704184649047666267979927),(1976,15839297573),(1977,13154230309),(1978,1148547663123669165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b643688bcf0dfd 0x7c404882388dff 0x30ac24d875f104a 0x24f4708899712ce) (w 0x3a94461855b0ed6 0x342407180ef105a 0x168c4a887d1072a 0xa044ad8bd112da)) (q (w 0x25d46a9827d050a 0xd5c69289710f5e 0x1c14385872909b2 0x25a400e894b0766) (w 0x22ac68b455b8f12 0x2dfc2ae80e3118e 0x254421b8cb30bb2 0x2dc44b685af1b3e))) (q (q (w 0x256c36b868f0982 0x1d4c5e5827d050a 0x195426c87bd06ae 0x252c384870b0e52) (w 0x1e244b4896f003a 0x2acc4ad455b8ab6 0x354c5b8827d050a 0x252c39485ad09b2)) (q (w 0x3a1a5e7c971003a 0x1f2c41882390132 0x1dac67c81f10bc2 0x223c49b8c2b1bae) (w 0x747a383931312 0x1c1438585a306ae 0x3a9457b88c28473 0x342407180ef0dfe)))) (q (q (q (w 0xa044ad87d1072a 0x254411c827d050a 0x2f3c4b688c38b46 0x156c4b887af12ea) (w 0xecc3c487050e16 0x156e4b4801d1296 0x9f45e8cccd12b5 0x2dc46378bcb1382)) (q (w 0x1c2c394875309b2 0x2f2c7b98b3a9a2f 0x13645b883570a5a 0x1c143948d1712ea) (w 0x1d4c3948c6e9797 0x256a68bc70b0726 0x254468b82851eba 0x25bc38587531d36))) (q (q (w 0x34961948b749a2f 0x18bc24d81f10faa 0xe4c75283571856 0x24e44cb886b1172) (w 0x2d643b580ef127a 0x25b468b89750bd2 0x25bc382870b1796 0xff45e789749797)) (q (w 0x1e921fecbcb12e2 0x13e25e7ce370f3e 0x394a68bcbf3125e 0x1e8435e8d478a4a) (w 0x18043208a550cfa 0x22e41f882c71a2e 0x1c2c430886710f2 0x29cc5e784410e0a))))) (q (q (q (q (w 0x2a2a6cec7290ea6 0x26dc4ad81010cae 0x259c4e58d9d15be 0xd5c5e7847d0906) (w 0x252c394875314e6 0x195e5e58971003a 0xecc382870b1185 0x195c4ba801d1296)) (q (w 0xff65e583fd12da 0xff232bc60b09f1 0xff64b487890ab6 0x223c3ea8d251855) (w 0x262411082351172 0x1c2c1c98f4710ce 0x13441a3455b86ae 0x230e4b68d7f068f))) (q (q (w 0x230c68480ef14d1 0x1f3c36b868f0982 0xa14144828112b6 0x1ebc4b8855b04fa) (w 0x20dc38487290ea6 0xecc3c388350e62 0x35fc2d488988ab7 0x1cc62c085e912da)) (q (w 0x1f4241bc6550f79 0x35fc11c8d090502 0x25c432285ab0b3e 0x1ca42ad8975106e) (w 0x744a5815112d2 0xff42c083b3106a 0x358211cc7890f0e 0x16a4393857b0236)))) (q (q (q (w 0x16044b68d7f1186 0x156c6378d088ab7 0x1e1c2c088350e52 0x744a587530766) (w 0x13e43088ea08fa3 0x120c37485511396 0x16ac54287a10b3e 0x1d4c3e889710c8a)) (q (w 0x744a581510e52 0x192c3ad8f508fa3 0x16a42cf855b0af6 0x3424071896d1afe) (w 0x1dac49e886b072a 0x1c1438587290e62 0x20d400e894b02a2 0x20d63c385810766))) (q (q (w 0x272c27c85350cfd 0x1e8c2418bab0dd2 0x167c3908551150a 0x20d44b886450b56) (w 0x1ca411c87d112ea 0xff40a889690f12 0xb4a11cc01d1296 0x6640cd81970f8e)) (q (w 0x1c1438583f307e2 0x44c083800c85a7 0x1f463828e2887fb 0x3db241ac4210efd) (w 0x36842498d230772 0x1f6c45c888f057a 0x219c4c4804b0442 0x1c2c1c98e871e8e)))))) (q (q (q (q (q (w 0x30408248c386ae 0x2f3e2a9800c9797 0x1c243858a690729 0x112c1a4849294d3) (w 0x259c22183f098df 0x26544978f75058e 0x223443c89851c66 0x2544116849b1116)) (q (w 0x1c14385854b1502 0x25a400e894b0f12 0x8e44b1872f12de 0x157426b8b549a4b) (w 0x32cc3e185d9113e 0x2544534843701de 0x1cbc384870b1b3e 0x25a43a9823912c6))) (q (q (w 0x16a46924a698f12 0x1a3c2608a6912da 0xa04142895b0dae 0x1e1c461827d0512) (w 0x25bc00e894b0f12 0xd5c11c89630e5e 0x25c4461c52d12d2 0x259a534c7890f5e)) (q (w 0x346158f0f0886 0x2acc7ac84d1111a 0x1e2475889690a96 0x1cbc4b785ab0e52) (w 0x744a5823912c6 0x223c1dc8c2a96ab 0x317a482c989120a 0x2fdc33c86130dfe)))) (q (q (q (w 0xe5468480e30326 0x168c4a8824d120a 0x1c143858b5512da 0x16ac3c4864506ae) (w 0x8e44b1872f12de 0x256c13e801d1296 0x25a432a8d53050a 0xe3c1f187bd0dff)) (q (w 0x241611c8a6912ea 0x1b9a534ce0f12a1 0xd5c5ba8b3b0d42 0x35f43f9890b0a5a) (w 0x265c45c862f18de 0x1cc43b5893d1272 0x252c3c487870e0a 0x258c397896f003a))) (q (q (w 0x25a446189750472 0x272c0e18ea09187 0x19143d086e90dda 0xe3c1f186fe8387) (w 0x230c4b881c312ea 0x258c397896f120a 0x1e2400e894b0472 0x54453542398e52)) (q (w 0x1e2629284e88dff 0x230e12a8243011d 0xf3c6b082af1c56 0x1c9a482c3df07a6) (w 0x154c2cf86510b9e 0x35841ea82ad001a 0x241423884a71c56 0xf7c395896f02a2))))) (q (q (q (q (w 0x252c4bb872d12c6 0x173e3948239003a 0x44c0f480270311 0x17642f58951085e) (w 0x2d5607181889397 0x2544013842f03bd 0x157c07181010312 0x272c32d88ed1326)) (q (w 0x54411c83df0e12 0x1cb44b1872b12de 0x2a8c461801d1296 0xabc34c85a50c4e) (w 0xf4c1e787251ac2 0x54411c83df0e52 0x1cb44b1872b12de 0x25c400e894b12ee))) (q (q (w 0xdc01a868e804f 0x345f9804f0312 0x19425fbc5510aa6 0x2fdc39385a50eae) (w 0x5441ea8699055a 0x2ec76e868e98bf 0x62401b802f006a 0x129462f8d61009e)) (q (w 0x9c2388baf094e 0x8e41ef87290a5a 0x25c4396896302a2 0x25bc2e785a912da) (w 0x744a589770e56 0x130c16945cf8f6e 0x158c13082891a4b 0x21ac4628a9f171e)))) (q (q (q (w 0x24c449e893710f2 0x25b44a88d210bee 0xab4006810b020e 0x38c6b0809107aa) (w 0x38ac4ba8441175e 0x9643da8905031a 0x1bfc4b385cf0b56 0x258c4b783df02a2)) (q (w 0x1ca44bb872d0e56 0x252c11c87090e16 0x1c146a245cf803a 0x1a2c05383129aa7) (w 0x35f60c5857b00a2 0x367e5788c0309f1 0x35f66be810b0019 0x1344708c2990d1d))) (q (q (w 0x3b6c6cf8d7d1c53 0x35f62d4859f0c96 0x9e436f8c430619 0x1d743258cf50f5a) (w 0x134400682911b3e 0x35f40a581710af6 0x12bc25487050e52 0x16a46bf84b10946)) (q (w 0x258c397896f12da 0x14b46a9895b07be 0x744a587b312e2 0x8e42e787b112ea) (w 0x100c6ba800c9887 0x3b6c77189b505be 0x2e2c0ef8ba50b96 0x62c028808b014e))))))) (q (q (q (q (q (q (w 0x35f60718b3c974b 0x252c3848705174a 0x25d42f48559003a 0x172c76d4ba592e2) (w 0x391618981df03d2 0x2e9414c80750226 0x25c42968d5312b6 0x128c25784a90f66)) (q (w 0x254400e894b0962 0x1ec44ba8c430b46 0x1c1438582390b9e 0x1bb4155833c974b) (w 0xce4774806f011e 0x39be28b861e867b 0x7a4774803b0352 0x3414c807503be))) (q (q (w 0x14b46a9895b067a 0x53c0a5817102f2 0x12a43d98971174a 0x25bc25884a3095e) (w 0x252c1ef89630e5e 0x168c4a88559003a 0x173c3d889751886 0x5e6382870b0472)) (q (w 0x2e963858d5114a5 0x2e226a8c75f1ae9 0x228c0f984d716ba 0x1f3c417865b0cca) (w 0xa0475288a911e6 0x2e7449b893b003e 0x35444b38a53174a 0x17a411c848d017a)))) (q (q (q (w 0x1c1438585a312a2 0x68c76d8c5c905f 0xa4419e864d0426 0x1d472242139806) (w 0x20bc109800d0532 0x6042968d5312b6 0x1ecc4b8817902fa 0x12c425184af0952)) (q (w 0xf7c4b1872f12de 0x168c4a8801d1296 0x173c3d889751886 0x5e6382870b0472) (w 0x2b7401e87ab0325 0x22a4479865b0b06 0x24f449b893b10d6 0x10ac4a885f116f6))) (q (q (w 0x24b459a8967096a 0x1c2c2968d5312b6 0x8e42398905029a 0x252c39789630e52) (w 0x13442bd4213803a 0x2ae43928d61067b 0x11cc482825502de 0x744a587290426)) (q (w 0x1ec44ba87b312e2 0x8e4397896302f2 0xac34742138b9e 0x296435e81891ac2) (w 0xcfc59a8b3b029a 0x343400644a98e0a 0xc24347482f9ac2 0x52441782990076))))) (q (q (q (q (w 0x160c56e803d0312 0x24ec45488f30cb6 0x25442f88b7b126e 0x1ca425484b50856) (w 0x24b44b3852d08e6 0xf4a184c72f12c6 0x12a60b9811b1ac2 0x744a583090471)) (q (w 0xc262968d5312b6 0x5dc04782af079d 0xc242c1c2550486 0x84c26c8b710952) (w 0x25bc397896308e6 0x25c400e894b0e52 0x173c3d889750f66 0x84e4b681790472))) (q (q (w 0x1f0c22a80c107e5 0xe5426b889f1142 0x229c43c886b09c6 0x3d64498893d0512) (w 0x2444b38a53174a 0x14412e8f0f0a5a 0x1304268800d12c6 0x15ec01e81510296)) (q (w 0x1c143858193031a 0x1cc42a585a90b02 0x2e6a451c01d1296 0x1c1438588a301c6) (w 0x228e00e894b0e62 0x25d43d9897102f2 0x296611c85cf0f62 0x2e6e3ae864b0f59)))) (q (q (q (w 0x5bc3ad8f510af5 0x19843138a330f5a 0x24ec4798b9b0a5a 0x129c04786ed0ed6) (w 0x296410a82550486 0x84c2d4854b0e62 0x744a587050e52 0x1ec44ba87b312e2)) (q (w 0x84e4b682390b9e 0x23c1e686ed0d39 0x53402784d91572 0x64c0718b58879b) (w 0x24140a4882f079a 0x744a587050e52 0x25bc397896308e6 0x2cd44ad4a598472))) (q (q (w 0x25c42d78a589573 0x227c26b4a598ab2 0x3ba256ecadd1a12 0x12d42368a6f014e) (w 0x25444ad8b350856 0x52c29685a31aa6 0x1c2c0c9818d029e 0x8e400e894b0e0a)) (q (w 0x2d5401e8adc96b3 0x24f449b886b1152 0x1c24382876b167a 0x16042f4801d1296) (w 0x12c4168b8896ab 0x8e42468add1a12 0x23cc536865b03e6 0x24dc49d886b1152)))))) (q (q (q (q (q (w 0x1dac59e882d927a 0x1c1452c85810a5a 0x84c2f481790e12 0x1ecc4b887b112ea) (w 0x2cf20bcc2390b9e 0x5e412589510202 0x744a587090e0a 0x1ec44ba82130bd2)) (q (w 0x8e42e787b312e2 0x167c4328e3482f3 0x156c2d48757120a 0x25bc0a8896d1afe) (w 0x1de45fa86508427 0x2fdc393859f0eae 0x2cc1ea84bf055a 0x11c45d78d610162))) (q (q (w 0xf7c48281911c56 0x9c109455b82a2 0x1ca411c872d12c6 0x25bc2d589710a5a) (w 0x744a589770e56 0x317c4e58d60804f 0xe6443489b90abe 0x84c0a887090e16)) (q (w 0x2ebc23885ab12e2 0x1dcc4ad8285004e 0x1cb44b1855b07be 0x25bc394823902f2) (w 0x744a589770e56 0x254405889d68b9f 0x219607181010312 0xf7c0138baf0b9e)))) (q (q (q (w 0x25bc2ad821302a2 0x25dc39689630e56 0x8e400e894b02f2 0x160c48240278e52) (w 0x84e1ef8255175e 0x258c4b78151004e 0x1ca44bb872d0e56 0x9e00e894b0472)) (q (w 0x22e44b8852d0df9 0x1a3c4338d9d0d7a 0x38c01b80350732 0x23c0278193050a) (w 0x24140a4814d105e 0x1b7c70a870b0e52 0xcfc3b9895b1496 0x105c4b38473097a))) (q (q (w 0xf7c3a9817916ee 0x8e4013801d1296 0x160e34a83ce8ab7 0x2adc2688abf1a2d) (w 0x26e44cf89708b9f 0x4041cc88691b3a 0x20bc14285cf12da 0x156c2c1814902e6)) (q (w 0xcfc58f896712a2 0x12f420b842f12b6 0xa45258b770ee6 0x1c2c394847307be) (w 0x5e400e894b0e12 0x156e11c80270ea6 0x281c4ca849d178d 0x39b470745cf8ea6))))) (q (q (q (q (w 0x28240808951085e 0x8e47b285cf12da 0x25bc0e189710ea6 0x9c0bc89630e5e) (w 0x173e394801d1296 0x1dce364806505f9 0xaf467883b905a6 0x12c43c87db10ba)) (q (w 0x3a1c4308867008a 0x256c1a78adf050a 0x105c216895112ce 0x1d4c4b68a070b6a) (w 0xb4e4b18239004e 0x1e9c058864d011d 0x38c50443b9897a 0x8e439483b90312))) (q (q (w 0x1d4c0bc801d1296 0xee64b1872f12de 0xee453788651411 0x25c411c87531c2a) (w 0x258c397896f0386 0x744a5802702f2 0x156c16985cf0e52 0x1d4c50482388773)) (q (w 0x1cbc4b781c312e2 0x252c013817912c6 0x70e1698729003a 0x252c2e7819301c6) (w 0x25422dac55b003a 0x2ecc21781c30202 0x156c1dc82d30b9e 0x1e022e7c1790472)))) (q (q (q (w 0x4044a8842f1c1e 0x16543d186e90386 0xb4c1dc85cf0b6a 0x156c4b1872f12de) (w 0x1d4c0bc82390e52 0x1d4c70a88c3004e 0x744a58239004e 0x1a64586402782f2)) (q (w 0xf54156800d0aa6 0x5441098e2b1ac2 0x258c1ef872b12de 0x8e400e894b0e5a) (w 0x2c41b141c38e52 0x12f41e7842b065a 0x1ca410983df0972 0xab45ad800c85a7))) (q (q (w 0x13c0ca8d6107aa 0xb4c2208baf07e6 0x40443c818912a2 0x294c59e893101c6) (w 0x16ac4b689710bd2 0x84c4b381c30b52 0x25bc1ef81510dfe 0x1ca4396872b12c6)) (q (w 0x8e438487050e16 0x25d40bc801d1296 0x1b1c59c41c3804e 0xcfc59a895b0a5a) (w 0x10ac3118f508427 0x2704071895b0af6 0x24f44358e33072a 0x1cc410984bb1742)))))))) (q (q (q (q (q (q (q (w 0x9c4ba81790e16 0x25c4326864b12da 0x1ca46bf859f0c8a 0x1cbc4b781c312ee) (w 0x744a583df12c6 0x1d6c5e342d38472 0x15e45f48f50865b 0xb4c0b8832d0af6)) (q (w 0x70c4bb81790e52 0x258c3978d7f12da 0x8e400e894b07be 0x21e476d8bfc85a7) (w 0x354c498827d12b6 0x1cc42968ba1174a 0x1c2c325864512e2 0x258c397896f0e0a))) (q (q (w 0x110400e894b07be 0x11b44b384a1093a 0x25d411c81c312ee 0x176455243b9804e) (w 0x367c74f8cf48ab7 0x342ad89c112b6 0x5c42bd857909a2 0x1ca41dc8a330296)) (q (w 0x25b44b781790e16 0xf7c4b1872f1afe 0x128424e801d1296 0x8e40e1897705a6) (w 0x2e82169c02712ea 0x25c42f4852d1b82 0x1e9c54286270773 0x19141dc44a18e52)))) (q (q (q (w 0x1c842cf83b98c4e 0x9c4ba87290942 0xf7c4b1872f12de 0xb4c11c801d1296) (w 0x12860bc81c312ee 0x156e39085970f4d 0x12842ad8e9d0f51 0xf7c4b1872f12de)) (q (w 0x70c4bb801d1296 0xee411c81790e52 0x25dc169802712ea 0x258c397896f0386) (w 0x8e400e894b07be 0x1c8434987a28943 0x25bc0bc859d1466 0x8e41ef89630e5e))) (q (q (w 0x744a581c312ee 0x25d416983b90e52 0x258c397896f004e 0x70c4bb823907be) (w 0x3ba21dcc01d1296 0x354c4a8895b00de 0x1c14385852d0b46 0xa8c2628d248ab7)) (q (w 0x21e44dc83bd0ac6 0x26dc43088691346 0xf7c4b187090202 0x165611c801d1296) (w 0x19fc4a880ad1dd1 0x30442ec85950c8a 0x52c0b8855b12e2 0x25d40bc83b9025a))))) (q (q (q (q (w 0x258c397896f004e 0xb4c00e894b07be 0x259c24e84770882 0x1284537809108da) (w 0x5c611c81c312ee 0x2e74296882d0ed5 0x16ac4b885e90e0a 0x16a44b6802712ea)) (q (w 0x258c397896f02e2 0x744a5823907be 0x26242fb8bf882e3 0x44c1cc896d12a2) (w 0xa1436380e30236 0x2cd41e6895b0326 0x24140a4814d105e 0x252c382870b0e52))) (q (q (w 0x12f40138975003a 0x25bc397896308e6 0x5e411c81c312ee 0x2dc418442d382e2) (w 0x12a42d684d912e2 0x11cc013897512da 0x258c0b881c312ee 0x744a5896f0e5e)) (q (w 0xb4e16987290472 0x25dc0138a5912e9 0xc2616981710386 0xf4c39185831495) (w 0x2b9c72143b988e6 0x17dc4a88415079b 0x184c1e644a18bb2 0x2cfc0808951082a)))) (q (q (q (w 0x2cd44ad86c70942 0xee40a4814d105e 0xb4c1848e3709f2 0x25d438487050e52) (w 0x12f425c8029004e 0x1cbc4b1817908e6 0x70c4bb817112de 0xa611c801d1296)) (q (w 0x64471580b100a1 0x30444b842d3897a 0x24dc3b785d90e62 0x256c36389c11312) (w 0x1c2c169814f166a 0x12f400e894b0e0a 0x8e4013897502e2 0x5e40e189770052))) (q (q (w 0x2d540a7821285a7 0x16ac4b689710bd2 0x744a582d30b52 0x12f4014802712ea) (w 0x84e0b8823902f2 0x3acc169c8a312e1 0x5c4013897502f2 0x70c4bb82130052)) (q (w 0xb4c4ba43098472 0x70c4bb8029004e 0x15d455942d382e2 0x10f414882d31822) (w 0x52c08d8117001a 0xe3c18481910326 0xa4109846d004e 0x744a581c312ee)))))) (q (q (q (q (q (w 0x5c40bc8239097e 0x17a46be8b588323 0x25d40b887090e0a 0x70c4bb8029004e) (w 0x18943498aba85a7 0x64c3df853503ba 0x19146088eb30cfe 0x6444b682d312e2)) (q (w 0x744a58729097e 0x29bc014817102f2 0x8e40e189770426 0x38c46a4191804e) (w 0x256c0c982850d8e 0x252c0c88b350162 0x29bc23b8171003a 0x25dc109846d12ce))) (q (q (w 0x9c4ba82390386 0xc5c191876c82e3 0x7cc2df881d103e 0x1574536865b0986) (w 0x231447983f107e6 0x24c449b893b10f2 0x2cf43b5810101de 0x25b44b885e90a5a)) (q (w 0x2440b885a90b56 0x11042368a6f12ce 0x1c24382870b0426 0x25d400e894b0472) (w 0xa40e18977004e 0x8544ff8b7a8053 0x1d7c4b386270be2 0x25c43768e150f52)))) (q (q (q (w 0x9644618a6f12a2 0x25dc01482550496 0x8e401389750386 0x760bc801d1296) (w 0x2902013c4d11561 0xa61ef88c3055e 0x44c02782490315 0x1b5c4ac870282e3)) (q (w 0xc9416141798d7a 0x70e03881e88323 0x5442d48dad0019 0x84e0d280e083bb) (w 0x283211ccc7d12ed 0x32047a942d38016 0x3b3c07043099b06 0xee61c4855302a6))) (q (q (w 0x259a1e6ccfb1a91 0x2abc2c784a193da 0x223436f89850d3a 0x256c1a584931e16) (w 0xab46dd84410522 0x3662254c27d0e76 0x7a42e58e0f17e6 0x924521455b83be)) (q (w 0x156c2c7c1850b07 0x40452e455b82a2 0x156c2cac951045a 0xa644ad834b0f76) (w 0x9f4254800d0062 0x16a44b681510e76 0x257c4b4897712e2 0x1af451e81788953))))) (q (q (q (q (w 0x156c02b80330d1e 0xd2c4b887bb0a5a 0xa142ca873b12d2 0x25c42d4896d0696) (w 0x1eec2ad417992d2 0x5e44ad873b00ea 0x1eec513455b92be 0x31644b387590b2b)) (q (w 0x156c4a8822d0202 0x16a44b6817912b6 0x257c4b4897712e2 0x2d74691816282f3) (w 0x135428586a1153a 0x1a7417a8ef10726 0x21644c288471152 0x223444786df13de))) (q (q (w 0xa142498f0b1116 0x156e156873b0696 0x33222cbce0f03c5 0xfc44a888791116) (w 0x1d341b6820b0b2e 0xb7c17089670912 0x11040c2855b12b6 0x36ec1ea82c7066a)) (q (w 0x5e400682ad04f6 0x25c40a8873b0952 0x5e64af896912ee 0x12546508ea51d15) (w 0x222c4a18393068a 0x21f443c887b1312 0x1d341b6844907e6 0x154c07081950942)))) (q (q (q (w 0x54439d8179017a 0x257c4b4897712e2 0xabc23c83d882f3 0x12a654984a18e76) (w 0x2abc2adca251985 0xb1c19f830a8b3b 0x223c03a8a9f0926 0x21844c4895b10f2)) (q (w 0x16d62248aaf0b3a 0x16d4142859512b5 0x16d64bb896912be 0x12540ca821503bd) (w 0x262443c888f07e6 0x9f4018839310c2 0x11244af874d0b6a 0x31622dac96912ee))) (q (q (w 0x16d44a8822d0202 0x1c8c6b0838512ce 0x16a44b6817906d2 0x257c4b4897712e2) (w 0x1ac642855c82f3 0x1c9c254853d009e 0x14740f445cf8e76 0x133c01d868f0306)) (q (w 0x3a4c2e7418380ee 0x18960778c948b9f 0x3cf455789b70926 0x24c443c836d0892) (w 0x1dac49e886b132e 0x173a3b6c7410bd2 0x307c24941838306 0xe4c4ad89150696))))))) (q (q (q (q (q (q (w 0x259c0c1827d0532 0x21ac4cb800f0eda 0x1dac49b88c5127a 0x2e020c1c7410bd2) (w 0xab413d8dbb07fe 0x12a42a9800d0492 0xffe0a8873b0e4e 0x1fac60f86311719)) (q (w 0xdbc08187c30f8e 0x27bc1c9839b0186 0x1dac49e886b1262 0x84a2e7c7410bd2) (w 0x60c1ff800d0e42 0x24ec479852f02a2 0x25d42f487410ed6 0xce44b885a912da))) (q (q (w 0x168c08088488307 0xe140c1895087ff 0x256c3b6896707fe 0x173c13e82850512) (w 0x231447983450a5e 0x24f449b893b132e 0x25d42f487410ed6 0x25c42d4896d02f2)) (q (w 0x5e64af896912ee 0x256c3b6841f12cd 0x14bc2e782850512 0x24ec4cb88f3068a) (w 0x17a43a0876b127a 0xffe142859c8307 0x10dc211895b12ce 0x60e0c1859d92ea)))) (q (q (q (w 0x1d042d187171679 0xd2c61a476d8202 0x108440ec95b0f7f 0x31644b3876d12ea) (w 0x254411681010bd6 0x38bc00641838306 0x1cec08381131ac2 0x11ec5fb808e905b)) (q (w 0x1d641e982ad0e4e 0x25d41c284a11e76 0x17ac62c876d12ce 0x6044168951045a) (w 0x60c0bc80e302fe 0x25c44b4897712da 0x1cec0a885a912be 0x1864698857c82f3))) (q (q (w 0x1c843b0876309f2 0xe140a48a8e82ff 0xf440be8dba9093 0x1b7c1a58f0b0882) (w 0xab419c869d12b6 0x1c9a432c3850e76 0x1ac451c1e90ace 0x1cec2c7817f0952)) (q (w 0x15c51f458f870a 0x1344347803b0d7a 0xc42b381e89187 0xd2c14288c30e4e) (w 0x256c03a88a29187 0x5dc0bd817f1186 0x341c2873b0b1e 0x5ee3a0884910ca))))) (q (q (q (q (w 0x25240bfc9971855 0x259c2c7c449174e 0xd9c4b684d902f6 0x40c668417b92de) (w 0xe6c24980c306de 0xd2c430888b1382 0x6940ef40c3850a 0x2094006824900de)) (q (w 0x5e42d748a38672 0x24163dd8ee49187 0x3cf41f982151a29 0x2e9c4a489971102) (w 0x259c3a6836d0892 0x25d4461861b120a 0x25c40bc896f02f6 0x5ee4af896912ee))) (q (q (w 0x5ec0c081731059 0x20b63a08b7882f7 0x8b4316834b1e35 0x241649f8ba69187) (w 0x267e22489599992 0x8b478e49cb92ce 0x18b44b4817b12a2 0x25c44bb817912de)) (q (w 0x25b41b3859c82f7 0x24dc71e459d92be 0x24544ebc3931312 0x126c22982350faa) (w 0xa141a583450926 0x281e7068ec493ff 0x22344c289a91382 0x343a0800f13fe)))) (q (q (q (w 0x2124432897512b6 0x219608b8423083e 0x3042ee85ed103d 0x25d44db8a531556) (w 0x26a44df81ed07e6 0x250c4cb886b1102 0xdb42248ba71292 0x136443289670e9a)) (q (w 0x25bc4af81b90b3a 0x256c21089ca8b3b 0x8b441689751186 0x18b40bd859d12a2) (w 0x25c44b4897712de 0x36f40f4417982f2 0x12544a182151352 0x13e20bdc7411dc2))) (q (q (w 0x18740d285571b0a 0x9245c581df0c12 0xce441283fd00de 0x16763ac83850e76) (w 0x2aba0bbc1770b05 0x3aaa2c1ccdb144a 0xa7c5cf48658e82 0x35940c488c3909a)) (q (w 0x17a43b58149127a 0xa6c4ba874d001a 0x10d44b3827d0526 0x4547908e51075a) (w 0x25c41ee837d02ee 0x1b1c62a417786ae 0x10c44b3895b174e 0x2ca42968e5112de)))))) (q (q (q (q (q (w 0xd5c0bb896d0b52 0x25d44b883dd06fa 0x25dc4b4873b1e6a 0x1d643bf417782f2) (w 0x23dc4cb84969397 0x8b41ab8a099626 0x28364b885eb12d2 0x289e08481190019)) (q (w 0x8140c4802b00a1 0xd2c54d4a3d8112 0x25d44ad87410ed6 0x28f4244841d0832) (w 0x110451383ab075a 0x35941e982af055a 0x15642f585af02a2 0x25dc1ee837d0e76))) (q (q (w 0x29064b88969045a 0x259c1a58a1b174d 0x3904219841d12b6 0x286c41689749437) (w 0x4741d5896f0c5a 0xdf4520896d0b52 0x2544116897707ba 0x5e44b8896902ee)) (q (w 0x5e6110865e82ef 0x20b636787bb0efd 0x26da520c07703d1 0x38c23ebcaaf0fae) (w 0x19442d24a4b8e76 0x124c144862494b3 0x1e02312caaf136e 0x3b4c1c94a6d8f76)))) (q (q (q (w 0x2a3e2298d7a94df 0x1a9c22980c91391 0x27bc3a48d550b82 0x2a4e2108cb28193) (w 0x29ba54dc7591e7d 0x8a43ea4a6f9d4a 0xd5460f4aa58432 0x8ae1158e669563)) (q (w 0x2eda559c0bf0209 0x3c0255dc5eb0202 0x2ca620e8add944e 0x126a5aaca3d0759) (w 0x18240f14b598696 0x1d644168e0e96b7 0x1c427c4b718846 0x15445b881e91902))) (q (q (w 0x23c21187590e4e 0x1d64548873d08f2 0x27c2494b718846 0x32d40f68bc90892) (w 0x27e3a6836d1e7a 0x77a04cc0991791 0xd545e441ed847a 0x27025bbc493092a)) (q (w 0x22344f78985153a 0x2de61a584931116 0x3246e2881116fd 0x307c3f98805122a) (w 0x126c55082350186 0xd2c29f888d119e 0x18b45bc845108a6 0x26144c98be68187))))) (q (q (q (q (w 0x20d63ac88348193 0x25d23b6c5f70ed9 0x2e2679a8b8186ce 0x33025cdca270759) (w 0x2a3c3eb4b9d8c56 0x265c4358f3d068a 0x12523ebcba71292 0x265c43588810c4a)) (q (w 0xd543ea462586da 0x2e862ec8a6c973f 0x2d643c582151001 0x3a023c5c34b050a) (w 0xb141cd836f06e2 0x20061a582851382 0x25ba5d2c01914ed 0x25b44a88a810b1e))) (q (q (w 0x10dc4a087828b1f 0x18b42c54bb38c36 0x6340578a42978f 0x5445fac18f17cf) (w 0x10741d44bf78e7a 0x1d8c07884f897f3 0x2542078c82517be 0x2ff679a8a1b045a)) (q (w 0xa4c0c681490019 0xd2c24b82150536 0x30462f88ed49807 0x2a9424a8ab10935) (w 0xdc47094c35868a 0x310e61a8a6f94de 0x13c0068b711b75 0x128404782490316)))) (q (q (q (w 0x2a4439e81510772 0x2dc621183850eb2 0x5c404781a103d9 0x265c3c541ed80ea) (w 0x10842ca478b909a 0x8f42cb4c558eb2 0x1d5c2cf8aa30ca2 0x322cbc7210eaa)) (q (w 0x1672551c1511496 0x24544e0459d8846 0x30c11a8985183e 0x30ac2ce895b16b2) (w 0x25b44b783b302be 0x4b40b884a88187 0x30c44588cd1542 0x108c3ac8385001e))) (q (q (w 0x30e4b6896f0c5a 0x23c70781c309f1 0x3417282e902ea 0x87c6ba84070352) (w 0x228c4ad8b790882 0x25bc548862d0186 0xe143ac8b710846 0x383a061c95f02ee)) (q (w 0x3b7c13d878305c2 0x16d40068291055a 0x189c2cf87250aa2 0xee421b87950b2e) (w 0x25bc4ad894902a2 0x1f5c1b683ff0c4a 0x30c4b3874d0892 0x25b44af873b02ee))))))))) (q (q (q (q (q (q (q (q (w 0x256c62a89668187 0x8b408087bf18b2 0x25e20b8c96d12be 0x336a0bac28514b6) (w 0x259c4db8989111e 0x11040ba895b0672 0x41c6b0800d1dce 0x254406180e30226)) (q (w 0x32061c95f02e2 0xce4250841f03da 0x2a0c1ca4171870a 0x1f541408289122a) (w 0x2a3c29785cf0fd6 0x265c43588f3068a 0x17a45e2893d1276 0x257c4b680c312ea))) (q (q (w 0x7b63988bc48187 0x5c44ad878b127a 0x21241c2873b02a2 0x281c1c94171822e) (w 0x27fc44689851352 0xe6a1dcc2850e82 0x4435885f174a 0x449e8e3c8003)) (q (w 0x2d6411a87eb1446 0x2002000c2850696 0x22344478985108e 0x114c22883b90002) (w 0x3d045c5400196f2 0x29e420f80f117b6 0x45c4248339001a 0x3b8449f817a81e3)))) (q (q (q (w 0x3403a80f10882 0x44ad8339083e 0x25d40b8896f0c5a 0x57c1f588491536) (w 0x45c0dc855902ee 0x250c4d481ec8003 0x152c2cf8627171a 0xa245e540f182a2)) (q (w 0xe4c4db83f30502 0x26744a4886b1102 0x163c4ba80f112de 0x259c3a6844906da) (w 0x5dc0af81b90002 0x62ac895f0e76 0x1d243a584fd1169 0x3c72078c62d0b82))) (q (q (w 0x27b20b8c22d0c5a 0x156439d81711afe 0x21ac6214171870a 0x7b649e817b932e) (w 0x189c5dc43b99622 0x2e9c3ca896f1afe 0x112479e888b13de 0x25d40b889670e9a)) (q (w 0x44a8822d0772 0x5dc4af80c30ab2 0x174c2ab40018e76 0x2a8c393840d0187) (w 0xea4005800904e2 0x1cec594841d0eb2 0x25ba0b8c3dd06fa 0xdf408a8b8917ee))))) (q (q (q (q (w 0x292c51343b987ba 0xf741be815117ee 0x110477089748953 0x4b44b383d302e2) (w 0x23344f7858b174e 0x17ac29f865f11d6 0x25b41dc8951045a 0x18b41ee837d0e76)) (q (w 0x1dc20b8c4a912de 0x22344d483b98d8e 0x188c1768ace89fb 0x3401c857f11f6) (w 0xf440a482af055a 0x13f424b844107a6 0x256c11685f10696 0x1cec728841912a2))) (q (q (w 0xeac5fe8975075a 0x25bc1ee837d023a 0x36fc4ad44978952 0x26744a489971806) (w 0xeb424b89670892 0x12a44b78171023a 0x5dc000837d07ba 0x186c4a08a6c8003)) (q (w 0x9ea0b8c117086e 0x44b44177858e 0x45c5d9400192e2 0x13f649e8bc4892f) (w 0x262443c888f013d 0x3204fcaaf10c2 0x45c5b0458f8236 0x1dfc4278e0e8b2f)))) (q (q (q (w 0x63a2cec4230f02 0x1bba0c7c1090292 0x9ec34e82d905c2 0x1cec1c382ad0522) (w 0x173e65a8d0a8b6b 0x18a2000c00112ed 0x154c10946239a46 0x35d439080e08427)) (q (w 0x172c7374625834a 0x1d40f481df0076 0x65439f8ce48c53 0x384393896710f2) (w 0x124c2a982131116 0xa6c149834b001a 0x258c58d83af12b6 0x25e42f489ac8f17))) (q (q (w 0x259c4ba895b0e9a 0x1f5e20d84350862 0x25bc3eb87390f15 0xf8c0be818112da) (w 0x1654314478b8002 0x38142ec852e8c53 0x32840ca80c703c6 0x23cc1df83c107e6)) (q (w 0x224c4d1887913de 0x20063a689791116 0x3c400862912b5 0xe7c4b18d3b12ce) (w 0xda4391839d06fe 0x61c0c281810f16 0x320c2c00107c6 0xe7e14d81878526)))))) (q (q (q (q (q (w 0x614314c44f12c5 0x148403e41858002 0x16ba3c5c1e90f06 0x13820c2c1850b02) (w 0x6144b448018a4e 0x21261bf89ec830b 0x228e58d87230b29 0x2d6a050c0a11791)) (q (w 0x6144b848fb8352 0x60e0c1895e830b 0x84a49fc2050915 0x33e46ea49ad871a) (w 0x31344bc49ff8e82 0x383c3dd8c28940f 0x281c4ad85950eaa 0x40c1896306d6))) (q (q (w 0x17a46f8418392be 0x60c2cac9750e82 0x25b4000895f12c6 0x52c1094a8392d2) (w 0x25b43eb8d408427 0x6160c28a83022a 0x6160c280010c51 0x84a314c37f1dfd)) (q (w 0x6144b44213871a 0x1d64536418592e2 0x2a467a8857c9507 0x29b464087210eae) (w 0x2a8e2d4896e9537 0x108c4b38905137d 0x45c30d8a9b1546 0x265c6c84905830a)))) (q (q (q (w 0x2b3e7708949137f 0x258c2278aa312ea 0x6160c28001120a 0x25a2482c52d1809) (w 0x258a0c2c971030a 0x1eec76c4aa38002 0x113c5064b298c42 0x2544506c96d1546)) (q (w 0x26cc5e24b5b830a 0x2d861108efa9367 0x25a25b8c1011331 0x23dc6dc4b5b96b6) (w 0x113c316822d1bce 0x20b25c4c96f12be 0x286c54d89950eaa 0x4745c4896f045a))) (q (q (w 0x6144a889631712 0x20b60008b5b0b52 0x20b44b7886512e9 0x16a44a88963089e) (w 0x25a4000818516b6 0x41c109418592e2 0x25b422781828427 0xdac50341839546)) (q (w 0x13f2416c95f12b6 0x16544af44fd9bce 0x60c551844f12da 0x16561cf83ae8307) (w 0x84e08a821306fe 0x2e641e04865886a 0x25e25adc3690e4a 0x259c4ad874d112a))))) (q (q (q (q (w 0x1f5c08a88651146 0x2f3a432c44f12da 0xebc2cf82930536 0x268c54b8b5b025a) (w 0x228c4ad89791116 0x189c10989670e72 0x1f5c08a818510ca 0x2a8c0c1844f12da)) (q (w 0x2f144df893c8427 0x84c4ba85e90faf 0x77a109caa312da 0x122c49f808900fa) (w 0x3417381a51aea 0xa4c14d86cf0d76 0x29b41d7861d1c1e 0x1cfc36f837f1dfa))) (q (q (w 0x2e9c2e0879712ce 0x256a03ec62d086a 0x225614b886592f2 0x176470282350cbd) (w 0x34ec1df8a6d001e 0x22541d783690e46 0x23cc4bf897d027a 0x251c4cb8877117a)) (q (w 0x10d4227807d1292 0x454551896f0c5a 0x1f600082130306 0x25ba0c1cefd12b5) (w 0x84c03e896d1702 0xf1424a407d92a2 0xf161ab84988427 0xefa03eca0d00f9)))) (q (q (q (w 0x1f44b448959ad2 0x228e2a18b7e80fb 0xe340d28e8309f1 0x78c03c8eea917b) (w 0xb8c16d893f03be 0xe340d28d75081a 0x24fe3ac8423020e 0xfcc1f880c71875)) (q (w 0xa244d18879152e 0x30e4370888b0502 0xdac5038cdb0b06 0x2aca4bfc74d089e) (w 0xdfc72849bf8546 0x379c4a48b8c941b 0xe344d34ab3889e 0x2aa44f08794934f))) (q (q (w 0xa3c00649e18e9a 0x2e0608c8c7496b7 0x315a105c20b0365 0x150c0a14b8981de) (w 0x1d2c6ea41438a7e 0x1e4a5ccc7970f2a 0x2d725d2cdd51b5e 0x1eec41a4b5d89aa)) (q (w 0x4b40718e7a9767 0x268c4c28d71072a 0x8b424a888b111a 0x113c1c783e312a2) (w 0x4540896306d6 0x61403e854b004e 0x2ee66c487949503 0x15e42ec84fd12e9))))))) (q (q (q (q (q (q (w 0x2f2e43984fd889e 0x13f411680e30425 0x152c4b1844f1796 0x403e81851502) (w 0x25440b8895a8427 0x258c1b5844f140e 0x29bc07841718002 0x2524446898512de)) (q (w 0x8b46f3849511ee 0x44b1844f02e2 0x3c6109807d030a 0x25d44b7862d1565) (w 0x410980f112c6 0x9c69d89ea81e3 0x15e44ca875502e3 0x122a109c54b023a))) (q (q (w 0x84c4af448b8116 0x84e03e818501e2 0x13f611685f11365 0x258c4ba88990fad) (w 0x36245c647d78a96 0x22664d189ef0782 0x1f40c280010fad 0x1eec63642138426)) (q (w 0x165e2cb861b0e42 0xefc09f82a5187d 0x198434f874b0782 0x17644ca85c1153a) (w 0x268c4798a6d13de 0x1d641e2888b1126 0x8b450d862d089e 0x25644b3859712a2)))) (q (q (q (w 0x25bc4af859712a2 0x84c078807d030a 0x2b3a03ecaa3089e 0x258c4ba896f089e) (w 0x6000821300fa 0x41203ec38b13d9 0x82c20640198032 0xb8c27c40f1880e)) (q (w 0x153c006840714f2 0x107c39287210a9a 0x3d6c3b341858672 0x260c18586bd0072) (w 0x13e4171840d065e 0x6140068a7900ea 0x1c94390854d0a9e 0xe619c841f022e))) (q (q (w 0x15ea0c2c6d31765 0x44b4420b8d16 0x27bc5cb88f48003 0x18b470e42139346) (w 0xf161c68726865f 0x29ba000c00112e1 0x108c47d45979866 0x23ee0778d2c8faf)) (q (w 0x5e2451c0ef1145 0x38c1d841798c62 0x260e1b585a292b3 0x36aa4d9c5d9065d) (w 0x29bc5cf4a1b8a9a 0x29e64cb886b0936 0x343a540c04b1c09 0x1d845484aa38232))))) (q (q (q (q (w 0x391a548c7210ec6 0x44bb4ab3822a 0x1d2c3158794959f 0x2e5e3188a9c8e97) (w 0x29b25cfc9150725 0xdc44514bb38846 0x18b440281451797 0x2c2432f844f0146)) (q (w 0x23b45478cdd0936 0x8cc064888d101a 0x252c4b8896d01f6 0x2ecc4a84a8f959e) (w 0x1d6454785d90bd6 0x25b41198c6112ce 0x2a3e567894b12e2 0x25c44a58e7912e9))) (q (q (w 0x2a3e4b68a8f159e 0x1e0a584c9851681 0x2ece30e8b418db6 0x217417a8f091b69) (w 0x307c48a89c110ce 0xa141a9845108a6 0x2fde3188dd4979f 0x14ae2f3852b0cc9)) (q (w 0x3b025fecbc10c41 0x3b645fe4c038c12 0x156c6544bfd8f02 0x33e46eb8df48ab7) (w 0x26241178937178a 0x1d0407d8acb14ba 0xe542f08cd4980b 0x2f12619c9851daa)))) (q (q (q (w 0x283c4c485e1126e 0x30cc4468d031bb2 0x30fe07d86c50d7e 0x21ac626cd031bb1) (w 0x30fc555893d132e 0x301660282810512 0x1e521a8ce0d06a1 0x29ea5fbc79317ee)) (q (w 0x1b543c14a7b8eb2 0x2a3e5478968987f 0x9262acacf1295 0x2a3c4af47758eea) (w 0x1e36304878c98af 0xb3c1668ce102d9 0xbf417b80590126 0x30a448e8e0e80b3))) (q (q (w 0x19c16482f8923b 0x1af407c87e70f9e 0x3b343bf855f1176 0x2fdc39f870f0e92) (w 0x5e43328533174a 0x216444589ef06a6 0x14ac5ce888d1326 0xb26119889311e6)) (q (w 0x259c35e805917ed 0x31b453d87850e7e 0x2e7429582c90bb2 0x27bc42c881511e6) (w 0x222c446888f1126 0xd4c0dc82330932 0x31543dd891d12b6 0x2746ea405998ae)))))) (q (q (q (q (q (w 0x5e4332852b0f26 0x23cc5a4816d173a 0x223c4498993102a 0x3d41198cdd111a) (w 0x1644a885eb18aa 0x251c4798b12813b 0x17ac62a8233013a 0x2ca202cc05912a2)) (q (w 0x393c53685cb1c1e 0x259c4ad8bdb0eb2 0x113c2208c5712c6 0x167204ec0590892) (w 0xb264a881798f76 0x722295c75901ea 0xb242e5c49b1362 0x393c0ca82330a56))) (q (q (w 0x1d640bc42c98eb2 0xdf41a582c882f3 0x110462b896312ce 0x315402c8449089e) (w 0x446da409d813a 0x25441be81788593 0x2742f5896312ce 0x1124227844118ae)) (q (w 0x137c2b2405980b2 0x223c4c9881502da 0x126204ec665111a 0x5e61ad8533162e) (w 0x18c1aa88151ced 0x147418940638466 0x2f04563862118f6 0x23cc119809c89bf)))) (q (q (q (w 0x3d4664809d9126 0x2544720852b8bd6 0x315c02c8c55086a 0x17f62fe8b4880b3) (w 0x25c24a3c29b075d 0x39f424c405980b2 0x2b1e30e8c3e9363 0x26a43158cf917ed)) (q (w 0x22346fe817913de 0x366c3a085e91116 0x252c119835712ea 0xf620bccacf00b2) (w 0x313c58d4b178e76 0x259c20d833906fa 0x113c4a8895b12c6 0x20346434b298892))) (q (q (w 0x2ca407a897514a2 0x17a45018bc49653 0x2ca4119834b12ea 0x1644af81791296) (w 0x313a02ccacf151e 0x208440641798672 0x154c0a9859e9653 0x30fe07c8e38973b)) (q (w 0x32224efc9df1539 0x156402c4c578832 0x254202cc787091a 0x315262ec95b02f2) (w 0x317e3c38c55891a 0x3b3415c8eaf02d5 0x1f7c4628d031c16 0x2f1449e8937132e))))) (q (q (q (q (w 0x113c11985e906ce 0x317c02c845308a2 0x31f6627895098eb 0x317c63a874108ad) (w 0x2fe61bf8bf898eb 0x137a5f5c12d17d5 0x21540bc800d005e 0x3443ac855914da)) (q (w 0xdfc20e83af1c9e 0x25440ec8a6c82f3 0x5e44ad834b0b96 0x6543ac8233091a) (w 0x10741d780e31c9e 0x1d645d0827d06fe 0x123462a8975083a 0x1e1c02c8c750882))) (q (q (w 0x33720bcc44912ce 0x1764541409d813a 0x25d465d80e3013a 0x1e1c567827d18ea) (w 0x1640bc8c5f091a 0x259c3a68bf683b3 0x76466e888b13de 0x18c04e85db0bce)) (q (w 0x2b3c13e8cbb01c6 0x123402c817918be 0x14ac4a840598f0e 0x31d44ba8059086a) (w 0x2a3c4af8c5f02f2 0x16624687870ab2 0x8bc3f5406392e2 0x256c1478adc813b)))) (q (q (q (w 0x7661be83a882f3 0x289c3ac8271080d 0x3ce45e944df92ea 0x17843b5452b8a7e) (w 0x256613e89588b97 0x2542541c5f3112d 0x3bd2547c95b1e52 0x289c1d54add8452)) (q (w 0x2e862198a570757 0x14aa5fbc29f057d 0x1e4c56e86e10dca 0x27bc4cb88c5171a) (w 0x2734498893d126e 0x2542295c7410bee 0x2b7607181151d52 0x254262ac5ab0951))) (q (q (w 0xabc2448a0d0a56 0x5246b283d3147a 0x25bc56e83ad073e 0x1d041be8787091a) (w 0x14ae0318c550e76 0x283651e82af0911 0xe7c1568bf91d4d 0x1cec1be8109144e)) (q (w 0x359450683d2947b 0x18a41d6839f0292 0x14ac4ba873b147a 0x14ae1be8787091a) (w 0x1032506c29516b5 0x1d6442480f10ba6 0x14c42948dd4947b 0x1e54381819b03f2)))))))) (q (q (q (q (q (w 0x21e44f788b907e6 0x1d344fb888b1122 0x5ec49e89cc95bb 0x184c0f44b5b8e82) (w 0x126c2298bc898ab 0x317e1ab83451856 0x31d64f389ab1399 0x32164d48dd71865)) (q (w 0x3226117804916d5 0x1e663cc84c51909 0x32564e885f301f6 0xd1424a81f316ed) (w 0x22f43b084f883e7 0x2dde3018613117b 0xd5c22884531809 0x22341448c32980b))) (q (q (w 0x2452619c49b14ba 0x319c0b24cc18046 0x11c4478815108e 0x312a633c22f1a06) (w 0x3ad427c4c099812 0x375c66a4cd19d26 0x33564c289a90726 0x2dde0d28b7703c5)) (q (w 0x338649e884d1ebd 0x27bc4cb81f31719 0x328a0f9c931127a 0x8746774ca399ce) (w 0x1fac09b8df899cb 0x1f7c4268d0319ce 0x2f4c4be4cef932e 0x1b0c15289a3119a)))) (q (q (q (w 0x2854644888b0d96 0x1341a589791dde 0x2114160497d8272 0x33ee02780ba9913) (w 0x263a684c61514f5 0x223456e87cd0d92 0x27bc3a687930dc2 0x22b42724d0d9116)) (q (w 0x34561b58c4a9a1f 0x20aa04ec21d0139 0x26c240bc19d102e 0x2b6a415c22501ea) (w 0x317477e49b18e7a 0x257c56dc95b12ce 0x348e03a800c9a2f 0xe7c5cd4d2583d2))) (q (q (w 0xf4c1e88149055a 0x258c1bf873b07ba 0x1104224844f12ce 0x258c1e683c09737) (w 0x178408a843112aa 0x25444ad8d17151e 0x38f467c8aab178a 0x268c43c89a9139a)) (q (w 0x1d04249888b111a 0x257c4a58b9b12be 0x339c153495586ae 0x24f44268ce1009a) (w 0x265c6818c1f107a 0x114468b8e3d127a 0x31d41ab8449089e 0xab457142a78e82))))) (q (q (w 0x1a3c1f384c10e76 0x313c35e86f11476 0xa5c2188cbb1556 0x22e43c98e3d12b6) (w 0x22444f789a91152 0x124c445888d111e 0x12344af8951054e 0x1d0463a835702be)) (w 0x4aac97512aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9371954901324368175222),(1,7971249444725963217195511197171739),(2,222653386473476),(10,2398315446752919101445),(11,25692699171557228517990405),(12,25388696716618210033680397),(14,974901),(18,8117522257818525302908),(19,972894631594500229),(20,869295344202227862),(28,517265091216675738608827694973047857455226),(32,1261025489796145157),(44,8264713367052251471937),(46,14648047889705121202184),(48,139104127631578),(49,1008876143438897217),(52,386576056485756745253679241136164585996292),(61,108312365498509),(62,1139545959749345443),(66,10994736873683535806495),(67,222654191878160),(76,29015916919841163728584713),(78,1765446791144415257),(79,314465786596499812024301355032),(80,29017208250474767954706456),(81,119696643086575925438324768),(82,16980599021),(97,963886882651070610),(100,1878051627853062164),(102,15237393441090730926099),(107,117658147291287),(120,619035913036677177452637946002),(130,25388696716618210033680388),(151,1126035161202704531),(152,53332018733081),(155,26295833830209098598187012),(161,10256772556582583205911),(163,959369535638675603),(177,38387305919409498479771664),(184,75565833687745197912793241),(186,292768064196681748),(187,801732004144242731),(188,6936800029963476738092),(189,1950128462002298909),(191,29058670654),(193,102816485113900),(194,76776124656499320247771309),(195,99516876472452),(199,65288783485267348429103240),(200,1333100127539552264),(215,986391685037916307),(225,66498484090639526938181777),(236,846777897297813668),(238,532378599941069271115811201170),(246,1715941281379033117),(249,7727912533544550645053586797723672),(256,124825059142337090847719446),(260,5071142201107727433211534411751570),(261,972894631594598548),(265,562187348295793579883531720901981391740981),(271,76473782318448895560229018),(277,1585320401456832529),(284,17047404663),(310,124825206662251983023669283),(326,1918659562392644632580),(339,38388006841624610367504409),(356,22971287808256118655918089),(361,74356833941526190629347480),(388,626464158657740063340095643796),(406,1153061708850094270),(407,1585336894333091927),(408,131403519107230),(412,102815948365981),(414,972894631594459269),(416,6003729429686885799182851891068932),(418,175930383802415),(419,9224480039475191783607),(422,11068532857726914764817),(424,7707625161601091245357957453815838),(432,12886352044),(435,572025878663061589),(456,93393098625440303915671572),(463,12148056210),(466,140754468700348),(469,6936804533563976597657),(476,208915598639149),(477,1148553160681996466),(478,1396149973036613654),(482,1126035160867233939),(486,52174673558427725714604732584797896727),(487,855785096552431766),(491,29319919527918515348176964),(502,29319624348471643982823449),(508,94905362862214706264096794),(510,89070979195029),(511,571992890763812909),(514,855787295844155546),(517,202317522280465),(554,1783460091014864912),(555,37783433305407044301864985),(561,567488191557672990),(564,8670839012738215592111),(581,9371810785588482916497),(587,76473265926722715320033433),(592,842273747579035798),(596,972895729294418073),(598,76473782570671367897391287),(611,486432744784920584),(623,3854123346672549273603390240366716),(632,222658218901580),(638,4686035998006323953693),(640,1531270608053706772),(646,126941195970631135958433804),(655,8154384221869138354346),(659,4685950429615417335854),(661,3732416507835824420457462161219646),(663,1585320401322909713),(676,14647120165776485146642),(682,9224371956933029175443),(685,38386531012023421849935897),(693,139103993102500),(705,571992890763812900),(706,9408947465916891193494),(707,3320801272524366372887),(708,292183169190877664491053121606),(710,12618104419007823659030),(711,959355791340642450),(714,846776247694557330),(715,1787964790355173405),(718,77380587633841937212391581),(721,4612235504314728464413),(730,1144023169285595299),(736,14093884496543493054526),(737,124834135071054884078067732),(741,1711436586065551445),(743,792301272364166625480484732944),(766,56494705144215067146147937672832974868),(785,6003868097409729115937185225539600),(786,470474041341850402655652970643),(788,1139513522411446420),(791,175928370536465),(803,4686035995256739479588),(811,1053966022695665877),(812,911162256293746265368415289374),(820,1148553160681898150),(822,75566940505900969258008722),(834,222108463161378),(845,74357756449884256280567958),(849,1657385143193329712),(855,124826092376219787239112746),(860,9261323968782303264931),(881,274849892356353988269101416452),(890,4686035998008136097841),(891,117108861280405),(895,74356870875548934120857753),(908,15938536383717355175986),(920,968358040913584221),(933,14093884494344469831742),(950,572025877857476637),(953,11068393247788337758237),(954,636377654011996476981967519868),(964,180333933264904),(965,42041906513849320543678717239074357380),(966,9335052420825262547101),(971,1720444884026638398),(972,126035128763691272176345108),(975,140203773345996),(976,9408979023553500029150),(980,1153061708313116862),(981,169334790332466),(991,292763115857379348),(992,732889520465272166948641447964),(993,216056316706820),(994,27202085455049552476389380),(995,218255339962372),(996,51509978373941032304083220645420351492),(997,220459195646028),(998,1878047776877813765),(999,224852409729028),(1000,1711436585864274005),(1001,128450877253388956818538501),(1002,217706389553168),(1003,9335038892430503157908),(1004,213858098855952),(1005,3481897),(1006,169878103629849),(1007,3547417),(1009,3219725),(1011,3350797),(1012,202326179414064),(1013,215507366297616),(1014,129660873038216801711955976),(1015,220455168622608),(1016,129660319644891343849947155),(1017,224853215133712),(1018,127242468005662085500534803),(1019,128451984121095870547787811),(1020,129661795582611912733114394),(1021,218260172464162),(1022,130568490019389275818967082),(1023,15385134061506068627506),(1024,812127053077128869831902789678),(1026,3252503),(1028,153388986351692),(1029,292182262238213470250569220116),(1031,154487894016032),(1032,1837526928593756245),(1033,3514649),(1034,3449113),(1035,10662623415065137864722),(1036,2150123602706401580692780295102491),(1037,8670771450496058425507),(1038,774654873592659988),(1039,427414925790639929054041969334664504246290),(1040,3416349),(1041,2531625),(1042,9224214310602019152016),(1043,3547421),(1044,15532708014095745040434),(1045,25692072022790019326615574),(1046,810742495289262135),(1047,9076653869361651662980),(1049,74356870862036485904023684),(1050,1153060608666984621),(1051,141304157175905),(1052,767558489956258392607069175812),(1054,3252519),(1056,3350823),(1059,3449129),(1060,1139545959749345461),(1062,3547433),(1063,8744815141316982169778),(1066,9224227824150619988131),(1068,3416365),(1069,2531629),(1070,3481901),(1071,3547437),(1073,1391629878721429524),(1074,175933403701310),(1077,3547445),(1078,292170473846215003929512673288),(1080,3449143),(1081,117108257234972),(1083,3547447),(1084,3383611),(1085,3416379),(1088,3547451),(1090,38083487868852574695440400),(1091,3350847),(1092,116012168552597),(1098,945879886451055143739527192614),(1099,216061149134924),(1100,68625776815248360883749907882540720178),(1101,3252549),(1104,3252551),(1105,414377898519445523),(1108,3449161),(1109,3481929),(1110,3514697),(1112,213862125879372),(1113,1139532766214004890),(1114,217710416576588),(1115,32040076413534074370097180),(1116,3481969),(1117,224307486343244),(1118,65893984287358909412515987),(1119,12617996332616766644249),(1121,1950150457066651684),(1122,3449173),(1124,4612172453921891262489),(1126,3383639),(1128,2892119),(1130,4612172439626294001684),(1132,12550824068),(1133,5071181815188910778404036479852698),(1134,118789506040538483139428372),(1139,11437512784544503603238),(1144,76472675527300427052908684),(1145,3514721),(1146,11437512784544503603222),(1148,990909029164671124),(1149,1531270607113986067),(1150,477435988608696324),(1151,11437373172956055117849),(1152,7859155234852317593747),(1154,911162256293746265370294337566),(1156,1148521271623344298),(1161,1067470223769706644),(1162,218256615301124),(1165,37783433399989785114329138),(1166,1153060605445644445),(1167,8302025745498272915603),(1168,636372513937346227216120504460),(1169,8191345281055680061594),(1170,2548021),(1171,4353710854812477866004),(1172,65893984296366659362726035),(1173,83568588398613),(1174,7121285486199130292377),(1175,140203572158634),(1177,4612172460518826811417),(1178,114852564954773951252668446),(1183,5152358495022741933637719016284307),(1184,1130524467246309524),(1187,846776247694557317),(1191,9335047913369357680668),(1194,9297731035179180892212),(1195,990910679573217413),(1196,846777897162416149),(1205,139101174472732),(1212,175926223028269),(1213,1139548160517439581),(1214,2576175540340105193778476141092889),(1215,4685972930018952011829),(1216,123706736386205),(1217,4612235504314862706717),(1218,3416373),(1219,208915598770235),(1220,3449141),(1221,9445872513899807908021),(1222,9445872513898734166044),(1223,3911115109376611991556),(1224,864796144299327633),(1225,3416405),(1226,139103926198485),(1227,3547457),(1228,169328482099220),(1229,1697253593662491852804),(1230,14093884482798926413883),(1231,4685909891719199416349),(1232,292760366474330120),(1233,3383607),(1234,292173496603562474860051693590),(1235,1126035161471213715),(1236,3416445),(1237,3121473),(1238,7932942211147155800211),(1239,4685909891718796730393),(1240,7932928714643804045465),(1241,1585388573392904279),(1242,584378427639960483573290868876),(1243,169328750534676),(1244,3514709),(1245,3121461),(1246,37783433354950488090910740),(1247,207990550768935739068799688708),(1248,169328347856941),(1249,387348603703902224),(1250,1878122549037973612),(1251,7859159751647963676829),(1252,15237560108916392214578),(1253,1153060608666992827),(1254,1711436586065502237),(1255,990910679572750483),(1256,563000536660877337),(1257,3121467),(1258,292753769136070676),(1259,4686035973816061370404),(1260,238047824592916),(1261,4686036009554215968830),(1262,3449175),(1263,1544804497485185075),(1264,38387748627738325544263718),(1265,9335178530960543547549),(1266,959370087072440467),(1267,175926222757913),(1268,100065961246871),(1269,137453383598258),(1270,1139545959749345458),(1271,3383679),(1272,11585253403306211369010),(1273,129756667609221),(1274,12986944728738130567197),(1275,38387896309803697845026864),(1276,3121521),(1277,9076770979996407218326),(1278,9224227823600461521050),(1279,940872817863847740869385109520),(1280,2892097),(1281,209461327560736),(1282,1139534415213011092),(1283,292768064196722733),(1284,3579082717203660144672),(1285,8302007727800892760212),(1286,99517413499026),(1287,3911115109377417396240),(1288,292172589650934328110566522900),(1289,115457101795695840444506167),(1290,35665599322621070972993544),(1291,3137889),(1292,314473646569911886701293961296),(1293,1139531116745236628),(1294,4685968426419525935152),(1295,117659959255191),(1296,76473265944723370471096468),(1297,3219755),(1298,2629941),(1299,99516675203221),(1300,869298094323474579),(1301,846777897163366547),(1302,7859128224799693914259),(1303,3219739),(1304,8782892482311230442357397299298312),(1305,9408839395470833500310),(1306,1531271707766587412),(1307,240188780772717486579109855257),(1308,990912329042010260),(1309,103366442524835),(1310,5132058753049614443774444026691730),(1311,37783433354926297895436300),(1312,66498484090639526938181765),(1313,74355727132375418508853392),(1314,12819243169),(1315,169885753966600),(1316,106115691405456),(1317,101167352012950),(1318,1387138925356941332),(1319,4612235483973226364940),(1320,1878069770600488980),(1321,208915598639163),(1322,1153061709319864540),(1323,1139511872942612643),(1324,5152341173534742342002605238239382),(1325,176475173322772),(1326,2398315446753187594260),(1327,6936791021115491508372),(1328,1139510223138218132),(1329,2398342471100536193044),(1330,105014837387408),(1331,1535756613347213332),(1332,139103926198300),(1333,9076667381809868628118),(1334,76776124724053316537417916),(1335,218273728077853),(1336,4686036004055584038967),(1337,1153061709319774413),(1338,16980598988),(1339,6085460710890110692861538700902412),(1340,130868618288729261569458205),(1341,1153060607593242781),(1342,75564800543957035869487248),(1343,3984933615818724737053),(1344,2029317504987400577028),(1345,14499703850169487016021),(1346,9445881521098324631742),(1347,9408979025751650787518),(1348,140200551866512),(1349,1153060607928795309),(1350,11585104753182225391642),(1352,1130524467044769940),(1353,1139548159443689645),(1354,208915598639155),(1355,1396185707433091094),(1356,3121493),(1357,628950012780196058994830704788),(1358,1720444882952634419),(1359,11585127269531094761514),(1360,12618104422856248696854),(1361,846777897163366533),(1362,1783461189653897245),(1363,169882936098924),(1364,1396185707433091110),(1365,208915733127276),(1366,25692736069540179337207812),(1367,169328750534692),(1368,1783495275789672497),(1369,6789217065776431997081),(1370,1441221704109449264),(1371,1153061709319676109),(1372,106114751643692),(1373,12544222867120810532893),(1374,9445872513898734166197),(1375,1139531116543770772),(1376,990910679573217485),(1377,869297544769216676),(1378,869297544567750809),(1379,1139548158437064861),(1380,116561454334093),(1381,1387155418031357977),(1382,1148553159004086455),(1383,1144037463540572278),(1384,208915598770275),(1385,97318457409695),(1386,209461327675440),(1387,4612172442925231693872),(1388,562985691509088301),(1389,99509694988316),(1390,6510967955209461147283989803171869),(1391,169328750534701),(1392,9335110950025413558412),(1393,111233277576635010706341936),(1394,2629913),(1395,119859250946199),(1396,128655344099495),(1397,1396180759630766127),(1398,71334187369106840803901597),(1399,1333091881000837125),(1400,117111747092643),(1401,13758660749),(1402,234990100538392389357105391839128193584800517106909196),(1403,15839035461),(1404,169881794904112),(1405,139104127525077),(1406,8117414155483206656027),(1407,66498041368780108373065868),(1408,153933775577108),(1409,436895897461702681),(1410,9076757466447672205490),(1411,7932955736791659724953),(1412,15384998935372285378580),(1413,37782068178774002191540244),(1414,7969961829224420925593),(1415,1441187619047448601),(1416,1711437685778554909),(1417,193520556802080),(1418,2695489),(1419,855784546461073558),(1420,53332018438169),(1421,846776247694762132),(1422,16980598910),(1423,1053944579265757355),(1424,64987511238522682488291475),(1425,71334187369105191335133341),(1426,1004422576154566802),(1427,9261256434031359631513),(1428,2335001),(1429,7859182273494592667801),(1430,1955517018993661739016),(1431,2695477),(1432,869295895300423853),(1433,12986944727638283100185),(1434,106114751766686),(1435,11437373172956055093273),(1436,563009333223882800),(1437,563017030879019056),(1438,4612235508165166907412),(1439,37783433354950489835978772),(1440,9335178522163913654445),(1441,13154680941),(1442,16624427273292065200537604),(1443,169328482099236),(1444,1531291499445788692),(1445,11843201542577665228825),(1446,26296534919090384597680153),(1447,12544348973407935283220),(1448,972894630655189140),(1449,7969952807730374017172),(1450,472948712273240620791474864276),(1451,65289853454974268908798100),(1452,175926222888992),(1453,4686035991409254113309),(1454,180333262413841),(1455,382841706615382041),(1456,1842025578270933025),(1457,11437512780696078565398),(1458,1139548159443697773),(1459,1955580069388444925960),(1460,5071181814282179479670321510105242),(1461,2398292919958219440136),(1462,12214853751),(1463,842272647731773588),(1464,1387155418165714973),(1465,35665710034614559919357984),(1466,202317522280513),(1467,557129844091804505550192017555),(1468,4685896368825488023597),(1469,1711436584387567645),(1470,8265132254051043573908),(1471,3394583760614417907732),(1472,6936804533563640979589),(1473,140204511477938),(1474,10330424393002091962376),(1475,10330568524683177787400),(1476,1531274456545533971),(1477,66497856833785376866992273),(1478,14093884498194169839678),(1479,1387141124380196884),(1480,68010194762987969937875091),(1481,6899884019419941470371),(1482,131403183644834),(1483,14093884482797248602143),(1484,945824577762658276045257687056),(1486,9076798002144061350035),(1487,1788098380413829124),(1488,9334881263146218397849),(1489,202317388062768),(1490,7748194941031549023410162369806352),(1491,14093884482798926438459),(1492,1878069770264944708),(1493,140200551833744),(1494,169328482099245),(1495,106115691372688),(1496,9076793500193768792262),(1497,9335178513916435472541),(1498,55617339931263982684496008),(1499,1531274456680013844),(1500,7748415323679420395048113369759767),(1501,9076798002144061104275),(1502,1955580078185410494484),(1503,9298154428528259072029),(1504,8154447273364238590130),(1505,129753379152005),(1506,208915733127260),(1507,103367843581523604846297110),(1508,29015916919841163728584720),(1509,50583239565331),(1510,130856313733286),(1511,2576026970911406459764335368601604),(1512,139101375594540),(1513,38387305910397901178519568),(1514,999917878962176150),(1515,1126035160867070115),(1516,1333095729291616264),(1517,8670825501939333521581),(1518,9408965512754416566462),(1519,8670825501389309190301),(1520,539807145985702535554175017108),(1521,77078245480485829981429950),(1522,209460522156052),(1523,4990007608212622220898556349415561),(1524,9445881518899032973502),(1525,855785096552529943),(1526,1445673074249859080),(1527,563017031013466160),(1528,64986884076261718724296848),(1529,16980484314),(1530,609131788111892360949530804372),(1531,1333157302144106504),(1532,1139513522411446436),(1533,11400637310795862392858),(1534,42540427933784759116402915815586152604),(1535,230905831440492),(1536,9408965512754617630815),(1537,76472638611309125105328268),(1538,38388006841624610367512601),(1539,137453047832754),(1540,1788098382561452057),(1541,1148548761762881719),(1542,25993159635432724009992196),(1543,292760366205837332),(1544,15385147560757058314260),(1545,1391681010508931092),(1546,163284725137456),(1547,202317387923501),(1548,1531274456545263621),(1549,38385571736276898901295112),(1550,2029317502238957109252),(1551,1783495275789672464),(1552,146090526637718666236546646020),(1553,28713242729567838944772100),(1554,11585951426613367660589),(1555,180326417088537),(1556,1153060607593250989),(1557,21475369022),(1558,17613812553373561905920873936061702171),(1559,93696436758871099528314884),(1560,2629947),(1561,2535563669437265168284874898145300),(1562,1783601382822518813),(1563,27204003916433218269806615),(1564,4686022467965317169199),(1565,32038231518424479794610180),(1566,33549388792942766262992900),(1567,1261054627055607813),(1568,846777897163399315),(1569,11807303385682694021149),(1570,846777897163530403),(1571,9445746396616224669791),(1572,99135090354650335810813960),(1573,1387155418031472665),(1574,6491133663879734460706272143679492),(1575,99516675235989),(1576,162730942431257),(1577,38387490355314590004428804),(1578,68009641365157813406564492),(1579,842274297536200877),(1580,4685765761137155244052),(1581,16980484140),(1582,842272646120177692),(1583,96718751474546356437319696),(1584,38386531012023421849829401),(1585,382835107800809497),(1586,84628386424216047893815318),(1587,4989943235028162949815376562782225),(1588,77378373745326616365867168),(1589,100616522416272),(1590,9445872513898734067869),(1591,175926222970927),(1592,11806488200064876650521),(1593,2398315447853504561184),(1594,4612235504315533598745),(1595,141304359002208),(1596,141304223744096),(1597,12886352031),(1598,99516675170332),(1599,11068816619138860818444),(1600,139103993299132),(1601,8191345279406278180960),(1602,126035128763691272176304132),(1603,1261054629270233113),(1604,228700969009160),(1605,4685855836428640165913),(1606,5755956154883662897177),(1607,14093884494341919203351),(1608,77682560577619534917451926),(1609,1531277205727518740),(1610,1878069769794920473),(1611,119311239938145),(1612,7748194942241065201893242218725392),(1613,169877768011801),(1614,1955580078185276186644),(1615,1720444884563222575),(1616,14093884494344469569567),(1617,10921796579616537034760),(1618,14093884496544901898271),(1619,124826276785104381853261853),(1620,1387155418434150425),(1621,141304291393633),(1622,1531276106215890964),(1623,10330604558978157584404),(1624,945870819507408005981089767444),(1625,1139548159443697837),(1626,175926223003695),(1627,1441187618846138393),(1628,866660789736636187310775582740),(1629,7084396500551222886548),(1630,869298094457921684),(1631,1837537924649664558),(1632,1787966988774432805),(1633,1441221704109482029),(1634,815240603533222034),(1635,162730942447621),(1636,1441205211435089949),(1637,1585320401322614801),(1638,139101375668388),(1639,1261043631469527057),(1640,70729687574825176061591709),(1641,869298094457921700),(1642,126035128786209270313287684),(1643,1765480877145907216),(1644,1261023840260227089),(1645,175930383802427),(1646,1441205211435089945),(1647,14094316844858177667134),(1649,93696104717477774434230294),(1650,1783461189653897241),(1651,162730942423048),(1652,15054074455645969932308),(1653,65288783381669163501232261),(1654,49187115527854839822308354698695090184),(1655,71946230051963542810423438158803828740),(1656,1333095729493024803),(1657,119996808316967952448692242),(1658,140202431144114),(1659,1711436586065559629),(1660,1711436586065502285),(1661,62870636594534725597626501),(1662,14093884496544902504510),(1663,10330613560679854186504),(1664,1441187618107891729),(1665,175926222725137),(1666,7084396500551826866197),(1667,115457101795695841518247991),(1668,1153060607928787101),(1669,1955562057739050041360),(1670,29322792856899579216824788241527826900304066224146),(1671,235849942335496),(1672,846777897163456669),(1673,1932057985513848840),(1674,1387155418165714969),(1675,31889327226908),(1676,111234678988720773255528494),(1677,11437512782895235981337),(1678,10330325317109160247304),(1679,116561924366477),(1680,1711436583582261277),(1681,779211806514233485),(1682,544750443182392329141432254610),(1683,1585320401322631191),(1684,58035376137028564168147092),(1685,15238014977428371193918),(1687,1715922041267961924),(1689,1126035161471164563),(1690,85837127659277656353087508),(1691,124826092412250233525387314),(1692,12987070831176964055057),(1693,12148170884),(1694,3394583760616229994504),(1695,12148170917),(1696,103366442524820),(1697,28412966877252667945926681),(1698,68727664672813),(1699,1657456068538499120),(1701,169882935853115),(1702,4612100396326310027289),(1703,6896281737849742154155923203063824),(1707,2892057),(1708,209464347951152),(1709,572025879535648816),(1710,4612172457769041264672),(1711,216057726263300),(1712,12282388612),(1713,1058448727910678691),(1714,9076622342513851834518),(1715,869295345343078544),(1717,963870387829194903),(1718,819743653069250706),(1719,128654404575399),(1720,11437553318590417379350),(1721,25692072022796068251238425),(1722,9224227824150619857043),(1723,176480005865580),(1724,3023169),(1725,1441205211435089951),(1727,14160674900),(1728,117111210131602),(1731,990910679572963476),(1733,11611185298),(1734,162732083281945),(1735,1400655222401269792),(1737,35666521794940442994188313),(1738,162730741104665),(1739,2810197),(1741,11806353092076257017881),(1744,202317522280496),(1745,93998668479510228742160406),(1746,38386973832963681820024854),(1747,1261061225534693401),(1748,103374594981762692249215001),(1751,4686026979260921790480),(1752,990910679707459780),(1753,12618104422856248696902),(1754,22971287808256118655918084),(1755,194068164771872),(1756,193520556818464),(1757,104465886896278),(1761,37783433354953239219109968),(1763,162738794405913),(1764,3394583759515912667144),(1765,9482702919763586662558),(1766,2398355970353002627080),(1767,314474553264218049226805329945),(1768,4612235510914550038560),(1769,218273728077844),(1770,4685972943763988004880),(1771,25502392427),(1772,762587084164157736837386993668),(1773,1788098380413829145),(1774,7708078285741688073339318464585778),(1775,2398315440155648008200),(1776,563009333223882797),(1777,792313665255936879660489957424),(1778,37782916796570231655292976),(1779,15975411828326790520885),(1780,14611532742964030554209),(1781,208915598630941),(1782,208915598680155),(1783,3121449),(1785,118788399289918011486683140),(1787,1769961385082691605),(1789,8302007727800892956829),(1791,12987070831177568526368),(1792,106390084249006641368277017),(1793,1531270608053239813),(1794,2029317504987400634372),(1795,1724931987959431193),(1796,2576175533691013271466408600313881),(1797,1441205211434975257),(1798,208915598762029),(1799,139103926198429),(1800,129755526832261),(1803,12987079838376621899805),(1804,208915598770227),(1805,1387190602403561508),(1806,193520556818524),(1807,959366238379024541),(1808,114860497212369227316109332),(1809,55012803315556162741665940),(1810,138004414431419),(1811,12544348967910376710164),(1812,129756667682949),(1813,7969822190145161576581),(1814,65288783381669163635441796),(1819,9445881518899301408958),(1821,1261037034869563397),(1822,208915733127213),(1823,1261061226339966996),(1824,1139514621721305151),(1828,1067448780742549666),(1829,14027366544),(1830,959372835784401053),(1831,1139515171880214682),(1833,1657456061760274480),(1834,14093884482798926389303),(1835,15495837047794686419029),(1836,66497856833787026402918545),(1837,990909029164441747),(1838,75566165760667020611002522),(1839,563009333559009305),(1840,116561924366485),(1841,9076626847213796245663),(1842,66497819940297229112336524),(1844,9445872506201146138781),(1845,2892085),(1846,1153060609606901948),(1849,9334899274795613192332),(1850,117107988783132),(1852,563003285439946777),(1853,7969822186296669536388),(1855,77682560577619534917410966),(1857,75566534542408513138040986),(1858,7969822186288145670153),(1860,2474746155116667824822939088732185),(1862,119695462494940364351602718),(1863,66497819940299978696794260),(1864,129755526570117),(1866,9445872506202085826686),(1867,8191345281055680061597),(1868,8744815141316914987162),(1869,3579060210200035606557),(1873,74356059205296692592320662),(1874,218256615186450),(1876,4612235505416387403796),(1878,1711436585126076493),(1879,25993897577256564964868112),(1883,8080529691580627828893),(1884,37782916774040687840886804),(1885,15385147566806989971476),(1886,238047488933896),(1887,846776247694680212),(1889,1058449279075770522),(1891,990909028023566469),(1892,9445872500152691040382),(1893,38387490193164662453977092),(1894,1531274456545304595),(1896,1139531666702049437),(1898,1878069770264682516),(1899,208915598860396),(1900,1153060609606656188),(1901,15906586797),(1903,139104127500461),(1904,14093884498192760496190),(1907,7010587004608913285269),(1908,465521675725584822268471689356),(1910,2580791),(1913,93696104699460626340290579),(1914,1441187619047473169),(1915,229256563998828),(1916,990909030104080532),(1918,102816485318804),(1920,846777347407552660),(1921,169328347815956),(1922,824258248618221716),(1923,4058644019924580040736),(1925,38387453349228756594982957),(1926,309517956961058164455071956996),(1928,100067236470951),(1929,1535796200598241372),(1930,743129675865522184),(1931,7859159754946901352605),(1932,3911115109377887215634),(1935,1139548159443574941),(1937,208915598884909),(1938,6287839147605864010397130856464388),(1939,208915598516253),(1941,9482495751981033201812),(1942,66497856869822970247463045),(1943,208915598639181),(1944,208915598680141),(1945,1387155418434150429),(1946,1139511323186667673),(1947,9335178530961013301421),(1950,1441221704109482016),(1954,121504357056540),(1957,1153060609606557869),(1958,7140274776597630169522229465055262),(1959,102816351010948),(1960,128657491927237),(1969,32039854976018154646650896),(1972,1441205211434950681),(1973,100067236438181),(1975,619034704184649047666267979927),(1976,15839297573),(1978,1148547663123669165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc45a8ea519a9 0x33e461985e10206 0x22344d48dd7178a 0x2a3e1ab87410936) (w 0x184c03c83fd03d1 0x107c5ef876309f2 0x2e6e12688250672 0x2e6c4ad8285149d)) (q (w 0x2a3c5e480950122 0x259c4b18b5b12a2 0x1d0403186551296 0x114422784490882) (w 0x293e602835708a6 0x14fc342836b0e31 0x26431b8ce71946 0x21044708c09194a))) (q (q (w 0x225c27888b5151e 0x2f1467c85e11176 0x26a44238b8d139a 0x1b8437289ef130a) (w 0x222c446888f132e 0x195461589db06ae 0x2554527874100c6 0x17f638785fc8e33)) (q (w 0x38f238cc71912e9 0xf424aac35315aa 0x1d462a49db8e76 0xb8c006898109f2) (w 0x3adc2038d7505b6 0x8bc77a4a4f8672 0x32bc6568a0e951f 0x89407a816695ab)))) (q (q (q (w 0x2e6e2808dae96b7 0xf7478084df0751 0xe1422087651c82 0x1e3c26d870089bf) (w 0x14fc2c6858b0ac2 0x246446b88cb06ae 0x24543fd89c88b1b 0xaf4663853d0502)) (q (w 0xf64370829f0e4e 0x32e40a8873d0f22 0x18c32a858d12de 0x4041c287590882) (w 0x30d40bd89491196 0x310c43387db10c2 0x126c11487ef11ca 0x113c4b184df12be))) (q (q (w 0x114c1ab844912ce 0x1c3c5cd458d88a2 0x283c6ea86a28f1f 0x228c28089c90bc6) (w 0x16340a0814306e2 0x218440282290f1e 0x11446218c350936 0x232c080835708a6)) (q (w 0x137c4af817b1232 0x11244b3844f12c6 0x2a4c4ad41419296 0x3241cd85d9050a) (w 0x1d640a0888d130a 0x258c26f895f0202 0x252c2248967089e 0x3452084f88283))))) (q (q (q (q (w 0x50e17282e707fa 0x40c5c58bcf12b5 0x22344c28dd301c6 0x23c0488c1f18be) (w 0x6a420382c70286 0x93421181a50342 0x5044a88615043e 0x1d6422080630caa)) (q (w 0x258c26f895f070a 0x252c2248967089e 0x87e114849a8283 0x50438c42e786b6) (w 0x17d403281cc8283 0x5560aa808e839b 0x3bc1adc3710729 0x257c080817489bf))) (q (q (w 0x1074210895b0b1b 0x1e3e1cf8bf88d47 0x1a8c2c683dd1456 0x1fee1ee8ba08b1b) (w 0x17642b1caf70ac5 0x9f438b8cb30dae 0x257c080839b072a 0x22344c289930ff6)) (q (w 0x1d644ad83570926 0x1c64351858d070a 0x256c3fd895e8b1b 0x5042c6894a8d47) (w 0x40c1b78eca8b1b 0x5d45038f0b057a 0x137c4478847050a 0xd5c249888d130a)))) (q (q (q (w 0x20941fe8b8a8ff7 0x1fec4ad48258672 0x3cd4211895f104a 0x1d641d989510c2a) (w 0x1c640a080631296 0xccc78847fb8b1a 0x19a639986688667 0x1612196c7330659)) (q (w 0x1ebc53945858e6e 0x12861c284a0904b 0x239a451c73d1739 0x7447a48e7803a) (w 0x29063048ed091eb 0x3b9a539c4311e59 0x1cdc5664b8b870e 0x1bfe1ef86fe959b))) (q (q (w 0x63a45ec41f1179 0x108c601418f87ba 0x2e7621b8bb29737 0xb4a5d9c72f1b25) (w 0xe3431242d3870e 0x247621b891c8c4b 0x2dda0ecc3dd03b1 0x744934b77883e)) (q (w 0x269600e89a4924f 0x3a3a508c01d1421 0x152c0ee4bcf8672 0x20be39d882e83bb) (w 0xb22419c73d1065 0x11644f040938126 0x278622f8c388593 0x2dca601c01d1bcd)))))) (q (q (q (q (q (w 0x1d642ce4b73803a 0x28f61bf8a3c8b3b 0x3a225aac20f16a9 0x107c5274c058e5e) (w 0x84e00e8212949f 0x1e12604cbb31c11 0x1bfa619c5110a26 0xa4466646ff8e7a)) (q (w 0x310e1bf8c569873 0xb22169c73b05a5 0x1cf425642c98e5a 0x28f620e8a3c895b) (w 0x14aa1a8c34306a1 0x5044a5895f07ba 0x124c44689851e66 0x16340a0896706ae))) (q (q (w 0x137c0fc8c228a57 0x27bc4c283f30f2a 0x2234140828910f2 0x336c04f836d1116) (w 0x25443a68f3512be 0x19540a0871912ce 0x1fec295894b00c6 0x254479a895e8a57)) (q (w 0x1fee0a08c2a8b1b 0x289c30082df01e1 0x1d6458d8cb30212 0x15043fc4c2386fe) (w 0x308e611895a8ff3 0x1b2403282d705f5 0x289c1d74c5589da 0x13e41cf8a3d05d2)))) (q (q (q (w 0x16ac39c86111776 0x18cc5f9896f0f06 0x2e645d286270b6e 0x6e4043885318aa) (w 0x223442c875907d6 0xdfc4a5888b13de 0x28741df4a3d883a 0x2e661ab86e5054a)) (q (w 0x223c4238cf11479 0x1af463f4a3d92c6 0x17640ca8783081a 0x71e3ac81cf038e) (w 0x10342ec81950395 0xbd435e82c70f06 0x38c1d7827d069a 0x1d64114805b038e))) (q (q (w 0xf020e5c41d06fe 0x268c0fc81f5153a 0x4ec3fa4bbb93de 0x1bea3fac3770a86) (w 0x802629ccf118a6 0x314a100c635027e 0x17642f187830d7a 0x1fd40e481cd00be)) (q (w 0x71e4238759038e 0x73639c812f073d 0x25bc0e380e3075e 0x28f410c8bbb0402) (w 0x20843ac80630396 0x22e4447888d10b2 0x2e641ab837f1122 0x258c38c895f083a))))) (q (q (q (q (w 0x1fec44589a30a56 0x6e40318c230282 0x1c644af841d1296 0x1b941528894838f) (w 0x71a0e5c9ef1346 0x2614295896316e2 0x34320e3c7fb111a 0x1ea100c2a306e6)) (q (w 0x1a3c188830d0156 0x256c21982970dae 0x257a03dc1b90402 0x1ec38c40ab92fe) (w 0x268c54b80c71552 0xfcc0cd83f1058e 0x1e4c055837310f2 0xd5c249888b13de))) (q (q (w 0x71c4b3874d0282 0x1e2a03dc52b12c6 0xc418381a10916 0x1e0c0f483af03c6) (w 0x108c3ac837f022a 0x8062958962838f 0x293c0a182711c91 0x101c3c187d7075e)) (q (w 0xdfc5c88115038e 0x108c30a824d0eb2 0xce41fe8d248287 0x108c0a1882d127e) (w 0x252c4a8824d0c2a 0x1c441e04143891a 0x8020e3c1ef194a 0x50438c87870286)))) (q (q (q (w 0x50e03d852b00c6 0x78a0f7ccdb12cd 0x2ac21a811513e2 0x222c43c89ef0f26) (w 0x1d34126861503de 0x259c4a5895106e6 0x1ec0a0871900c6 0x1c0a03dc2010286)) (q (w 0x35144ad40ab8142 0x25c4513852d1dfa 0x12a40a885ab1496 0x50638289750472) (w 0xabc5138b550911 0x2c1c0a88d651496 0x1ca4246837d0472 0x17ac1168a088287))) (q (q (w 0xf740a0814283df 0x743c3895f12c6 0x5064a5807b0e5a 0xd4c22081ef12e1) (w 0x16343518b070b56 0xdf41ee82390952 0x252c03d801d0f0e 0x1ec39689630282)) (q (w 0x1ee03d801d12be 0x1c644ba801d054d 0x54c4d6414180f6 0x5044aa8d168287) (w 0x25d463a801d07d6 0x50638c807b0e0a 0x29cc3478b2309a5 0xb1c35e85d9052e))))))) (q (q (q (q (q (q (w 0x2a7c76b876b032a 0x10c443c89a907e6 0x124c4ad888b111a 0x5044b3844912aa) (w 0x15641ab8c7512a2 0x25d4382870b00f6 0x1c6400e895f0e32 0x2b1c64084f88283)) (q (w 0x8063ac86151d6e 0x1c9c061c0df0185 0x1d6439d837d0ab2 0x1104153c1411c9e) (w 0x4a45f98bc2860f 0x21241d785530aa2 0x57c2ac8201039a 0x10743ac873b06fa))) (q (q (w 0x328c41e8ce48253 0xc1a1fec3b319da 0x18c03d81410252 0xc1e22489670882) (w 0x12265f9863f0f19 0x12644478815190d 0x2d7c03d448b844a 0x2b42d886788a57)) (q (w 0x2fcc4248b9b0b9a 0x254430a89810f06 0x11ec23c808f0a56 0x1ec0af8559054e) (w 0x1d6439d830700c6 0x1e0a153c141083a 0x122c4a886150912 0x1d6420e82a708f7)))) (q (q (q (w 0x18c1ab814100f6 0x20ec65142a7860e 0x136434e44899bee 0x259c645807a8917) (w 0x1341fe45cd854e 0x38c13e8cba8bc7 0x20544238b0118a2 0x9410a8499111e)) (q (w 0x17344a884350c2a 0x57c2ac848d054e 0x1ec1ab81410eca 0x2ff2153c30700c6) (w 0x1d6409487bb0b3a 0x11042248e4112ce 0x50403d8559091a 0xa9c3c3823906fa))) (q (q (w 0x1d6420e847a8253 0x32344b3430786ae 0x50411c8129060e 0x11ee153878700f6) (w 0xebc62782d904f5 0x19d433788a3141a 0xabc21a837d1516 0x1224580459d9302)) (q (w 0x256c54f82cd009a 0x21e440a88470b3a 0x126418a888b111e 0x185401282151302) (w 0x1564183896708f6 0xd5c0a0876502be 0x8e438583b300f6 0xa9e09482a70f0e))))) (q (q (q (q (w 0x4a41538b0312e1 0x31043c7412980f6 0x10d40af848d07ce 0x113c09c882b12a2) (w 0x1ec1ab812912c6 0x8546c742a78282 0xa9c4b38025152e 0x4e441589510c2a)) (q (w 0x5043b2815f0ab2 0x258c227807b06ae 0x113c29542a78252 0x1d640e68bf8860f) (w 0x2564628431586fe 0x223c40a88471602 0xc5401282150932 0xc1c4a884350c2a))) (q (q (w 0xf9c22782a712de 0x57c2ac848d12c6 0x1ec1ab81410eca 0x2db403142a78252) (w 0x257a094c129054e 0xc1e21082a7903a 0x1ea18ac9e700f5 0xc544478815190e)) (q (w 0x108c1c28200862b 0x504031895112c6 0x8062278441062a 0x80423dc01d12bd) (w 0x32cc4ad42018252 0x8043ac81750913 0x1ec094895f01f6 0xc544a886150846)))) (q (q (q (w 0x4a423d814100c6 0x18c224896680c7 0x806094895e8283 0x16fc04e86e10005) (w 0xfcc64f87930f2a 0x87443c89ef153e 0x156c1b68861044a 0x259c6548c610e9a)) (q (w 0x740a0806300f6 0x5e40ec40038402 0x2832031c95b0832 0x2104485407b96ee) (w 0x5e604c82c48283 0x76608c829b0759 0xe7c0a48be7031d 0x806283881e831f))) (q (q (w 0x4742d6818f0759 0x252c1be800312da 0x8e42d484a8831f 0x12340c7800112da) (w 0x1cec4a580030f0e 0x494088800c831f 0x16b411c8000862b 0x64a000c7870b52)) (q (w 0x153c105447b805a 0x16b45a9820b873e 0x63c4b1872d159e 0x25b408e8787091a) (w 0x22f20c7c94b0006 0x19da24cc6190c0e 0x1dc438185d90a4a 0xfc461683f28953)))))) (q (q (q (q (q (w 0x3bf44b383731552 0x12a436286c712b6 0x2e343c986270dc2 0x27bc0e589a91172) (w 0x223444889a310f2 0x1cb42278ab51116 0x1d943dc874106ae 0x19ea254c48d0f0e)) (q (w 0x934307888b1a56 0x1ee425489510926 0x1cb4567844f0eca 0x4741ab8787091a) (w 0x14ae14f8ae28953 0x2b741df87930de2 0x268c4f788a91172 0x223c44883730e9a))) (q (q (w 0x2ad44b389511116 0x1c74260841d086a 0x15e44a0857f0f06 0x25d450d860d17e6) (w 0x113c08e83570952 0x12344b1872d159e 0x252c1ee80010f0e 0x1234001818f12da)) (q (w 0x63e5128a6e8003 0x2a02254c11b19d5 0x3d442bb455b808a 0x1c843b087630b3b) (w 0x3457884f88b9b 0x15347a8857f0236 0x19d6001896c8cdf 0x21340bd81790935)))) (q (q (q (w 0x5e62288453132e 0x283c02582291341 0x45c52742299bd6 0x17642e6822912a2) (w 0x38f43b586c512b6 0x5e449e8aab1bae 0x19d42d6865506ae 0x743c3848d159e)) (q (w 0x25d43a0895f1296 0x114422984410002 0x259c2278963070a 0x1cf458241798892) (w 0x8a61c2854b1b62 0x141c35085971169 0x2aac3b58deb0f26 0x740bd893d1292))) (q (q (w 0x18cc5bc417b8e82 0xe434f895b116e 0x15346bf854b09f2 0x15fc50585070996) (w 0x183c4b38aab0ed6 0x254404f81f3022e 0x156432a817902f6 0x123456786750b5a)) (q (w 0x257c4a5801d0f0e 0xe64ba87410002 0x27e268811b0afd 0x15fc3458d631ea1) (w 0x259c5c582ad1436 0x27c00684410892 0xe430685ad139e 0x743c3848d159e))))) (q (q (q (q (w 0x252c33a800112be 0x12c31a899a82f3 0x2a7450e8327008a 0xe4c15e82c506e2) (w 0x223c4f78985108e 0xd5c615888b111a 0x3412e822912de 0x18342d689cf013e)) (q (w 0x1e1c2468acf0072 0x19d4000895f003a 0x259a01cc1791296 0x44af80390b06) (w 0xe6c74282c48073 0x268c4c288471ae2 0x30ac445888d111e 0x2b3c2d6844f06ae))) (q (q (w 0x257c00e87871296 0x41f189630cea 0x2a4a01cc039091a 0x1d6479b41798eb2) (w 0x3426c85b483e7 0x16b404f89cf0452 0x743c3848d159e 0xa144ad86751296)) (q (w 0x8a6000895f0072 0x183c5e281ed12a1 0x12344a58acf0bb2 0x25d433a801d0f0e) (w 0x258a0f6c00112be 0x25440bd844f0452 0xa144ad89750672 0x273c04f800d0072)))) (q (q (q (w 0x123456785ad03da 0x44af801d0f0e 0x2e32114c94b0cea 0x25444f7824d188e) (w 0x112466d817b1116 0x16b40f6822912ce 0x252c00e8acf0cea 0x1ee4000895f12ea)) (q (w 0x320f6c48d0f0e 0x214204fc09f139e 0x1aac16a81991d4a 0x2a7c1f98c9f0f26) (w 0x336c445887913de 0x2544224874d06da 0x1b5c0bc849712ce 0x97401c828512b6))) (q (q (w 0x16b40f6860d013e 0x743c3848d159e 0x252c33a800112be 0xe6085858e8003) (w 0x373a0f6c5ff0cad 0x37bc55542298c5a 0x309c58a8d9a85ab 0xd2c4d0432786ae)) (q (w 0x1d345dc8a96892f 0x12522c1c9ef1346 0x163e11280f314b6 0x339442289851bb5) (w 0x30d22cbc9a1058a 0x16d640a8915111e 0x3aba114c01d0451 0x38fc0b58d0301ce)))))))) (q (q (q (q (q (q (q (w 0x21a44c48813111e 0x7a231ac233009a 0xa242da46578242 0x3cc6ef8b6702da) (w 0x39c6e945b5844a 0x307c33ccddb1d4a 0x1c2e4cb886b1a06 0x8023c5c54b0e4d)) (q (w 0x294c0fc85bf01ce 0xfcc5c689b71556 0x21e44f789851352 0x743a0888b111a) (w 0x3162100c36d0892 0x3d423c7c22501e6 0x1d8c39347b98ec6 0x8063c782008f77))) (q (q (w 0x37a23c7c44f1811 0x17343c547d78d42 0x1e47328a0c8f17 0x3adc27c8b6f0c26) (w 0x106c4e347f5883e 0x254462e87f48ff7 0x2f7c4ad47f592b6 0x2f7c668481d8fea)) (q (w 0x512415c41f070a 0x2cf2416c3cd172e 0xbd241ec5e10a82 0x1f3c13f82bb04ca) (w 0x37ac36581c51176 0x9965558bc51c1a 0x2054423873b07f9 0x134112849b111e)))) (q (q (q (w 0x42288441070a 0x1d847a843fd8696 0xe7c3128e5b1aea 0x48c20d89c71d6e) (w 0x389442a46258c1e 0x4445ed800d15e2 0x210677e8419024a 0x1c9a3c5c5a70f15)) (q (w 0x1e2c0f688518ec2 0xff44a841ed8a96 0x21044ad83850c4a 0x18b46dc43fd8882) (w 0x1cf4676489592de 0x205442388f3112a 0x8cc705888f1126 0x256c1a583fd12e2))) (q (q (w 0xe14000804d1082 0xd2c2cb43fd8882 0x44af804d050a 0x35c1288a428b2f) (w 0x79c0f48b7d0e3a 0x1bdc26580790afa 0x256c19c841f1056 0x1342da89510b2e)) (q (w 0xfa42288441070a 0x2f142ec848d02be 0x257c000870b127a 0x165e4ba867507fa) (w 0x18d45b586791561 0xf4c4b8812d0466 0x165c2c0873d0f16 0x1c2c49e8bc50bb2))))) (q (q (q (q (w 0x19d41fe83e912be 0x1234220845308a2 0x1341d9897502be 0x22ea1fec3850002) (w 0xbea228c6cb0d86 0x17e40e288bb0d56 0x4cc3e784510ee2 0x8940208b6b02da)) (q (w 0x24041cf44538696 0x189478b89c70792 0x114c4a881230836 0x1e4c4b8863319ce) (w 0x20544238ee1171a 0x223c4f788591352 0xd2c4bc888b111a 0xe1402689750e82))) (q (q (w 0x44b787870472 0x38c5f684948793 0x256c68b8efd044a 0xe3c1f5804d0792) (w 0x2fc13243c98002 0x1340208dcd02da 0x22344d488590696 0x25e44478847102a)) (q (w 0x996000822512ea 0x50c20d839f138d 0x38fc13280e312a2 0x25c44bc888f102a) (w 0xe141e4873d03da 0x38c71f41438002 0x256c4478efd102a 0x7b44b8814319ba)))) (q (q (q (w 0xe1400083c90e7a 0x1f3c2288aaa8287 0xdc431980f71352 0x2de40ba888d06de) (w 0x348a1b7c979140e 0xce420f81e916ee 0x373423c8bea8793 0x1bdc1e482151302)) (q (w 0x183c1b7895b0672 0x4026822912e2 0x1f5c5554229870a 0x26144d487930cf2) (w 0x3374445888d13de 0x25bc39e81ed12e2 0x740bd89510452 0x19d40a183e912be))) (q (q (w 0x57c246838507fa 0x50e00089750e82 0x38340bdc507116d 0x339c2298aab178a) (w 0x2e9c5c687930c66 0x21644d48815108e 0x222c446888f13de 0x11243a0834b1986)) (q (w 0xfcc13487ce83db 0x1a840df88bb07ea 0x1d045558bc50a0e 0x1e4c020816d0c66) (w 0x27bc4d48815171a 0x2234447813310f2 0x8945878dcd1116 0x4224804d0e82)))))) (q (q (q (q (q (w 0x8a61be8e1e837f 0x2aac355850717a5 0x2a7c5c6879314a6 0x262443c89ef126e) (w 0xd14672867910c2 0x8041b68f3d1a06 0x6fc4a8822912be 0x25bc11c81ed12b6)) (q (w 0x402687410f0e 0x25d40a189670892 0x9920dfc6750ab2 0x7b60a189670892) (w 0x373405f88051059 0x8cc71f8de90bba 0x17642bc85a712e2 0x38345558bc50a0e))) (q (q (w 0x1604224804d0e82 0x222c4f788790a96 0x223c40a888d1352 0x8044af89510246) (w 0xecc0f680011986 0x6fc4ba814312ce 0x1bc43cb41ed8cea 0x2f5426a862709c6)) (q (w 0x38c0b2812d13f6 0x169c6d885790982 0x2aac5e289710bb2 0x8942a5897509fa) (w 0x26a440a88a90002 0x222c446888f13de 0x1124000804d161e 0x257c1008c2a84cb)))) (q (q (q (w 0x256c13289510452 0x19d40df873d03da 0x40a189670892 0x1774228414392ea) (w 0x1cb4227897c837f 0xa5c2188d1083db 0x8944a881ed12b6 0x12341f3804d1b9a)) (q (w 0x36943c7895f02be 0x25d44b1844f0272 0xdfc3fd41ed8002 0x50c0f6896e8403) (w 0x8a6396871883db 0x1354193426592c6 0xa7c2d38bcd12e2 0x7b400083bf1132))) (q (q (w 0x27bc3c986df1346 0x113c4ba87410e5a 0x22d2134c14312c6 0x383428385b919e6) (w 0x9a41bb8a951556 0x2e34132896d1afe 0x223c4f789a9108e 0xd2c4bc888b111a)) (q (w 0x258c396844f12ea 0x40f685810286 0x25442d38dfa84cb 0x222c66e8b0f12e2) (w 0x310c4b3837304d2 0x57c24683e7089e 0x7b42c08d7f0002 0x9944ad822912da))))) (q (q (q (q (w 0x30aa132c14312c6 0x257c1b582691116 0x8a44b68d7f04ca 0x16040a18963089e) (w 0x3d3c4f6414383da 0x8a60798b2c83db 0x1672132ce07174d 0x9a639087550eae)) (q (w 0xc9e4f78cdf17a9 0x7b21a2c6b30819 0x277c6d4407d80fa 0x303a0f6cda3166e) (w 0xebc4a880e3044a 0xd4c0d7839f0402 0x5e43c1895b17e6 0x1074094896d0c1a))) (q (q (w 0x50c3ac800106fe 0x3cc1128306835f 0x40a1842312a2 0xa9a100c1af12be) (w 0x257c00080f3044a 0x258c1c28c06860f 0x1e0c5f9854d089e 0xc4b687590c1a)) (q (w 0x286a1b7c1430402 0x189c3358a9d0f56 0x223474b89ef130a 0xc1c4bc89511116) (w 0x256c5f9854d06de 0x18340bc87810f06 0x257c100800312da 0x6be0a18759035e)))) (q (q (q (w 0x2544100c0f3054d 0x1074210842312be 0x25c400082330286 0x2d644ad42a7835e) (w 0x1104227896317b6 0x18b432f88f7132e 0x265c66480010466 0x26547a2865f11ee)) (q (w 0x25b41538a6d0bb2 0x25c402c82330c5a 0x1d942468759035e 0x25bc3c382390286) (w 0x327c65141af8002 0x2d340998005107e 0xd2c0208ce71b9a 0x211c40a896f009a))) (q (q (w 0x125444589ef111e 0x1e1c11c8001044a 0x160d789670892 0x10d44a8843312b6) (w 0x371c65d43078286 0x2544091815f091a 0x124c4478847000a 0x259c224800106a6)) (q (w 0xc1c094896d035e 0x1a3c2b98268800b 0x1b5c14b8cb31442 0x25b4306800512b6) (w 0x160a183070252 0x10d4094c1231535 0x267c4b689511e8a 0x1234002897100b2))))))) (q (q (q (q (q (q (w 0x8e44b781430eca 0x160d789670f0e 0x259c00283ff12bd 0x12409b4059835e) (w 0x5b40b3832304c2 0x20541f887931c76 0x222c447887913de 0x1d34224858f161e)) (q (w 0xc1e079822506da 0x1644ad843712a2 0x1e1c11c896f0002 0x257c0d789670286) (w 0x1124132436f800a 0x1e4339852284cb 0x32cc27c8f5104d2 0x1b5c5458a411902))) (q (q (w 0xc1c4ad860d12a2 0xdbc001805912da 0x144af826512e2 0x25bc11c81af12ce) (w 0x160a180010f0e 0x1c9c4b187290b05 0x281413483a3095a 0x25b46bf860d0b4e)) (q (w 0x4587888b0006 0x259c72080050b02 0x50c21a8951083a 0x6be4f48bd480b3) (w 0x3d44256863f1166 0x169c2bb8c8104d2 0xc4b68d7f0c1a 0x1604000815f00b2)))) (q (q (q (w 0x1f0a001c143000a 0xb2c40183f106f2 0xfca02cceaf028a 0x1d340cb8631153a) (w 0x39461780588473 0x2c0402087ed16d6 0x1d34119804d0696 0x223c40a89a31126)) (q (w 0x222c43c89ef0472 0x256c4a880419992 0x3904219843512ce 0x50c0028581083a) (w 0x166000800312e2 0xf9c4f2839f0751 0x29b44ca88510e7a 0x9962a5875906fe))) (q (q (w 0x1d944a88f450251 0x341458041298ab2 0x223c020881512b6 0x259c2248129161e) (w 0x1e1c246867504ca 0x142c0814302be 0xc4b880010466 0x5d44af400380b2)) (q (w 0xa9c4b384490006 0x19d40028a0501c6 0xc9c44540418286 0x25440938c71019e) (w 0x255c020895b086e 0x57c30685a7140a 0x4001895f003a 0x1433a854b0286))))) (q (q (q (q (w 0xa9c4b3874d0892 0x39c06381668083 0x10e40dc87c480b3 0x2542094c2f3059a) (w 0x30ec21b82610b1e 0x18ac02c812912b6 0x1e5471d86ab0646 0xfcc54f8ca10f26)) (q (w 0x223c43c89ef102a 0x25c41198cdd1116 0x11243a6836d0082 0x50c24682a712ce) (w 0x4001895f003a 0x247c3c681268083 0x1e0c4ab8bf30c7e 0x152c30685a7140a))) (q (q (w 0x8047a241298eb2 0x1e1c24682f314da 0x1d642ac895f0eca 0x19d409489710466) (w 0x50c00280030082 0x2652100c00102be 0x8044ad8a6d030a 0x1e1c24687590252)) (q (w 0xc002800102be 0x4a60a186750082 0x4a44b3844902e9 0x2814071800312be) (w 0x5d60a18675000a 0x5d44ad82691965 0x104002860d0b4e 0x22d2002c1430cea)))) (q (q (q (w 0x5d63e287c70bde 0x9841cd80e31535 0x149c33285d902ea 0x16435583230c56) (w 0x32843c987951c76 0x205447983f3153e 0x224c43c89ef130a 0x3374445888d111e)) (q (w 0xdb400289710466 0x4a44b384490e9a 0x257c00e80410cea 0x1e1c24681430006) (w 0x10644a640018002 0x3cc5f240038836 0x340c50740059622 0x4e431681ec8083))) (q (q (w 0x25441be881c80b3 0x1d6420e87828253 0x245414183928287 0xa2c1cd41758f8e) (w 0x347a0bac1750206 0x1e445e41858a36 0x1d8474141ed9cca 0x9963b083448403)) (q (w 0xa0e1bc82cd153d 0x172a145ccc11595 0x17cc79742a78e8a 0xaec13e8d28860f) (w 0x1f2a15dc3b3076e 0x1dc45d487430a06 0xc9e4d482a70ed6 0xaec232805d1105)))))) (q (q (q (q (q (w 0xfac246815f16d6 0x211c1aa80470006 0x40718d03111e 0xa9c6eb8a0e80bb) (w 0x118a02ec30700ba 0x24f44cb849b07d6 0x258a02ec00100ba 0x263a094c9710252)) (q (w 0xaee1538a9504da 0xb1c15c82b70a06 0x1d0c5d4840702d6 0x23ac6e8873f0e1a) (w 0x17a43b888f70fbe 0x126c6ff88ed1352 0x4a46ff88f7132e 0x17422681fb03fe))) (q (q (w 0xdfc22080e901f2 0x2b94681405d8006 0xc1c50742b7999e 0x22344d482a71bae) (w 0x17415b83570936 0x20f42808a0e8573 0x1d142f087f8868b 0x29444768dfe86ab)) (q (w 0xae422681ff0252 0xeba02ec44100ba 0x1c343a182bb04fa 0x1dac766877109fe) (w 0x4a42f48665187e 0x26a44c9800306fe 0x224c40a88f318ba 0x126c445888d111e)))) (q (q (q (w 0xc9418d83210896 0x1a202ec44100ba 0x73c04d80110a16 0x232c3ef882702da) (w 0x3d44e687711692 0x141403441298bee 0x73c2b2809b0022 0x1f7c41388c502da)) (q (w 0x3d4094893d126e 0x2d244e640118bee 0x126c44689931352 0x17dc07a801100d3) (w 0x1cfc4fe895a8023 0x26a40e489cd032a 0x172094c5f71042 0x3d409440118022))) (q (q (w 0x4418d849a8253 0x110402e8129111a 0x1763af89768023 0xf0a094c3530021) (w 0x1dc20e7c70704ce 0x20423242678d96 0x1b2c6ae40818106 0x106c4a840838be6)) (q (w 0x25bc39a8be28573 0x25c38142bb92e2 0x22e4225844d1b6a 0xbec17b801b1122) (w 0x110415c8407058e 0x126c446885906fe 0x221c0408066812f 0xfac04b88bb0fce))))) (q (q (q (q (w 0xb1c17d82f70036 0xdfc22082b9080e 0x424d888d10b2 0x18e444b88e08103) (w 0x25e000844d117e 0x1b1c3b4873f0101 0x26a41538e0d0106 0x44094849b111a)) (q (w 0x3d409480688023 0x1bea008c0110bee 0x1adc6b740698652 0xbec00d82f68103) (w 0x24f4066885f0f8e 0x2a0c3b840839262 0x20e04182a71c1a 0x114415383551275))) (q (q (w 0x357c0e7891a819b 0x1d142f080f91bee 0x22fc04b8ad5013a 0x268c46687df118a) (w 0x8bc498893d126e 0x4e429f844b0466 0x18e427584ef0e5e 0x233445f87ef11ca)) (q (w 0x8bc10e80011262 0x19a04bc44b0466 0x6e17d82f70036 0x6c42c890f00d1) (w 0x3562034c8b10fc2 0x1a2094c3290d8e 0xa9c70683070642 0x1a636388850252)))) (q (q (q (w 0x2174136893915a1 0x9fc15182f710ae 0xb1c066808306ea 0xae42048407032a) (w 0x239431d805d06fe 0x1fbc3ea87f30fd6 0x6c15182d68107 0x1dc438885f30786)) (q (w 0x217c3638e0d0ed2 0x18e445f88d710ee 0x1f6447288530fc2 0x1cbc09c87ef010e) (w 0x112c0418097054e 0x8941f584410002 0x123c119822f043a 0xfac03440838022))) (q (q (w 0x17cc282855c80d3 0x40418068810f 0x123c117821d044a 0x1fd44b840698022) (w 0x101c4ad82e306fe 0x3312041c37f0006 0x1e45e781e501a2 0x254c27c83390c26)) (q (w 0x1d843b1897312ba 0x8cc04180030ebe 0x8940348001042a 0x99a001c4410022) (w 0x331458d40118be6 0x1e9a034cd7510aa 0xdfc03440838f7a 0x20e313808280d3))))))))) (q (q (q (q (q (q (q (q (w 0x25e2c087e90575 0xb3c1668df70689 0x21c00d40cd8e8e 0x2743f180cd05f6) (w 0x231449e885f045e 0x21e3a38769126e 0x1b7c363835317dd 0x256c32a85810576)) (q (w 0x1da40438a02819b 0x25bc29f86c706a6 0x6e43a3895b019a 0x1da44fc8096810f) (w 0x26e414b8562819b 0x283c2f082a71276 0x38c393853d18ce 0x1af436286bf1636))) (q (q (w 0x1cdc1be8357019a 0x283a066c4310caa 0x2c6c07182b7107a 0x33ba094c6c50d7e) (w 0x24f40268a3101f2 0x25bc09483570ed2 0x1d1c0438431019a 0x258c39b837d12ce)) (q (w 0x17a40418dd0810f 0x123404389710466 0x1cdc4b387470eca 0x265c4f3408392c6) (w 0x20c4a88d21127a 0x111c222844112ce 0x25dc00189670886 0x24d468040838002)))) (q (q (q (w 0x21e6eb8307141e 0x110c4b140cd854e 0x102133c00312ce 0x26a444782a71bae) (w 0x4a2020c845108e 0x2544363895b0862 0x1c8c2f1412998ea 0x24f43ef83570e36)) (q (w 0x1cfc39181290ed2 0x1d6c27c84fb0082 0x20c13384410eba 0xc4b38445088e) (w 0x10676d895a8007 0xe000800312ed 0x3ec68a813910c5 0x13e427d8a0e8107))) (q (q (w 0x223c49b80cc8253 0x11344af8d151312 0x2232066c0030896 0x5600a849b190a) (w 0x99e0f881fb1015 0x27442f980fb0029 0x3360668962802b 0x37dc6af81cf0ffd)) (q (w 0xe001895e839f 0x4b4136c3e90b09 0x223c49b8086856f 0x22141c28c66810f) (w 0xc861d9844112ce 0x35344c485e1010d 0x1cdc00083211952 0x8741ab80fb019a))))) (q (q (q (q (w 0x64200ac357002a 0x32540268015108a 0x99a001c00306ae 0xc4bb401583fe) (w 0xf9c31440038002 0x3362f581c8810f 0x25c20c8c00312e9 0x31b44a841318262)) (q (w 0x197c4fa85d90393 0x4c2133c7a70c4e 0xc860008b1d150e 0xc821a2c5410abd) (w 0x3b22190c1910882 0xc844b7436f8f5e 0xede005866c8643 0x3b221e4c13912c5))) (q (q (w 0x1adc27c43fd886a 0x174420e84071db2 0x110c4b3837f1c9e 0x1e9c3d2844112c6) (w 0xffe0008b1d0882 0x1dfc5e086b309f1 0x10742038ed90f02 0x1c7c4b1844312ce)) (q (w 0x458e844107fe 0x2d6c59480cc87ff 0xbea066c23301ea 0x22345b588590126) (w 0x1af44ad8f6906a6 0x13e40a184fb173a 0x11264a882331c1e 0x11241748c7d010d)))) (q (q (q (w 0xb1c06689511d6e 0x393c20e8407032a 0x112c226896706fe 0x1ebc4b189710886) (w 0x12340af83c907fe 0x21e0008b1d0882 0x31b43bf86b11c1d 0xcb427c40cd886a)) (q (w 0x99a196ce37104a 0x25441128e0b1402 0x458e87a5019a 0x25c439b832c819b) (w 0x11041ab8737019a 0x1ebc0984087810e 0x1ac427c4087810e 0x1e045f48ed90efe))) (q (q (w 0x21c4af40cd8f4a 0x2b32043c3210322 0x3002133c4090186 0x57c136432d8dbe) (w 0x258c1c7848d04db 0x3ec0b3812d0106 0xfda1e4c321010e 0x1a0c1358a0f0b7a)) (q (w 0x1fcc2808ce91392 0x26c43c89b9026e 0x2184434801716fe 0x1114654836d14c6) (w 0x59c0b683c912ce 0xc8400e853f002a 0x119200bc08701f6 0x126c145831b1106)))))) (q (q (q (q (q (w 0x223c6258ca9146a 0x203440a89851326 0x14fc00a8001002e 0xc8404180fb003a) (w 0x34244b34015810e 0x25c44b187af0886 0x8cc112819112a2 0x5641364017802a)) (q (w 0x16040af84231aea 0x18543d38649004a 0x57c4a889710f5e 0xc2208559091a) (w 0x40c88b1d071e 0x89410a80870642 0x5c39b80150466 0xc00089768007))) (q (q (w 0x561b68b7e8007 0x5e4ba8a5112e1 0x20e00882a706a1 0x1b1c04780910035) (w 0xb1c15d833706a6 0x18f469383c0810f 0x17a470087d1152a 0x22ec47087e7010e)) (q (w 0x441538e0d112e 0x26a4479897512b6 0x223444989a310b2 0x21e00180011116) (w 0x26e18382a71269 0x1a4001808710c9 0xdfc20481a1080e 0xeba034c95112c6)))) (q (q (q (w 0xdfc4ad8c5d00f6 0x4d431e407b92a2 0x23cc1e088e51c02 0x223444989a3064e) (w 0x1c4438287451116 0x8cc2f48457092a 0x6c09a8f62810f 0x1c443f383c1077e)) (q (w 0xc1c6eb87691176 0x21644d48ed7054e 0x124c445888d1346 0x24403d83530d8e) (w 0x11fc0018a891302 0x21a09bc95112c6 0x258c4b880030002 0x259c0348975026e))) (q (q (w 0x1a43af896680d3 0x21e542896e80d3 0x207c1e680e902cd 0xa9c3b4876b0a0e) (w 0x223c43c89a9102a 0xc24a888b111a 0xc7c1de41378e8e 0x1a942f98a0f079a)) (q (w 0x26a41f882a70ed6 0x222c44689a310f2 0xdcc3a3849315ae 0xc09b822f06ae) (w 0xcec24381eb06e6 0x25bc39a86450f46 0x39720c8c3eb091a 0x6444b1426d8aa2))))) (q (q (q (q (w 0x1252043c069010e 0x21e44cb83f315fa 0xea20c8c931127a 0x2b644ad829707ce) (w 0x1a40af8723091a 0x25c404389630517 0x1a4001874708ae 0x30c41f8408792ea)) (q (w 0x2c8c19f82c70926 0x1da435e829715da 0x1d1c30980790322 0x124c65b809a8323) (w 0xaee001888b1262 0xa2c3d6826d0f3d 0x6444b786450e6a 0x25444b88ad912b6))) (q (q (w 0xaec43c83f3032a 0xdcc001874708ae 0x1aea145c06912c6 0x22344d487690d7a) (w 0x1e7413684f91856 0x654163828b0f36 0xaec43c83f307e2 0x191456c895b0322)) (q (w 0x258c4b7897106e6 0x1d1c22b808712a2 0x1a64ba800300d2 0x85410e808300f5) (w 0x265c4d484950926 0x1ee00188d7119e 0x37dc474883d0c71 0x87418c809d0fe6)))) (q (q (q (w 0xef424a849306ea 0x24f44d18997166e 0x4e400180011262 0x12543888b4a8107) (w 0x21e001823308ae 0x24f40418997151d 0x345a041c0870006 0x20c3b4409d8d8e)) (q (w 0x124c10e809a8107 0x268c4d4888b092a 0x20c3888b3710de 0x259c03d88bf013a) (w 0x21c4b8838f0006 0x17cc1178a0e80f7 0x124c65b83170d5a 0xfc4153876b092a))) (q (q (w 0x268c43d89a91116 0xdcc59b8c0510de 0xc4b1807b0e8e 0x2372034c0690a7e) (w 0x9ac31c88e11bee 0x1ee2df81f90d5a 0x4da034c06912e9 0x161c0fa883d02c2)) (q (w 0x20e3a3800307e6 0x124c65b83491d5d 0xfd40428144810f 0x161c3638853100e) (w 0xc1c6eb84f10f96 0x22344d482a70ed2 0x20c1bd8379010e 0x25a041c7470006))))))) (q (q (q (q (q (q (w 0xfac3af847d013a 0x87440f4085871e 0x15840b387170a86 0x319c3a380030106) (w 0x21e41be87370766 0x223c40a89931116 0x1a3c2608307054e 0x1af4363895b052e)) (q (w 0x22344d487470ed2 0x20e00183570926 0x2eac0db89811cb1 0x33d404184850906) (w 0x256c58d80e3021a 0x1da43b586c70bb2 0x22e404289670e8e 0x124c44688911352))) (q (q (w 0xdf4001865506ae 0x20e4b7806912a2 0x28341388b951815 0x38046ba83af0c4e) (w 0x23cc484847d01c6 0x22344498967002e 0x115c24a873f0e8e 0xdf400189710466)) (q (w 0x1d7c23e8266802f 0x2bdc51a408586fa 0x256c14b8b1b01c6 0x26a43b486bd0d8e) (w 0xd5c249888d1326 0x2144b387470006 0x156400b80830b02 0x5e034895106fa)))) (q (q (q (w 0x25d2034c17f1279 0x2b644b14017802e 0x35dc4bc408392ce 0x259c4ad87470d8e) (w 0xc4a8841b0862 0xfca00bc01712ea 0x21ec4c983f100f6 0xf046a18c0510de)) (q (w 0x1d1c29f813906e6 0x2ecc4b1407b8e5e 0x34544b1408592be 0x17cc3cc408792be) (w 0x30ac07d888d1daa 0x25d400b895f0006 0x1ebc1fe8950802f 0x25e0988001002e))) (q (q (w 0x257a04dc5130a71 0x35cc4b34097812e 0x26c33e409d8006 0x26e54386451322) (w 0x2582042c08512dd 0x121a098c36b06da 0x26c10287a10676 0x21439a8a870c8a)) (q (w 0x123430a8d0914aa 0xe3c0008b1d0006 0x256c7b48970810b 0x312c4c4888f0137) (w 0x1e0453d84370262 0x26a09bc001163a 0x1764064888d123a 0x254404280fb026e))))) (q (q (q (q (w 0x17f2042c097002e 0x9b204dc74f0ea2 0x14d427c809b13e2 0x2eac3d0867d0d62) (w 0x1cdc3b28a870c8a 0x283a09bc6150caa 0xfcc16782cb0b7a 0x2edc280809b07e2)) (q (w 0x8bc09b896f0a7e 0xd4c2488215043a 0x2c743b2800312b6 0x26e444786550002) (w 0x2184434898910f2 0x29544b38ca906da 0xdbc30a8d09086e 0x25c07d8001002e))) (q (q (w 0x27204dc951010a 0x33204ec9650466 0x33639b842308fa 0x26244478cdd12e1) (w 0x276001809d1952 0x400b8b1d019a 0x254404d8085012e 0x22344c28086810b)) (q (w 0xe3c001897119ba 0x205415b8c64810f 0x21c4b88cdd111e 0xe3c04287af013a) (w 0x12340af8017012e 0xe0018b5f0006 0x25da00bc0f51c4d 0x2842001c0010006)))) (q (q (q (w 0x2a40f140858272 0x3b6c347408783ce 0x22d43a28de8812f 0x3da44d587708137) (w 0x147436e409d8d8e 0x294c4dd89b6819b 0x2dec4d58cc8826f 0x3d4434741618886)) (q (w 0x161420f8f6e82ff 0x6463af838508fa 0x124a102c5f11625 0x272210ec44b0686) (w 0x14c45d240c5818a 0xf6c1e8422f8a52 0x7f447a426786fa 0x9bc13983d083fb))) (q (q (w 0x153c2a681b684d7 0x3d443ae872684db 0x36ba137c57d0776 0x9ce3c887970636) (w 0x61a145c7590f01 0xc8c3c941878222 0xbaa15bc45b07e2 0x101a15dc3fb066a)) (q (w 0x134596431785d2 0xc6e116849a8633 0x24d218fca49109d 0x37ac24984950432) (w 0xc8e20b89ca8643 0x11741f981f90f29 0xfc414f817683f3 0xdcc4408877077e)))))) (q (q (q (q (q (w 0xc9e1c289da82ef 0x268c4d48a95077d 0x351219bc88b111a 0x1d843dc433b8a5a) (w 0x2d3c07c81ce8687 0x233c3f588771326 0x118422f823111ae 0x16409c8a37117e)) (q (w 0x1cb43a0862d0a7e 0xe0452f40598bd2 0xc661428318839f 0x3c9207cc0f91831) (w 0x13621a4c3731a36 0x8c40b543518b26 0x1d1c4e440498092 0x3d44dc856486df))) (q (q (w 0xdd62fb87671276 0x341a1bcc2850579 0x11642c1437b8e9a 0xf260988392877b) (w 0x35b21fdcad912cd 0x87a0b7c16f019e 0x37ac7938a0f126a 0x97c61e421f9bae)) (q (w 0x2aa454f8793017e 0xadc00f8459152e 0x9840608c3a817f 0x2a7c1f987930d56) (w 0x38b212fc2b7003e 0x66461042619c56 0x1d341f98a9f032e 0x12dc12a8a4887fb)))) (q (q (q (w 0xa6c34743ff897e 0x17c41dc441b89a2 0xe6442d82fc8893 0x5a2227c285069e) (w 0x1f7c1e18397056a 0x230446589a310d6 0x4e407d836b003a 0x114e2e88b248787)) (q (w 0x115e13f8287131d 0x383400882a71169 0x39e073835a8023 0x2621adc7330775) (w 0xaf416281f1064a 0x116e42689970926 0x6fe3b581bf0ed1 0x23c21a0cbd90681))) (q (q (w 0x2afc27c4463822e 0x11e664084d108cb 0x1da2247c0750cad 0x8e2248c3f313a6) (w 0x15bc04b423988ba 0x4245da44ad8a9a 0xbfc19582ec8213 0x13ae3b2877485ff)) (q (w 0x59a01fc03f0fa5 0x2f1a0b3c135042e 0x1d3450942178272 0x13fe01580ba89fb) (w 0x2bba0e5c45f0395 0x1b1c60b4505869e 0x146e1c18a2c8a17 0x8a2293c62f0b9d))))) (q (q (q (q (w 0x16a42bc4229809a 0x12640f145638a96 0x16161ab8e0a8adf 0x20f22c3c6c71bc1) (w 0xa14533458f8e8a 0x12e41af8a488b2f 0x105c145459d897e 0x353c2f38dd48b6b)) (q (w 0xd5c18d45cb8dc2 0x178e2168cb28b9f 0xe62102c22d0409 0x8626480210046) (w 0x86c6ea82730e01 0x18b42f786630456 0x8e2968e17065e 0x294a115c43713c5))) (q (q (w 0x36dc58942738bd2 0x189660989988bfb 0x14ce29983590e05 0xde46c80371c21) (w 0x30aa12fc74d04bd 0x1ec43d346298886 0x18ae39b875308e6 0x322319ca6f1169)) (q (w 0x1d1c79146358bee 0x3c9c4c286328c73 0x2234319cdeb1bae 0x18ee6018c2b127a) (w 0x114a0a0c1410dcd 0x145429c463d81a2 0x195e0e0816a8a2b 0x2cfa332c5e10689)))) (q (q (q (w 0x2662335c7110e2e 0x16ac52c466d81e6 0x19ce39e8b0d02a2 0x197a33ac41d0515) (w 0x5a232fc631194a 0x1f7c66c804d0682 0x24dc3b84341909a 0x152c4f546839312)) (q (w 0xb7c19c80f08d43 0x90c59a40f18016 0x158a121c59d07fe 0x4cc0b443ff823a) (w 0x29e45378aa48267 0x63c45a46a590d6 0x375c6f58f27043e 0x113422586a5127a))) (q (q (w 0xa1422d418f8c76 0xf3a22dc9970936 0xd3c1bc43cf829a 0x18ee524840886f3) (w 0x86622382190929 0x1cec1c3c3870e4d 0xff614183fc892b 0x7661ee837d03b1)) (q (w 0x1dfa08cc119128d 0x5a356c78115f6 0x982359c5f71e26 0x4045854261829a) (w 0x1b2e12a8d668d87 0x9ea1b7c37306dd 0xf6c1d646d7855a 0x17dc71046f186fa)))))))) (q (q (q (q (q (q (w 0x78a382c9a91326 0x2fa043c08714fa 0x24c44d1887913de 0x7452981370c8e) (w 0x15ba05fc36d0e8e 0x1354687456f834a 0x3a940818b9e8e0f 0x375c78c470b9ba6)) (q (w 0x137c5a382a7060e 0x18ca386c9851352 0x24f410f46339352 0x223465a82190d4a) (w 0x2409342198c66 0x11640bb400b8016 0x5de2098242824f 0x259a121c285092d))) (q (q (w 0xda41b687270ec6 0x1a963698f74892f 0x1bf238cc82306f1 0x25c2394c8671172) (w 0x94c4b847698f6a 0x1dd63d9897084a7 0x25c2306c60d12e1 0x19c44b845ad8b5a)) (q (w 0x199e33389708ce3 0x25c230ac61512e1 0x9344b8425184a2 0x183e3078970849b) (w 0x25c2308c61112e1 0x182c4b846138c26 0x191632289708c17 0x25c2320c64112e1)))) (q (q (q (w 0x19244b846438c86 0x14d629a89708c93 0x25c22d5c5ab12e1 0x9644b845a78b4e) (w 0x17fe2ff897084b3 0x25c2300c60112e1 0x18fc4b846038c06 0x91e12389708c7f)) (q (w 0x25c2122c24512e1 0x96c4b842418482 0x95e12b897084b7 0x25c2340c68112e1) (w 0x19ec4b846778cee 0x19f633e89708cf7 0x193a33fc67f12e1 0x1954328464f8caa))) (q (q (w 0x14de32a85368ca3 0x16ca29dc6550a75 0x195430f45b38caa 0x188632a86208c3f) (w 0x1eda2d7c6550b5d 0x18344a746558caa 0x13f639684fc8f17 0x118a1bdc72d06f5)) (q (w 0x1cac6d144638496 0x1e363968bba8e57 0x71a0e5c72d0395 0x1d340fc41c783e2) (w 0xade3a682b683f3 0x160a248c7470921 0x18443c245838e5a 0x19ec05b86768f1f))))) (q (q (q (q (w 0x63612c818c8f2b 0x174e2e985d50e4d 0x3c0a321c6431905 0x1e5e1a782851936) (w 0x294347827d0451 0x1d543ab8f51044e 0xd4216829c8f33 0x2c36a868f0f0a)) (q (w 0x18343b4857d09f2 0x1d543ab8f510e42 0xe3c0af87990017 0x27bc72a47998372) (w 0x292c1cd896310c2 0x38c01c827d12de 0x2c9c34785a902e6 0x26545f982690afa))) (q (q (w 0x1d5c7a88b1d0e42 0x252c3ac89670eaa 0x2c2d6826882e7 0xe3c0dc81730c1a) (w 0xd3c64d839a8017 0x252c37b8c3912b6 0x15f408b80e304fa 0x1d5c7a88721132a)) (q (w 0x1a3a08bc9510eaa 0x3d4408b817397e6 0x2a08bc7550eae 0x15f2005c1170f32) (w 0x1c8401a84f90c2e 0x25a208bc7570eaa 0x2c744af80010016 0x29d430b857d030e)))) (q (q (q (w 0x1d5c7a88721022e 0x1d547a881730eaa 0x234569400b8eae 0x26c434c8672822f) (w 0x7a45738e7e82e7 0x1b5c006418783ce 0x270a134c7230292 0x14b427084e90096)) (q (w 0x334a270cc9f1942 0x44b447998852 0x13aa3cfcb1d0f37 0x145c3c284b18962) (w 0xf845f98a750d1e 0x1c8c3cf84290752 0x257c00587570eb2 0x17c02287d28f3f))) (q (q (w 0x66c0cc82cf131e 0x21e41f983f10506 0xa141cc886110ce 0x10b44a8895b0202) (w 0x44b4836d085e 0x22ac4ce84e08f43 0x1eae46088c713de 0x7427089d91291)) (q (w 0x207c48244e186da 0x27bc48881f9193e 0x138445288a910f2 0x15942b085eb0a7e) (w 0x1eac47d836d1926 0x2bfc4a844e1803a 0x3ec080894b0ac3 0x1e143b484e101c6)))))) (q (q (q (w 0x1d644b3873f0f42 0x2c74000896912da 0x2bcc27d879f0016 0x2fcc34785170982) (w 0x21fa270ca750eae 0x2ba473147a19156 0xc4c1888b35095e 0x9413483d28f57)) (q (w 0x1d9425984af163e 0x1d543ac871b0e46 0x854631894a84d3 0x20bc1e984b50292) (w 0x12c23d7c71b0e46 0xa1413487af07be 0x1c8c3bb87ab12b6 0x25b43ac87550e36))) (q (w 0x1592134ca750a2e 0x4042f5895b0b2e 0x39a43c28951085a 0x1d644b3836d04d2) (w 0x1304000896912da 0x134ca750a2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,38388006895661207014055961),(5,16980598997),(8,1783634368037298221),(10,3394583760614820585492),(11,12544348967910376710169),(12,25388696716618210033680397),(13,6085386449600359341903236829511696),(14,974901),(16,97934354961478523006918706),(17,945897424176514925828900577309),(18,8117522257818525302908),(19,972894631594500229),(20,869295344202227862),(27,1062952328410538133),(28,117108861247637),(31,128450877253388957154115589),(32,15906586668),(36,1261061223655587857),(44,38388006895679902000275481),(46,16845856894),(48,139104127631578),(49,842273747780182060),(52,25569009726),(61,2555893124087361605546061244850201),(62,1139545959749345412),(64,131403183644839),(65,837769594638180397),(66,26296424220610443245461524),(67,619036517499586984766352867476),(73,2804112281281264459785),(75,119859922182308),(76,29015916919841163728584713),(77,14611532742962956738636),(78,4612122918173140164633),(79,990910679572824217),(80,29017208250474767954706456),(81,119696643086575925438324768),(82,16980599021),(85,7464194158208291123517869808386072),(95,38388006873146508687351852),(97,117661972979867),(98,124826092412243082874101779),(100,1878051627853062164),(102,1135037413930541228),(107,117658147291287),(115,169328347652115),(120,75565907353110007013286051),(124,1531274456545304581),(130,25388696716618210033680388),(132,55617340025843423485517960),(139,11879678111),(140,846776247694598277),(147,8782724114607131703739080176525367),(148,70730203705302985696591888),(151,1126035161202704531),(152,102266795630643),(153,10330568508190167818248),(155,563000534916046868),(160,1328631166756798510),(161,1139540462862295221),(163,959369535638675603),(170,968374536876777616),(176,4612122903329330618397),(177,38387305919409498479771664),(179,10330424396301230874644),(183,100066363891861),(184,75565833687745197912793241),(185,5152271846172163979042682693730457),(186,14648101949943415414802),(187,9445602263284059578521),(188,139102986395821),(189,32947139726638968994431004),(191,1062978169551364260),(193,102816485113900),(194,14228693133),(195,2865980632418427204415851868347867673035702412),(198,65289115531148881464295520),(199,562985691240636445),(200,631414104466804369375133671576),(215,67103352950441142543147160),(223,15054254600733059719213),(225,66498484090639526938181777),(227,115463853326544813659791391),(228,9445872513898734067740),(229,227057674412079),(230,1126018116490772645),(231,846776247359135892),(236,100617461899397),(238,64987621946024666032447634),(246,66498963701488990584733843),(247,3579051192006268551197),(249,1139540462862295213),(252,115464000900497403604779039),(254,11437409201753074081823),(256,8670816494189718904986),(258,1585335794821242909),(260,5071142201107727433211534411751570),(261,972894629648441492),(265,68626385290013864731876430770409496629),(267,846789374619841370900866195481),(268,562985691509071901),(270,1441187618577834029),(271,114859759342582636346589213),(276,238710573607657497),(277,9335178530960543424669),(279,945824577762640264395527405598),(284,115464000900485858732531741),(288,88521357631584),(289,292763115857379336),(290,88521357598816),(291,106113677910112),(294,88521223381088),(296,88521223315552),(297,106113677893728),(299,88520954880096),(300,106113677860960),(301,106113677795424),(303,63477005789817715133497132959064694805),(304,65288783485255803959713936),(306,8744815140217403359386),(307,9076667383459068944550),(308,23112793705079100898659403378741950944420823834677),(309,9076653869361651818659),(310,959382731590189211),(311,77078097789425905091100820),(313,1711436584387780667),(321,11585127269531094720547),(325,1153060607593251003),(326,1918659562392644632580),(339,208915598630997),(347,115464000900497403604779055),(348,103916399665180),(349,860291444220715170),(356,572008833682432038),(361,963871487609299096),(362,163286000574572),(371,175926222757905),(383,1053939631060721826),(387,208915598581837),(388,626464158657740063340095643796),(394,117110136389781),(395,75566534551416262752616611),(396,238715521409949716),(397,1441205211434975261),(399,71637525651179516816933008),(400,114859759342588684935872541),(401,1153060608667033787),(403,855786745887121574),(406,9408965512751395758175),(407,1585336894333091927),(408,131403519107230),(409,12215214247),(411,97020909241567756383871014),(412,102815948365981),(413,68727664812077),(414,972894631594459269),(416,130868249317809644040781828),(417,138003005087931),(418,1531274456948449300),(419,9224480039475191783607),(420,6287839148814974274934498989834244),(422,11068532857726914764817),(424,14967054535),(426,15827869416879370706970),(429,140203504844978),(432,12886352044),(435,572025878663061589),(439,124826203092707527279206455),(442,37783433354946640403996697),(444,162731278049318),(445,1720444884026351671),(451,1126035160867201187),(456,93393098625440303915671572),(463,12148056210),(466,140754468700348),(469,6936804533563976597657),(475,75566940505900969258008739),(476,208915598639149),(477,1148553160681996466),(478,1022603762377029074485873434679),(481,12581071318170431037465),(482,1126035160867233939),(484,1387210952025743396),(486,52174673558427725714604732584797896727),(487,7010591510957521100953),(491,29319919527918515348176964),(502,29319624348471643982823449),(508,94905362862214706264096794),(509,837738254530175021),(510,6368991071057130144741433542836228),(511,990910129817165977),(514,855787295844155546),(517,202317522280465),(525,129756667748485),(548,1711436584387452957),(551,3984735438192324542476),(552,1837537374759501869),(553,122608030015634),(554,1783460091014864912),(555,3911115109377350344722),(557,1072085090639125515916626067480),(561,76472675617390561542217868),(562,9335106460721517985940),(564,8670839012738215592111),(572,76472675617396610936504453),(573,65289263105105319632732293),(580,1139548159443697708),(581,135255903879334),(583,66498779238551853317988485),(584,4612172441275964211226),(586,137453047832739),(587,1108005918949679155),(588,8154420250116200046739),(592,102816619552918),(596,65289853400915678338359429),(598,959382730717823125),(611,486432744784920584),(623,169330495365139),(624,139105066582078),(629,77682819093261288694087832),(632,222658218901580),(638,1720444882952609847),(639,62870636617056572025176197),(640,1531270608053706772),(642,162730741014533),(645,202318528774189),(646,126941195970631135958433804),(650,14026932365),(653,959366236768223379),(655,8154384221869138354346),(659,792310943992111501792724107282),(661,111233277576587730900877351),(663,1585320401322909713),(665,202317388062737),(666,114912723607648),(667,14027423841),(669,14026932321),(676,14647120165776485146642),(682,9224371956933029175443),(685,247719421995532297),(688,66498041368777909014200348),(689,990910129816936596),(693,139103993102500),(695,527419283148955378952613036179),(705,1022603762377029074482115338295),(706,175928370536473),(707,68725651406893),(708,292183169190877664491053121606),(710,1139511321306759196),(711,68725584338964),(714,846776247694557330),(718,77378373745328265700417696),(721,4612235504314728464413),(723,119311441764448),(725,119311441272928),(726,119311307055200),(727,119311374647393),(729,119311374155873),(730,1153060607593291963),(736,14093884496543493054526),(737,124834135071054884078067732),(741,56494765961730596853832481674746822672),(742,1130524467246309563),(743,175928370536477),(745,135254628515995),(753,1139548159443738797),(766,436899745752285216),(767,121510733455456),(768,139103053766752),(769,121510732996704),(773,121510330736736),(774,139103053717600),(775,121510330343520),(776,139103053652064),(777,121509793472608),(778,139103053258848),(783,9298154428528259072097),(784,8154442781860312612961),(785,6003868097409729115937185225539600),(786,4612100396326041591828),(788,175926223003703),(789,1148557008100139191),(791,175928370536465),(793,229256563433501),(794,15385147554159988547604),(796,208915598368813),(797,75564985015906321535549584),(798,122608030015637),(799,122610245099616),(800,140202699612256),(801,66499000725600768852484192),(802,140202699579488),(803,4686035995256739479588),(804,140202699120736),(807,1004422578033639521),(808,1144036915529629793),(810,141304291885153),(811,84628238598039886771691528),(812,911162256293746265368415289374),(815,945892580172179116144766713887),(818,1531292598890307604),(819,122610379333728),(820,140203504746662),(821,4612172457770383466516),(822,1387138925356883993),(823,579422437275589595830643007634),(824,141302077005920),(825,628939434347187993419564957849),(826,1153060607593242805),(827,9445732885817342951520),(828,218273728077849),(829,9445732885817342558304),(830,9445732885816805687392),(831,9445732883617782431840),(832,9445723876418527690848),(833,169882935984220),(834,222108463161378),(845,74357756449884256280567958),(848,137453383622834),(849,9334876757895644872748),(850,1148557008972505261),(854,1153060609606721724),(855,124826092376219787239112746),(857,37783433354947741056475161),(860,9261323968782303264931),(865,4612068869479248314397),(869,869295345343144089),(875,824256599753523363),(881,274849892356353988269101416452),(888,869295345544495252),(890,4686035998008136097841),(891,117108861280405),(895,968380035307593881),(898,15385147566806519750676),(899,235858599378952),(901,1788098382561452050),(902,1878069769794936885),(908,169878103629862),(916,1391672765245423664),(917,11474446824332170084374),(920,968358040913584221),(933,14093884494344469831742),(948,141304224292960),(950,572025877857476637),(953,11068393247788337758237),(954,141304358510688),(964,180333933264904),(965,1139532208202743836),(966,15237582596125317390363),(967,9445872506201146097760),(970,9445732885817342435424),(971,29140078239764),(972,1139516820879220900),(973,1572991),(975,139105066582068),(976,2695483),(980,1153061708313116862),(989,1108005918950777010),(991,292763115857379348),(992,732889520465272166948641447964),(995,218255339962372),(996,51509978373941032304083220645420351492),(998,1878047776877813765),(999,224852409729028),(1002,217706389553168),(1005,3481897),(1006,169878103629849),(1007,3547417),(1009,3219725),(1013,215507366297616),(1015,220455168622608),(1016,129660319644891343849947155),(1017,224853215133712),(1019,128451984121095870547787811),(1022,130568490019389275818967082),(1024,812127053077128869831902789678),(1028,153388986351692),(1031,154487894016032),(1032,1837526928593756245),(1033,3514649),(1034,3449113),(1035,10662623415065137864722),(1036,2150123602706401580692780295102491),(1037,8670771450496058425507),(1043,3547421),(1044,15532708014095745040434),(1047,855785096552267908),(1049,7932955736791659593860),(1050,1153060608666984621),(1051,141304157175905),(1052,767558489956258392607069175812),(1059,3449129),(1060,1139545959749345461),(1062,3547433),(1064,1108014715043799218),(1066,9224227824150619988131),(1068,3416365),(1070,3481901),(1071,3547437),(1077,3547445),(1078,292170473846215003929512673288),(1080,3449143),(1081,117108257234972),(1083,3547447),(1084,3383611),(1085,3416379),(1090,38083487868852574695440400),(1092,116012168552597),(1099,216061149134924),(1101,3252549),(1104,3252551),(1108,3449161),(1109,3481929),(1110,3514697),(1112,213862125879372),(1113,1139532766214004890),(1114,217710416576588),(1115,32040076413534074370097180),(1116,3481969),(1119,12617996332616766644249),(1121,1950150457066651684),(1122,3449173),(1124,4612172453921891262489),(1126,3383639),(1128,2892119),(1130,4612172439626294001684),(1132,12550824068),(1133,5071181815188910778404036479852698),(1139,1396149973036736550),(1145,3514721),(1146,1396149973036736534),(1148,990909029164671124),(1150,477435988608696324),(1151,11437373172956055117849),(1161,1067470223769706644),(1168,636372513937346227216120504460),(1169,8191345281055680061594),(1170,2548021),(1171,279253417023684628),(1172,65893984296366659362726035),(1173,83568588398613),(1174,7121285486199130292377),(1175,140203572158634),(1177,4612172460518826811417),(1184,1130524467246309524),(1205,139101174472732),(1212,175926223028269),(1213,1139548160517439581),(1217,4612235504314862706717),(1218,3416373),(1219,208915598770235),(1220,3449141),(1221,9445872513899807908021),(1222,9445872513898734166044),(1223,3911115109376611991556),(1224,864796144299327633),(1225,3416405),(1226,139103926198485),(1227,3547457),(1228,169328482099220),(1232,292760366474330120),(1233,3383607),(1234,19647332212729983858376726),(1235,1126035161471213715),(1236,3416445),(1239,4685909891718796730393),(1240,7932928714643804045465),(1241,1585388573392904279),(1242,584378427639960483573290868876),(1243,169328750534676),(1244,3514709),(1246,37783433354950488090910740),(1247,207990550768935739068799688708),(1248,169328347856941),(1249,387348603703902224),(1250,1878122549037973612),(1251,7859159751647963676829),(1254,1711436586065502237),(1255,990910679572750483),(1256,563000536660877337),(1258,292753769136070676),(1259,4686035973816061370404),(1262,3449175),(1264,572024226576744495),(1265,9335178530960543547549),(1267,175926222757913),(1271,3383679),(1272,11585253403306211369010),(1273,129756667609221),(1275,38387896309803697845026864),(1279,940872817863847740869385109520),(1283,292768064196722733),(1287,3911115109377417396240),(1290,35665599322621070972993544),(1291,3137889),(1292,314473646569911886701293961296),(1295,117659959255191),(1297,3219755),(1299,99516675203221),(1300,869298094323474579),(1301,846777897163366547),(1303,3219739),(1305,9408839395470833500310),(1308,990912329042010260),(1309,103366442524835),(1311,37783433354926297895436300),(1314,12819243169),(1315,169885753966600),(1316,106115691405456),(1317,101167352012950),(1318,1387138925356941332),(1321,208915598639163),(1323,1139511872942612643),(1326,2398315446753187594260),(1328,1139510223138218132),(1329,2398342471100536193044),(1330,105014837387408),(1332,139103926198300),(1333,9076667381809868628118),(1335,218273728077853),(1336,4686036004055584038967),(1338,16980598988),(1339,6085460710890110692861538700902412),(1343,3984933615818724737053),(1350,11585104753182225391642),(1352,1130524467044769940),(1355,1396185707433091094),(1356,3121493),(1358,1720444882952634419),(1359,11585127269531094761514),(1360,12618104422856248696854),(1361,846777897163366533),(1363,169882936098924),(1364,1396185707433091110),(1365,208915733127276),(1366,25692736069540179337207812),(1367,169328750534692),(1369,6789217065776431997081),(1371,1153061709319676109),(1372,106114751643692),(1373,12544222867120810532893),(1374,9445872513898734166197),(1375,1139531116543770772),(1376,990910679573217485),(1377,869297544769216676),(1378,869297544567750809),(1379,1139548158437064861),(1380,116561454334093),(1381,1387155418031357977),(1387,4612172442925231693872),(1389,99509694988316),(1391,169328750534701),(1392,9335110950025413558412),(1397,1396180759630766127),(1400,117111747092643),(1401,13758660749),(1402,234990100538392389357105391839128193584800517106909196),(1404,169881794904112),(1408,153933775577108),(1411,7932955736791659724953),(1412,15384998935372285378580),(1416,1711437685778554909),(1417,193520556802080),(1419,855784546461073558),(1420,53332018438169),(1421,846776247694762132),(1422,16980598910),(1424,64987511238522682488291475),(1429,7859182273494592667801),(1431,2695477),(1432,869295895300423853),(1433,12986944727638283100185),(1435,11437373172956055093273),(1436,563009333223882800),(1437,563017030879019056),(1439,37783433354950489835978772),(1440,9335178522163913654445),(1441,13154680941),(1442,16624427273292065200537604),(1443,169328482099236),(1444,1531291499445788692),(1448,972894630655189140),(1449,7969952807730374017172),(1451,65289853454974268908798100),(1452,175926222888992),(1454,180333262413841),(1456,1842025578270933025),(1457,11437512780696078565398),(1458,1139548159443697773),(1459,1955580069388444925960),(1460,5071181814282179479670321510105242),(1461,2398292919958219440136),(1463,842272647731773588),(1464,1387155418165714973),(1465,2398355982999265525792),(1466,202317522280513),(1469,1711436584387567645),(1471,3394583760614417907732),(1472,6936804533563640979589),(1473,140204511477938),(1474,10330424393002091962376),(1475,10330568524683177787400),(1476,1531274456545533971),(1478,14093884498194169839678),(1479,1387141124380196884),(1481,6899884019419941470371),(1482,131403183644834),(1486,1139548158436941981),(1488,9334881263146218397849),(1489,202317388062768),(1494,169328482099245),(1495,106115691372688),(1496,9076793500193768792262),(1499,1531274456680013844),(1502,1955580078185410494484),(1503,9298154428528259072029),(1506,208915733127260),(1507,103367843581523604846297110),(1508,29015916919841163728584720),(1509,50583239565331),(1510,130856313733286),(1512,139101375594540),(1513,38387305910397901178519568),(1514,999917878962176150),(1515,1126035160867070115),(1517,8670825501939333521581),(1518,9408965512754416566462),(1520,539807145985702535554175017108),(1527,563017031013466160),(1528,64986884076261718724296848),(1529,16980484314),(1530,609131788111892360949530804372),(1531,1333157302144106504),(1532,1139513522411446436),(1533,11400637310795862392858),(1535,230905831440492),(1537,1950094376940527669),(1538,302086991478316143573624832025),(1539,137453047832754),(1542,25993159635432724009992196),(1544,15385147560757058314260),(1545,1391681010508931092),(1546,163284725137456),(1549,38385571736276898901295112),(1550,2029317502238957109252),(1554,11585951426613367660589),(1555,180326417088537),(1556,1153060607593250989),(1557,21475369022),(1561,1153060606855192764),(1563,27204003916433218269806615),(1565,32038231518424479794610180),(1569,102816686710957),(1570,846777897163530403),(1572,99135090354650335810813960),(1574,6491133663879734460706272143679492),(1576,162730942431257),(1581,16980484140),(1582,842272646120177692),(1588,77378373745326616365867168),(1589,100616522416272),(1591,175926222970927),(1593,2398315447853504561184),(1595,141304359002208),(1596,141304223744096),(1597,12886352031),(1598,99516675170332),(1600,139103993299132),(1601,8191345279406278180960),(1604,228700969009160),(1607,14093884494341919203351),(1608,77682560577619534917451926),(1609,1531277205727518740),(1611,119311239938145),(1612,7748194942241065201893242218725392),(1614,1955580078185276186644),(1615,1720444884563222575),(1616,14093884494344469569567),(1617,10921796579616537034760),(1619,124826276785104381853261853),(1620,1387155418434150425),(1621,141304291393633),(1624,945870819507408005981089767444),(1626,175926223003695),(1627,1441187618846138393),(1629,7084396500551222886548),(1630,869298094457921684),(1631,1837537924649664558),(1635,162730942447621),(1636,1441205211435089949),(1637,1585320401322614801),(1641,869298094457921700),(1643,1765480877145907216),(1644,1261023840260227089),(1646,1441205211435089945),(1649,93696104717477774434230294),(1651,162730942423048),(1656,1333095729493024803),(1659,1711436586065559629),(1660,1711436586065502285),(1661,62870636594534725597626501),(1662,14093884496544902504510),(1663,10330613560679854186504),(1665,175926222725137),(1669,1955562057739050041360),(1673,1932057985513848840),(1676,111234678988720773255528494),(1677,11437512782895235981337),(1678,10330325317109160247304),(1680,1711436583582261277),(1683,1585320401322631191),(1687,1715922041267961924),(1689,1126035161471164563),(1690,85837127659277656353087508),(1691,124826092412250233525387314),(1692,12987070831176964055057),(1693,12148170884),(1694,3394583760616229994504),(1695,12148170917),(1696,103366442524820),(1698,68727664672813),(1699,1657456068538499120),(1701,169882935853115),(1702,4612100396326310027289),(1703,6896281737849742154155923203063824),(1707,2892057),(1709,572025879535648816),(1712,12282388612),(1713,1058448727910678691),(1714,9076622342513851834518),(1715,869295345343078544),(1717,963870387829194903),(1724,3023169),(1725,1441205211435089951),(1727,14160674900),(1728,117111210131602),(1731,990910679572963476),(1733,11611185298),(1734,162732083281945),(1738,162730741104665),(1739,2810197),(1744,202317522280496),(1747,1261061225534693401),(1752,990910679707459780),(1753,12618104422856248696902),(1754,22971287808256118655918084),(1756,193520556818464),(1757,104465886896278),(1761,37783433354953239219109968),(1764,3394583759515912667144),(1765,9482702919763586662558),(1769,218273728077844),(1770,4685972943763988004880),(1771,25502392427),(1772,762587084164157736837386993668),(1774,7708078285741688073339318464585778),(1777,792313665255936879660489957424),(1778,37782916796570231655292976),(1780,14611532742964030554209),(1781,208915598630941),(1782,208915598680155),(1785,118788399289918011486683140),(1787,1769961385082691605),(1793,1531270608053239813),(1794,2029317504987400634372),(1797,1441205211434975257),(1798,208915598762029),(1799,139103926198429),(1803,12987079838376621899805),(1804,208915598770227),(1805,1387190602403561508),(1806,193520556818524),(1809,55012803315556162741665940),(1812,129756667682949),(1813,7969822190145161576581),(1822,208915733127213),(1829,14027366544),(1830,959372835784401053),(1833,1657456061760274480),(1834,14093884482798926389303),(1835,15495837047794686419029),(1837,990909029164441747),(1839,563009333559009305),(1840,116561924366485),(1844,9445872506201146138781),(1845,2892085),(1846,1153060609606901948),(1849,9334899274795613192332),(1850,117107988783132),(1852,563003285439946777),(1853,7969822186296669536388),(1855,77682560577619534917410966),(1862,119695462494940364351602718),(1864,129755526570117),(1866,9445872506202085826686),(1867,8191345281055680061597),(1868,8744815141316914987162),(1869,3579060210200035606557),(1873,74356059205296692592320662),(1874,218256615186450),(1876,4612235505416387403796),(1878,1711436585126076493),(1879,25993897577256564964868112),(1883,8080529691580627828893),(1884,37782916774040687840886804),(1885,15385147566806989971476),(1886,238047488933896),(1887,846776247694680212),(1889,1058449279075770522),(1891,990909028023566469),(1894,1531274456545304595),(1898,1878069770264682516),(1900,1153060609606656188),(1903,139104127500461),(1908,465521675725584822268471689356),(1910,2580791),(1913,93696104699460626340290579),(1915,229256563998828),(1916,990909030104080532),(1921,169328347815956),(1922,824258248618221716),(1923,4058644019924580040736),(1926,309517956961058164455071956996),(1930,743129675865522184),(1935,1139548159443574941),(1939,208915598516253),(1941,9482495751981033201812),(1944,208915598680141),(1954,121504357056540),(1957,1153060609606557869),(1958,7140274776597630169522229465055262),(1959,102816351010948),(1960,128657491927237),(1972,1441205211434950681),(1973,100067236438181),(1976,15839297573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a8c258c149105d 0x1e5c4a583df0b2f 0x2544216810112b6 0x9a43b48e690f0a) (w 0x25b43cf871b0e46 0x2bcc00089690016 0x2fcc34784cf0a2e 0x258c2208a750eae)) (q (w 0x1d644b384e108b2 0x21146284269963a 0x3272270c34f099f 0x2c4b6479f81f6) (w 0x1b8436087fc8f57 0x1c542e1898f059e 0x264c3e6828307fa 0x210c422884d10f2))) (q (q (w 0xa7c048834f057e 0xf4c1ea8441175e 0x32f407180cf18fa 0x1cfc38d872307b6) (w 0x28a44a5804d017a 0x33643e683fc87ab 0x21e442280e318fa 0x1c5642588131086)) (q (w 0x4b438a89f101c1 0x210c4d188790782 0x1cb439f87210e46 0x1d644b3845906e6) (w 0x3862148a291296 0x258c070834f0589 0x13ec4a5804d07aa 0xe7c53a895b1452)))) (q (q (q (w 0x9f458e875912ce 0x10a413482970526 0x1da43c740e18f56 0x38c080856087ab) (w 0x16c262803e8ac3 0xb2c1678129131e 0xfc414181970336 0x11c4339403f87e6)) (q (w 0x16ac3294129960e 0x22429a867d0d02 0x2aec0b9896e8507 0x359c04482550506) (w 0x1e5c4a5417387be 0x1d4c390872302e6 0x1d5c27c87790eee 0x26e4216895b0eaa))) (q (q (w 0x25b4080839910d2 0x9a413e842f12a2 0x257c3ac896706da 0xfa0b9c00b01c2) (w 0x258c22c83f30332 0x2184433887902e6 0x25441b681010732 0x259c4b6895b12be)) (q (w 0x10bc21684f909f6 0x1d5c3aa87590e7e 0x384134827d163a 0x1314606403f8016) (w 0x369c2b282a3032e 0x204c4dc8aa907e6 0x249c5e589a310f2 0x17ac74d886110d2))))) (q (q (q (q (w 0x5ce22c8aaf0202 0x1b7c2e58b5d0d39 0xdec6508c93053e 0x27bc45689b91552) (w 0xe5c43088691346 0x2fec4e04283803a 0x78c03c819512b6 0x3ec4a5824b0ac2)) (q (w 0x383c4f0828301c6 0x258c22c817312a2 0x4c41ea896712da 0x1d543ac873f0e36) (w 0x2c134827d163a 0x3844af80a5007e 0x4c63ab875509f2 0x18747348079030d))) (q (q (w 0x359c12581c282e7 0x92c70781c2830f 0x4044a589511ace 0x1d5439180e301f6) (w 0x1e7c0c3894a8387 0xdb40b9895b069e 0x41c0db417392ce 0x224127802503ca)) (q (w 0x4ac0678e7e804b 0x1d6438d872309d6 0x359c0388024830f 0x39a40b98035030e) (w 0x1c6c39187651c1e 0x9f43ab87550eb2 0x1a64094402592da 0x252c4b783df1362)))) (q (q (q (w 0x204c4dc8da71576 0x944a8839910d2 0x259c4b6836d0386 0x1d5c3ac87210e46) (w 0x384134827d0ea6 0xfc1ea81310016 0x3844af80a514ea 0x96495896c8017)) (q (w 0x359201fc0011639 0x2c4b440718292 0x4740e7400b807e 0x29644d88b4807f) (w 0x236c20484a317f1 0xdfc3ac842904ca 0x4a639a83ba81c3 0x1e5a098c37d180d))) (q (q (w 0xe44526417381e6 0x70e0448260830f 0x21e3b181a9010d 0x13c44c786850189) (w 0x9862f88646818b 0x1c2132c7471379 0x96c04740718e76 0x2a45324247848e)) (q (w 0x1a3a054c313061a 0x111c6bd42699592 0x6640cd898e8507 0xe66308877c8723) (w 0xeee33d85110cfd 0xf56005841d0efd 0x3ab2275ca49080d 0x2a8c006445188a2)))))) (q (q (q (q (q (w 0x1b541cc45619456 0x946128808e8733 0x5d22e5c60d0ef9 0x745b1417589be) (w 0x18ec0d5808e8ce7 0x3dc52641ab871a 0xe0c09747158512 0x1dde6ab8db8825f)) (q (w 0x1de616782cb141d 0xed638b83b50b15 0x162a23cc12508f1 0x10122a3c547027a) (w 0x18344e741ad835a 0x1e2c3c047178b5a 0x14e433e47598eb2 0x10e617984388f17))) (q (q (w 0x464d481750021 0x23a0bac54f0019 0x9ba12bc257048a 0x43e087854f0712) (w 0x9be11280f314c5 0x273c2b183df02b9 0x22405981930316 0xf3a0aec57f1c96)) (q (w 0x1c441fa43cf88e2 0x65c50743ef87de 0xdf45fa43f58336 0x180433e478f87ba) (w 0x264c55d479f8c82 0x18045f947ab91da 0x31dc3c0877f0f5f 0x174c2eb47b38ea6)))) (q (q (q (w 0x1ae635c87268f6b 0xff23dbc42d1ce5 0x4e42a447b986e6 0x16b40c640cb8196) (w 0x15265b085fc831b 0x196a3dec22d1625 0xcb62968da1065a 0x2da23e1c2311689)) (q (w 0x5660ac80d7011a 0x138a3e2c5a71b61 0x1da435647cb8982 0x2abc12f89b68f9b) (w 0x1f4e00587268fa3 0x1e443c984610c6d 0xdde1bb8ef28c6f 0x4e009801f0581))) (q (q (w 0x1c9a3ebc6dd0d1d 0x31dc55b47d98716 0x1f9e35b869c8fc3 0x15fa3f4c54f073d) (w 0x11341e047ed823a 0x34da3fccd270feb 0x169c2bc46a98d52 0x1ce410947fb8a96)) (q (w 0x83432742138a96 0x17c4599420d8ba2 0x1d841c583168ffb 0x1ffe2a585b2862f) (w 0x200e30d87690749 0x25a2402c5310e05 0x2be41cd48039006 0x278c35e8285069e))))) (q (q (q (q (w 0x256c071800b0a5a 0x118c3ff48079006 0x146429089130afe 0x320423244638c36) (w 0x118e23186870c36 0x201c231800b13c5 0x15fa231c9691006 0x314228cc57d0ffe)) (q (w 0xc244e347ff982a 0x11e42a68abf1a76 0x186c4af8bf30246 0x118c00589e3158e) (w 0xc2421789688613 0x10be3aa8e6c8613 0x49a184c30912d9 0x1f9c13d41278e9a))) (q (q (w 0x134400684d9055a 0x15341cf868f1ea2 0xdf438e854b0a9e 0x115622a88e688c7) (w 0x3c7a128c24104a1 0xef223cc00b0c2a 0x8d43f543bd8b4e 0x29426442358442)) (q (w 0x13262a583bc814b 0x1dc238ec42d12b5 0x11fc20347e780d2 0x201e41a895a9007) (w 0x31bc22582a5066d 0x202e209895a866f 0x118466b8e051be5 0x17a43b3481d8e5a)))) (q (q (q (w 0xdcc22c8a9e903f 0x208e2f68cf69043 0x17f2055cba30155 0x20ae119882586ae) (w 0x6fc3a284511bc5 0x352c55741bf9c1a 0x1b1c3418b4688a3 0xec61cf83b08d07)) (q (w 0xf842148a3b0ac1 0xa46148895a8ac3 0x20b6119813916d5 0x20d63638aa70725) (w 0x261c54b85ed0799 0xdac3a0845914a6 0x24dc43088791346 0xdac130483d9312))) (q (q (w 0x180430884f8907f 0x2a5c77683f28c23 0x21063a0837308b2 0x2abc05f85dd1079) (w 0x123c2b7800c909f 0x32247c3390dee 0x104c4b3456f9726 0x104e2208459096e)) (q (w 0x1eda429c83f109d 0xce14c868f0066 0x1be20d6c46b0359 0x1e0a18ec703063a) (w 0x3442be446b8c1a 0x1a844b7485781be 0x332238dc71b0e3e 0x2234476849b0146))))))) (q (q (q (q (q (q (w 0x28e76a8c131ba6 0x256a42dca5712b5 0x1b1c3478297852e 0x10bc30848638d7a) (w 0x19143154865874a 0x220629a868090ff 0x3a5a315c6410c55 0x2ebc25b48838c82)) (q (w 0x21962148864910f 0x8da44ac3251109 0x283c4188db91c2e 0x58e29687ef02c6) (w 0x256a11bc5e312b5 0x23cc4d944338866 0x1fbe1c08ebe8bc7 0x4123e4c3770f91))) (q (q (w 0x256a009c01306ee 0x198a082c42d1382 0x25c4ad43779e9a 0x1467148050812f) (w 0xe4c4cc82890f91 0x1c644ad47c986d6 0xe4a082c42d020a 0x10b61b587c90502)) (q (w 0x1b3238cc74919f9 0x256a366c8b11206 0x7fc0fe430b8616 0x7fe16d895a83fb) (w 0x3d2a114c2270451 0x144429c42db8016 0x2a5a3a4c67f0cf6 0x169c51947c990e2)))) (q (q (q (w 0x22662d5867a9063 0x256a074c0e91709 0xbcc21f489b9662 0x1096212895a887f) (w 0x256a218c43112b5 0x10ac4ad441f883e 0xd7e1af895a8857 0x256a14cc29912b5)) (q (w 0xa3c4ad4295852a 0x106620c895a851f 0x10f2210c42112b5 0xbcc21d443d85e6) (w 0xc4e189895a8877 0x256a186c30d12b5 0x1b644ad46db8db6 0x1ce039895a8db3))) (q (q (w 0x256a03cc07912b5 0xc444ad430f861e 0x228e4da895a8623 0xbaa177c2f305dd) (w 0xbcc17642eb85e6 0xd8e179836285db 0x256a14ec2f30539 0xb7c4ad4437886e)) (q (w 0x1d603a895a85bf 0x256a368c6d112b5 0xbcc36e46d38da6 0xb86170895a8dbb) (w 0x1fa171c2e312b5 0xd744ad407f85e6 0xc06180895a86bb 0x256a16cc2d912b5))))) (q (q (q (q (w 0xc144ad43038606 0xb7616e895a860b 0x256a036c06d12b5 0x29844ad406f80de) (w 0x22ee570895a9163 0x256a45ecb6f12b5 0xbcc5ca48cf97b6 0x2396496895a91bb)) (q (w 0x256a28fc51f12b5 0x30a44ad48f19242 0x2406494895a91f7 0xd82481cd8b12b5) (w 0x2bc44ad436185e6 0x236e17988da920b 0x256a42ac85512b5 0xce44ad49099636))) (q (q (w 0x24465d0895a8673 0x256a48acb9d12b5 0x310c4ad491b9566 0x7ce0f9895a923b) (w 0x256a0bcc17912b5 0xbcc040466f8cde 0x806100895a8103 0x256a0c8c19112b5)) (q (w 0x3b7c4ad44998932 0x73e0e7895a923f 0xaea40dc81b12b5 0xbcc06642bb85e6) (w 0x16762ce895a819b 0x256a01bc03712b5 0x12b44ad4921988a 0x24a6634895a895b)))) (q (q (q (w 0x256a115c22b12b5 0x2e044ad40f181e2 0x5de0bb895a9257 0x256a352c6a512b5) (w 0xbcc08b492d9c46 0x2a6054895a822f 0x256a01fc03f12b5 0x38a44ad41ed83da)) (q (w 0x24fe5a0895a926b 0x256a070c2f301c1 0x1edc4ad447988f2 0x1f5e17987d68f6f) (w 0x562184c2f30611 0x123c4ad415985e6 0x123e2b7895a85e7 0x256a209c41312b5))) (q (q (w 0x1444ad40338066 0xb6e16d895a80a3 0x7b22b7c1750af5 0x4e460d4087810e) (w 0xebc14a817483db 0xa5c0bf41cf839e 0x2c4c6ab8b0082ff 0x23e40e7857c852b)) (q (w 0xdfc20c83a8839f 0x253614b8bd0928f 0x3b62a180ed0abd 0x253e1b98d2719c5) (w 0x30424a9c2e10d75 0x149c557495581e6 0x24f4077899710d6 0x149e2f48273026e)))))) (q (q (q (q (q (w 0x6fa1e2c1750789 0x4fc3fa41bf96c2 0x1fd66cb88be827f 0x6760ce8a2f0fd5) (w 0x22fe1c181111211 0x25a3c4c4c10f11 0x39409949578522 0x23941c286ca81cb)) (q (w 0x1b2e407816c8267 0xe7a084c3dd0211 0x1e6465e813101aa 0x1c2c45a47998016) (w 0x137c15383071bae 0xc1e63b85ca854f 0xa0465a8cb71899 0x23a226fcaaf0512))) (q (q (w 0x10a43e6470b8fe6 0x1bc43f4857a901f 0x23961c08726916b 0xd0c275835f0619) (w 0x202c34782df0716 0x25663b485ca91d3 0x2e8a15dc2790575 0x94c4a8495b9af2)) (q (w 0x11e623c895084a7 0x1dce1a782850ee5 0x161a4aec22d0f7d 0x1b1c5d149618a5a) (w 0xb6413d4965869e 0x5346dd42d98552 0x25ce4d482a692e3 0x19e46eb8f310135)))) (q (q (q (w 0x382c44689851352 0x1d1c41a467986ae 0x142445b497d86da 0x217449b82fd0ee2) (w 0x219c4c487450e86 0x14263638393106a 0x25423a2c63d0cf9 0xc244a848358c1e)) (q (w 0x25fe03a803a8613 0x241c3ea86e70815 0x260600584888817 0x24f44d1886b0859) (w 0x10ac4a8442d9262 0x266e36984f89327 0x3c9c10f844d0641 0x87e447893718de))) (q (q (w 0xde433081fd0ab5 0x3ac4d1884711e6 0x222c44788931342 0x254418d822d12ba) (w 0xa1429685d90c36 0x198614286468643 0x1034202820f1ad5 0x24c4153499d943e)) (q (w 0x9344a842a790c2 0x7f40e38db8849b 0x52473d41c7803a 0x26863998976933f) (w 0x2542043c499010d 0x1b3c35d41238246 0x26ae39280268933 0x219c4d6c8b912c9))))) (q (q (q (q (w 0x26d614289d69367 0x424ddc4af0175 0xb2c1fa4011930a 0x258a165c3f107e6) (w 0x1fec0ad43f587a6 0x263a0adc20302de 0x258a0b7c2cd059e 0x18fc44c42038e6e)) (q (w 0xfc440c83f29133 0x3cc41a87fa9033 0x3640ab49bd81c6 0x160a06cc20f0796) (w 0x182c560420f88b2 0x18fc0d785d68797 0x4a406c8bdc835f 0x1cd432288310eb6))) (q (q (w 0xb45a840d98a96 0xf7c25481931ace 0x26ac6b341298236 0x172a12ac12904aa) (w 0x181c4a844a997e6 0x181e1c287ba8b07 0x1d5e2a687570261 0x18d2304c60912a1)) (q (w 0x1943bc46358202 0x1aea3bcc2fd05ee 0xbcc4b347bb8666 0x20fc4a8884f0856) (w 0x20c636889348857 0x359a427ce4d12a1 0x9ec00649ab9ac2 0x1044514839e938f)))) (q (q (q (w 0x24945b849c9958a 0xe7c4e349259552 0x29c0c449c79a76 0xeae51d83aa9397) (w 0x274e39783731051 0x25424ecc2971e09 0x3aa44b741e983d2 0x38c525815113b7)) (q (w 0x4544a8811d12da 0x25d403189670e8e 0x2764513838f0d46 0x2152031c3dd06fa) (w 0x110c4b384190ebe 0x30ac00089770882 0x25b44e6893d132e 0xeb4212811d12d2))) (q (q (w 0x24744b387470752 0xa3c4ba891b12a2 0x18c4b1838110b6 0x1a60348d20851f) (w 0xea603189630886 0x23cc5a982050b59 0xea44b68c2b1126 0x251c4a889670886)) (q (w 0x289c03189631236 0x8164b48297051e 0x289c10284251a81 0x24ac69d4205851e) (w 0x25d2147c4331222 0x25d2102c28f040a 0x10c4219895100d2 0x1ecc283832c80d3)))))))) (q (q (q (q (q (q (q (w 0x1d3c3a889750d9a 0x23cc1f8873f0e8e 0x224444988791172 0xcac2438c2b1116) (w 0xc4418982c718f6 0xa5c3cd897700d2 0x110c1b983eb06ae 0x1ccc031896912c6)) (q (w 0x8141f0879b12ee 0xa3e2ac829704d2 0x22f418882df144d 0x25d2196c2970832) (w 0x254453f87b315ae 0x25dc0318963022a 0xa3c4b483570f36 0x8141f0832d12ce))) (q (q (w 0xa3e14b855904d2 0x13641a885990315 0xbc4391866917ba 0x2c414787ef1212) (w 0xcac1b28487016a 0xc44189833318f6 0x1e6c4bb873300c6 0x9a4196820507c2)) (q (w 0x110c0348559052e 0x258c134832d12ce 0x8141f0896900c6 0x1032034c2970ab2) (w 0x22f42e98a2705be 0x2b5c4b3837f0832 0x316c02089750eba 0x1ccc1ab80690d7a)))) (q (q (q (w 0x25dc4b4806312c6 0xa5c10283e10f36 0x13dc774862080d3 0xd9417880b509ea) (w 0x2d61898c7b0656 0x32147c723075d 0x3adc4a8432b8076 0x16b42ff8578865b)) (q (w 0x10cc24443658a9a 0x121e45f8d808753 0x4742a6857d007e 0x259a244c06912da) (w 0x10c420c895102c2 0x258c1d489750912 0x25dc3ae896900c6 0xd9410283e10f36))) (q (q (w 0xea6034896d023a 0x1f9a20cc39d1705 0x259c49a84430d7a 0x258c45f8183001a) (w 0x25d420c803f0bb2 0x47427b83a9132a 0x1e6c4bb875d0a9a 0x18c10283e112d2)) (q (w 0x25a031c06912da 0x25b401f8297090e 0x5d201fc06300d2 0x5fc1ad892f05c2) (w 0x1e6c4bb8041126a 0xe74031806912da 0xfe01f820507c2 0x18e4b48ad712c5))))) (q (q (q (q (w 0x1a64af899912c5 0x25e15b819d07e5 0x5fe07980fb0611 0x261c07b82811e19) (w 0x2abc0738dd70ed6 0x26144d483f3072a 0x30ac445888d10f2 0x261a07bc36d0e8e)) (q (w 0x19144bb417b82f6 0x183c20f82f2833b 0xb8617186ba840b 0x200a0fac1f5186d) (w 0xb3c00d42f383fe 0x32d411a8a0f0fc6 0x6e24d82210c5e 0x116a110c6331119))) (q (q (w 0x107c4a842358696 0xa7614e856a8613 0x204400dc6c10035 0x1fcc18d85db0bce) (w 0x18bc1a98493088a 0x6c507435b8506 0x111418d862f0506 0xefa00dc3530926)) (q (w 0x1b246da43a98886 0xb5a1dfc2f705ea 0x29dc1df8db509da 0x103a16bc7eb1446) (w 0x193c106808d05da 0xdb400e87d0811b 0x58a106c9ef10f2 0x196466587730d82)))) (q (q (q (w 0x217445c8239056e 0x21e44f78ca711e6 0x2e3c430886910ce 0xd3c142801d06da) (w 0x58e2f581730202 0x25d42fb86c71d71 0x8e6080828512ce 0x2edc2ec8bf30ef9)) (q (w 0x2c7443f862b12de 0x26e44bb87750472 0xa144b38b8f10d2 0x34844ba42398202) (w 0x24dc11c84390f66 0xe3c4b38b8f1312 0x25dc08081b9050a 0x3f4075898e8473))) (q (q (w 0x21e1c6808681fb 0x10664b680031295 0x116e11589151335 0x32aa243c617127d) (w 0x11ac403848d0d4a 0x108424384f90da6 0x9be1ab826e88d7 0x116c4b389511296)) (q (w 0x9bc4b3445b88d6 0x316c11581f312a2 0x1d4c4a5845b0c0a 0x8ae001896d02be) (w 0x1a3a22dc64112ed 0x5ec529446b8ad2 0x27540208f7082f7 0xc4b6854d0632)))))) (q (q (q (q (q (w 0x88611089e68633 0x26dc781819112cd 0x25dc1c783e900d2 0x1a6246815f0002) (w 0x64628582850f81 0x255c4b385b702f5 0x126c6eb81910672 0x22e444789371856)) (q (w 0x1a443389890fb6 0x254430786f70f8a 0x25b41ab86790442 0x25fa0bdc0e30006) (w 0x21c0b6800d007a 0x20544a8841f0672 0x2234447827d12aa 0x25b41ab858514ba))) (q (q (w 0x8cc3df817b0006 0xa14102408792ce 0xc643ed82c5042a 0x15f40348867009a) (w 0xd5c4a8860f0ff6 0xc4b680870442 0x942034c96702f6 0x1d7c20f820505e6)) (q (w 0x1c4477b8844810f 0x1b1c14285091b1a 0x183c47c8357010e 0x44bb800312da) (w 0x3cc4a8896702f6 0x10449a406980d2 0x5b6001896d010f 0xfd2034c67900d1)))) (q (q (q (w 0x2a34399812d0882 0x16e42de858b07e6 0x261c28385fb0a8a 0x21e4466893714a6) (w 0x1fcc430898911be 0x169c1f4896f09be 0x2544307857f11f2 0x57c00e838f091a)) (q (w 0xdb40bd800312da 0x32dc68186790e8e 0x1a40008977196a 0x81613780688323) (w 0x9f435e846b0af9 0x26144d48aaf130e 0x644307888d0afe 0xc4b6820512a2))) (q (q (w 0x1a633c806902f6 0x9d4199810f0019 0x1ccc3348687125e 0x57c06c84d909a2) (w 0x25dc001896d0c1e 0xe1c4b140d98002 0x3407b84430406 0x175c44181a712ce)) (q (w 0x3d442a686410eba 0x2544268860f01b2 0x25dc001896d0442 0x19e44ba80690002) (w 0xa146c6406992ea 0x8ac5ac888f108e 0x8cc000897700d2 0x1e7c3c4857c81b3))))) (q (q (q (q (w 0x212c0e981d7115a 0x1340b98c5112a2 0x1d4c356860d050a 0x1904459854d18ee) (w 0xc1c3f086cf09f2 0x8ac3a9834b01b2 0x25b4000897700d2 0x39ac3de40698006)) (q (w 0x25ca06cc5eb16e2 0x7421640f7930a 0x24f44cb8282821f 0x267a0bdc2730a4e) (w 0x262410f41918216 0x1b141e641d396e2 0x2a344c383c10b7a 0x74221874708a2))) (q (q (w 0x218443c89a306d6 0x75e5a38989126e 0x113404a81bf1791 0xd4c4bc82fd18e6) (w 0x219c42e836b00d2 0x26244478c6f126e 0x16b43f64095968e 0x80e18a8912837f)) (q (w 0xbfa102c5d90ee1 0x2b428a421f84e2 0x8ae1ef83ce8443 0x1262119c00b046d) (w 0x202c2ce42378eaa 0x2a652280a884a3 0x3c2137c72f0a8d 0xa4416c40f18716)))) (q (q (q (w 0x9ce3b082e084e3 0x1e3213ac763134d 0x15643ac42d988c2 0xbce39783b485c3) (w 0x1e6217fc7250b29 0xa4447443078852 0x4fe397813e8633 0xea219cc00b0951)) (q (w 0x153c337438786e6 0x9de13b83b68753 0x642019cc5b0065 0xa0c7464191800e) (w 0x8d603482348507 0x49a1dac72d0c6d 0x1cb426441278e5a 0xef639683bc876f))) (q (q (w 0x25da1e0c73712ed 0x1d6c4bb43cf8e6a 0xfd63ae897687d3 0x25da20fc7b112ed) (w 0x1e744bb442d88fa 0x11ce239897688fb 0x25da236c46d12ed 0x19344bb44878dda)) (q (w 0x126632589768913 0x25da242c48512ed 0x11d44bb44838906 0x11de23b897688eb) (w 0x25da240c48112ed 0x1ba44bb447f88fe 0x13263ba89768953 0x25da26fc64912ed))))))) (q (q (q (q (q (q (w 0x1e944bb45078f52 0x149e3d389768a2b 0x25da2a2c7a312ed 0x1e1c32945478f5a) (w 0x16163c386ee8ad3 0x19522ccc7870ca1 0x6944a8459d8f0e 0x69e0d38950834b)) (q (w 0x25420e8c1d112a1 0x6844a8419f833e 0x68e0d189508343 0x25420edc1db12a1) (w 0x6a44a841d583aa 0x16e630e89508353 0x25422dec61912a1 0x1e44a8407780ee))) (q (q (w 0x45608a895080f3 0x2542086c10d12a1 0x109c4a84107820e 0x10d621a8950884f) (w 0x254220ac41512a1 0x186c4a844238846 0x92e12589508bb7 0x2542124c24912a1)) (q (w 0x47c4a8424f849e 0x4860908950823f 0x2542089c11312a1 0x1d44a8406b80d6) (w 0x1be037895080eb 0x254211fc23f12a1 0x180c4a8423d847a 0x17ee30989508bcf)))) (q (q (q (w 0x2542301c61512a1 0x10dc4a842418482 0x10c62188950886f 0x25420f1c1e312a1) (w 0x7844a841e783ce 0x7960f2895083c3 0x6c20efc1df12a1 0x6e40da41b18372)) (q (w 0x6ce0dc81b2836b 0x10f203fc1b900fd 0x6e4310443d8372 0x10ee0dc843a8c1f) (w 0x10fa21cc1b90871 0x90404741b98372 0x1362120c67b0f2a 0x12a42a2869d033a))) (q (q (w 0x1c9c0618408887f 0x184e0d282008187 0x18560268d1d1601 0x166230cc6df0a0d) (w 0xa52108c5a10422 0x10b42a345a1844e 0x6a4206461b80ba 0x187618482df01e2)) (q (w 0x188643988350afd 0x103a315c42d0a29 0x160c51c46378366 0x19162ff8a388c83) (w 0x206a324c8730ac5 0x2602325c9530d2a 0x20d42bc464d886e 0x10122bcc5ad10e6))))) (q (q (q (q (w 0x792180c1e50602 0x6745ea465180de 0x1e12329c54b0b4e 0xabc175465592d6) (w 0xf0423985268cd3 0x11dc23a808e8cdf 0x94c21384be8cf3 0x16b408e8b528d47)) (q (w 0x1b362ff84f88d4b 0x18aa374c9a10a29 0xf3c2a2462b8782 0x15d473046ed833a) (w 0x1bde0d281e28ddf 0x7415b81f91bb1 0x103c04481b28e23 0x1cd60ff84068e67))) (q (q (w 0x1cde03a811303d1 0x1d3e23984c90979 0x145425e848706c5 0x1d4e2e981b48ea3) (w 0x147428884ff0625 0x3941a4406d80da 0x3d42072c7df10ee 0x1eec34e434987d2)) (q (w 0x13fe4d084a907d2 0x257a288c5db0c99 0x256c7b4464d80d2 0x169c4b7475586a6) (w 0x25b418a8ec68eb3 0xe041c1800d0006 0xa6c2b5475b8c9a 0x185c30284f909a2)))) (q (q (q (w 0xe0c006800312da 0x1d76326875b0702 0xdfc21d829b1975 0x1d7c04e8f448ebf) (w 0x34001896d062a 0x17640af83810706 0x1d74326848d0eb6 0x27604e89748ebf)) (q (w 0xbac46e83350a29 0xe041bf87230e3e 0xbac25486ba85d7 0x182c2ff84f90e46) (w 0x43af800312da 0xcf2175c64d0eb6 0x15ea19ac7250ce2 0x1ac426885450cce))) (q (q (w 0x182c27c833505d6 0x1c8c38f875f0bfe 0xc4b683150e4a 0x1d6c1c08383001a) (w 0x5b2175c64d0002 0x34001896d0bfe 0xbac3ad83810706 0x1af449a416d8c9a)) (q (w 0x337444689a90ee2 0x110c0b6800312da 0x1d74175896312ea 0xe0c006837f12ce) (w 0x1764326837d0702 0x674293416d8eb6 0xcd62b6834685d7 0x102219ec06f011d)))))) (q (q (q (q (q (w 0x1cd21a3c3090342 0xd1a2b6c05d08fe 0xf421a3c05d0902 0x10b41e944818102) (w 0x114c0f2464d8782 0x1ac6129810d0cfa 0x221a39ac52d0ffd 0x24a411f824f1572)) (q (w 0x18ec0d0808e8eb7 0x1d7e03c81e88ebb 0x19c45f0476b8b7a 0x29c0ef81e90bce) (w 0x1dd612c8baf08ce 0x19523c2c45b0cdd 0x76c45d46558c06 0xf0c5db42018402))) (q (q (w 0x180412c88988787 0x1e262ad82c48f0f 0x145207dc0fb0785 0x231428643c388da) (w 0x19426185010a52 0xc1420240658bea 0x6a432881e51492 0x14361c5861c8a03)) (q (w 0x6c20fac74b03e9 0x2ae22fac67b048a 0x187629384bb09be 0x22323c6c7151071) (w 0x1e562218c2b0e1a 0x32180c1a10601 0x187c28f806d05be 0x7a40ef81a9034a)))) (q (q (q (w 0x7fc28f406d80de 0x6a40d0861f011e 0x1d446c451f8612 0xc240ef84090f33) (w 0x1e7e21688ce8f3b 0x1e8e2368415080d 0x132423684150971 0x17dc4e847a584a6)) (q (w 0x1ea624385468f4f 0x7a2193c42d064d 0xcf61a3856d067a 0x18aa3d6c05d0a19) (w 0xfa421f462b80ba 0x1204207443f9342 0xf0402e862b085a 0x120630586cc881f))) (q (q (w 0x108602e84210d59 0x18ae1fa83e909f1 0x18342d687170be9 0x1b3625485448beb) (w 0xc241a3856d011d 0x15b6697876e868f 0x22ca38bc6df0a8d 0x108427c845b0bea)) (q (w 0x31e42e586db0da6 0xfc4a54421963a 0x1b6e1ef875a8beb 0x259c1b4805d0f45) (w 0x194c0ad867a86d3 0x195c5c3415b833a 0x12a437646578272 0x182c2ff84f907d2))))) (q (q (q (q (w 0x25ba0adc5a702b6 0x1d6e09681390ca6 0x16b41f484811281 0x19e43a84481823a) (w 0x5240d947519342 0xe14535840f0f0a 0xf0421e811700ba 0xf7c23984bd0972)) (q (w 0x6ca1e0c4c904b2 0x102426f845b0a9e 0x1741bf85270e4e 0x902207c4c90822) (w 0x1944083818108a6 0x1452120c06f03d2 0x10f64d083e90952 0x12ee12989930975))) (q (q (w 0x19142aa81b10bad 0x15561fa85ff0a9a 0x194431ec63d03d1 0xf3c17547a380de) (w 0xf3e76c84f885d7 0x8e64af823912d9 0x25b23d8c17312bd 0x25bc4af896301f6)) (q (w 0x7a43a281e48f67 0x121c37447458c06 0x1ef612483468dd3 0x1efe26085d911f1) (w 0x1f062be826d03c1 0x10223e2c54b0915 0x1ef419e47d18352 0x1f862548272867b)))) (q (q (q (w 0x1a723e8c42d0fa1 0x268423e847f1ed6 0x21cc6c3833c88fb 0x1d4006447f8612) (w 0x1b4e36987e08fc7 0x926124823d011d 0x6a419e879903cd 0x44c083800c83cf)) (q (w 0x79c48f81f2867b 0x1eb43698a69067a 0x68c0f141f3886e 0xe34309423d847a) (w 0x79a3ccc00d0c27 0x1c9a0f3c7ad067a 0x25ac25c47e79342 0x81c19847ed883e))) (q (q (w 0xf0c29384b9096e 0xcc602e846d082a 0x12dc25f824f0cf1 0x19e411f84b88787) (w 0x1d947a28780896f 0x193c040861a8973 0x12fe23987ec8103 0x15f23f6c41f12e9)) (q (w 0x1cd44a547ff8b7a 0x1b6e4c986da9007 0x23d23d4c7a9011d 0x77a408c8e7137e) (w 0xd740d081ab0fc6 0x6ae4c9835f1572 0x1f8e37c85c50e2d 0xf0c1af84b71571))))))))) (q (q (q (q (q (q (q (q (w 0x48400643c39326 0x7460e884048243 0x12de2c185d103c5 0x48c2de84cd039d) (w 0x16a45e3896e839f 0x85e3968216899b 0x15b241cc16f1041 0x37dc30a485b8a7e)) (q (w 0x21de26b89c3113e 0x259a3a2c5210e89 0xcba43fc96f0dfe 0x1d122e0c5c1142e) (w 0x12e41708a751866 0x15644b582530caa 0x27bc27e42e18ed2 0x7fc202465590c2))) (q (q (w 0x8442cd4405811e 0x4822cdcbb10423 0x183447d41219cea 0x1d40d2800c8e8b) (w 0x250428681e903c6 0x42c0a4818c9107 0x20161ac8804831b 0x221e58b819f18d5)) (q (w 0x1a72078c76101e1 0xa7c26c86df0e36 0x2aa41db837b11fe 0xdee4f789a308b2) (w 0x25d438e87690e89 0xedc59b896e8e8b 0x6ec0b543b79346 0x21d443d881307e6)))) (q (q (q (w 0x4e40f68b3710de 0x6ee22c8373009a 0x21d666c8cb1141d 0x33640e58167141d) (w 0x13e4078800c82cf 0x1e403a81a50352 0x2ae244cc1e903c6 0x99a180c9930602)) (q (w 0xdf45d78bf10552 0xcf444c42a98e7a 0x18241e7473d8a1a 0x3bc1cb43cf8f02) (w 0xd64651437186e2 0x11e41d87eb008e 0x15f23c0c06f1491 0x744187483b8b06))) (q (q (w 0x2ae4524808f03fe 0x7464c9823f049e 0x13541fc87a109c9 0xfe62c184f883ff) (w 0x24623d0c8990ed6 0x114272489f9d7a 0x64452581dc9177 0x6461ef85a902a2)) (q (w 0x7762d385cd0d41 0xdda207c46d081d 0x270c450823111c6 0x174350423189ae) (w 0x1fa4393437786fe 0x135e1bf805d075e 0x20c476381cf07f1 0x1fbc45f8909001a))))) (q (q (q (q (w 0x9f440141cf8246 0xd3c091837f075e 0x17b405243f9839e 0xa1c2c384c70bba) (w 0x1b84401804d0a5a 0xfe44b3845913ee 0x57c2ac86c7069e 0x258c3968741039e)) (q (w 0xdfc0d28594814b 0x65409c884112ce 0x94c3fd81e312de 0x48c4b180a5106a) (w 0x1efc1d740a5884e 0x14b413e8587098e 0xa1e1a786c71006 0xe0c42b83490e4d))) (q (q (w 0x137c22d845304da 0x7a40f182210cfa 0xa1c41a82530992 0x2944d084d7009a) (w 0x57c2138123039e 0x13444318932814b 0x1fbc45f800d0a5a 0x73e0af804d050e)) (q (w 0x17c40e780e30529 0x17fc02041cf844e 0x242400689351d8e 0x25ba136c7ef117e) (w 0xee42ec86570ff6 0x211442589a91026 0x6ec3ac8b56850f 0xdfc69d896709a2)))) (q (q (q (w 0xa1c628827d075e 0x1d044b1826d069e 0x88433e4287809a 0x2ae425185d10616) (w 0x6b41238855081a 0x10415585ff0ec6 0x6b616f8319091e 0x167c43e812d0f91)) (q (w 0x1c642d386271032 0x25bc38d8f2709fa 0x6ec4f0893d1292 0x259c1b98459024e) (w 0x1cb43a084ad035a 0xa4c12e8111024a 0x44618a83811476 0x190c34089bb011d))) (q (q (w 0x131c1728525048e 0x13042b9869704f6 0x1d8c03f87d711ca 0x13cc27b85ff0a9a) (w 0xc541c08293024a 0xf2c42884f880ff 0x6b62d3854b0e72 0x2e1c40689a91c79)) (q (w 0x1fc0d6430b809a 0x210203fc3150702 0x14141618391183a 0x210c37088051e4e) (w 0x83c4fb8919127a 0x1fc4b38459024e 0xc2c6bf896f0b4e 0x14c08886c7069e)))))) (q (q (q (q (q (w 0x9741498a3b0702 0xa1c0718315024a 0x57c2ac81cf009a 0x258c3968741014a) (w 0x4463638e5e80ff 0x17641dc83bd1261 0x320a092c9630ff6 0x176431386770956)) (q (w 0x142c1dc84fd0a4a 0x49c48c893d1292 0x49418a83a70746 0x6ec6bf896f0b4e) (w 0x109420889670222 0x258c2ac874100fe 0x2414315407f814a 0xc5425683810fce))) (q (q (w 0x332092c29704da 0x1a3c093c6670d9a 0x34ec2688ec716ae 0x4944d0828f075e) (w 0x18ac305857c835b 0x34fc2a787270d16 0x26840d681bb873e 0x9ec24382ee835b)) (q (w 0xe0414f843f0916 0x38c18a886d0526 0x1cbc09281ad04db 0x259c026896f06e6) (w 0x1d6c264840f02b6 0x26844b1815f039e 0x3d44101868e824b 0x6b639383f50c56)))) (q (q (q (w 0x23c46b809101c9 0x3c31384df0b16 0x1c840ba85270dd2 0x127421e81ad0a7a) (w 0x10444b389a1075a 0x1cbc02684c90eb6 0x2d4c093841a81cb 0x1c8c69d839d1d8e)) (q (w 0x244c34741279342 0x1f9c1fa862b1ea2 0xbbc34a827a835b 0x6b439085150dd2) (w 0xeb4072849d087a 0x104421289a1024e 0x26844b181bb0992 0x57c264815b12de))) (q (q (w 0x1344b7872f04da 0x4443ad84c902b6 0x1094208896706e6 0x29403f89a1024a) (w 0x1fe0af895f12c6 0xa5c09184311975 0x18ac47240a582be 0x24b418a84ad120a)) (q (w 0x3963cd89a1052e 0xfa43158f510ffd 0xe7c2a7872707ea 0x272088c123075a) (w 0x223c4f3409d8be2 0xeb40718165102a 0x2684088804d044a 0x3c543cd896902da))))) (q (q (q (q (w 0x89404e875b009a 0x3941f3834b0222 0x25a44b189a102da 0x57c03f879b12be) (w 0x17fc2a687b480ff 0x25d204ec3f508b6 0x574641407f80fe 0x78c4e7888308a6)) (q (w 0x16b44398993106a 0x1a4439340e584b2 0xc64139834302ea 0x1a6421f4111926a) (w 0x1a3c7a884ff024b 0x56e41a847e824f 0x24e20aeca2b0761 0x109c0d6c449135a))) (q (q (w 0x252c1f0811d02ba 0x6ee4af807f0bea 0x6ec35285ad0415 0x1fc4a5811d07c2) (w 0x73e3cd81bb92be 0x80e4af807f0be9 0x6c4b382b909ad 0x17b42ee899710be)) (q (w 0x25942c389190be2 0x1a1c27f401b8a5a 0xffc7a884d90417 0xd942d688350c42) (w 0xccc31b426d823a 0x1b7c2a3848b09be 0x22e44bc86fb0882 0xd2c49e8939132e)))) (q (q (q (w 0x1c9c2a783770d8e 0x3d42143c9a106fe 0xa1c10281bf0416 0x1204363837709b2) (w 0x6fe136811d06ca 0x27c44689a90409 0x10ec22187ef1856 0x16b413681bf12ce)) (q (w 0x25a44b186c70036 0x4740e789a10406 0x1fc4af81bb1296 0x1a3c27f8f5080ff) (w 0x1fe03f89748377 0x221a0dfc54d0c0d 0x2ebc6dd800d0712 0x7a406b807500de))) (q (q (w 0x1fec4c9825303c6 0x11c647816a81af 0x1afc43a88970382 0x294c4c38deb0bf2) (w 0xfd43c2416b993e 0x161434e41c18992 0x73e15682711036 0x1d4a101c1c31571)) (q (w 0x20cc0a9851b08e2 0x1bc4208829b073e 0xf6c1be8315197a 0x22c1774153909e) (w 0x9ec35c82a91586 0x152c0a98293055a 0xdf41ed889b0e76 0x21345fb848a82a7))))))) (q (q (q (q (q (q (w 0xee427c893d0d6a 0x15f42ec85ff0c16 0x4c472f804d0d16 0x1bc413e829b02ea) (w 0xd3c0a982d3062a 0x213c39d894b0d8e 0x54e1be83db1136 0x81600681490a35)) (q (w 0x812105c1d90baa 0x5d4098820b036a 0x1bc420880890526 0x4740ec8b2b1ace) (w 0x257c427837d02a6 0x32ea0a9c97500fe 0x2a4415c81310fd2 0x122a0dac123106a))) (q (q (w 0x1b6434742058b0a 0x1c9a105cf5109f2 0x15f2136c3e908c6 0x1f02138c1310692) (w 0x15405782878112 0x151a057c4d10076 0xabc1e3808f09be 0x1ac3eb84a90d3a)) (q (w 0x13641d680af15e6 0x20d413887210ff6 0xdf439d809d0246 0x153c0ba839f09a2) (w 0x48c41a81b504e2 0x1ae1be873b013a 0xec176873300a9 0x13e40ac85210942)))) (q (q (q (w 0x186c26f81b28077 0x134401d84a91d32 0x4c42a7846302ea 0x10ec02e8377085a) (w 0xdf439d809d075e 0x17c4415403b80d6 0x104136820a80ab 0xa5c0528055013a)) (q (w 0x3c5202ac37d0e76 0x6c035803b044a 0x252c1ab804d00aa 0x1e6c39d831512d2) (w 0xfd42a681308037 0x15640d820a8077 0x122c24384a905dd 0x20d43f787fb0572))) (q (q (w 0x4b4329406b8246 0x71436f81650916 0x22e417d87710df6 0x224442c89a9102a) (w 0x8944f3888d111e 0x1b1c026875500d6 0x1544b4894b06ae 0xa4c156827b058e)) (q (w 0xec1be873b0036 0x17644b0401b8f36 0x5d409882710902 0x76478282970526) (w 0x1e6c01d801b023a 0x1fc4af815312ea 0xee0e882508037 0x2ae404782dd0619))))) (q (q (q (q (w 0x69c0cf806f1ea2 0x20d412981e303d2 0x21ac12f899880ab 0x1164429887913de) (w 0x13a44b388a5115e 0x742ce852d0076 0x1ae4a5804d06d6 0x1a3c00684c100aa)) (q (w 0x4844c9801b126a 0x1a1c2a6883a80ab 0x4841f280550082 0x1564b1801b071e) (w 0x301203fc459076d 0x1b1445b896f0b76 0x261c6eb88fd137a 0x24c438a89b701ce))) (q (q (w 0x116405f807f10c2 0xc64260896700d6 0x252c3a085590d1e 0x1ae12e801b06d6) (w 0x268c43584130f19 0x2294457833f06b2 0x167429684e9098e 0x252c026836b003a)) (q (w 0x261c03f8930813b 0xdac129850112ce 0x1042c186bd1326 0x2963b187d880ff) (w 0x2944b3883d136d 0x15dc07185b30e72 0x1fc04e84c10afa 0x1042db854d0b06)))) (q (q (q (w 0x1541f2806b0d7a 0x252c4b1801b071e 0x2e1c0ee896e80ab 0xc64006804d071a) (w 0x176435e8967126a 0x2c445e28aab06f6 0x21a44c48813126e 0x15433680f310c2)) (q (w 0x15600d89631296 0x1ae2be85830081 0x1674429803b12cd 0xec41a8ef88077) (w 0x48413e89630036 0xee148829902ea 0x48401d868d00d5 0xee148829902ea))) (q (q (w 0x314447086f30769 0x2aac44b804d0cae 0x17e42f289371bae 0x262440688451286) (w 0x19b413086330c8e 0x15413e83e50076 0x1d044b1894b06d6 0xee4ba801b071e)) (q (w 0x15620a81a903c9 0xec4b1836b1369 0xa146ca403b8036 0xee01d897480d7) (w 0x4f422c872b152d 0x22644b78ea512ce 0x37a42ec87310856 0x92c4398741178a)))))) (q (q (q (q (q (w 0xad4009407f9326 0xe4c4cc84e90502 0x268c435884d1152 0x1fc498893d126e) (w 0xdac0af801d0ab2 0x1af435f868f0982 0xacc009407f8a5a 0x21341c989990502)) (q (w 0x24c449e89a310d6 0x156403f8aab1676 0xdac3a0815f003a 0xad43e540138a5a) (w 0x166c087857b09aa 0x25bc38d85a90ac6 0x266419780e31afe 0x24ec43588a911e6))) (q (q (w 0x2c442f8893d126e 0x57c2ac801304c2 0xdac4da852d06d6 0x1e643d040138036) (w 0x264c148829912ce 0x275c42988730496 0xdac009827d107e 0x4e4b1803b0036)) (q (w 0x27c6c389410c95 0x3c47a7811080ff 0x176405f89671016 0x24d43478f5100fe) (w 0x1fe2d683650082 0xc644b384591031 0x2aac6eb8f270d7a 0x21844c48879126e)))) (q (q (q (w 0x38c01c899904ba 0xdac3a089e100fe 0x191c2ec809e80ff 0x39403f827d0522) (w 0xdac4da85ad06d6 0xec4b180130036 0x192a009c79b12ea 0x1c840ba83a90082)) (q (w 0x15e441a83650e4a 0xc3201dc5ad10e6 0x68c0068ab904f2 0x175c763868701ba) (w 0x160c24c86a10afa 0x1fe2a5899307ea 0x151c06e80a903c5 0x1c9c4a98593001a))) (q (q (w 0x1a1c1f484a909fe 0x26842be84d11ea2 0x2d0c3b8409d8a96 0x1fc04e85d90ae2) (w 0x16ca04ec9930b66 0x175a03fc64100fe 0x342d981a70932 0x5d41fa85830c82)) (q (w 0x1d1c04e8ddc8153 0x229c4b3886b1352 0x13a43f0854b115e 0x6ec2608f5109b2) (w 0xdac03f80410d1e 0x2764a5804d0a5a 0x27407985f10b41 0xc943f5409d9296))))) (q (q (q (q (w 0x32c024867311ea 0x1a144b3836f1a36 0x13c404d825d0f5a 0x3cc46eb8121112e) (w 0x23cc49b87fd1bda 0x21a44c489a31026 0x742ac899910c2 0x252c04e80e30a5a)) (q (w 0x26e4d98bac8093 0x12600d80130092 0x114427c87e112cd 0x1a2c28c85d90b7a) (w 0xa4413e80a90082 0x9f44a582290532 0x369c090409d8136 0x204c04d894b0522))) (q (q (w 0x274071839710d2 0xdac009804904fa 0x1a44b440498036 0x6c024809d9296) (w 0xf941e1404992c6 0x13468940a98992 0x2a433680f310d2 0x252c04e875b071e)) (q (w 0x2bc3ee8bac815f 0x12400d80131296 0x22c2024c76512c6 0x22fc3c1800d0aea) (w 0x2be62d800b0866 0x176c11380f30d95 0x1d14119804d0bb2 0x257c3cd894b0197)))) (q (q (q (w 0x12434780af01cb 0x392087cc5b126a 0x396024810f052e 0x43e2a685a7035d) (w 0x200a0a9c00b101d 0xd3c7a2896b16ca 0x2c2ac87b1050a 0x394024895f1296)) (q (w 0x2fca0acc0130f36 0xc5426889f3157e 0x152c35088e51a76 0x1dda0b2c00b0e72) (w 0x38c0918b87044e 0x26bc4b3837f075e 0x10a40b2896f0c5a 0x25ba091c79b009a))) (q (q (w 0x1a845b2884b0bc6 0x9f469f880318a2 0x564214834f0246 0x252c4b180e50016) (w 0x1ee2091c0130f36 0x21bc111804310f6 0x4e447f80851836 0x43c4b3896f08b2)) (q (w 0x2fcc20b895f02fe 0x25643e682e102a6 0x1e6c4a581230c1a 0x2c07289630002) (w 0x2bc4a640438026 0xb6a042cc5b126a 0x10a435640af883e 0x3964ba800b0fda)))))))) (q (q (q (q (q (q (q (w 0x20b45f98c790b95 0x1a843e9896f0a9a 0xd3c072896902da 0x26844af8085009a) (w 0x2c4a589630086 0x12e2072c04912ea 0xb6c3d8800b12d6 0x3941c7809d0fda)) (q (w 0x156402189751296 0x73c00640438092 0x44427c40498e76 0x24d46b0873b037e) (w 0x312072c68f0996 0x375c6f682890502 0x259c1b68aaf136e 0x21ac4d4882301ca))) (q (q (w 0x13a445288af114e 0x14b400e868f0982 0x13e43b08966818b 0x17642e485bd08a2) (w 0x13a45978aae821f 0x15f454884c112ce 0x14087c121021e 0x9f414881750e4e)) (q (w 0x3584026852d018a 0x1d043cd873b126a 0x39c2998d0a800b 0x22e464f8ca1155e) (w 0x24f449c89ef10d6 0x6fc4b389871262 0x1cec00286bd0082 0x1c1c4344005803a)))) (q (q (q (w 0x38c73a89b70092 0x130449a883501ae 0x24dc0b540498d1e 0x203442289431312) (w 0x1240798633136e 0x1400e80e512ce 0x35844ba801b0f36 0x10c1d9804d126a)) (q (w 0xa7c64440499296 0x396c09083d90c66 0xd0c480860b0afa 0x1c9c0df84671016) (w 0x5ac09080d681cb 0x27bc40987db126e 0x21a443389890bb2 0x259c557845110c2))) (q (q (w 0xa440ba800d01ca 0x7439d804904fa 0x25d400d879b000a 0xecc02689351ac2) (w 0x1c42002c94b0086 0x2abc40282890502 0x21e44f7886b1172 0x261c498893d1272)) (q (w 0x15340df849712ce 0x1cec00286bd0082 0x10c00d894b12ea 0x1b1c16a806a800b) (w 0x6c4ba894b000a 0x2c2318130800b 0x176c4b587828093 0x1d9406540d78016))))) (q (q (q (q (w 0x32c0bf87968197 0x43cd830712be 0x1602180051296 0xab4148881b09f1) (w 0x32e2a68175120a 0x241413e8229021d 0x1c9c39f862b018a 0x3584026852d0196)) (q (w 0x1fa062c73b126a 0x21ac4db80e301e6 0x261c6b0893d0532 0x6fc1fa89670e4e) (w 0x31435e80410a9a 0x10c04e80050e76 0x291c1ec407f9296 0x38c0678967171e))) (q (q (w 0x15f4006827d00ba 0x1a3c02680cb0e4e 0x3d446b0860b120a 0x10421e893509f2) (w 0x1cec03f81c10992 0x10c04e84731296 0xb1c1b4407f800a 0x261417b89c115be)) (q (w 0x1b1c1a7884510b2 0xa141c787b100d6 0x25d44a5809d00fe 0x12203fc0050036) (w 0x257c024c75717e6 0x25aa021c04300fe 0x2bc00586ad02e6 0x10c0348969083e)))) (q (q (q (w 0x16002807f1296 0x10e2ce8b110db5 0x1b6c47985f1065d 0x25bc021859d1276) (w 0x25d400980050322 0xa4440d82048087 0x26ac006808b055a 0x63412c81291ac2)) (q (w 0xf7c39d80430b5a 0x10e00280130322 0x62034c7410675 0x235451f80c1037a) (w 0xdb4363834f0922 0x1104233825d12ce 0x964094882f001a 0xa1403485ad031a))) (q (q (w 0x25d400d87410086 0x140af855907be 0x1872009c79b0026 0x132402e846d1016) (w 0x116c2ff867a8033 0x1fe2d6815a8087 0x9d405280270019 0x1af43f140a58a9a)) (q (w 0x1c9c00689351d8e 0x11b442a854d04ea 0x1152060c05d1016 0x1ea2062c04b056a) (w 0x12dc0f4806f0cf2 0x26841fa8583047a 0x396002824b10e6 0x243a073c2590031)))))) (q (q (q (q (q (w 0x268406080e50c66 0xf1400640c19016 0x30402080f3926a 0x11b440588550072) (w 0x3064d0805d000a 0x37943d686bd01e5 0x3044b48357031e 0x6c4d0805d0a5a)) (q (w 0x3064ba801312c6 0x3462072c99301c9 0x13a401084ed0a06 0x1f3c483889d018a) (w 0x3ac4358aeb1d4a 0x229c487801f0502 0x114409b893d10de 0x742f88b7b0c66))) (q (q (w 0x142010c52d06d6 0x3740c581df014e 0x3439385a90296 0x13fc4a9817509b2) (w 0x18ac27c89350952 0x264c072876b0082 0x156401088730496 0x259c4b189a1000a)) (q (w 0x261440889988043 0xa24445888d1346 0x58422181d70c52 0x3044b3802112d2) (w 0x4c002815f0ab2 0x864b189750036 0x1fc073818f12d1 0x1a2c01c856e80a3)))) (q (q (q (w 0x10449a81270522 0x16b426482590086 0x9f401d407f800a 0x63c31081d709a2) (w 0x1444b3807f12d2 0x25d44b180210b5a 0x4c4d080050036 0x6c04d89628043)) (q (w 0x220201dc02112ea 0x137c27c808f0c16 0x11b421e85270dd2 0x29402e84c904b2) (w 0x14600289a10b5a 0x1b1c142818f0129 0x1444b4897512c6 0x6c01d80210026))) (q (q (w 0x23c24387c480a3 0x13e426f85350aee 0x10fc33d86811ea2 0xde43b7829f0bb2) (w 0x219c4c487db126e 0x259c3638bad0e8e 0x964021897512c6 0x16b401089a10992)) (q (w 0xec028801b000a 0x20c4b4403b8026 0x84028803b12ea 0xd7c49a89aa8043) (w 0x264c07284b50082 0x4c239800507be 0xee002824b0042 0x1461ef8d610b2d))))) (q (q (q (q (w 0x10437c83f50e2d 0x189c02889350d7a 0x24ec45c88f30cb6 0xec2f88b7b1272) (w 0x4cc4d089670a5a 0x840098473000a 0x204104403b92ea 0xc9c5358149029a)) (q (w 0x26841c281bf00ba 0x11cc002819107be 0x259c3a3833a80ff 0x4c010803b00fe) (w 0xf7c101403b92ea 0x47445a407f800a 0x3d44310807f0782 0x132412c843d097a))) (q (q (w 0x11cc01d85ad0382 0x84009800507be 0x1c9c04380ca8077 0x26841c281bf00ba) (w 0x15f42ec845080ff 0x2414347803904fa 0x32c393862b0996 0x2cec35e89351ac2)) (q (w 0x259c1ab87470a5a 0x1fc4b489a112ea 0x84002801b0076 0x358406540818026) (w 0x16b4310857909a2 0x8644b34083800a 0x25a4040808312ea 0x84009801b00fe)))) (q (q (q (w 0x25c4046407f8076 0x20dc21e85270c9e 0x6fc216805d0d42 0x4c4d08005070a) (w 0x20603f803b0042 0x25d44b3828512f9 0x20603f801b0102 0x8d4284893d1c31)) (q (w 0x2252041c2850d8e 0x25e4173837903d6 0x102444688450366 0x153c04181b90c66) (w 0x6fc216805d0e4e 0xa144be8967070a 0x25a41a9808112ea 0xec03f801b071e))) (q (q (w 0x4c4d080210766 0x2144af40138ab2 0x8639c807c8037 0xb8c187899d1395) (w 0x2ae452484a3094e 0x42c0a3890109f2 0xc6400681750042 0x1c7416d8935000a)) (q (w 0x185c3028c5b0016 0x31201dc0130466 0x2084271887d10e2 0x3ac3478c3b0982) (w 0xe5413e801f0502 0x22941b583c914de 0x84410784d510c2 0x25bc6bf871b0b52))))))) (q (q (q (q (w 0x1d3422c89e10b82 0x14b434f803b12ce 0x6c4b1899506d6 0x256406b85d90c0a) (w 0x142ac80af0466 0x6e0098c5b0016 0x26540bc401f8f36 0xee009801f0da6)) (q (w 0xe4482895309f1 0x16a42cf8e7b0932 0x1b7c34e87c509b2 0x2694783829f025a) (w 0xd5c116852d16e6 0x25a44af89670886 0x268401d842112c6 0x1400d83e3003e))) (q (q (w 0x316c49a80850016 0x1f4a00dc0130a22 0x6c39d8d610196 0x6e0098c5b126a) (w 0x16a42a580270041 0xaec35d401f800a 0x185c27c84a9087a 0x2c3be8e950efe)) (q (w 0x6c2010c01b0026 0x273c459859f029e 0x181424c80a50c92 0x192201dc54b0b52) (w 0x46c763407d8bb6 0x1e0c640806080ff 0x1b3c27f40618016 0x2394763800c8103)))) (w 0x15343028d330fa6 0x20e002811d0016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,1745048),(5,2072827),(8,1878069769794920493),(9,2064597),(10,3394583760614820585492),(11,12544348967910376710169),(12,74356059191773245836361772),(13,1744940),(14,974901),(15,139102651064507),(16,1153051261274579070),(17,945897424176514925828900577309),(18,116558433525781),(19,972894631594500229),(20,869295344202227862),(25,1139516820409065516),(27,1062952328410341420),(28,117108861247637),(29,76473634875116090589126782),(31,12147957804),(32,15906586668),(33,77379333102135180203638880),(35,14463580448967891337241),(36,139102516601013),(40,9076667383459068715140),(42,66499000622006432550715420),(44,38388006895679902000275481),(46,16845856894),(48,139102986649788),(49,7084369448163374227504),(50,32644133445425022003027988),(52,69827377766445),(53,162731278049305),(54,343039854211750319701560014862951997866012),(55,79724055724060),(56,824258248752439443),(57,112709673787436),(58,77524495597596),(59,112709405286428),(60,112709404557340),(61,2555893124087361605546061244850201),(62,1139528917520162844),(63,990909028023607429),(64,1139539911630045310),(65,1139545960353538229),(73,2804112281281264459785),(74,309517653216799120414323539996),(75,34896852981155191996265837073821770019232706347024),(76,29015916919841163728584713),(78,12886147125),(79,990910679572824217),(80,29017208250474767954706456),(81,2535541388632510257158853467807764),(82,9076784491345045053593),(84,477899867930461734692985339932),(85,911156511682264092116403847192),(87,139101173956652),(90,176616355197473653651617520403119407643775373702602796),(95,38388006873146508687351852),(97,619044376476757768278719815858),(100,1878051627853062164),(102,1135037413930541101),(107,1139540462392582172),(108,3579051192005798830109),(112,636377653495402075076345151533),(115,74356059191769397545664556),(116,10330559517483923038216),(118,1531274456545337363),(120,8670951602728899731500),(123,229256563695669),(124,1531274456545304581),(125,3394592769463074332697),(126,32039854976023651869237269),(130,9334921799932521627686),(131,84122639949852),(132,6752323570481449033864),(134,99515802738716),(137,84122639835164),(138,99516071190556),(139,11879571501),(140,846776247694598277),(143,99515802624028),(146,1153050710578806880),(151,1126035161202729107),(153,869297544701878316),(155,563000534916046868),(159,11437373174605322534943),(160,1328631166756798510),(161,1139540462862295221),(170,968374536876777616),(174,846777897163366548),(177,314466089565846999927789821981),(179,68627074671554114239840359292755714068),(183,27203635112165480195047428),(184,75565833687745197912793241),(187,9445602263284059414572),(189,4612122914324849582133),(193,102816485113900),(194,14228693133),(195,240186664894134611164583370772),(200,968391030826524825),(206,122609975935072),(208,102815008776220),(210,102814740275228),(212,120409073868828),(213,5071080302291894706830041478955036),(214,68725986664477),(221,71334667097054843168391294),(224,986394433548173408),(225,7969822202790015131801),(227,945892586923709953572908474399),(228,9445872513898734067740),(229,227057674412079),(230,1126018116490772645),(232,8707732500334132953116),(233,4612068860133533720605),(234,121506840666140),(236,100617461899397),(237,121506437898268),(239,6936696432327499284508),(240,8117288053044910587932),(241,8117414157133414563868),(242,8117414157133414498332),(243,544759812911009250869135114268),(244,8117414157133011845148),(246,38386604771975918021410824),(247,3579051192006268551197),(249,9334894758548447002652),(250,63473212956932565588895247312894492695),(252,115464000900497403604779039),(254,1396168114978594847),(255,4036513984771407422138159114436616),(256,5132031528342425097738831717040156),(258,9076852044237326565503),(262,124832954641551108868579372),(263,124829560837039681943593015),(264,609132393755537921764811071585),(265,8377170021392732858654916658782261),(267,103367843486942514777612313),(270,1441187618577834029),(271,128654740119717),(272,1712269),(277,869295344537821337),(279,945824577762640264395527405598),(280,7139720170694912231021148501164057),(281,139102986444844),(283,139104194748586),(284,524942798459932365000150458397),(287,106113677910044),(288,2854794865135441075186630644883022466974580764),(289,292763115857379336),(290,88521357598816),(291,106114550341728),(292,95668317397020),(293,106113677860892),(294,88520954478620),(295,106113677795356),(296,9445602263284059471916),(297,106113677393948),(298,7969952812678310469765),(299,95668317397088),(300,106113677860960),(301,106113677795424),(306,4612172457768638652436),(307,9076667383459068944550),(308,129756600500365),(309,9076653869361651818659),(311,1540282755446136851),(313,1071986469458370604),(315,75566940505900969257918627),(321,14611262511589399945264),(323,4462657534504331135835065795313692),(325,1153060607593251003),(326,1918659562392644632580),(328,11074297900),(330,436899743537504276),(331,12148056108),(332,11074052140),(334,76473228943144432673259565),(339,226507784626229),(347,115464000900497403604779055),(348,103916399665180),(356,572008833682432038),(357,52174673550995853722001449922404261904),(363,408348478181765161856766306230834854756356),(364,1860056468783620123),(365,140754468479020),(366,129204361715756),(367,102815814148140),(369,129205167022124),(371,175926222757905),(373,9445858983856384753760),(375,1053944579064422445),(377,12617996332615290249267),(383,950362887616102546),(384,544751954966968745270758965276),(385,94019318292524),(386,130303604662316),(387,139101174423733),(388,103916398542876),(390,8707709976289287110700),(392,8707709972990349377580),(393,8707709976288884260908),(395,1058450378654703779),(397,1441205211434975261),(398,202317387923503),(399,71637525651179516816933008),(400,5131996863600115610933679100395565),(401,1153060608667033787),(405,59243416422837519587049608),(406,8080529691580627828764),(407,1585336894333091927),(408,77380329122718077049356316),(409,12215214247),(410,9224480043873439621303),(411,4612217493765315026991),(412,1153060607459237984),(414,89070710726684),(416,130868249317809644040781828),(418,1531274456948449300),(419,6899884003474337529884),(422,11068532857726914764817),(424,14967054535),(426,15827869416879370706970),(429,792372298158201704922147676205),(430,106114751782956),(431,106114751537196),(432,12886351917),(433,97318457180205),(435,572025878663061589),(439,124826203092707527279206455),(440,1387155418031357971),(442,37783433354946640403996697),(444,162731278049318),(451,11437512786194039496742),(456,32039338390617948640468996),(460,1153060609606656096),(463,12148056210),(466,140754468700348),(469,846777897163571353),(474,7748747065010334141907482415120439),(476,208915598639149),(477,9445732883617581105248),(479,49847023511499406093487412370250792964),(480,5111645120290382867976657230471197),(481,9445602261630898765852),(486,52174673558427725714604732584797896727),(487,9445872513899673649180),(490,1153060608666984629),(491,29319919527918515348176964),(500,16846250110),(502,29319624348471643982823449),(503,1414164371814563866),(506,16846119038),(509,837738254530175021),(510,6368991071057130144741433542836228),(514,57430913249726602662772780),(517,119697233512998372200792094),(522,106115557187612),(524,14228324417),(527,141304224292990),(529,139100906020892),(530,106115557138476),(531,106115557138460),(534,105015911309438),(535,140754468823228),(537,139100905971756),(538,139100905971740),(539,139100904849436),(540,7084401006900702191645),(541,9298023808194400591901),(542,140753260494974),(543,1153050708364214368),(551,3984735438192324542476),(552,563000534916046884),(555,3911115109377350344722),(557,122610244370528),(562,9335106460721517985940),(564,8670839012738215592111),(565,1062968823366967460),(566,106115691405438),(569,106115691372670),(570,106115691307134),(571,106115691176062),(572,139094663725084),(573,65289263105105319632732293),(574,77680789681183458837438590),(577,105015642808446),(578,105015642677374),(579,16040452222),(580,122609976205438),(584,4612172441275964211226),(586,137453047832739),(592,102816619552918),(596,16040943742),(600,7010591510956648620164),(605,77378373754329411734568988),(607,76471679362600694675652636),(611,486432744784920584),(612,141300197212256),(614,6937121414806866310216855207952406),(615,228701640097817),(623,122606217838688),(624,228701438771225),(629,75564985015906321535680656),(638,1720444882952609847),(639,1062978717964746878),(640,4807475835878541371689398392160284),(643,1153052361390276734),(646,1126002722118926364),(655,41875164804690357448653886271862964252),(659,9445859000900962992254),(661,111233277576587730900877351),(663,1585320401322909713),(665,202317388062737),(666,114912723607648),(667,14027423841),(669,14026932321),(674,9445859000902036996222),(675,9224480053219892379774),(676,15089873552040165507118),(682,4503237215037731240598471871037469),(685,247719421995532297),(688,139101174407321),(689,990910129816936596),(692,1004422578033639551),(693,139103993102500),(694,37783433354950489835978820),(706,131407344418943),(708,292183169190877664491053121606),(710,1139511321306759196),(711,68725584338964),(716,1004422574275289185),(718,141304156643425),(721,4612235504314728464413),(725,119311441272928),(726,119311307055200),(727,119311374647393),(730,1153060607593291963),(732,139103053651996),(736,4686022487209253986366),(737,124834135071054884078067732),(743,175928370536477),(745,135254628515995),(755,121510732496924),(762,12147064856),(765,121509792972828),(766,436899745752285216),(768,139103053766752),(769,139103052759068),(772,139103053766684),(774,139103053717600),(775,8154442781860312129565),(776,139103926198368),(777,8670816494187637473308),(778,153933708468244),(780,1153043563149246575),(783,9298154428528259072097),(785,6003868097409729115937185225539600),(786,4612100396326041591828),(789,16845996158),(791,175928370536465),(794,1878069769794920477),(796,208915598368813),(797,75564985015906321535549584),(798,552187755378171936426433806364),(799,122610245099616),(802,986407079945338976),(806,6899911046516069023870),(807,1004422578033639521),(808,66497856775236931906011164),(810,1391682110154563639),(812,911162256293746265368415289374),(815,945892580172179116144766713887),(816,4686035995256739479597),(818,1531292598890307604),(819,122610379333728),(820,6863013048171214684205),(821,4612172457770383466516),(823,9445858987704877244542),(824,141302077005920),(826,1153060607593242805),(828,106115691053182),(829,9445732885817342558304),(830,9445732885816805687392),(831,9445732883617782431840),(832,9445723876418527690848),(833,4612100379833232891940),(845,74357756449884256280567958),(848,137453383622834),(849,77378373727310568118550556),(852,15237542090670196015154),(855,124826092376219787239112746),(856,348485701716144171014088583587874418196508),(857,37783433354947741056475161),(865,4612068869479248314397),(872,15906725932),(875,824256599753523363),(877,9445602261082954891292),(878,1135037413930401837),(881,274849892356353988269101416452),(886,9445858996502446194784),(887,121509726691477),(890,4686035998008136097841),(891,66497856896837420582068252),(895,968380035307593881),(898,15385147566806519750676),(901,192967377928208),(902,1878069769794936885),(907,9224480044421651349615),(908,1720444884563615806),(910,139101174472748),(916,1391672765245423664),(922,486442089291481113),(923,66497856775236381344890908),(926,619036517499586974870478880796),(932,9445732883614561075296),(933,14093884494344469831742),(935,58337460022480482365063264),(936,633900865099112577825688764461),(942,619028357250304586020564369436),(943,66498484090639526333349916),(948,141304224292960),(950,572025877857476637),(953,1351122222965956637),(954,349842344694528806905363154478509826244636),(956,49848240565018580112596429178392518672),(960,7121303502794514595868),(963,77380587494244093061701728),(964,89462540009524891985625106),(965,77379443800609073168253024),(967,74356907723997784650727572),(970,4612068860133802172469),(972,71031328720393378424258588),(973,1572991),(974,619027450518924776515440050204),(975,8670816494190054064172),(977,552187755378171936425761931292),(978,7121285486745731465244),(979,562996686222499865),(981,13023838213037258874909),(982,842262748972023836),(983,139104127524960),(984,98959066636313),(985,7896161326736329113625),(987,9334921792793145868332),(989,9224444023324234137767),(990,56523849833037815620141084),(993,240176992048637069793811423236),(994,1108016364512764070),(995,218255339962372),(1000,619036215268132083859247317020),(1001,139104731414706),(1002,217706389553168),(1003,9298212967625759424557),(1005,3481897),(1006,169878103629849),(1007,3547417),(1008,1062978717226090540),(1013,215507366297616),(1015,103366241050772),(1016,129660319644891343849947155),(1017,224853215133712),(1018,12581102844469347541017),(1019,128451984121095870547787811),(1020,7140175738976635686348633753927711),(1024,812127053077128869831902789678),(1026,24696946705),(1027,1153060608666984492),(1028,153388986351692),(1029,106115557187628),(1033,3514649),(1035,10662623415065137864722),(1037,8670771446647633502252),(1038,767561210076245998276498817028),(1039,14020088513050138386517),(1042,53332488495136),(1043,3547421),(1044,15532708014095745040434),(1047,855785096552267908),(1052,6368991079520238111880239168765956),(1059,3449129),(1060,1139545959749345461),(1062,3547433),(1069,37783433354950489970221124),(1070,3481901),(1071,3547437),(1073,107764287250541),(1074,1153060605781254240),(1077,3547445),(1081,117108257234972),(1083,693272417041200941865982173200),(1084,3383611),(1087,869295343664807994),(1090,38083487868852574695440400),(1092,116012168552597),(1098,38083487868852574225678352),(1099,216061149134924),(1100,66497856896837420581224476),(1101,869295895300423724),(1103,202863116845064),(1105,584378427639960483573290598444),(1108,3449161),(1109,3481929),(1110,3514697),(1112,1139510222467006508),(1116,3481969),(1117,180324605132805),(1118,842272647127662636),(1121,1950150457066651684),(1122,3449173),(1124,4612172453921891262489),(1126,3383639),(1127,8670825501939333521452),(1128,2892119),(1130,4612172439626294001684),(1132,12550824068),(1133,5071181815188910778404036010000429),(1138,1126035160867184803),(1139,1396149973036736550),(1144,636372513937346227214912421932),(1145,3514721),(1146,1396149973036736534),(1150,477435988608696324),(1153,11074158636),(1156,846776247694557228),(1168,846777897163448364),(1169,8191345281055680061594),(1170,38386530984999625062400029),(1171,279253417023684628),(1190,139101375733804),(1191,871603483761796348430827053087),(1193,9224444023324233981996),(1196,9335178530960543588448),(1198,3578961113415510368276),(1200,68725987049517),(1205,139101174472732),(1212,175926223028269),(1213,1139548160517439581),(1214,562982392571469860),(1216,139102986403884),(1217,4612235504314862706717),(1219,208915598770235),(1220,3449141),(1221,9445872513899807908021),(1222,9445872513898734166044),(1223,3911115109376611991556),(1224,864796144299327633),(1225,106115556016156),(1226,139103926198485),(1227,3547457),(1228,169328482099220),(1232,2023550),(1233,3383607),(1236,3416445),(1237,869295343665283204),(1239,4685909891718796730393),(1240,7932928714643804045465),(1242,572025875709968429),(1243,169328750534676),(1244,3514709),(1248,169328347856941),(1249,387348603703902224),(1250,1878122549037973612),(1251,815245002183688324),(1252,106115422920857),(1257,127243943961394303509946423),(1261,7895769480577023189012),(1262,3449175),(1264,572024226576744495),(1271,3383679),(1275,38387896309803697845026864),(1279,940872817863847740869385109520),(1283,292768064196722733),(1290,35665599322621070972993544),(1291,3137889),(1292,314473646569911886701293961296),(1299,99516675203221),(1301,846777897163366547),(1311,37783433354926297895436300),(1316,106115691405456),(1317,101167352012950),(1318,1387138925356941332),(1321,208915598639163),(1332,139103926198300),(1333,9076667381809868628118),(1336,4686036004055584038967),(1355,1396185707433091094),(1356,3121493),(1358,1720444882952634419),(1359,11585127269531094761514),(1360,12618104422856248696854),(1364,1396185707433091110),(1365,208915733127276),(1366,25692736069540179337207812),(1367,169328750534692),(1372,106114751643692),(1374,9445872513898734166197),(1375,1139531116543770772),(1377,869297544769216676),(1381,1387155418031357977),(1389,99509694988316),(1391,169328750534701),(1397,1396180759630766127),(1401,13758660749),(1402,234990100538392389357105391839128193584800517106909196),(1408,153933775577108),(1412,15384998935372285378580),(1420,53332018438169),(1424,64987511238522682488291475),(1436,563009333223882800),(1439,37783433354950489835978772),(1442,16624427273292065200537604),(1444,1531291499445788692),(1452,175926222888992),(1456,1842025578270933025),(1458,1139548159443697773),(1459,1955580069388444925960),(1464,1387155418165714973),(1466,202317522280513),(1471,3394583760614417907732),(1475,10330568524683177787400),(1476,1531274456545533971),(1478,14093884498194169839678),(1479,1387141124380196884),(1489,202317388062768),(1494,169328482099245),(1495,106115691372688),(1499,1531274456680013844),(1502,1955580078185410494484),(1503,9298154428528259072029),(1506,208915733127260),(1509,50583239565331),(1510,130856313733286),(1513,38387305910397901178519568),(1515,1126035160867070115),(1527,563017031013466160),(1529,16980484314),(1535,230905831440492),(1537,1950094376940527669),(1549,38385571736276898901295112),(1550,2029317502238957109252),(1554,11585951426613367660589),(1555,180326417088537),(1557,21475369022),(1572,99135090354650335810813960),(1576,162730942431257),(1581,16980484140),(1582,842272646120177692),(1596,141304223744096),(1598,99516675170332),(1600,139103993299132),(1608,77682560577619534917451926),(1611,119311239938145),(1612,7748194942241065201893242218725392),(1616,14093884494344469569567),(1617,10921796579616537034760),(1620,1387155418434150425),(1626,175926223003695),(1630,869298094457921684),(1631,1837537924649664558),(1635,162730942447621),(1637,1585320401322614801),(1641,869298094457921700),(1644,1261023840260227089),(1651,162730942423048),(1656,1333095729493024803),(1660,1711436586065502285),(1661,62870636594534725597626501),(1663,10330613560679854186504),(1689,1126035161471164563),(1690,85837127659277656353087508),(1692,12987070831176964055057),(1693,12148170884),(1694,3394583760616229994504),(1698,68727664672813),(1699,1657456068538499120),(1702,4612100396326310027289),(1703,6896281737849742154155923203063824),(1709,572025879535648816),(1712,12282388612),(1713,1058448727910678691),(1715,869295345343078544),(1744,202317522280496),(1753,12618104422856248696902),(1754,22971287808256118655918084),(1757,104465886896278),(1761,37783433354953239219109968),(1764,3394583759515912667144),(1765,9482702919763586662558),(1770,4685972943763988004880),(1778,37782916796570231655292976),(1793,1531270608053239813),(1794,2029317504987400634372),(1803,12987079838376621899805),(1805,1387190602403561508),(1806,193520556818524),(1813,7969822190145161576581),(1829,14027366544),(1833,1657456061760274480),(1834,14093884482798926389303),(1835,15495837047794686419029),(1840,116561924366485),(1852,563003285439946777),(1855,77682560577619534917410966),(1864,129755526570117),(1866,9445872506202085826686),(1874,218256615186450),(1876,4612235505416387403796),(1879,25993897577256564964868112),(1884,37782916774040687840886804),(1885,15385147566806989971476),(1886,238047488933896),(1889,1058449279075770522),(1891,990909028023566469),(1894,1531274456545304595),(1921,169328347815956),(1922,824258248618221716),(1941,9482495751981033201812),(1954,121504357056540),(1960,128657491927237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373542 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c1cf86d50375 0x3d4408e857d08ca 0x1404089a10106 0x9142aa824c8107) (w 0xce4021845b014a 0x1fc006404398f2 0x181424a87d30712 0x1cec00580050a9a)) (q (w 0x23ac4a28022810b 0x234c46689dd1172 0x81c04487508047 0x64420f866f0c9e) (w 0x6c005800507be 0x15fa043c013010a 0xf44254817d1ea2 0x141568dbb0f8a))) (q (q (w 0x9c6b040898e76 0x142d4854b0d42 0x1aec334869c804f 0x4a04dc4a9011b) (w 0x84c43040498092 0x38c3a684591e06 0x16a400f856312ce 0x18144b1801b000a)) (q (w 0x1e241bc40a58026 0x2134479826f038e 0x245c4d188cd13de 0xa14316890d1232) (w 0x3f478140a7869e 0x252415180c190d6 0x105c4b38e550592 0x1af436480d70f06)))) (q (q (q (w 0x29c6d087030dc2 0x2944b7862d069e 0x6c00585b70c0a 0x257c3cd852d12c6) (w 0x21845d640a58026 0x152c00f8967041e 0x4c4af80050b52 0x177c060401f8036)) (q (w 0xb242e089490546 0x18b43a684591caa 0x23dc4358bac8183 0x105c3c185d9065e) (w 0x1b8436480c112ce 0x25bc0538da10e06 0x2fcc06b834f003e 0x258c005879b014a))) (q (q (w 0x4c4af852d0036 0x1a7445c8e52803f 0xe41cd8bd710ce 0x1af43438abf01c6) (w 0x1534009800b000a 0x22e429583868073 0x223c44889a31152 0x2afc4bc84c11116)) (q (w 0x10e44b488730886 0xe474a8783083e 0x23644b38285069e 0xec3e984d900fe) (w 0x2c002854d0c0a 0x14b400e89630036 0x7c4d0801312be 0x4c20f80208073))))) (q (q (q (q (w 0xc8407185628043 0x1f4010896912ba 0x2fcc00580050d42 0x7c01c834f12c6) (w 0x8600d801312be 0x211c09f855b06f1 0x223c07582431346 0xc6c4ae822d1116)) (q (w 0x281a01dc34f06d6 0xec21189670886 0x1df43c1841f12d2 0x25bc26c8081132a) (w 0x7c01c8bf30042 0x4c005895f06d6 0x5c200fc9630036 0x2c00285a90a96))) (q (q (w 0x2044ca40218026 0x1e6c01084d90106 0x8600980050ac2 0x189c07186551e05) (w 0x16d433d864512ce 0x1e6c3b482590672 0x16b44af801b12c6 0x4c010801f0c1a)) (q (w 0x26840214039800a 0x8400f85ad0072 0x95200fc013000a 0x1f4c02887830ace) (w 0x141c28467082e 0x1cec005808517e6 0x1332010c013003e 0x15f41e9853d025a)))) (q (q (q (w 0x134408d82551d8e 0x1df43c1849f00a2 0x35c011800507be 0x740428bf30f36) (w 0x25bc39d804912be 0x4c005801f004e 0x1104135808c8047 0x28642e0868f0dbe)) (q (w 0x8c2ec8335132a 0xf7c01089670e9a 0x74002879b0c5a 0x2fcc296896f12be) (w 0x2c01384d9010a 0x7c39d80490036 0x1b0431140218026 0x12c5d18b750cc6))) (q (q (w 0x211c45c88f30bde 0x224444985fd0486 0xa142e7822d111e 0x372a011c52d069e) (w 0xab4044869d090a 0x108c3be800510e6 0x8404389690046 0x25bc024895f09b2)) (q (w 0x2c3c1801b004e 0x4c3e9808517e6 0xa1a01cc01f0e76 0x13e201dc53b016e) (w 0xc401d85230136 0x3404f84d108d6 0x21cc3e9854f0072 0x25a40118423000a)))))) (q (q (q (q (q (w 0x1cec26c8021010e 0x9c4b7804912be 0x2fcc00587830036 0xe6009801f010a) (w 0x1401c807f1ac1 0x25a40118f45003e 0x25bc3b28021010e 0x2c013855912be)) (q (w 0x7c024801b0026 0x25643cd8c78800b 0x2145f980050672 0x16009800b003e) (w 0xc44004835d05e1 0x13cc0c284d30626 0x26002868f09ee 0x93c11f8a490809))) (q (q (w 0x622009c1a90a02 0x12bc2598ab9029e 0x134c37787b7005a 0x1434781850a2e) (w 0x6e005877f0f06 0x117c40080911385 0x1bac3c98791011e 0x1f4c20086bb0dbe)) (q (w 0x77c29e870f0342 0x1426081850aba 0x1a7c00587830bb2 0x861818236803f) (w 0x169406e869303be 0x1bbc00f40238fa6 0x7e00587830b72 0x240c2a9814b0045)))) (q (q (q (w 0x3cac3db40238e72 0x253413485170dde 0x1e0c4c58005052e 0x9e62d84290016) (w 0xe62a9838d0fa5 0x2d201dc06d0a3d 0xc444588183000e 0x9a428b86ef09a6)) (q (w 0x316c14b894d1302 0x11f43bf4043800a 0x34cc26c80c317e6 0x4641d7800d025e) (w 0x2c4d0800506fe 0x10cc02140498fde 0x65402b8af48087 0x252a03ec1e303d2))) (q (q (w 0x1fe002896d1cf2 0x77a041c95f12ea 0x1d8c0d4879d0f02 0xb7c0d540859326) (w 0xc4418981df0806 0x214020861f00f2 0x842042c9931132 0x9ec39087630d32)) (q (w 0x604286838b05be 0x92c0028085067a 0xe3459040858e72 0xcf40068553034a) (w 0x21604282910532 0x13745c48ce711f9 0x211c46284c50d7e 0x20a41eb8dc30b12))))) (q (q (q (q (w 0x14fc3168e570dea 0x14b43a0801d0bd2 0x5dc042896e810f 0x2fc4b3859d010e) (w 0x1d044c1836b0bd2 0x258c4ba800512da 0x25d42f480830cc2 0x257c1b5800512da)) (q (w 0xa14341408592c6 0x1fe03f895e810f 0x6ac44c803b0f39 0x17423687ad067a) (w 0x14ca01dc24b1326 0x253c20587d50d7e 0x23b44878ea515d6 0xa9c07b8bcb1346))) (q (q (w 0x17a401d896708a2 0x25d400e800512da 0xec08086248077 0x257c002896d0bd2) (w 0x25d4042807f12c6 0x17a44b1895f010e 0xee002896d12ea 0x307203fcc5d0305)) (q (w 0x2a5c55480f91a72 0x24ec4d188c511e6 0x2162f48931126e 0x34f4452853d041d) (w 0x207c43184c109d2 0x1343a085e9010a 0x2c6456d40858a5a 0x1644b78c97010a)))) (q (q (q (w 0x144b6803f0bea 0xec4ba896300d2 0x2bac69c87ea80b3 0x7ac4d188ef112e) (w 0x229445487090a82 0xc4c2748d3d1572 0x1afc43182690982 0x1440f8cf90d7a)) (q (w 0x13414b84250bd2 0x274a034c7470a5a 0xa3411882630a7e 0x381443182c1063a) (w 0x13a407c8d390982 0x23cc67f80e9184e 0x213445488c51172 0x24dc49c893b0fbe))) (q (q (w 0x259c3a38069127a 0x13458c852d00fe 0x25b42f489630bea 0x1644b0838f000a) (w 0x25b44ba85e90076 0x32fc5ba403b800a 0x37944878b610d7e 0xcdc38683570bfa)) (q (w 0x1e6c00e85e90a5a 0x25d401d896912c6 0x166002896d12be 0x144b685e912c1) (w 0x164042c5f500d3 0x25d401d89690006 0x80201dc00512da 0xfb4108827d0e4a))))))) (q (q (q (q (q (q (w 0x252c64b80fb0f66 0x1c744af896312da 0x8cc3048a690bb2 0xcc3cc40598f36) (w 0x1a4c02c833d0356 0x14340e882730d22 0x8cc62d800b14d2 0x1401d879b0e3a)) (q (w 0xa6401c800c80b3 0x316c39c801b0522 0x1eac19740398e3a 0x2c644a5803912de) (w 0x8cc2ec896d00b2 0x144af803b0f36 0xa2414087c28073 0x1341f682951836))) (q (q (w 0x27844b6894b004a 0x11643a685c106d6 0x387450b84fc80b3 0x29a41258022810f) (w 0x1f4c069871d0466 0xa6400687390aa6 0x229c27340238522 0x4044928b090ab6)) (q (w 0x52c2d284d50046 0x189c31880bd0aa6 0xa4414c8087001a 0x1ce402c801b04fa) (w 0x11643a685c112de 0x1764296803912ce 0x25b462d82330e3a 0x257c01d879b12c6)))) (q (q (q (w 0x217417c4023800a 0x29342068867058e 0x15c01780e311b2 0x1af40d4805503c6) (w 0x2c640878309f2 0x61c1f64039882e 0x25b44a58025050a 0x8c002895f12c6)) (q (w 0x2fcc304803880af 0xf444f40398daa 0x76c36f80bb0e02 0x3b0c11b84eb094a) (w 0x2c174838b062e 0x134c14e403d882e 0x23cc0e3801e80b3 0x268c4f788ad1372))) (q (q (w 0x1604396886110d2 0x16440c4401f8e72 0x1f4c67d84af0326 0x105c00584690eba) (w 0x23d2043c7390496 0x4b404889a3103a 0x1c042d2808f121a 0x8dc36f86930dd6)) (q (w 0xdc404387250802 0x77c0d08599003e 0x14b40028185005a 0x14dc30483230496) (w 0x105c00587830b72 0x207200fc739001e 0x268c43588f506e2 0x243448c812d0122))))) (q (q (q (q (w 0x1bac38085a5011e 0x166411b86df0d26 0x21c0d087250802 0x15ac018802b03be) (w 0x92c2968739003e 0x16e429b86090646 0x3c20b800b0f06 0x23dc26e8ebc803f)) (q (w 0x18b4197858907ae 0x16400f896f0a7e 0x16e429b803d067a 0xc8c3c185d914d2) (w 0x1cb4005824b0072 0x105c296800512da 0x1e6c1a7895f050a 0xb1432f855a803f))) (q (q (w 0x211447689430e1e 0x2ef45848bcb16fe 0xd3c00f85eb0202 0xec3968057050a) (w 0x8c4b1895f06d6 0x7d200fc00512da 0x27bc54b83f31caa 0x21840b189a310f2)) (q (w 0x1d3402b815f15be 0x8c00f896708b2 0x144b6895f06d6 0x64b1872d0002) (w 0x212417f88890d1d 0x2c39c812f039a 0x234410b401f86fe 0x7c4b7853f065e)))) (q (q (q (w 0x10a40a185d90b72 0x25b43cd85611296 0x3840e4401f800a 0x7c5f986090352) (w 0x7e3cd80270016 0x13a417f820f1149 0x1a3c2dc84c10dde 0x2432011c00b0f06)) (q (w 0x2fcc3818551041e 0x4bc1cf80230d7a 0x259c4d7896f0e72 0x14b40268b19003e) (w 0x9c4a5834f192e 0x1e6c00085610852 0x2c4b1800512da 0x29a414540018076))) (q (q (w 0xb5a00fc423085e 0x33c4162862f008a 0x11343ed885d111e 0x281c43389890896) (w 0xd5c0f989c1050a 0x7c20f8969013a 0xf3a00fc36b07d6 0x2c20f896b085e)) (q (w 0x239c0818e048047 0x3243fc8bcb0a5e 0x223447b85d91346 0x300c21b89811116) (w 0xd5c2218a070926 0x7c4b3802312d2 0x25b41b5801d0002 0x257c4b1803b000a)))))) (q (q (q (q (q (w 0x7f410d865c803f 0x211447682c50ab6 0x2ef45848bcb10de 0x25a40578285069e) (w 0x7c2f5810101b2 0x25b44af836b0a5a 0x401d8963000a 0x8e2178a68803f)) (q (w 0x10d4005841f157a 0x17642a4890a804f 0x2e8c3608b650dce 0x21e445c8c2516ea) (w 0x124c44588911346 0x45402489670886 0x10c00183571296 0x25b421a802712d2))) (q (q (w 0xec0058963000a 0x1bf2013c01f0002 0x3c29683411232 0x23942a2800d0dbe) (w 0x171c2e280f51a66 0x2af44a586bd17e6 0x107c2b0834f1316 0x2c002896d015e)) (q (w 0x171c307402b9342 0x8b41a585fc805b 0x17ac01589690086 0xec000801f004e) (w 0x6002896d12c6 0x4e20a85e70025 0x7e1af8a490601 0x1c2a013c4c51175)))) (q (q (q (w 0x1c6440283b508c2 0x1d0427786bf0dc2 0xa8c14082bc8057 0xe630989028063) (w 0x12ea01dc7bb087d 0x137c3d18ab90cf2 0xf64c982530992 0x10e12984c90cf6)) (q (w 0x12a41f486d10075 0x12608686f68077 0x15e1c1810d1211 0x13642fd84ff09f1) (w 0x1a240978d330092 0xdfc08c83af001a 0x1fbc12689a100ba 0x30a006c2b9022a))) (q (q (w 0x1741bf846d05d6 0x21e26489a1000a 0x64c27b86ef0fad 0x19fc33d80b3177e) (w 0x6742d587490776 0x1da416d4089800a 0x2c301898c811b 0x116c27c409b8ed2)) (q (w 0x2c04fc527087a 0xe62052cc791342 0x108c14540a78016 0x1ebc33a40b38c06) (w 0x49404040b587aa 0xdc31d408198f2 0x1540d481e300de 0x202c00982530bce))))) (q (q (q (q (w 0x43b189b50b46 0x1d043cd800512da 0x4e4af896306d6 0x2a5c4c483cd17fd) (w 0x21e410680378be6 0xa9c2d180bf1346 0x4c4b38459136a 0x1d04002896d0b6e)) (q (w 0x4e4af896306d6 0x292403788f10ca1 0x944405801f096a 0x1542ec862480ab) (w 0x26d402083e5004a 0x1d042d182530026 0x258c002896d06d6 0x156000879b12be))) (q (q (w 0xcf416f82910619 0x7e4058899003e 0xcf40d580390619 0x13e4171876101e2) (w 0x94c02a801f0bf6 0x26d42d1880b0082 0x1e6c002896d0002 0x257c4b1836b0e82)) (q (w 0x178401b40138026 0x2fc4d18879041a 0x11644da82a70b46 0x257c1b5801312ce) (w 0x1d04002896d12c6 0x134c3eb401392ea 0x7940f188db005e 0x94c2f3807f0352)))) (q (q (q (w 0x10441bf80050002 0x7e3b184f709e6 0x250c0e5802b02cd 0x24c4261880d121e) (w 0x1d9c35983751d76 0x3d42fb87410e5a 0xa5c73088bc8057 0x7c01586c710c6)) (q (w 0x25b400084f30b6e 0x252c4ba8963000a 0x1a3a00fc79b0026 0xbe00283af1cc2) (w 0x314402489c51089 0xd3c363827d073e 0xaac4e3403780fe 0x21dc272403985ca))) (q (q (w 0x212c0e58813115a 0x2f3414f82c31086 0x1a042b483510b02 0x23c05d84af0cfa) (w 0x79429881a10b0a 0x13d428785fb098e 0x9a4347802f0982 0x134208837f000a)) (q (w 0x9a024cac304a6 0x4d45a288ad1386 0x285442585810dca 0x244161827713ee) (w 0xc7c14f86970882 0x143b08d63062e 0x9e12e804d0e5a 0xd543c8861513fd)))))))) (q (q (q (q (q (q (q (w 0x212c4f789a91026 0xa7c1618843108a 0x189c2b48351179a 0x2ec257867d0d02) (w 0x6540d0808f0122 0x3342898af303ca 0x12401384f90b0a 0x47c12e80530072)) (q (w 0xebc071810d18fa 0x1b1c1a780371586 0x1cb4000825300fe 0x25d43a0800512da) (w 0x4c208837f12c6 0x252c026801f0f36 0x2e1c66c8c48803f 0x72c3ef88ab0c2a))) (q (q (w 0x159446088cb118e 0xd12013c0f5009a 0x218c01587671532 0x17dc07a80270982) (w 0x25b44b18001003e 0x4c4ba8741000a 0xa5c004401f9296 0x1b844f78c988013)) (q (w 0x24c4294853105b2 0x18e46a284911ab6 0xdcc3a086c7069e 0xde4ba896708b2) (w 0x24240f480751a75 0x1a6418289c68073 0x15442e985a503ca 0x47c02b87390c7e)))) (q (q (q (w 0x179c01c8c7d0702 0x7b44b740498002 0x38c60d812d0092 0x109c2f380090072) (w 0x4c3cd800104a6 0x16dc01b804d12ce 0x1264b1894b003e 0x109400486bd0055)) (q (w 0x42db80370092 0x144b689750f36 0x7c4b1894b0026 0x1ac425789208013) (w 0x109c129803918fa 0x6540ff869c8057 0xbc0ef86b70e3e 0xac2fd86ef09f2))) (q (q (w 0xd7c16383331c96 0x1a3c18983110982 0x258c14b804104d2 0x7c4b389750e82) (w 0x24002894b009a 0x1e6c213800104a6 0x16fc248402b8026 0xdcc363803714e2)) (q (w 0xbe4ba896708b2 0x1a3c2fb84c1004d 0xbc14b80410056 0x258c4a5801f0012) (w 0x4c002896d12ea 0x109c08a815c8013 0x27bc117401f87c2 0x24c40cb819b0dca))))) (q (q (q (q (w 0x18e42488d5b1672 0x7c2fb86c7069e 0xfc4b3837308b2 0x25d400980091392) (w 0x1cb43cd800512da 0x1ec4046400992c6 0x4004879b0136 0x1da443240139296)) (q (w 0x26e47018838804f 0x2184434813d10f2 0x14fc0808b71124e 0x1af429f806508b2) (w 0x16d43be896f12ce 0x2c2db86010f0e 0x4044b180130ed2 0x9c4af800512da))) (q (q (w 0x1e6c004808d0136 0x1141c840138002 0x21741f982c50ee6 0x219c15188790fb6) (w 0xa144e0810510c2 0x259c22c874d069e 0x13e43bf83230d3e 0x257c1b5801317e6)) (q (w 0x23404d80a7004e 0x1e6c004800b0ed2 0xcc2004c9630002 0x2a2009c4c907ca) (w 0x13e2015c0090002 0xbe25486790a6a 0x219c3ed806b0055 0x268400989671952)))) (q (q (q (w 0x14004800112da 0x252c3d3895f1296 0x4e4af800512da 0x13241e189930481) (w 0x1ca45d6402b84b2 0x149401586c7069e 0x1b7c243846d0cf2 0x179c2a285270cfa)) (q (w 0x26844b183f508b6 0x9644af80090992 0x19f2015c0010026 0x26842a28527005e) (w 0xbe00480010992 0x10c0c0875f09f1 0x39c1e189930076 0x96400484c91342))) (q (q (w 0x7dc49340378002 0x150c077813b0fe2 0x24c03387e50f8e 0x12c21f84f909f6) (w 0xbf414f82a5008a 0x21741bc8031058a 0x2eb443488670fb6 0xdc3638285069e)) (q (w 0x4264800512da 0x258c4af836b0012 0xac2018c02b0026 0x10f4376847504ee) (w 0x18ac27c84a9087e 0xac01880378bf6 0x426489a1000a 0x4dc4b3402b8012)))))) (q (q (q (q (q (w 0xfd422d852708da 0x2400084c91342 0x144b681010bee 0xc64ba895f0056) (w 0x16ac33d83bb177d 0x26e45db896f033a 0x404018899910d2 0x4c12c802b0bee)) (q (w 0x25b44ba896312be 0x2400084c9000a 0x1a8c1d085d28027 0x2b405c81e503d2) (w 0x179c293867d0cf2 0x94c26483f508b6 0xe7c347402b884e 0x7a4289850f01a2))) (q (q (w 0xbc110862b03ca 0x109c12984c90cfa 0x400489a10056 0x88431e81e48063) (w 0xc40ce85b10d02 0x21c12984c9000a 0xdc0008009084e 0x13244d080050056)) (q (w 0xae00080090026 0x25bc2a886930b49 0x11dc4b3815700f6 0x1514293844108da) (w 0x25b41fa845b1a66 0x13244ba89a1000a 0x2400989631296 0x121c28340318002)))) (q (q (q (w 0xde12d82470cf2 0x6744b787f5002d 0x138414b40398c4e 0x218c3478ebb04fa) (w 0x19f431585130a1e 0x3d42fb84c9005e 0x44b180090072 0xda01dc00512da)) (q (w 0x1c1426740378992 0x1a3c13e8297069e 0x2efc28e851710c6 0xc401c80370076) (w 0x25b44a5802b01ea 0x4c4ba8963000a 0x216a015c0010012 0x224347896f0982))) (q (q (w 0xfd469986dd073e 0x13244d084f309ee 0xfc363825907c2 0x7c2fb80010012) (w 0x259c3a3800512da 0x25d4009802b1392 0x1bf433c86188063 0x19f431585250a6a)) (q (w 0x2400084c9005e 0xa7c13f82be805f 0x1b7c354869d11fa 0x3fc26d84dd0dfa) (w 0x15b41b78db301da 0x136429f872f176e 0x2684313819d12de 0x23344b18373069e))))) (q (q (q (q (w 0x231449e884d1262 0x1dbc49c88b9126e 0x1b1c002896d0bee 0xde00080090e8e) (w 0xb3416788fd06dd 0xbdc29f872f00be 0x9f4076896f05fa 0x145c1dd868f0b56)) (q (w 0xdc0178bbf0a3a 0x217c46288b90062 0x24c449e89371272 0xd3c2fb87470ede) (w 0x96400f89670d8e 0x4c01589c9007e 0x400489630992 0x4e002896d12ea))) (q (q (w 0x2aa00fc30903cd 0x243c10e849b027e 0xd4c008888d10de 0x15444b7801f0d8e) (w 0x1e544b381a91246 0x25d44b1895f06d6 0x4c4b480031296 0x2422d800512da)) (q (w 0x259a00fc0010bce 0xd4c006c00d00c6 0x2400f85f50d8e 0xc4a589750002) (w 0x144b6801312d2 0xae0e9895e803f 0x25e437d84410e2d 0x24f449c89971172)))) (q (q (q (w 0x17d436383530772 0x116c00f85f70056 0xc4d0896307ea 0x4c4b4800512da) (w 0x7e4ba80010012 0xbe00480410fc1 0xc636382850129 0x1e544b3801f005e)) (q (w 0x258c002896d12be 0xbe009896912ea 0xc401bc3090e79 0x17401784f90bf6) (w 0x258c4af879512ce 0x93400f89750012 0x4c4b480031296 0x7e000800512da))) (q (q (w 0x25d4363800d1295 0xc00f85f506a6 0x4c4b4800512da 0x20a2006c0010012) (w 0x1d0c353872f05e6 0x189c0ce86e712de 0x1fcc36f85471216 0xb9c37d8441089a)) (q (w 0x1c9c29e8979043a 0x1b1c4d0805d06fe 0x24c4466893706a6 0x24e445c893d132e) (w 0x258c01585f50772 0x25b400685f70006 0x240098969000a 0x17d41fd89750002))))))) (q (q (q (q (q (q (w 0x25a4001800d0056 0x144b689750026 0x116c3c5400d92c6 0x10645f98991049a) (w 0x2cc3be8969014a 0x2c00286030136 0x340048c79014e 0x1ec405740138002)) (q (w 0x34004894b013a 0x2b7a00fc95f0026 0x11b44b3834f0e52 0x316c35e852712be) (w 0x19f429286df0efa 0x26842a2848704ae 0x180422d801f0016 0x4004800d18f2))) (q (q (w 0xd4c3948b708057 0x19f4292802b12d2 0x316c36f848704ae 0x116c3be85450d7a) (w 0x2684002896d0c02 0x240068c790016 0x258c4af80130002 0x20427c4013803e)) (q (w 0x31e40538013003f 0x4e000800d0012 0x121c29c82570cf9 0x116c29385451322) (w 0x29c00589a10c02 0xc4a5801f18f2 0x4c01380b512d2 0x240068c79014e)))) (q (q (q (w 0x6002800112da 0xe1423384150659 0xd40d2812a8013 0x1a6c1ec400d8626) (w 0x141c0aa87230e42 0x10c01e85b10cde 0x12ec00c835d06be 0x4239873b000a)) (q (w 0x151a009c2530992 0x1c8c2d784890d2a 0x2ae46b3822b0386 0x144c984b506be) (w 0x11cc12583df0e76 0x33c65e401f8002 0x28ac326843a804f 0xae1ee837d0292))) (q (q (w 0x39fc0ef86950041 0x36c06f80d51922 0x13e426987d30ad6 0x1cec00280070712) (w 0x26042dc860905b6 0x398423d402192d6 0x6c34785af09a6 0x316c00083df000a)) (q (w 0x119c20b80c2805f 0x1cec00283850dfe 0x38ac02c40318016 0x140a885ab1496) (w 0x1e3c0a4839e806b 0x199c2a240399e0a 0x1c401c877d0d2a 0x1cec1cf83a70d12))))) (q (q (q (q (w 0xdf400583dd0756 0x1afc6a7403998f2 0x404665833f0cb2 0x14b436d84bd1c2e) (w 0x54401483df0b3a 0x24dc462836712de 0x24ec47989391172 0x32841b68879056e)) (q (w 0x17a45e2893113de 0x257c00e800512da 0x4099896712ea 0x4046a740298106) (w 0x2a7c04886ab012e 0x11045d787930e96 0xadc6508b890052 0x24dc43c89ef118a))) (q (q (w 0x17a400e8bc51262 0x1d1c1b6800512da 0x20c000813312ce 0x4da014c97512be) (w 0x259c014801f0202 0x17a44af80010266 0x20c002896d12ea 0x87c058832a803f)) (q (w 0x187c28b806d034a 0x233c20384090fa2 0x1ef401b806f067a 0xe141a387ad0612) (w 0x8b4051402980ba 0xa201dc5e90202 0x5ec4b3803b085a 0x20c00f879b12d2)))) (q (q (q (w 0x144af800112da 0x3444c401f92ea 0x17ec03c81e50602 0x24467804109f2) (w 0x11a004c2531326 0x261c2f986bf112e 0x18543328d4d056e 0x204c4dc87db126e)) (q (w 0x219c4c4887913de 0xdb4654886110d2 0x741d9800912ce 0x257c0008025003e) (w 0x25d4002896d1296 0x25b44af89750eda 0x205c11d4009800a 0x3abc1688aac801b))) (q (q (w 0x17dc361801701f2 0x5a433280c7001a 0x26e41f883f30c2a 0x218443488791026) (w 0x2441b68ca916ce 0x11042338baf12ce 0x25d41d987410012 0x257c012848d003e)) (q (w 0x252c026800512da 0x17ec00940098002 0x11cc264843d09f2 0x512006c0010382) (w 0x150429f86bf1012 0x644b3801504ca 0x18545808169042a 0x17dc31a8bcb101a)))))) (q (q (q (q (q (w 0x10f427c84fb001a 0x2423981c10992 0xecc4a58025009a 0x257c000896d0e76) (w 0x2600f8975000a 0x1cdc55c86710385 0xf7c39d8051096a 0x436d899304b2)) (q (w 0x7a43388192801b 0x4e12c83df0eea 0xa4440d89b10409 0x44c19e8d61055a) (w 0x2ebc237806f0026 0x264c36d84c9001a 0x3600083df0e76 0x4e0a885ab1c55))) (q (q (w 0x25b439d805113b6 0x1d1c12c83df000a 0x56000813312ce 0x2e3c3ea81991d49) (w 0x21ac15b81f907e6 0x24c449e887913de 0x2ebc239809114a6 0x4042fb80150882)) (q (w 0x259c1b68747001a 0x44b680090266 0x25d44af801d000a 0x1e7c27c4009803e) (w 0xdc18485e70bf6 0x1afc0a0400d80ba 0x2840558ca30e02 0x344b38cb50132)))) (q (q (q (w 0x144b680030766 0x41ab849b042a 0x163c5e5898e801b 0xaf435f86c50502) (w 0xca419286fb198e 0x17dc1738137110a 0x30ac0f8800d0202 0x2234422890f0936)) (q (w 0x25a404e835701ee 0xecc00f80090f36 0x257c000800512da 0x1a44ba400992ea) (w 0x1f74565400d8012 0xa14002896d1296 0x2e340fd8aa0802b 0x23344f78db517a6))) (q (q (w 0x14a429886e50dc2 0x28fc6a28d5b1262 0xd3c36387411556 0x17ec03b81e0802f) (w 0x10f408b84f9036e 0x704264874f0f4a 0x4c089896f002e 0x1cec0288007001e)) (q (w 0xa1400e800512da 0x5412c800107be 0x344af89750012 0x27bc0fc8db4801f) (w 0x14a4372810310f2 0x27dc46a8a3f1262 0x1b1c1a78aab1a8a 0x259c048874106da))))) (q (q (q (q (w 0x11042338baf08e6 0x74002896d001e 0x25d40048001050a 0x3aa443f400f92be) (w 0xf043a086c71d72 0x5400781010bee 0x4142800512da 0x344ba895f0012)) (q (w 0x20140f88894801b 0x243c5ac897906f2 0x25f4008888d108a 0x343cd89690d8e) (w 0xecc4ba8009050a 0x257c000800512da 0x15ac2608dc88013 0x84296804d1206))) (q (q (w 0x144b685d90002 0x94004823314d2 0x2c64002894b12be 0x36002896d1296) (w 0x16e40108903005d 0x8cc38e80010496 0x6c2d781c2801f 0xcc14c84b31572)) (q (w 0x1c7416d8c5b000a 0x228a008c00107be 0xd7c01684f500e6 0x35844d587d30116) (w 0x34099800f0022 0x1cec002871d0466 0x360048c5b0002 0x21ac1418ea5155d)))) (q (q (q (w 0x6541f7400f932e 0x222c037887903be 0x11042428c2b011e 0x23dc32d86270a8e) (w 0x9242968bcb001e 0x254c16382dd067a 0x29a41ab84a9046e 0x7cc4c089670bb2)) (q (w 0x144b6873b086e 0x1e6c0048c5b0016 0x344b48001013a 0x17ac412400f92be) (w 0x344b4800f045a 0x25ba006c00512da 0x21a437689b9176e 0x176430889b70952))) (q (q (w 0x31e4403877d12ce 0x23423c879b0202 0x257c4b68c5b001a 0x36004800b000a) (w 0x2c22007c0230749 0x1cd442286bd12f6 0xa14005896b00d6 0x940068009069e)) (q (w 0x144b6894b12be 0x46006894b0f62 0x21ac42f8e1b00f9 0x1c0c486891910f2) (w 0xdb400587830d7a 0x614748401392d6 0x1c08b81b703be 0x1cec0028051096a))))))))) (q (q (q (q (q (q (w 0x401883df001a 0x1e125800912d6 0x292c0c4804f00b1 0x2ebc2e0896f02a2) (w 0x1dec2ec80070882 0x4c2dc860914d2 0x3c25f874d0a5a 0xc44b3824b12d6)) (q (w 0xa141a7801107be 0x257c002800d0002 0x26c42ab40078012 0xcf46b082ad092a) (w 0x182400381070226 0x12fc3a6852d0026 0xa1400580050496 0x259c1ef834f12be))) (q (q (w 0x400480110062 0xa843fb4007801a 0x16c0cb83911a9e 0xbdc17a83f70d82) (w 0x1dcc38984c502de 0x2d24076855f0aca 0x21e44dc885d0b86 0x2e3c430886910ce)) (q (w 0xdb400381010bd6 0xd3c008803112ce 0xa14004800512da 0x1e4af8001001a) (w 0x40c3e382cd077d 0x14dc67d400f81de 0x36ec250808f00b2 0x7540ed8a690b72)))) (q (q (q (w 0x102403081510342 0x10b421187d10186 0x2c39d8005070a 0x257c1b0809d0f36) (w 0x1c00680010012 0x1b040078d4e8023 0x2e8c317835b0506 0x26e442e88b9111e)) (q (w 0x219c4c48445088e 0xdb456f8a0710d2 0x144b6801112ce 0x25a41a5895f050a) (w 0x2572007c00d000e 0x1c4b4800f0202 0x344af800512da 0x19f445c8d46800f))) (q (q (w 0x2b7c22d88670a8a 0x1df44b386bd17e6 0x27463c824d0166 0x257c04d86030f36) (w 0x25ba007c34f0016 0x17643088bb7006a 0x1da4053825907be 0x259c5c788691372)) (q (w 0x4043d8894b0062 0x24003800f12da 0x34142873b000a 0x1de2008c95f0002) (w 0x16dc02f83fd08ba 0x1af45f9844f069a 0x21e442e80110efa 0xdb45c7886110ce))))) (q (q (q (q (w 0x1da401889670472 0x4041a782850016 0x1ec44a5896d12be 0x439d8005001e) (w 0x460068009000e 0x8e4053842d013d 0x3c008879b18f2 0x24005800d000e)) (q (w 0x1e000873b000a 0x334c65e810d073d 0x6b444d4009884e 0x1c1be83db0012) (w 0xc042400b8002 0x25d4003800b12d2 0x20ba005c00512da 0x119c2088a6b004e))) (q (q (w 0x1c00083db0e76 0x41ed8ac30536 0x21e40fc400d800e 0x130c4a185311baa) (w 0x2fbc2c789310e12 0xdd475d866b1a8a 0x1b1c1a78aab1192 0x25b42fb894b01ea)) (q (w 0xf6c44d8009000a 0x259c003800106fa 0x3e4ba8741001a 0x2f4c33f85ab12dd) (w 0x27bc1658a9d0c4e 0x14a437286e110f2 0x35145f789310a4a 0x127c363834f1556)))) (q (q (q (w 0xeac02880910882 0x3c0ec89ab04b2 0x24005873b0e82 0x41be83db1136) (w 0x344b38975000e 0x115c37186ae801f 0xafc0b7871304fe 0x3e459f8ecd0b86)) (q (w 0xd3c07a804d1a6a 0x24f442688271262 0x1b1c3b78937118a 0x142008c7470bee) (w 0x244008894b03b2 0x91c27d874f06c6 0x10f414f82af09f2 0x11cc0e084c904ce))) (q (q (w 0x226c0068967001e 0x25b439d83db0012 0x4003837d000a 0x24f2004c00b12ea) (w 0x18e403881091186 0x3c144b3827d073e 0x25d408a824d0572 0xeac00585f5069e)) (q (w 0xc4a583dd06fa 0x144b6800912d2 0x20ba005c001000e 0x2c015843b085a) (w 0x17d41ee81d90756 0x1e6c4b480031296 0xdf4002896d0012 0x1b5a004c001000e)))))) (q (q (q (w 0x12c41e9400b85de 0x7641ee837d0e76 0xc1c4b480031296 0x1c002896d0012) (w 0xd2c0f7400d8002 0x17d41c7894b0b1a 0x2418389690006 0x1c002896d0002)) (q (w 0x289a007c00d0882 0xe4782856b0016 0x3c63c80a709a6 0xeac20e800d0906) (w 0x252c2fa83dd03b2 0xc1c3cd89690006 0x25b4003837d0012 0x50002))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h84 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,Z728,Z1490,Z2358⟩,⟨⟨(R u7 Z304 7),Z3596,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u20 Z866 20),Z1595,Z2487⟩,⟨⟨Z459,Z3809,Z459,Z459⟩,Z1105,(R u37 Z1910 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨Z588,(R u121 Z1270 121),Z2170,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R u1 Z44 1),(R u1 Z44 1)⟩,Z768,Z1535,Z2377⟩,⟨⟨(R u7 Z343 7),Z3645,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u20 Z918 20),Z1637,(R u37 Z2703 37)⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,(R u7 Z1143 7),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨Z628,Z1317,Z2220,Z3253⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3506,(R u20 Z155 20),(R u20 Z155 20)⟩,Z788,Z1553,Z2411⟩,⟨⟨(R u1 Z392 1),Z3707,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u20 Z994 20) u28 28) u52 52),Z1712,(R u56 Z2757 56)⟩,⟨⟨(R Z514 u3 3),Z3881,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u20 Z1183 20),(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨Z665,(R Z1364 u28 28),(R u37 Z2296 37),Z3318⟩⟩,⟨⟨⟨Z265,Z3563,Z265,Z265⟩,(R u1 Z817 1),Z1572,(R Z2459 u64 64)⟩,⟨⟨Z436,Z3752,Z436,Z436⟩,Z1056,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2808 56)⟩,⟨⟨Z547,Z4034,Z547,Z547⟩,(R (R Z1230 u84 84) u120 120),(R (R Z2141 u44 44) u58 58),(R u121 Z3149 121)⟩,⟨Z700,Z1432,Z2335,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z742 71),Z1496,Z2365⟩,⟨⟨(R u71 Z320 71),Z3613,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u20 Z878 20),Z1603,(R u116 (R u114 Z2580 114) 116)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,Z1122,(R u37 Z1914 37),(R u57 Z2921 57)⟩,⟨Z593,(R u121 Z1277 121),(R Z2191 u44 44),Z3228⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,Z772,Z1539,Z2383⟩,⟨⟨(R u71 Z362 71),Z3654,(R u71 Z362 71),(R u71 Z362 71)⟩,Z954,Z1645,(R u37 Z2714 37)⟩,⟨⟨Z488,Z3857,Z488,Z488⟩,(R u7 Z1149 7),(R u56 (R u36 Z2023 36) 56),Z2999⟩,⟨Z635,(R Z1336 u122 122),Z2253,Z3261⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3512,(R u36 Z159 36),(R u36 Z159 36)⟩,Z795,Z1557,Z2418⟩,⟨⟨(R u1 Z401 1),Z3713,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1024,(R (R Z1737 u33 33) u50 50),(R u56 Z2769 56)⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R u56 Z1191 56),(R Z2086 u33 33),(R u57 Z3116 57)⟩,⟨(R Z675 u30 30),Z1373,(R u101 Z2310 101),Z3323⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3569,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u1 Z828 1),Z1581,Z2466⟩,⟨⟨Z444,Z3757,Z444,Z444⟩,Z1067,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u115 Z2843 115)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4076 u60 60) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1235,Z2145,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z704,(R (R Z1446 u84 84) u124 124),Z2341,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3436,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z749 71),Z1527,Z2369⟩,⟨⟨Z334,Z3617,Z334,Z334⟩,(R u114 Z897 114),(R (R Z1627 u28 28) u30 30),(R u116 (R u115 Z2625 115) 116)⟩,⟨⟨Z476,Z3828,Z476,Z476⟩,Z1127,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨Z597,(R (R Z1309 u28 28) u30 30),Z2200,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R u65 Z67 65),(R u65 Z67 65)⟩,Z776,Z1543,Z2392⟩,⟨⟨(R u71 Z366 71),Z3661,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z964 u67 67) u84 84),Z1651,(R u101 Z2729 101)⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,(R u71 Z1165 71),(R u56 (R u36 Z2030 36) 56),(R (R Z3024 u51 51) u60 60)⟩,⟨(R Z646 u69 69),(R Z1340 u122 122),(R (R Z2273 u100 100) u124 124),Z3294⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z3521,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,Z799,Z1562,(R Z2432 u103 103)⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1034,(R u114 Z1758 114),(R u114 Z2786 114)⟩,⟨⟨Z529,(R (R Z3977 u60 60) u124 124),Z529,Z529⟩,Z1196,(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨Z680,Z1389,(R u101 Z2317 101),Z3328⟩⟩,⟨⟨⟨Z288,Z3575,Z288,Z288⟩,(R u65 Z843 65),Z1585,Z2473⟩,⟨⟨Z451,Z3761,Z451,Z451⟩,(R Z1075 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2862 56)⟩,⟨⟨Z575,(R (R Z4150 u60 60) u124 124),Z575,Z575⟩,(R u57 Z1245 57),Z2154,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z713 7),(R Z1469 u30 30),Z2345,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3443,(R u1 Z40 1),(R u1 Z40 1)⟩,Z761,Z1531,Z2373⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u114 Z909 114),(R (R Z1631 u28 28) u64 64),(R u116 (R u115 Z2630 115) 116)⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,(R u7 Z1135 7),(R u101 Z1937 101),(R (R u57 Z2929 57) u58 58)⟩,⟨Z605,(R (R Z1313 u30 30) u58 58),Z2214,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,Z780,Z1547,(R Z2406 u39 39)⟩,⟨⟨(R u71 Z370 71),Z3668,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u20 Z982 20),Z1655,(R u101 Z2746 101)⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,(R u71 Z1172 71),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u121 (R u115 Z3039 115) 121)⟩,⟨Z652,Z1359,(R u37 Z2278 37),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨Z259,Z3528,Z259,Z259⟩,Z803,Z1566,Z2444⟩,⟨⟨(R u65 Z427 65),Z3733,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1050,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u114 Z2798 114)⟩,⟨⟨(R Z541 u67 67),Z4002,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u56 (R u20 Z1201 20) 56),Z2117,(R u121 Z3138 121)⟩,⟨Z685,Z1393,Z2329,Z3334⟩⟩,⟨⟨⟨Z293,Z3589,Z293,Z293⟩,(R u65 Z854 65),Z1590,Z2483⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,Z1099,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨Z580,(R u57 Z1253 57),(R Z2166 u122 122),Z3194⟩,⟨(R u7 Z720 7),Z1473,Z2349,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z736 71),Z1493,Z2359⟩,⟨⟨(R u7 Z305 7),Z3609,(R u7 Z305 7),(R u7 Z305 7)⟩,Z869,Z1597,(R u57 Z2506 57)⟩,⟨⟨Z460,Z3810,Z460,Z460⟩,Z1108,(R u37 Z1911 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨Z590,(R u121 Z1271 121),Z2187,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,Z769,Z1536,Z2379⟩,⟨⟨(R u7 Z344 7),Z3651,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u20 Z919 20),Z1639,(R u37 Z2706 37)⟩,⟨⟨Z485,Z3852,Z485,Z485⟩,(R u7 Z1145 7),Z1957,(R u121 Z2941 121)⟩,⟨Z629,Z1320,Z2221,Z3258⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3508,(R u36 Z156 36),(R u36 Z156 36)⟩,Z790,Z1554,Z2412⟩,⟨⟨(R u1 Z395 1),Z3708,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R u20 Z995 20) u28 28) u52 52),(R u36 Z1723 36),Z2762⟩,⟨⟨(R Z515 u3 3),Z3882,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1184,(R u57 Z2074 57),(R u57 Z3110 57)⟩,⟨Z667,(R Z1365 u28 28),Z2299,Z3319⟩⟩,⟨⟨⟨Z266,Z3564,Z266,Z266⟩,(R u1 Z821 1),Z1577,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z440,Z3753,Z440,Z440⟩,Z1058,(R (R u36 Z1841 36) u52 52),(R u56 Z2810 56)⟩,⟨⟨Z548,(R (R Z4047 u60 60) u124 124),Z548,Z548⟩,(R (R Z1231 u84 84) u120 120),(R Z2142 u58 58),(R u121 Z3150 121)⟩,⟨Z701,(R (R Z1442 u84 84) u124 124),Z2336,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z745 71),Z1497,Z2366⟩,⟨⟨(R u71 Z321 71),Z3614,(R u71 Z321 71),(R u71 Z321 71)⟩,Z881,Z1604,(R u116 (R u114 Z2583 114) 116)⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,Z1123,(R u37 Z1915 37),(R u57 Z2922 57)⟩,⟨Z594,(R u121 Z1279 121),(R Z2193 u44 44),Z3229⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,Z773,Z1540,Z2385⟩,⟨⟨(R u71 Z363 71),Z3656,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u115 Z956 115),Z1648,(R u37 Z2716 37)⟩,⟨⟨Z490,Z3861,Z490,Z490⟩,(R u71 Z1158 71),(R u56 Z2025 56),(R u57 Z3011 57)⟩,⟨Z637,(R Z1337 u122 122),Z2256,Z3262⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3514,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z796,Z1558,Z2420⟩,⟨⟨(R u1 Z402 1),Z3715,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1025,(R u114 Z1755 114),Z2773⟩,⟨⟨Z523,(R (R Z3957 u60 60) u124 124),Z523,Z523⟩,(R u20 Z1193 20),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R Z676 u30 30),Z1379,(R u101 Z2311 101),Z3324⟩⟩,⟨⟨⟨Z284,Z3570,Z284,Z284⟩,(R u1 Z830 1),Z1582,Z2467⟩,⟨⟨Z446,Z3758,Z446,Z446⟩,(R Z1070 u69 69),(R u37 Z1875 37),(R u115 Z2845 115)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4133,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1239 57),Z2147,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z705,Z1447,Z2342,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,Z754,Z1528,Z2370⟩,⟨⟨(R u7 Z335 7),Z3618,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u114 Z899 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u116 (R u115 Z2626 115) 116)⟩,⟨⟨Z477,Z3829,Z477,Z477⟩,Z1128,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨Z598,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2201,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,(R u65 Z68 65),(R u65 Z68 65)⟩,Z777,Z1544,Z2394⟩,⟨⟨(R u71 Z367 71),Z3663,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u20 Z971 20),Z1652,(R u101 Z2736 101)⟩,⟨⟨Z497,Z3874,Z497,Z497⟩,(R u71 Z1167 71),(R u56 Z2031 56),(R u121 (R u115 Z3036 115) 121)⟩,⟨(R Z647 u69 69),Z1341,(R (R Z2274 u100 100) u124 124),Z3300⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z3524,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,Z800,Z1563,(R Z2434 u103 103)⟩,⟨⟨(R u65 Z421 65),Z3721,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1038,(R (R Z1760 u97 97) u100 100),Z2788⟩,⟨⟨Z535,Z3979,Z535,Z535⟩,(R u56 Z1197 56),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨Z681,Z1390,(R u101 Z2320 101),Z3330⟩⟩,⟨⟨⟨Z289,Z3577,Z289,Z289⟩,(R u65 Z845 65),Z1586,Z2478⟩,⟨⟨Z452,Z3762,Z452,Z452⟩,Z1076,(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨⟨Z576,Z4152,Z576,Z576⟩,(R u57 Z1248 57),Z2158,Z3186⟩,⟨(R u7 Z714 7),(R Z1470 u30 30),Z2346,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3445,(R u1 Z41 1),(R u1 Z41 1)⟩,Z762,Z1532,Z2374⟩,⟨⟨(R u7 Z340 7),Z3635,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u114 Z910 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u115 Z2639 115)⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,(R u7 Z1137 7),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z609,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2217,Z3241⟩⟩,⟨⟨⟨Z87,Z3500,Z87,Z87⟩,Z782,Z1550,(R Z2407 u39 39)⟩,⟨⟨Z386,Z3670,Z386,Z386⟩,(R (R u20 Z991 20) u28 28),Z1656,(R Z2748 u113 113)⟩,⟨⟨Z505,Z3878,Z505,Z505⟩,(R u71 Z1175 71),(R (R (R Z2062 u100 100) u103 103) u120 120),(R u121 (R u115 Z3040 115) 121)⟩,⟨Z653,Z1361,(R u37 Z2281 37),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨Z261,Z3530,Z261,Z261⟩,Z804,Z1568,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z428 65),Z3739,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1051,(R u36 Z1819 36),Z2799⟩,⟨⟨(R Z544 u67 67),(R (R Z4014 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u56 Z1202 56),Z2135,(R u121 Z3142 121)⟩,⟨Z687,Z1421,Z2330,Z3335⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3591,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z859 u113 113),Z1591,Z2484⟩,⟨⟨Z456,Z3773,Z456,Z456⟩,(R Z1100 u30 30),Z1905,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨Z581,(R u57 Z1254 57),(R Z2167 u122 122),Z3198⟩,⟨(R u7 Z722 7),Z1475,Z2351,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3425,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u71 Z739 71),Z1494,Z2361⟩,⟨⟨(R u7 Z314 7),Z3610,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u20 Z875 20),Z1598,(R (R (R Z2511 u33 33) u50 50) u51 51)⟩,⟨⟨Z462,Z3820,Z462,Z462⟩,Z1112,(R u37 Z1912 37),(R u57 Z2919 57)⟩,⟨Z591,(R u121 Z1274 121),Z2189,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z61,Z3456,Z61,Z61⟩,Z770,Z1537,Z2380⟩,⟨⟨Z360,Z3652,Z360,Z360⟩,(R u20 Z922 20),Z1641,(R u37 Z2710 37)⟩,⟨⟨Z486,Z3853,Z486,Z486⟩,(R u7 Z1146 7),Z2011,(R u121 Z2944 121)⟩,⟨Z631,Z1328,Z2222,Z3259⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3509,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z791,Z1555,Z2414⟩,⟨⟨(R u1 Z396 1),Z3710,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R u20 Z996 20) u28 28) u52 52),(R u36 Z1727 36),(R u56 Z2767 56)⟩,⟨⟨(R Z519 u3 3),Z3883,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u20 Z1187 20),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨Z670,(R Z1366 u28 28),(R u101 Z2304 101),Z3321⟩⟩,⟨⟨⟨Z267,Z3566,Z267,Z267⟩,(R u1 Z823 1),Z1579,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z441,Z3754,Z441,Z441⟩,Z1060,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2815 56)⟩,⟨⟨(R Z567 u28 28),Z4058,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1233 u84 84) u120 120),(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨Z702,(R (R Z1444 u84 84) u124 124),Z2339,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3433,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u71 Z746 71),Z1498,Z2367⟩,⟨⟨(R u71 Z330 71),Z3615,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z889 u50 50),Z1606,(R u114 Z2586 114)⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,Z1124,Z1931,(R u57 Z2923 57)⟩,⟨Z595,(R u121 Z1280 121),(R Z2194 u44 44),Z3230⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R u65 Z65 65),(R u65 Z65 65)⟩,Z774,Z1541,Z2388⟩,⟨⟨(R u71 Z364 71),Z3658,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u115 Z958 115),Z1649,(R u37 Z2719 37)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u71 Z1161 71),(R u56 (R u36 Z2028 36) 56),(R u57 Z3012 57)⟩,⟨Z641,(R Z1338 u122 122),Z2262,Z3263⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3515,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z797,Z1559,Z2427⟩,⟨⟨Z410,Z3716,Z410,Z410⟩,Z1028,Z1756,(R Z2778 u50 50)⟩,⟨⟨Z525,Z3961,Z525,Z525⟩,(R u20 Z1194 20),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R Z677 u30 30),Z1381,(R u101 Z2313 101),Z3325⟩⟩,⟨⟨⟨Z285,Z3572,Z285,Z285⟩,Z833,Z1583,Z2468⟩,⟨⟨Z447,Z3759,Z447,Z447⟩,(R Z1072 u69 69),(R u37 Z1876 37),(R u115 Z2850 115)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4137 u60 60) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 Z1242 57),Z2148,(R (R Z3182 u30 30) u64 64)⟩,⟨(R u7 Z707 7),Z1461,Z2343,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,Z758,Z1529,Z2371⟩,⟨⟨(R u7 Z336 7),Z3619,(R u7 Z336 7),(R u7 Z336 7)⟩,Z907,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u116 (R u115 Z2627 115) 116)⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,Z1129,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨Z599,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2203,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3477,(R u65 Z69 65),(R u65 Z69 65)⟩,Z778,Z1545,Z2401⟩,⟨⟨(R u71 Z368 71),Z3665,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u20 Z973 20),Z1653,(R u101 Z2740 101)⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,(R u71 Z1169 71),Z2052,(R u121 Z3037 121)⟩,⟨(R Z649 u69 69),Z1353,(R (R Z2275 u100 100) u124 124),Z3306⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z3525,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,Z801,Z1564,Z2435⟩,⟨⟨(R u65 Z422 65),Z3722,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1046 u5 5),Z1765,(R u114 Z2796 114)⟩,⟨⟨Z538,Z4000,Z538,Z538⟩,(R u20 Z1199 20),(R u121 Z2109 121),(R u121 Z3136 121)⟩,⟨Z682,Z1391,(R u101 Z2322 101),Z3332⟩⟩,⟨⟨⟨Z290,Z3578,Z290,Z290⟩,(R u65 Z849 65),Z1588,Z2480⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,(R Z1097 u30 30),(R u101 Z1892 101),(R u56 Z2869 56)⟩,⟨⟨Z578,(R (R Z4165 u60 60) u124 124),Z578,Z578⟩,(R u57 Z1250 57),Z2161,Z3187⟩,⟨(R u7 Z716 7),(R Z1471 u30 30),Z2347,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,Z764,Z1533,Z2375⟩,⟨⟨(R u7 Z341 7),Z3641,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z911 u84 84),Z1633,(R u115 (R Z2646 u113 113) 115)⟩,⟨⟨Z482,Z3835,Z482,Z482⟩,(R u7 Z1139 7),(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨(R Z621 u5 5),Z1315,Z2218,Z3246⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,Z785,Z1551,(R Z2408 u39 39)⟩,⟨⟨Z387,Z3674,Z387,Z387⟩,(R (R (R u20 Z992 20) u28 28) u52 52),Z1657,Z2753⟩,⟨⟨Z509,Z3879,Z509,Z509⟩,Z1177,Z2064,(R u121 Z3041 121)⟩,⟨Z657,(R Z1362 u28 28),(R u37 Z2285 37),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z263,Z3531,Z263,Z263⟩,Z811,Z1569,(R Z2457 u44 44)⟩,⟨⟨(R u65 Z430 65),Z3746,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1053,(R u36 Z1822 36),(R Z2803 u120 120)⟩,⟨⟨(R Z545 u67 67),Z4016,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1210,(R (R Z2138 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨Z697,Z1423,Z2332,Z3337⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3593,(R Z296 u69 69),(R Z296 u69 69)⟩,Z864,Z1592,Z2485⟩,⟨⟨Z457,Z3774,Z457,Z457⟩,(R Z1102 u30 30),(R u37 Z1907 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨Z582,(R u121 Z1265 121),(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨(R u7 Z723 7),Z1476,Z2353,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z740 71),Z1495,Z2362⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3612,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u20 Z876 20),Z1600,(R u116 (R u114 Z2579 114) 116)⟩,⟨⟨Z467,Z3821,Z467,Z467⟩,Z1121,(R u37 Z1913 37),(R u57 Z2920 57)⟩,⟨Z592,(R u121 Z1276 121),Z2190,Z3211⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,Z771,Z1538,Z2382⟩,⟨⟨(R u71 Z361 71),Z3653,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z943 u3 3) u51 51),Z1642,(R u37 Z2712 37)⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,(R u7 Z1148 7),(R u36 Z2022 36),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨Z632,Z1331,Z2250,Z3260⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3510,(R u20 Z158 20),(R u20 Z158 20)⟩,Z794,Z1556,Z2415⟩,⟨⟨(R u1 Z398 1),Z3712,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1023,Z1730,(R u56 Z2768 56)⟩,⟨⟨Z520,Z3885,Z520,Z520⟩,(R u56 (R u20 Z1189 20) 56),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R Z673 u30 30),Z1372,(R u101 Z2307 101),Z3322⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3568,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u1 Z827 1),Z1580,Z2462⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,Z1064,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4062 u60 60) u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1234 u84 84) u120 120),Z2144,(R (R Z3179 u58 58) u64 64)⟩,⟨Z703,(R (R Z1445 u84 84) u124 124),Z2340,Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3434,Z35,Z35⟩,(R u71 Z748 71),Z1499,Z2368⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3616,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z895,Z1614,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,Z1126,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨Z596,Z1288,Z2198,Z3231⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,(R u65 Z66 65),(R u65 Z66 65)⟩,Z775,Z1542,Z2389⟩,⟨⟨(R u71 Z365 71),Z3660,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u115 Z961 115),Z1650,Z2722⟩,⟨⟨Z494,Z3868,Z494,Z494⟩,(R u71 Z1163 71),(R u36 Z2029 36),(R u57 Z3015 57)⟩,⟨Z644,(R Z1339 u122 122),(R (R Z2270 u100 100) u124 124),Z3293⟩⟩,⟨⟨⟨Z178,Z3519,Z178,Z178⟩,Z798,Z1560,(R Z2430 u103 103)⟩,⟨⟨(R u65 Z415 65),Z3718,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1032,(R u114 Z1757 114),(R u114 Z2784 114)⟩,⟨⟨Z526,Z3971,Z526,Z526⟩,(R u56 (R u20 Z1195 20) 56),(R u121 Z2100 121),(R u57 Z3123 57)⟩,⟨(R Z678 u30 30),Z1388,(R u101 Z2316 101),Z3327⟩⟩,⟨⟨⟨Z287,Z3574,Z287,Z287⟩,(R u65 Z840 65),Z1584,Z2471⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,(R Z1073 u69 69),(R u37 Z1885 37),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z573,(R (R Z4144 u60 60) u124 124),Z573,Z573⟩,(R u57 Z1244 57),Z2152,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z710 7),(R Z1468 u30 30),Z2344,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3441,(R u1 Z39 1),(R u1 Z39 1)⟩,Z759,Z1530,Z2372⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u114 Z908 114),(R (R Z1630 u30 30) u64 64),(R u116 (R u115 Z2629 115) 116)⟩,⟨⟨Z479,Z3831,Z479,Z479⟩,(R u7 Z1132 7),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z602,(R (R Z1312 u28 28) u58 58),Z2209,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3483,(R u65 Z70 65),(R u65 Z70 65)⟩,Z779,Z1546,(R Z2404 u39 39)⟩,⟨⟨(R u71 Z369 71),Z3666,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u20 Z976 20),Z1654,(R u101 Z2742 101)⟩,⟨⟨Z500,Z3876,Z500,Z500⟩,(R u71 Z1171 71),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u121 Z3038 121)⟩,⟨(R Z651 u69 69),Z1358,Z2276,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z247,Z3527,Z247,Z247⟩,Z802,Z1565,Z2439⟩,⟨⟨(R u65 Z424 65),Z3724,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),(R u114 Z2797 114)⟩,⟨⟨(R Z540 u67 67),Z4001,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u56 (R u20 Z1200 20) 56),(R Z2112 u97 97),(R u121 Z3137 121)⟩,⟨Z684,Z1392,Z2325,Z3333⟩⟩,⟨⟨⟨Z291,Z3579,Z291,Z291⟩,(R u65 Z851 65),Z1589,Z2482⟩,⟨⟨Z454,Z3764,Z454,Z454⟩,(R Z1098 u30 30),(R u101 Z1901 101),(R u56 Z2875 56)⟩,⟨⟨Z579,(R (R Z4166 u60 60) u124 124),Z579,Z579⟩,(R u57 Z1251 57),(R Z2164 u122 122),Z3188⟩,⟨(R u7 Z719 7),(R Z1472 u30 30),Z2348,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,Z765,Z1534,Z2376⟩,⟨⟨(R u7 Z342 7),Z3644,(R u7 Z342 7),(R u7 Z342 7)⟩,Z917,Z1636,Z2700⟩,⟨⟨Z483,Z3837,Z483,Z483⟩,(R u7 Z1141 7),(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨Z626,Z1316,Z2219,Z3251⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3505,(R u36 Z154 36),(R u36 Z154 36)⟩,Z787,Z1552,Z2409⟩,⟨⟨(R u1 Z389 1),Z3701,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u20 Z993 20) u52 52),Z1658,(R u56 Z2755 56)⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,Z1182,(R u57 Z2067 57),Z3105⟩,⟨Z659,(R Z1363 u28 28),(R u37 Z2291 37),Z3317⟩⟩,⟨⟨⟨Z264,Z3534,Z264,Z264⟩,(R u1 Z814 1),Z1571,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z431 65),Z3749,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1054,(R u36 Z1831 36),Z2806⟩,⟨⟨Z546,(R (R Z4031 u60 60) u124 124),Z546,Z546⟩,Z1222,(R (R Z2140 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨Z699,Z1426,Z2333,Z3339⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3594,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z865 20),Z1594,Z2486⟩,⟨⟨Z458,Z3801,Z458,Z458⟩,Z1103,(R u37 Z1908 37),(R (R u56 Z2883 56) u64 64)⟩,⟨Z585,(R u121 Z1268 121),(R Z2169 u122 122),(R Z3206 u122 122)⟩,⟨(R u7 Z725 7),Z1487,Z2356,Z3408⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
