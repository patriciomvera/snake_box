import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (lf 155653) (lf 106114751733905) (lf 7315693637) (lf 155653)) (node (lf 1220629) (lf 35738221912093) (lf 2056427) (lf 1220629)) (node (lf 4228112411) (lf 117111478853765) (lf 3522845) (lf 4228112411)) (node (lf 1384489) (lf 14564270233) (lf 102265050841116) (lf 1384489))) (node (node (lf 13221798021) (lf 169328347742228) (lf 6778593321) (lf 13221798021)) (node (lf 117108525670533) (lf 106115557138589) (lf 17248936159) (lf 117108525670533)) (node (lf 53328528744465) (lf 745549) (lf 3375425) (lf 53328528744465)) (node (lf 32438613270563) (lf 68725718556701) (lf 102266124582956) (lf 32438613270563))) (node (node (lf 9887797112474236461060) (lf 104465551376534) (lf 139104127590605) (lf 9887797112474236461060)) (node (lf 1261025489527685128) (lf 12953575611) (lf 3227907) (lf 1261025489527685128)) (node (lf 15235063971) (lf 15906611405) (lf 3424597) (lf 15235063971)) (node (lf 90673421238057828838834188) (lf 139103053652125) (lf 116561118134336) (lf 90673421238057828838834188))) (node (node (lf 5436219409) (lf 9224227824150620029082) (lf 2056403) (lf 5436219409)) (node (lf 85837127663781805736280076) (lf 1441187619047702560) (lf 3260687) (lf 85837127663781805736280076)) (node (lf 99517145063557) (lf 8117540287063797563540) (lf 3285391) (lf 99517145063557)) (node (lf 11745452199) (lf 141302345490653) (lf 1867876) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 1482931) (lf 1099008066820260004) (lf 1335443)) (node (lf 46731190542357) (lf 68723570810925) (lf 16846119099) (lf 46731190542357)) (node (lf 10805829783) (lf 954875284611965060) (lf 3391789) (lf 10805829783)) (node (lf 3288670217) (lf 1558297154291458074) (lf 123155772080156) (lf 3288670217))) (node (node (lf 22541666230281) (lf 9002857885867424759972) (lf 15906726115) (lf 22541666230281)) (node (lf 7822230218758660702340) (lf 103915996946589) (lf 140754267521246) (lf 7822230218758660702340)) (node (lf 123708011454623) (lf 1925339) (lf 3522881) (lf 123708011454623)) (node (lf 102816082665643) (lf 139103053766869) (lf 125355869110316) (lf 102816082665643))) (node (node (lf 95118293049477) (lf 12953526425) (lf 1135037413930598572) (lf 95118293049477)) (node (lf 1269787) (lf 12953575599) (lf 3416479) (lf 1269787)) (node (lf 1351717) (lf 1513254010118275088) (lf 3490139) (lf 1351717)) (node (lf 95119232770189) (lf 9298167940976408625308) (lf 138551351017536) (lf 95119232770189))) (node (node (lf 14026940553) (lf 35738222026805) (lf 1728691) (lf 14026940553)) (node (lf 86322065875085) (lf 9445602264933595545776) (lf 3227927) (lf 86322065875085)) (node (lf 125906229502117) (lf 9003002018649834291348) (lf 3187075) (lf 125906229502117)) (node (lf 35737416622125) (lf 9445746397716005191888) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 4630585349) (lf 1532083) (lf 1099008066820014244) (lf 4630585349)) (node (lf 46732801187861) (lf 106115557187757) (lf 208915598639164) (lf 46732801187861)) (node (lf 8191210140627843104918) (lf 1646791) (lf 3391797) (lf 8191210140627843104918)) (node (lf 101716168335497) (lf 1810525) (lf 94569274638376) (lf 101716168335497))) (node (node (lf 92919001325701) (lf 9002857885867424645268) (lf 9224444023324234498218) (lf 92919001325701)) (node (lf 10268893331) (lf 7084401006900703232156) (lf 137454927200446) (lf 10268893331)) (node (lf 123708011454621) (lf 5167947789) (lf 3227973) (lf 123708011454621)) (node (lf 129205167022243) (lf 139103322218709) (lf 1474612) (lf 129205167022243))) (node (node (lf 385055) (lf 1531963) (lf 24562753582) (lf 385055)) (node (lf 102814874558611) (lf 1564859) (lf 3178761) (lf 102814874558611)) (node (lf 55528894308389) (lf 14295916691) (lf 3408225) (lf 55528894308389)) (node (lf 8707709976289488486564) (lf 1843423) (lf 138551887888456) (lf 8707709976289488486564))) (node (node (lf 1204243) (lf 33539064504365) (lf 16980549813) (lf 1204243)) (node (lf 6936696433977169445004) (lf 55531042054213) (lf 3408153) (lf 6936696433977169445004)) (node (lf 8412526037914533249156) (lf 122060287918278) (lf 3416479) (lf 8412526037914533249156)) (node (lf 35737416572945) (lf 9445746397715736690848) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 12550824083) (lf 15168225446) (lf 13221568645)) (node (lf 86321931657349) (lf 139100906021045) (lf 9445872513900345000124) (lf 86321931657349)) (node (lf 35736342732825) (lf 972891882211819716) (lf 3359035) (lf 35736342732825)) (node (lf 792726454291169416) (lf 68725987057749) (lf 125355600674856) (lf 792726454291169416))) (node (node (lf 756688309946753156) (lf 104465954128038) (lf 68726792233005) (lf 756688309946753156)) (node (lf 1302679) (lf 35738356244511) (lf 141304157438144) (lf 1302679)) (node (lf 8265006124671490523280) (lf 15906513101) (lf 3342667) (lf 8265006124671490523280)) (node (lf 26941055131661) (lf 139103322218653) (lf 123157785346106) (lf 26941055131661))) (node (node (lf 1433759) (lf 1414163272302936090) (lf 2007267) (lf 1433759)) (node (lf 981871590655615122) (lf 1564831) (lf 3326221) (lf 981871590655615122)) (node (lf 125905692565667) (lf 186923151433796) (lf 3359083) (lf 125905692565667)) (node (lf 4228259887) (lf 1843297) (lf 138552693194836) (lf 4228259887))) (node (node (lf 10403094675) (lf 68723570860061) (lf 2072827) (lf 10403094675)) (node (lf 8117414155484147122316) (lf 117111747322053) (lf 3195163) (lf 8117414155484147122316)) (node (lf 11745435815) (lf 122059885166742) (lf 3383707) (lf 11745435815)) (node (lf 106114751783081) (lf 1925347) (lf 106114751783081) (lf 106114751783081))))) (node (node (node (node (lf 141839281831940) (lf 864788446912544936) (lf 130307497681061) (lf 141839281831940)) (node (lf 15944596496403) (lf 68723839311917) (lf 2056411) (lf 15944596496403)) (node (lf 4228112407) (lf 125907571875973) (lf 3424547) (lf 4228112407)) (node (lf 2751782921) (lf 123709622493385) (lf 105563585773596) (lf 2751782921))) (node (node (lf 7231862348606289805445) (lf 103916265447589) (lf 598057) (lf 7231862348606289805445)) (node (lf 117110136348821) (lf 139101174472885) (lf 17248936127) (lf 117110136348821)) (node (lf 53330676293657) (lf 181426532859980) (lf 3408193) (lf 53330676293657)) (node (lf 58827831877675) (lf 123709890978005) (lf 105564659515436) (lf 58827831877675))) (node (node (lf 86321394720901) (lf 12953526453) (lf 139104127590573) (lf 86321394720901)) (node (lf 1261025489527668744) (lf 12953575599) (lf 3252619) (lf 1261025489527668744)) (node (lf 11476983971) (lf 14832738445) (lf 3490133) (lf 11476983971)) (node (lf 90673421238059478307602444) (lf 9298167940976811344076) (lf 123158187999296) (lf 90673421238059478307602444))) (node (node (lf 11879456909) (lf 9224227824150619963546) (lf 2056371) (lf 11879456909)) (node (lf 88521223397525) (lf 1441187619047604256) (lf 3293455) (lf 88521223397525)) (node (lf 125906229469349) (lf 9003002018649834406036) (lf 3309935) (lf 125906229469349)) (node (lf 12819226795) (lf 141302345474265) (lf 138553766936676) (lf 12819226795)))) (node (node (node (lf 10872832132) (lf 12550840499) (lf 1062975421309026468) (lf 10872832132)) (node (lf 29138736029701) (lf 68723570810909) (lf 2072701) (lf 29138736029701)) (node (lf 12819112095) (lf 1026932878649892996) (lf 3522861) (lf 12819112095)) (node (lf 97318121824421) (lf 16846135515) (lf 125354795368476) (lf 97318121824421))) (node (node (lf 40134926082057) (lf 9002857885867424759956) (lf 15906726059) (lf 40134926082057)) (node (lf 1237015) (lf 139100905971885) (lf 140754267521214) (lf 1237015)) (node (lf 106113677893785) (lf 15705260236) (lf 3547567) (lf 106113677893785)) (node (lf 102815948431523) (lf 121510733455517) (lf 1409068) (lf 102815948431523))) (node (node (lf 112711552966797) (lf 12416524441) (lf 1067481769849749676) (lf 112711552966797)) (node (lf 50031738724379) (lf 12953575583) (lf 3449251) (lf 50031738724379)) (node (lf 24741763391523) (lf 123709085556881) (lf 3162463) (lf 24741763391523)) (node (lf 130303739125901) (lf 1826911) (lf 116561655005256) (lf 130303739125901))) (node (node (lf 11879587985) (lf 35738222026797) (lf 1126034062429536434) (lf 11879587985)) (node (lf 121506572230805) (lf 9445602264933595545760) (lf 3277079) (lf 121506572230805)) (node (lf 125905692565637) (lf 14564352199) (lf 3219847) (lf 125905692565637)) (node (lf 35737416622121) (lf 8302034753247350751392) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 1466531) (lf 16040878279) (lf 4630814725)) (node (lf 99516071190675) (lf 106115557187741) (lf 1711436585126035516) (lf 99516071190675)) (node (lf 1318945) (lf 1646665) (lf 3424565) (lf 1318945)) (node (lf 101716168319113) (lf 53332555817045) (lf 109962437656616) (lf 101716168319113))) (node (node (lf 110512261111941) (lf 12819308695) (lf 1941613) (lf 110512261111941)) (node (lf 10671562903) (lf 9298023808194401632412) (lf 17249050849) (lf 10671562903)) (node (lf 123708011454617) (lf 7315496973) (lf 3162443) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 123709890928797) (lf 105565599039546) (lf 1053937981860438178))) (node (node (lf 148437157003280) (lf 33539064422427) (lf 1958123) (lf 148437157003280)) (node (lf 120407060603027) (lf 12819325103) (lf 3211529) (lf 120407060603027)) (node (lf 95119098552483) (lf 1794259) (lf 3440993) (lf 95119098552483)) (node (lf 8707709976289488486540) (lf 15101321375) (lf 123159530176596) (lf 8707709976289488486540))) (node (node (lf 1812127763) (lf 33539064504349) (lf 16443547861) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 3424537) (lf 8117288054694580748428)) (node (lf 161631296618535) (lf 122060287918230) (lf 3441021) (lf 161631296618535)) (node (lf 11215841098488869093392) (lf 1876195) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 13221601413) (lf 1482805) (lf 15973531814) (lf 13221601413)) (node (lf 99516071190661) (lf 103916399599773) (lf 9445872513899808129212) (lf 99516071190661)) (node (lf 53328528777241) (lf 936859236700815496) (lf 3277119) (lf 53328528777241)) (node (lf 828755251310133384) (lf 53332555767837) (lf 1376296) (lf 828755251310133384))) (node (node (lf 900803498022609028) (lf 104465954128022) (lf 139104127639781) (lf 900803498022609028)) (node (lf 1253401) (lf 1432179320012783646) (lf 3162371) (lf 1253401)) (node (lf 1306066984232058915) (lf 14832738501) (lf 3178833) (lf 1306066984232058915)) (node (lf 59926672416805) (lf 139103053717709) (lf 1523770) (lf 59926672416805))) (node (node (lf 11678236816) (lf 105015911211163) (lf 2007251) (lf 11678236816)) (node (lf 981886983952621714) (lf 1581121) (lf 3162383) (lf 981886983952621714)) (node (lf 125906229436579) (lf 186923151433748) (lf 3162479) (lf 125906229436579)) (node (lf 4228243499) (lf 1585320401457348640) (lf 125359358771296) (lf 4228243499))) (node (node (lf 10403111059) (lf 35738221977645) (lf 16980599019) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 125907840344261) (lf 3326235) (lf 8117414157133615890572)) (node (lf 1384615) (lf 15101272277) (lf 1245208) (lf 1384615)) (node (lf 106114751766697) (lf 1859747) (lf 106114751766697) (lf 106114751766697))))) (node (node (node (node (lf 1204357) (lf 797232803100295312) (lf 125909316706469) (lf 1204357)) (node (lf 46730922074131) (lf 68723839311901) (lf 2056379) (lf 46730922074131)) (node (lf 6375596055) (lf 125908377247941) (lf 3506467) (lf 6375596055)) (node (lf 3288670245) (lf 6376104027) (lf 109961632350236) (lf 3288670245))) (node (node (lf 1122313) (lf 134702591025301) (lf 7315742763) (lf 1122313)) (node (lf 117110136283269) (lf 106115557073053) (lf 16846282943) (lf 117110136283269)) (node (lf 106113677910173) (lf 1794253) (lf 3440961) (lf 106113677910173)) (node (lf 58827831894059) (lf 139103322218715) (lf 116559775957036) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 12416622761) (lf 130307497500845) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 12953575583) (lf 3318163) (lf 6789122479188201341064)) (node (lf 15235113123) (lf 8707854109071898083468) (lf 3539285) (lf 15235113123)) (node (lf 97318390292645) (lf 9298167940976811344028) (lf 125357211287616) (lf 97318390292645))) (node (node (lf 14026940557) (lf 9224218816401005428890) (lf 1859795) (lf 14026940557)) (node (lf 103914654638235) (lf 1441187618913386528) (lf 3391763) (lf 103914654638235)) (node (lf 125905424130181) (lf 9002984002601856041108) (lf 3252619) (lf 125905424130181)) (node (lf 16040452267) (lf 141302345474257) (lf 2064508) (lf 16040452267)))) (node (node (node (lf 1409359877) (lf 12148170915) (lf 1099004218327990436) (lf 1409359877)) (node (lf 46730922074117) (lf 68723570745373) (lf 208915598770268) (lf 46730922074117)) (node (lf 14966595743) (lf 1026937276696404100) (lf 3309873) (lf 14966595743)) (node (lf 92919941079177) (lf 14832853147) (lf 1277980) (lf 92919941079177))) (node (node (lf 9740205152083120300036) (lf 9002839869819446395028) (lf 16040943843) (lf 9740205152083120300036)) (node (lf 17044108140563) (lf 139100905971869) (lf 140754267390142) (lf 17044108140563)) (node (lf 106113677893777) (lf 5436448837) (lf 3178821) (lf 106113677893777)) (node (lf 129205167038635) (lf 139103053766813) (lf 138550008840236) (lf 129205167038635))) (node (node (lf 253969) (lf 106115288703145) (lf 1135037413930401964) (lf 253969)) (node (lf 10404368998033204142098) (lf 12819325103) (lf 3514795) (lf 10404368998033204142098)) (node (lf 55528357404707) (lf 123709085524113) (lf 3277151) (lf 55528357404707)) (node (lf 130303739076749) (lf 192420910940190) (lf 123158724870216) (lf 130303739076749))) (node (node (lf 14027202705) (lf 35738222026781) (lf 16980549861) (lf 14027202705)) (node (lf 103914654638229) (lf 9445602264933595480224) (lf 3293463) (lf 103914654638229)) (node (lf 125906229436549) (lf 14564253847) (lf 3375485) (lf 125906229436549)) (node (lf 35737416605737) (lf 9445746397716005191840) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 10000343173) (lf 1466515) (lf 15973761222) (lf 10000343173)) (node (lf 99516339626131) (lf 103916399665325) (lf 9445872513900345131228) (lf 99516339626131)) (node (lf 35736342749209) (lf 5436416069) (lf 3506485) (lf 35736342749209)) (node (lf 6789194545579406164104) (lf 68725718605909) (lf 116559507521576) (lf 6789194545579406164104))) (node (node (lf 110511187435657) (lf 12416508055) (lf 68726792478765) (lf 110511187435657)) (node (lf 1253527) (lf 1564735) (lf 17249050817) (lf 1253527)) (node (lf 123708011454609) (lf 14027432133) (lf 3195211) (lf 123708011454609)) (node (lf 1053944579064422562) (lf 139103322218701) (lf 109963645616186) (lf 1053944579064422562))) (node (node (lf 1302673) (lf 1414164371881812010) (lf 1958063) (lf 1302673)) (node (lf 120409073885339) (lf 12819325087) (lf 3178765) (lf 120409073885339)) (node (lf 99517145063587) (lf 1728659) (lf 3490145) (lf 99517145063587)) (node (lf 8707709974640019669132) (lf 1827035) (lf 125358553464916) (lf 8707709974640019669132))) (node (node (lf 1234000593027235859) (lf 68723570860085) (lf 16443547829) (lf 1234000593027235859)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 3490073) (lf 8117414157133615939732)) (node (lf 11342766243) (lf 118761350283414) (lf 3506557) (lf 11342766243)) (node (lf 97318524526761) (lf 15772459235) (lf 97318524526761) (lf 97318524526761)))) (node (node (node (lf 11074183301) (lf 169328817643556) (lf 827465) (lf 11074183301)) (node (lf 117110136316053) (lf 139100906021021) (lf 9335178535360133824700) (lf 117110136316053)) (node (lf 53330676293661) (lf 972888033719779464) (lf 3309887) (lf 53330676293661)) (node (lf 828759099802173576) (lf 68725987057693) (lf 138549740404776) (lf 828759099802173576))) (node (node (lf 900812294652502148) (lf 101167016493206) (lf 130307900350637) (lf 900812294652502148)) (node (lf 1261025489527685140) (lf 12953575611) (lf 3187075) (lf 1261025489527685140)) (node (lf 11208532131) (lf 15906480325) (lf 3211601) (lf 11208532131)) (node (lf 90671650296583557193433100) (lf 121510330736797) (lf 138550948364346) (lf 90671650296583557193433100))) (node (node (lf 1187857) (lf 7010609527555859234970) (lf 2007219) (lf 1187857)) (node (lf 1286173) (lf 11806208975238779502624) (lf 3211535) (lf 1286173)) (node (lf 99517413531813) (lf 186922681532436) (lf 3211631) (lf 99517413531813)) (node (lf 12819243183) (lf 1585320401457250336) (lf 1835104) (lf 12819243183))) (node (node (lf 14161240211) (lf 35738221977629) (lf 16980599003) (lf 14161240211)) (node (lf 2214846487) (lf 112713432342661) (lf 3391773) (lf 2214846487)) (node (lf 1368227) (lf 14564368585) (lf 92369446043676) (lf 1368227)) (node (lf 97318390276241) (lf 15772442787) (lf 97318390276241) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 864788446778294416) (lf 1099008066820260036) (lf 1335429)) (node (lf 29139004497941) (lf 33538661785629) (lf 16846250171) (lf 29139004497941)) (node (lf 6375858207) (lf 125908377182341) (lf 3326247) (lf 6375858207)) (node (lf 2751766537) (lf 6376087579) (lf 116558702215196) (lf 2751766537))) (node (node (lf 22541666164741) (lf 6936804533563976614036) (lf 1630363545496281130) (lf 22541666164741)) (node (lf 6641530511650192507012) (lf 139101174472861) (lf 16040845503) (lf 6641530511650192507012)) (node (lf 123705863954589) (lf 1925325) (lf 3506497) (lf 123705863954589)) (node (lf 58827831861283) (lf 123709890977949) (lf 123156845821996) (lf 58827831861283))) (node (node (lf 112710479126669) (lf 12953526441) (lf 139104127393965) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 1581247) (lf 3326211) (lf 7969822190145161576596)) (node (lf 8338730055520019054755) (lf 1712209) (lf 3359067) (lf 8338730055520019054755)) (node (lf 103915728511147) (lf 9298154428528259072156) (lf 1572928) (lf 103915728511147))) (node (node (lf 11879456905) (lf 1548349) (lf 1859763) (lf 11879456905)) (node (lf 121506840682651) (lf 7121298999747529801888) (lf 3211543) (lf 121506840682651)) (node (lf 99517413499013) (lf 9003002017000365523092) (lf 3449251) (lf 99517413499013)) (node (lf 16040452263) (lf 141302345441441) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 12148170899) (lf 9003074083391570215076) (lf 2483101701)) (node (lf 46732801155093) (lf 106115557187765) (lf 208915598770236) (lf 46732801155093)) (node (lf 10671579287) (lf 1026937276964839556) (lf 3375413) (lf 10671579287)) (node (lf 101716705222823) (lf 9224371956933029675162) (lf 138548935098396) (lf 101716705222823))) (node (node (lf 92918464454789) (lf 9002857884217955877012) (lf 16040943787) (lf 92918464454789)) (node (lf 152834129715218) (lf 139100905906333) (lf 140753462083774) (lf 152834129715218)) (node (lf 123705863938193) (lf 6241755205) (lf 3195205) (lf 123705863938193)) (node (lf 102816082649251) (lf 123709890928845) (lf 105565196386356) (lf 102816082649251))) (node (node (lf 385041) (lf 101716973658265) (lf 1135037413527748780) (lf 385041)) (node (lf 102815008792731) (lf 12819325087) (lf 3547567) (lf 102815008792731)) (node (lf 29140078370853) (lf 1745107) (lf 3318163) (lf 29140078370853)) (node (lf 6936768500368374268044) (lf 15101321435) (lf 1638472) (lf 6936768500368374268044))) (node (node (lf 7674638256168252833928) (lf 68723839311931) (lf 16980549845) (lf 7674638256168252833928)) (node (lf 121506840682645) (lf 1613893) (lf 3375385) (lf 121506840682645)) (node (lf 8412490009117514285188) (lf 14161600663) (lf 3391869) (lf 8412490009117514285188)) (node (lf 35737416605713) (lf 9445746397716005126304) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 11074084997) (lf 12550824099) (lf 15973761190) (lf 11074084997)) (node (lf 117110136283283) (lf 103916399665309) (lf 9445872513900345131196) (lf 117110136283283)) (node (lf 53328528793625) (lf 4899512329) (lf 3522869) (lf 53328528793625)) (node (lf 828759099802173604) (lf 51133398294557) (lf 123156577386536) (lf 828759099802173604))) (node (node (lf 110512261177481) (lf 12819161239) (lf 68726792429613) (lf 110512261177481)) (node (lf 1237139) (lf 35738356244527) (lf 17248821441) (lf 1237139)) (node (lf 8265006124671624773784) (lf 14832771277) (lf 3244363) (lf 8265006124671624773784)) (node (lf 1417261) (lf 123709890863261) (lf 116560715481146) (lf 1417261))) (node (node (lf 1433745) (lf 1414164371881811994) (lf 2056437) (lf 1433745)) (node (lf 837756402579759250) (lf 1564847) (lf 3195149) (lf 837756402579759250)) (node (lf 125905424130211) (lf 1744981) (lf 3514795) (lf 125905424130211)) (node (lf 8707709976289488437388) (lf 1826975) (lf 1736788) (lf 8707709976289488437388))) (node (node (lf 10134659219) (lf 68723570860077) (lf 16443416757) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 11953940561512800755716) (lf 3522841) (lf 8117414157133615939724)) (node (lf 11342766243) (lf 122060287819926) (lf 3539325) (lf 11342766243)) (node (lf 106114751783085) (lf 15369789603) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 13221666949) (lf 169328817643540) (lf 827433) (lf 13221666949)) (node (lf 99516339626117) (lf 106115557138605) (lf 9445872510601273245884) (lf 99516339626117)) (node (lf 35736342700049) (lf 972891882211803272) (lf 3350935) (lf 35736342700049)) (node (lf 1400875) (lf 68725718556749) (lf 98967589650476) (lf 1400875))) (node (node (lf 1155085) (lf 104465954029718) (lf 139104127639725) (lf 1155085)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 3195139) (lf 1261021641035644936)) (node (lf 11476967587) (lf 13758931085) (lf 3391829) (lf 11476967587)) (node (lf 90673421238059478307651620) (lf 139103053717661) (lf 109964048269376) (lf 90673421238059478307651620))) (node (node (lf 3288473609) (lf 9224227824150620029098) (lf 2056419) (lf 3288473609)) (node (lf 85837127663781805736280084) (lf 1441187619047702576) (lf 3244303) (lf 85837127663781805736280084)) (node (lf 95119098552453) (lf 9003002018649834406084) (lf 3244399) (lf 95119098552453)) (node (lf 16040468655) (lf 1585320401323032608) (lf 138553498501216) (lf 16040468655))) (node (node (lf 7748434236364146507923) (lf 68723839311925) (lf 16980598971) (lf 7748434236364146507923)) (node (lf 2080595991) (lf 125908377215173) (lf 3440925) (lf 2080595991)) (node (lf 1433767) (lf 15101272265) (lf 94568469331996) (lf 1433767)) (node (lf 106114751766673) (lf 1876069) (lf 106114751766673) (lf 106114751766673))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7fe0058635039706ac12f41338092072c31a826304be035409941f7853603dc32181ce83a7012c1954139890e097a094c445087a0caa063c34d07d502661e485ab072202642e380c70272122c1ab83c503ee07fc0e9812900b507ee05c823a83a7122c1ab83c5027207fc1e941c588c612b209cc391018e0b1c2458357078a0a44108838b078e0d041a181d3035217ec098c4b705d904462318238818f145c2dd40b38a82124204cc0990b8e0a940fd81f703fe0b2c0638391038a04c412482eb07c60f84059805a818f0a940fd81f703fe0b2c09c40b38166044407580c683f70a940988391058e0b9c12481c5027316ec095860c81cf084414d80e682570844073c487035a097a04cc5c70722039c09581fb03ee07fc2dd859b00b60b2413a81250526144c09c8249016602040a880c50bc20fcc04c412b8b8e039c15282c709160d5c1c8833702560a4a19bc2e704920a4e2dd81c58d0615ea0b8c08f0a2505ae047869281cf122c1ab82a5057a08441c583c306860d0419d839101ce07ec0fb81ff0b36016c1668125019e0a4c22f845701e20714040840f0d2603be0a885e081cf122c1ab82a5057a08441c583c306820e4410d8661029203bc173824701ce020434940e781de0a941e183430682074c330813f066e039c0b586a102e11a4e34982208d43075c00b86a281b303641304683811e09d428943d3858212dc14883d30d4103be09680ef01cd05ae07881d701a205aa048c28b0122144a1e9c4b7090a0f4a28bc6830aee14ac28b858d0122189a2b0c31106ed13862b084e08d4b10cc0eb40e7878a0a9435280e7024a016c0d4826384c6118c12e46a5878a1a9435386a986820f0a353c3c50d4a0f0c1a180f10c86074a352c38d071603c4024863487170e2c1c682608d4701bc1a18045078d1a86164805b03ee0bb215fc31106e104ce243832a813308ec22e861101320064206412b825604cc1e2429385260afa34fc60d0af9104616b82d900b50f262e3869f0af60e441e48249058e1a842cd440b8822116420545fd886e178204cc6110132005c0624139827208721e4c289027217f21e2c3c9064a0f12350c17b016a08fa329c0330ca51a7e04783910d260a2410f4513843e04e6289813909211a7621781b28d3706b419546998356051a299c4590a6512ee2b484bb000514c62b285308d2f0fec2354695843e1a4e302835a8d230d3c1b3468f873a124229cc0870d0d0c8e29c83228d1b023c343468b84160a5411746898182130c17246878186181c10f468584d2087a341c27509211a0615a82408cff0a841134369811e030a1b0c36108b60da233ec297045119ee1cc835a8c4f09d410f45418a820d6a27bc48709120caa15fc2bf019e097214fc29f045113d631384f489e7159c27944cf899e13da26ec4dd00a519e61a4867780a614ec2b484da8ceb05ec11c467382d208ba338c0b7047914de29b83228cdf048c05e465f80f6197a336c11b0cd700ac061466982920882333c08f06b919960ba82388cc709ac16f46618096075a32fc10f01b519762ab84f48cb70c0c20644c3898613ca138c2710bf91966328816503361024206833d00320c2232bc0b5047908c61f984f8844f089c22e82308cab014c15d84e10ac2146a329c165033505ae0b58159001518ae1f9862a860b0c14195465188e60594183840c8a6705ec20c41df80d6077c02d44bd897a14cc191464f816a18ba09cc5670ae504de09b8055027115062b9849f8ace150224dc49b08ae127a166c2cd0c9b016c167c0cf059e0982166c1a90599190e0d486428c970bfc203461b896a186a324c3f708110b36166825e87a70f4c256453f82c608b2264c2e50a46132429f835c85ab0b4c16a805a8c8f12cc322c3d10959184610986108c87033c02d464182a6065231fc1ab04c9078e068800a82170984132810b03c507d60fa805a8c7b08ac11480950bd118ee1df82a7093118762c4858f0afe12cc30e463984f609a42d042c985920b2e165805a8c6f18141ae45ad84f609fc2d646358432085c00541e383c6016a318c3f3080d13f62b884fc8a2318c4288463388f21252318c4c90a460b92317c31106e9187623c861c8c5b11cc315c2ff081918a616384aa8c4f155c2ba41dd83ba042c02d4501899e1402312c1570015188e0aa82288c430b0413044ed841a08a2262c4c509d91876237861c89f30c4420c44e789ce15ac27c45098ae2142230fc5ed0a4501fe1a8807e8a6b014c19184dd0ad614d230ec497093210fc1d4461b88f2125a2b7c3b106c515562ab85548aa30f6c2b785710aa1186610780970455185e1a8800a8c2b083c106800a8c27025c052800a8c230854005460f88820caa306c3b7074e0caa305c4cf0a2d18261a783708c0f14442b884f08c0b133428a4601881a1804204460387421242300c33d06111346029802d09b615a426845ff808a075a2fec14f043917ee094813500b5150e2658572899b13342a143a3874617e61d7832a8bef048c17085f5892217ce29180098ae215ba002c005001205ba261c5670a49130600184c3098114a6267852887530ea41dd832a85630b1c16882b08be315c429f45ef80060c8c26085650a6d132e26585128bdb15c428845eb8902120c1954127825e049c02d45e982aa058400540938126002a2f3c2ff06bd) (ReplayFast.packedGroup 6 0x11d40b48105081a10cc1778133073212342b9849f06b101f62bd8001083e108c1c984430b8e16ac2f085cf03da01f424885770ae614a41e4849f0712156c2b282e5066e137408c84d506b60214046815080fb0fcc23a83a1072a0e7c2c684bb08660bcc2a4816d02b6002c107809501ea034c03e832b090211aa25dc48f0ada15dc29483890ab6159402985350ac6068c22883c687c30e242b2867709750dde24584b90bc2173c250817f07a20dfc18883eb06ee0d341f04393883e110c1c9848f086604162f0847502090e4e20f8573093e0e4c2f044bb82460e641ef8359065a0d221c9c47502d20e4c040835d05de0fcc206410582d20bca07ec0fd020a0f6a0a8c151052509e613c8602894308c42e7444384de171a152c3d10549109e1fd817d082d10261148227041e0834028429f88ea05a414f43e18172016a1e9c26f04ea16ba1c9c47502d2045a1c4c1f1023e0b921c2c58d055216aa199c2c704750bd60d3858885e70fcc20440018002166a155c2c70c890a961bf83ec84a70d4c23541cd858e090c17541bf87a20fba0a8c14b034206fc0de83330081000600085e4807f082412182c7047100062eb857b007e16ec0008089011e16c423c847104a61262000c2f3083e000423685e08003108c20f8267055611e424a80750b62054428a84cd0cce0cbc00085c7054e163423e85cf0bba0dfc152400188f2125403a81510bda148c28a865d039a144408a811f0ab60002179c479093211b40fb42ab88f211c424c82a305560ab42c685c708f2125420f85ab084610cc24c82670232073417284c90a42148c29285090be213cc1c2832f0186009c0c382f70a5a06fc0d184bc84e312842914253855a16320e6c1ed0b5500fe01f85ba838700a408f80c2807f00fc2bd41a7812a014604f800a807f153c02881eb007e155a090c209048608aa01fc47901120204091841f08e2094c01f81ed034e073201fc47105ca148c284858d055a03ec24e8117007e10cc0a481c30241094e238826704d6073608b812188e2069c24e85ab02d2073407d858a822f082411740518a9e01440f5847908e2048413884f10cba17c4293841f0aae11f40f8858d05ca0ab408b405180a207ae25985dc834f0aac156857e80a311e423880510a8a14a4267841f0aae048c061818905ca099c08bc26b027501461c9835d08fa0cbc0f58557022e11e423882b900a2009c17a80c30cba149c28b82e104ce04ee24e80ad8b5601d622185e080a3045c15c805108f211c4211858d083e0ab417b849d0a5a109c21983e1097a14f42288349015a13bc278865d09e60f1c2938553034e0b841ee84bb04a6041403a40ad822e19bc061854b015a061c0c183dd097615540d3813a83d70cbc1ae83930aae048c1c4802705e6030c32e84f30a4e154c0f5438982460e2432e84f30a4e154c21181ea8713048c33580c3083e062400082f7056e14b421382e307a614f429383cd069215541ee41eb83d60cdc124853b0a9a0d241e683dc83d707ac15b82e2865f0d6c197835c870b032c1cb83850711153e2a785570b621a142b385150052047c32e80c28acf09a434286950a2a17b420f84230cba1334291835d065e156c0008565822a0ae41704001866e092429684eb05ee000401380af017d156e0f582b705bd15660c485108aaf12d42e3454f811e16c22a5c115020a02f21c2c38506b501e603c80a887270e4c1ad454985f6101a2a3c61f0439144634282690a2114be302847c894317c423ec08907360d6a23dc14108d509c6014812101850546047841504e208841338151093612642d4847b08fa183a21fc447087e0caa20ac08f043d0dd61bb83750942119420a452b841e0254115451f81f603dc04a80da8a3311941b8451783da198a02ac0550409142e22984148a0f176c20f85968a0b0a6c2ff41f583fa07d209cc1ab02720caa281c489071d13ee23983f508d513a623985e689cb0d0419e836689c70844168848504bd1386242862089bf085c13244db88ae11841b242cd85360b32001c51f0005136628f850689af147c27d44c78a3e1362029c54f00a512fe2b284e8852715ac14944278ad614ba207c56b09ad0cde2b4833687c315a42ad43d38ad2152a1e4c52b0a150d0e2b3834280eb15c403a43c58aae0f121e3c579078d0e262bc8388878f156421343898a8e0e221e2c549071104ee282813a8687140c09d407589ca01d2029c4e300a50cde26d805285db137c0294003898e000a166c21105990b2e239862a858b11dc30c42c383ca1a72152c4b707a20fb2098c09102621632131c31108290926270805281230e840484133896e1772098c5c7054a086c1ab8099049204cc13181310595098e15282c3058a0b2402280f701f601e405480db000e00741948262859704cc12485bb04ea15ec047869507321772099c2490b8e02641ab821b057a04ca149c4bf00050a46047839904ea1a52131c1b5039d065601781948493171c1528249058e0b9a12ec59b03ef107c2f041dd8af214620e8c3990d25072603581dc8267084414d80e70266098c02581c90656035412e413383a204cc0fb426381f603dc00e80d1015104ce14d804b026507de14d81f701f603dc0e780d501a210ac054832b002a0ce403741d18536074433081d7035606b4024800b065618d4068848904c1)) (q (ReplayFast.packedGroup 6 0x110c2c384230356172c118850b02fe1aa4092807c807300e41038236807300e40fb423781da087623c85e481db175c0fb80ed0072081e2ee81398886163201cc0bb00721652076c2070bca1774050846f01da04e42c680870436173c07784e88273028423780ed04360d3c1be862f015603bc2c68087023604e411042078bca028425a8207058e18a4256845307aa0caa103c47307760546220863281db12d431d40a787ee11aa050c59b0142171a03bc4b300ed028605080a701da09fc20f84150a2a132c26685730cce123c17784330b2a17840a883d103ab0dfc15f40ed8b2a02840fb813b0bca0dfc1e884790c8a0c4c25082370ac1029e05085950bae0e0c174407788de11e41e8834f06f60ec410383730a8612641f6807701da029a09dc4b30bc902862ee85c70b3604ec05081d4827702840fb813b0bae048c047801305d605ae0c482e4827711e4091826704fa09ec134813b072208740b5835b0a8a133c0c38368843b161c2d285b705a20f041d6854e827711b41ff813a8143166c05081f6830b107c2f140a18af202842ef85c304fe0e4c21185cc814302842e34039869e11cc17f837d06220c7418c830100710286091838b08e60fcc1a784e701420e442a384910aee14a43058375030a0872050c34f024611cc21185d1088602842358253090a12042da855901020c141b345598ab21a1a050c4730b0a084c10a800b060e02841b3454788461742273c27f04d216f421ec485042211aa1c5c3ff07e60b2c293814907160e4c2a381ed01590e2e1f9852704ce09fc13485ad0b7a111421e834f0716139a1c9c3f30596149c0a48433072515e62cd85790b2b108c2e745798b360df4188860907aa07dc188834f09ce0eec100832a8ae3178417885ce8843167421085d08213042431444218842178a1c5c21105a20e2a268c1fd05990bf608181d909a1075605d821b03aa1792176c03305fa0bb210bc485042e1a5a06dc0f101f60e3406d456b8b5a172414485a28a7b14f42c7827f0b050e2e1c5832a8a9f04ac1954019811e19ba00ac15f0332006400a83608a670c44299454386be007c1b1403b87e6144c2a7803a89d3150c33644e786fa13a2224c3a706a61122066c073019a139c0574539823214e211ac231046a1582056c0ad0bc9151e2a382e48a87181c110419d8bb206742c742f185e2199a227c4750ce5026e04d822683af057c0eb429b875a0caa0eac5d70b6215ec0b885dc8357165420f85d48273181c05e4129835605dc09c859b0536001c2a1812903ed04e600385430536012c2b5813882ef05dc22740ef8b3603bc2d8415987660faa094c159025207522b5c04505a90d962f084210b9d0c0618080a106c90d0624b83410931150e14d80d5091218d431f435b811e0d6a0efc3b903bd064606a832b090e150a0abc3f702ae06440a344df8362137a0ebc04903ad150e277825f0362002a26fc48709bd140e24484eb81aa098222cc24909d602ba227c21707f6054c34c444981aa140a0a8c46502a10c9e22c856a840f0d3c2a1420388920c9c22740578406015c1034037848e00da2b5c4650ad506d600381b48adf0a6c0ff4139842e04e22a7c6530cb115261c0864e832b07f40ca454388de153a285c3f30a9113e621f85aa84030fe428541f9835a099201cc0690071066e26180bc82e30e6413f8170832b057c0ca403782f60c4401b8419040207e40cd403782f613e4233817b006d066e23382c903f6016a01dc5430076066a2b5c35f06c6007c03b800a8ad30d5405b837881f30a6c06880f888d30d442f48469045906761de83ab065505e60bc82d70471005e0cb80170339159e10986648ac705ec11e40378472067401b82c88ab70b142f4420d841a188a2abc00b012a162a23fc47f04160a64130455185420482176c3110639069629b81a505d9153e1bd856e879f0f3c24184ac8a970e642484543832e019c0cd4541873a144229ec28b04fa1722296c2150ce1144e0b2862488370c4420d42538906094a276c47502b613b2221c39d0516021c28942eb8a4617b410f42e98622110a0efc479093104b617080ab0d010496092812d00b5042616382eb05d204240ef452788e6192a28bc435091d0dd609182e4838b0c441ba410d810a02341494109821204340e245118aa21242215c2e1098603020e7c015003a066a0dac15f0092075c0e7842b036907160e2823a89af0a0c16f44bb869e0d7a0f0c3f908d5022e1f984188027048c346401183c2135a007c08b001e030c27885ed0be208840098666801f003c00884ba83ff13bc0ff41cb842e072a277c21901a2098226bc143036512ee31b822088870f44304442588c20dc21f0c4f30aa50e4e247854304390dde12a8257084a033426b832284f302dc1aa862e837f12dc0df4275873217da03ec5bb000201f42eb857b0846107c2d885e10b9e023c13a83f30c4e144c28a84cb073213342b985dd0cce123c177837f06220f44219837102a3116c203407d8bae15ec03e800102a20a84107c58d039b02241d0854104f10546000841f084601f40a885cf06ee0a942ee415184ce0e642488573093e11f42c682a10b8e0e6424885750aaa15cc24f85770a52156c1f0407d8bae000403e841f039a178423a81510b5609dc0998399092215cc24f867b010204820a8c5e107e6) (q (ReplayFast.packedGroup 6 0x102c08a80ab08ba144c0ce824100e216ec15a8376803f007c239803901de064200fc039001e0f441bd80ef069e0dcc017845303220d3c00f80a8805f003c01c817b06f6105c21383f907460c9a00fc4830bf2049200cc03902f600540078479003e00bc1e880330bae105428a84cd0cce0bbc00c85bf05e21714236803a8033105428a84cd0072003c0bd83d10066006423685708033105428a84cd0cce0bbc0478695072200e400783d108f212cc254845305ae0b4415a821b092a126401b82b1003200ee1f9840d02ca144c3088098806f023c20a8515099a0cbc32e84cb0a4a143c0ee8695055e163408c8539072e16ec05e82dd00be095412b80ff00e602bc25f81a480670dfc1888519083100be00780bb043601da00fc00f096611e43224019855e049c225833907dd00560078039003e010c00c82d10029006610d801907a609fc2d940198142172200ac53d0ad6005401983d1043612c42298455024e00641e9827f026213442d940198ad614f413385c904d216f4108856f059a0984024802f03fa035400c806e802b0f441bd834f02f60dcc05b80b9002a12c416b84110466049c0fe819502b2002c0348640802b0ecc22a805b024e07f40ac801500d2002c0a98198803f099c00780390176086c02184b307a201dc32284a905a2114c01b82d705a212cc00f8410806f01ac13e82690b01007e1dc81df024e126c23683ef069601b4032844b01f603dc0da807880330d2c1954013896a11e4084400f8072003c05d817b058e091c11c845d042a00dc01d8190801f177400f80870b8e105428a84cd0cce132c292865d00720604091801300320b9400782e1062e017c17e4087810e175a00fc01f0087086c22f845708c211e424284e7029d007e04380390436007c0bd803300860b4409c814f8b920f4c2d9413982e2028613485bc8087021c019808f0a7a099c01c821b008617240e883990cf60f4c1448149093e16cc2d18573059a12340fe80450d49010e0b882690b5a16f4166856f03fa057c01781988067170413f85d8803f021c00f82d10142099c0218411007205ec29983110462106c10084190946129c23283fb0682125c1bc844b03fa00ca050c5c104d216da00fc039010e0284021803902f60c4420c8467048202e41fd841b08aa0804133801f00b600cc0fe81b309c618e4035c5b304e6160a021c5c704d2064401c817b07e611b404585bb033a0dbc21e401f807205ec188841b0402106422a846707f6090405b80b90016016c0178043006607f4035806d03660c6c271801f01b500ce01985c68143099c2e0827d04f609a42c385a50b6e0844271817709de098400580d5059a057c34d81fd0141033607f80cc8143111c28240878142021a096c4ef0015028601c80bb02f603bc123852d0142064200bc17b002e1842043c0870b8d02b624084fa810f00e4077808708e60642043c0870bba00e4077827f0246064401c817b069e0fcc04580a9082e118c2408483094a02b4182824101020db426d40ef82f60d3c1be827906220dc420c820107aa0fec00582ed0655021e04385c681530fcc328812c810f02a42ee812301de064401c817b069e0df4188862f0832080423383fb064e02b4043813881df00e40bd83f308e6194420b861108a602b41298081010e0c1409c86908153099c13e827b04d203bc2ef861d0b4e16e423c846f077e0b44108849d0152039c22380d5065503be077834f0072053c0c8419d85a2084412041918bc2054620e85ce829f0fcc23984e70ca211e4096c61108d503be091827d069e0df4188812d06e2080404083d5027203bc1b0413986ae0ea40ce412d869e0df4188862f06e2080405583cb07aa02f4279855307ba0d1c18c80ef85f20caa056c21f0a2a132c32e8525025a02f2054c29d04c10286239803a8067023c01c80ab016e006400584f1006617b4334819881330d5423540398b36028401c80a9015a0b1c16d8099096e0f3c3228481027102b605082c70072028425b80ad07a212bc22a83650bf60a92056c0a1058e02b42418481015200e405082db01de026409cc5f90bad03be0508039015a120c2408457096e0f44257832b08aa03bc2fd83ee824b0dec18284ba815b028416380a1007212dc32240a98072028405484b7015a0b1c1e8864508c2075421040ad896e11e415540a9896e02b404780a908ae11e42428481090616f419582c707a212bc22a85fb01de06fc1c883b70d2a09cc2c740ef86720cd431840ed88da0ed40a840ad8152115c23084790902120c2ec832b060a0dec1d7835e815312dc15540398072023c05480ad027216241d0828b0d2902b62ee80ad015200e4047821b01de16342978220815b00e404780a1015a177c16384b508f211b431484ad08a60f5419583410882099c31983910d2902b61ff80a90072023c2c6839b08fa1a542a282870c1608840a480ad05e611b42f240a983ee165401c80ed015217742428457011e0744148814f0bd61684222850a81531774050803901da0b6c04c808f06ae02ec10d81d1073219ec14881490d2a151424f8267099e15cc24684330b76061c20582c109de0da418182fb022602a407a82c105e611740c840ed83ee087405085e5096a0a9c236861b09320d0421d829a8073028405d80ed08ae11e42428481090600e42e985d90656) (ReplayFast.packedGroup 6 0xd5c05d809305ca148c00481cd07a212442c6839100770824095803b0b36049c03e409387a20734104812b04ba166c23a81ed0b2a16ac1c2837f046a0282046c3750a4600242a54069800616ea033c1a3034204340594049835e06c4195812700b60edc0344003890a000a011c09f0091000e001802300bf0a142c640238006099c15a8023009f082c0e584ef00a2113c0ff8167044e07dc054402384160ad4001826704be008c141804f027e050c0a28037047209142c880150216107c2d44015844a10f41b78014809f082c12f83d909160b6c022c2c3097212aa020c5a9083e1642011c485056a000c142858d0416099c141828509de008c2d381cb05ea002c2278167044e0914283402384ce13bc105825f050616ac0e581ad03520b34022820b024e140c0274003856a000c02081130232048c1ab858d041612140a7848b0a0613bc2d581cb059a011402f82f5001603ec0b386a90046019c282405f890a082c0a7850309de072c12f81ad059a0114027c00b0656027c078403d87d601bc1bf803c80831214001811902920102026c475013e05b411740418006048c08c81130b1a0ad42ee802d84160984067850304be06dc1ab83d10962079421782c3000e04fc0a2832b00b60edc1a583eb06fe00a60c884750c0100361cf800c802310bc00840038006054c001825103b203bc081805e801b10e42494003811a003402781d903b60b94291800902720b9429284f3004e108c2918009091e10dc21c851701b214240988537098e14c402082f7037a13240a58002801b02341058251056a003417285230a4a0024279848f01b2145c2c68439052e04e401380290caa040c34480bd030e060c042848504be067c1a185ee805301340ac8029057602140578688801b023412882b503de07b409c856d0aee15cc2ba84cf0792127c2c68655052e04040818107025e030405e800d01020214242814d073e10e41ac8331062e024c016414d8416121412f819f029a10d40dd81310bde0d0c26c8172829b082c242825f033e057c1e384510abe1574260840f029904e6247859b0bfa04e42c6415f8a6e12f426084d5029b01040494149852e1632049c20b04be067c0e08149029a08bc1138475048a1662046c251011a024c0ec815382120b92049c0ef02060e8402f85f505c9017e1d080890576146c07384f10186017c124408d856a024c0ec82e50a4600242c6854b091e1244219839102a6020404f84c905de100404684750c61054e0a7815f02c904be1ca83c4816702cc197853481ab0f341908348812703540a78153020602f427885f100121634247835d080216ac049812e82a7035412881530caa05660e184c30711054e12882b50576146c124805d02be0562073c00909210356040814f056a054c081810702be035417285230012152c248839102c90356040815f029e05c424885110aee133c06081890b22165c06a80e682e302040a7839107320596073841f025d057e105812a825f082c2d5844f0bc1039e0a7820b0afa05642cb812f01cd054e1288655010a094402e815302b200a40f88689057602be05784c50a3905662be8591090a0b320a9c20b056a04aa073c57d0b22140c07381d301f5034609480cf01a2002c0fa81d6829f0a5c14a857e8273084423a8163048a19f2001c085000504c621c8435064502ce1ca80b281ff0e64288407381fe01cc22c412b848a19d2092c2450ac50076122811f045208ac10680b70039047e122823a806f084c01b407d830201f208ec211059d0456142868e816b11d405a40ed896603b200dc33f0035021e23680868223046404480bc81f303e42d5410b88ea045a05cc115017103be08c8089022203ba07cc20b052e012e094804a80d713dc275832a8097069c34581670016034408e80f901ea012c022810b091201aa08ec3a7076e01aa088c4f5017904262f980ee81e30edc07d40ef850a180a06cc3950921007600e800a81ab04ac34f40c580220ca424380d88173047c26e40b582b61922054c2450b3502860b48228811b162c2d481290aad009e0468026813709bc2dd40878782021a04cc19b05c5024e09481a6811f0824047409184120914115408f848a18f2043c4410939009e01380c2805b0a4c269802c80f311dc2344077849e083403b81610c2a01e203bc077045101e6049822a80ef026c30a4071823a0a14170406b8656121c035406d8042002a035c21901a207e4195405380a614340f9404982ce08ba00dc01b061500be0f684d68047012407d80f100460e3401740378482050c12f4019823a0a142a0401587f60062007c00f016a005401b859a80670e040194069808e03ea01bc037001e0e042ca40438782153a01dc45505ae12c201bc03703ed00e613e858c806f003c2ca8033816a0c442a4856104020d4c1eb832b006600d200ac24b02f60054308823c806b0c4417d831c80670fcc1188263006a079c02d4031890a13ba017c33b0785007e2418304803305f420c401780b610440fd400f801e15ea00ac031049605ec11f823d002e073c0e480c4801f00e400a800f096e0f440bd82c7048e04442564015802a006400f85c7007205ec00783d1006617940c8803902f60fcc2eb85cf011e105434a80910a1e1454265839f072a077432e84cd0ae6199c24782ef062e10cc1b480bf080e)))) (q (q (ReplayFast.packedGroup 6 0xd3c00a80a308ee0d8c1be824500470d942cc841d0b2500561de83ab041211dc1a78014803b17ac23d4015865612040f0400d8146082423b8245012208b4072816102aa002c003c0b700fd000e10480f301f6197c1548223047608f4208813d02de062c0c6806e8003000c0038001006216ea003c001000e005400185ba800f001c000826708e2000c046806b0019005613485b0801b16ec13585aa8007000c00080150002099c10882d10a06000c003847904c2007427c800d08da07dc034400d84ce08441688503093a010c006401d836e0032001c00104ce001c23c821105a20074238821105a2000a00ac0390b6100362d8827b0b55001e2f28007090a0032003c0070bca017c000401181fa1162003c0070bca003604d8000800f003c2d8800708ea0034168800104ce013a006c00d002206142ce401180020a0c020400d8002099c16884ef048a17a42b38051044d001e2d8800704160004133800d004604a401a400d8002099c16d800d022e0b44271813f008900361688001012a027c005820b04ce097c09f81450452005401b400784160004133800700960004133802500220edc1d3800c804b082c13382d109c60474281804905860f4425840118002027c10580950016099c16d80bb05a20f4400881270892097c13081b1019e03a402b832b00b60d2c01e400d813e0254075800b09be0caa003c20b0002099c1ab800d004a001c1db83a707c60f941958027045e08ac0b1816103260c3c18f8190804f027c04a80eb09be002a012c20b0002099c0254007801a0004133835704160f440038011024e0094326401185a6097c0f284b0800f0f44224820b000e0b4c25182d5024e00441958027045e03d40b0815503c5009e04f80950612002c0aa81b107fa10c420682028023082c1a5804701f603dc04f809504b6002c0aa820d004e0fdc0ab8147031e01ba003c3d10892097c13084b103ca0044067842f0586049c02d832b000e0d2c023821707d60dac045802784060c341a2400d800200341d3820b076e0cac13383d1095210b4217846b04ca0d5407585e9045d0036000864505a60f44254844904ce0d5c09382d507de0a941a58065065603ec216809f012a17a40144001802e000423885e5001a00b42ee400d800211d41e885e102a2116c0ea4001801a022408c8001005e009c17085230a4a09c42f884f306ba044406180ab062e00ec0f5805c807712cc2e8837f038900be006802f0232000401d85dc80bb009c08c80010bbe00ee13882e0805f00bc23c800d01ba0f4432384a905b20b44229803b06560e941a9838f01ae08542b4841304a500ee23c864708220f4407683b506960fa41bf8190805f00342f280278232000408482e0804b0dfc063400d801e16c42c6800d08f20824156808d030207dc05783f304a500360068017801e16c2006c0250bca163400b8297070a00041ab80bb03da00bc29085230a4a077400484f301b2145c0068491072201f408980270b76095412b81a1019a026404285ee802f0a5c1c285bb0412166c1228179002e017401d848f086617f40b1822d016a069a01dc0010ada15dc2b981dd0a52127c17082df0aca07a405c806704a9009601285e4806b0b440964025805a00942ee402d800209d2012c58d06ae02ec03a808d004a01cc016402580020f441ab80bb08c2121404385eb00fa044c1f38373015610ac0128595006a07da016c3d106ae02ec01d83d10962138c07c81e5024e00b203ac357017601d4046807383020b4416b82d90822049c03e8073074e02a2039c32500e50236047859a80eb0f441ab80bb0c8a12bc2428075010e01f422a8126810f0edc2f54075841204ac2cd4073876e011c28f4001801e0002034c5ab0b3610fc06840018b620824000403184da1632000c2b5000201a4018801d84ce11c400e858d0b360a040394031800201a4133803104d6082415a8471003a166c039c5ab00d7107c03a8104806316ec000826700d20ad423c820908e2000e00e8503015d000603480310b620ad423c800102460232000c2b5056e0ae403584790c8e0944001835705b602ec043813700020e440358479011a16342cd808902b2028412480df0a9a032c03983cd02220f841ed4087841211c4156808701660ca41d683d506a6094c000849d071e038c069822f080605042258023001502ce15680af810e02a6195859b04ba16541fa845304c5023632385dc80d7082423884790c8e047c1228567003a02ac05b800b055a05841168081017a13c42f8858d08fa1772034c0030bc900c615a8003011a01a42f285b10b7611c414c820b003a166c23f80c90bba048c018858d01120284054403184160a6412f8031010e01ac10581b10016013412e40a98736037a050c4ff09fa13cc291816b0185021e043825c811b01a409d864480d311e424285bc8007003c2d8800300d216ec13782b705720232034c06908ae118c22f8003056a17ac2dd820f0142166c1ab80bb076e01f4093845504c61652050c2450ace047c05580b701de002c2f4858d013e08b2049c5770a52133c1728189018101a6001848b056a0b6c034826f012612e425683cb0bba048c07f408d8bba152c0918399011a15cc2ba849f0aaa0d641ef832d062a018433c40938126046405d83d106ae163401dc4b10076114c306409384de) (ReplayFast.packedGroup 5 0x1406d400b807e08241218333058e000c2cd828f090a005403d810f0016004402681f68013002401c858c801300042e380030b360a840fb8475041200042e3824309da08ac0d3858d051a00e2003c1330042009418884250045000e001800f0b62082c12282d10ce9000e0018019048e0b1c33a40038b8e003c2d8801d0b8e002400f80030b1a00342bd80070bca003c2d8820908f20d3c2358027014a025c01a4027801e16c401d85e9016e00f2006c00f0b62082404e803b0bd202c409240098b8e003400785b10012007623b801d0bad002600785b100ee15ec00085d7048a0022006c00f0b620914006801f8bae171c00ec001006e15ea006c00f0b6211dc006815d0412007405280970c2605d401a8147038e065a006c0030566003c2d88209003e11dc0f584790c660d3c2358429001a112c19e8026801b0d3c23b800c8007005c01b857b0006175c00085c7058e00dc2bd80030bae00042e3803108ba04aa001c0410b8e003c00185b080830d5c02082a1002d010600b80470bae11dc0204003806e15ec00080030bad011e00782450b6101062ad8408801b00340208612808b05a42d5404382da196a01ac3fb0015008e0128021006a008c16440418426029a013c027097500f61048124807711dc00e40398742039a01bc24b003205ec32b4009858a0022018c2a1049a00c410685e9034e19fa01ac021095900c6150852a805b0824235402980b20152011c023005200b2017c3f30a4d00b61f885dc805304d42ee402786f61772012c37f0bb9008e1a685dc80430f442ee401f8762177200ec209048a08b200dc17d007d004606280108033003c10485b0802b082c14784e080230af4108825e801308340058161014a089a003c009000e01c2006c209048a14fa004c009036e0a14003837503b20e740918115003215d4083855507be01840298249066e108c2a6853b01a90026142800706ea07641ce8123001207bc08a80190ada15dc08381dd0a02092432a854d079a0e1c12c81b901c10026142800706ea076415a84430b3e0a140038375073a048c08a85770aea0824267855502560f7c2c880610312024c00880830185001e29180090229000e0518477002a1a441048007014611dc11680150006056c202806d06a2007a001c0a3041211dc003822d004208ac1548015000600340b7807906fa0d8a006c2f90412001c0518477045a0d3c00e40038146082423b8007045a00841158297002a006c1858325066a000c0068022800f005410480a308ee009400383f7069e007e1b380ad003e11aa003c025002a08240518477069e0d9c056830700160c140698006804b)) (q (ReplayFast.packedGroup 3 0x1200cc045000900360068004802f00bc002401585960012009c4730009004623a83f30059002e23b800a801b0fcc021400b8c261392004c3f702b618b2000c001002d000e001859a800f06dc226400580060972000c0030b3607dc000857b0006166c0198594800300142f285d70002171c1518243002500162eb80010b8e000c2cd8243041200142d5829f03ed001600085c70006166c0028081011216342a8847503ed00160db82090002171c12180030b360b1c199803f003602ac0bf800b0b7609dc00484f1017e02f401581130b9e00142c6811b000d001612180030542069c17381210cfe0814031802908ea) (q (ReplayFast.packedGroup 1 0x140078002800b16c423c834f0009000e2d880030026005c00a8009001a001c00c40038b2a000a003c617000a002c2408006800b004400240098012) (ReplayFast.packedGroup 0 0x1001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 5 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h64 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u91 := (R (R (R Z4046 u27 27) u56 56) u120 120)
  have u107 := (R (R (R Z4143 u43 43) u56 56) u120 120)
  have u115 := (R (R (R Z4158 u51 51) u56 56) u120 120)
  have u127 := (R (R (R Z4164 u56 56) u63 63) u120 120)
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1225,(R u52 Z2553 52),(R u1 Z5 1)⟩,⟨Z440,Z1514,(R u127 (R u121 Z3142 121) 127),Z440⟩,⟨(R u7 Z719 7),Z1753,Z3458,(R u7 Z719 7)⟩,⟨Z970,(R u107 Z2258 107),Z3964,Z970⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u52 Z2663 52),(R u65 Z71 65)⟩,⟨Z484,Z1538,(R u127 Z3245 127),Z484⟩,⟨Z776,(R u37 Z1875 37),Z3614,Z776⟩,⟨Z1028,Z2348,Z4001,Z1028⟩⟩,⟨⟨(R Z269 u5 5),(R (R u91 Z1393 91) u123 123),Z2796,(R Z269 u5 5)⟩,⟨(R (R Z571 u28 28) u44 44),(R u127 Z1583 127),Z3321,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z847 65),(R u101 Z1939 101),Z3710,(R u65 Z847 65)⟩,⟨Z1101,Z2375,Z4070,Z1101⟩⟩,⟨⟨(R u7 Z344 7),Z1496,(R u121 Z2940 121),(R u7 Z344 7)⟩,⟨Z676,(R (R Z1629 u28 28) u64 64),Z3386,Z676⟩,⟨Z904,Z2165,Z3823,Z904⟩,⟨(R u71 Z1167 71),Z2464,(R (R Z4154 u56 56) u120 120),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u91 Z1265 91) 121),(R Z2589 u116 116),(R u65 Z31 65)⟩,⟨Z453,Z1518,(R u121 Z3150 121),Z453⟩,⟨(R u71 Z736 71),(R Z1760 u97 97),Z3528,(R u71 Z736 71)⟩,⟨(R u52 Z989 52),(R (R Z2299 u41 41) u61 61),Z3973,(R u52 Z989 52)⟩⟩,⟨⟨Z158,Z1336,(R u101 Z2732 101),Z158⟩,⟨Z490,Z1543,(R u127 (R Z3258 u123 123) 127),Z490⟩,⟨Z794,(R u101 Z1901 101),Z3619,Z794⟩,⟨Z1051,Z2361,Z4011,Z1051⟩⟩,⟨⟨Z290,(R u91 Z1426 91),(R Z2801 u120 120),Z290⟩,⟨Z599,(R u127 Z1588 127),Z3331,Z599⟩,⟨Z864,(R (R Z2034 u39 39) u56 56),Z3739,Z864⟩,⟨Z1108,Z2381,Z4077,Z1108⟩⟩,⟨⟨(R u71 Z367 71),Z1501,(R u121 Z2944 121),(R u71 Z367 71)⟩,⟨Z683,Z1654,Z3425,Z683⟩,⟨Z908,Z2169,Z3866,Z908⟩,⟨Z1184,Z2482,Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1274 91) 121),(R Z2593 u116 116),(R u1 Z39 1)⟩,⟨Z459,Z1528,(R (R (R Z3181 u58 58) u61 61) u64 64),Z459⟩,⟨Z754,(R u115 (R u107 Z1799 107) 115),Z3564,Z754⟩,⟨Z1004,Z2329,Z3980,Z1004⟩⟩,⟨⟨Z181,Z1340,Z2748,Z181⟩,⟨(R u91 Z522 91),Z1547,(R u127 (R Z3263 u123 123) 127),(R u91 Z522 91)⟩,⟨Z800,(R u37 Z1912 37),Z3635,Z800⟩,⟨Z1067,Z2367,(R (R Z4030 u56 56) u120 120),Z1067⟩⟩,⟨⟨(R u7 Z314 7),Z1447,(R (R (R (R Z2831 u39 39) u51 51) u56 56) u63 63),(R u7 Z314 7)⟩,⟨Z631,(R u127 (R u91 Z1592 91) 127),Z3351,Z631⟩,⟨Z879,(R u121 Z2100 121),Z3759,Z879⟩,⟨Z1124,(R u127 (R u107 Z2414 107) 127),Z4112,Z1124⟩⟩,⟨⟨Z387,Z1505,(R u121 Z2979 121),Z387⟩,⟨Z699,Z1726,Z3433,Z699⟩,⟨Z914,(R (R u107 Z2217 107) u123 123),Z3875,Z914⟩,⟨Z1199,Z2486,Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R (R (R u115 Z2644 115) u116 116) u123 123),(R u65 Z65 65)⟩,⟨Z477,Z1533,Z3207,Z477⟩,⟨Z770,(R Z1865 u116 116),Z3589,Z770⟩,⟨(R Z1019 u116 116),Z2341,Z3993,(R Z1019 u116 116)⟩⟩,⟨⟨(R Z188 u67 67),(R (R u91 Z1389 91) u123 123),Z2773,(R Z188 u67 67)⟩,⟨(R u107 (R u91 Z538 91) 107),Z1556,(R (R Z3316 u120 120) u124 124),(R u107 (R u91 Z538 91) 107)⟩,⟨Z810,(R u101 Z1934 101),Z3670,Z810⟩,⟨Z1079,Z2371,Z4058,Z1079⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1472 u25 25) u61 61),(R u121 Z2932 121),(R u71 Z330 71)⟩,⟨(R Z647 u69 69),(R u127 (R u91 Z1598 91) 127),Z3380,(R Z647 u69 69)⟩,⟨Z897,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3801,Z897⟩,⟨(R u7 Z1137 7),Z2435,Z4138,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z418 65),Z1510,(R u127 (R u121 Z3132 121) 127),(R u65 Z418 65)⟩,⟨Z703,Z1749,Z3443,Z703⟩,⟨(R u91 Z948 91),(R (R u107 Z2222 107) u123 123),Z3881,(R u91 Z948 91)⟩,⟨Z1213,(R u121 (R u115 Z2525 115) 121),Z1213,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1230 u120 120),Z2574,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z441,Z1515,(R u127 (R u121 Z3143 121) 127),Z441⟩,⟨(R u7 Z722 7),Z1754,Z3481,(R u7 Z722 7)⟩,⟨(R u52 Z980 52),Z2260,Z3965,(R u52 Z980 52)⟩⟩,⟨⟨Z87,Z1325,(R u60 (R u52 Z2667 52) 60),Z87⟩,⟨Z485,Z1539,(R u127 Z3246 127),Z485⟩,⟨Z777,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3615,Z777⟩,⟨Z1032,Z2356,Z4002,Z1032⟩⟩,⟨⟨Z284,(R u91 Z1421 91),Z2797,Z284⟩,⟨(R (R Z572 u28 28) u44 44),(R u91 Z1584 91),Z3322,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z849 65),(R u101 Z1940 101),Z3713,(R u65 Z849 65)⟩,⟨Z1102,Z2376,Z4072,Z1102⟩⟩,⟨⟨(R u71 Z363 71),Z1497,(R u121 Z2941 121),(R u71 Z363 71)⟩,⟨Z679,(R (R Z1631 u28 28) u64 64),Z3388,Z679⟩,⟨Z905,Z2166,Z3824,Z905⟩,⟨(R u71 Z1169 71),Z2473,Z4156,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1268 121),(R Z2590 u116 116),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z454,Z1519,Z3158,Z454⟩,⟨(R u71 Z739 71),(R Z1761 u97 97),Z3534,(R u71 Z739 71)⟩,⟨Z997,(R u101 Z2310 101),Z3974,Z997⟩⟩,⟨⟨Z161,Z1337,(R u101 Z2736 101),Z161⟩,⟨Z493,Z1544,(R u127 (R Z3259 u123 123) 127),Z493⟩,⟨Z796,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3620,Z796⟩,⟨Z1054,Z2362,(R (R Z4013 u56 56) u120 120),Z1054⟩⟩,⟨⟨Z293,(R u91 Z1428 91),(R Z2802 u120 120),Z293⟩,⟨Z609,(R u127 Z1589 127),Z3333,Z609⟩,⟨Z865,Z2052,Z3750,Z865⟩,⟨Z1112,Z2382,Z4105,Z1112⟩⟩,⟨⟨(R u71 Z368 71),Z1502,(R (R u121 Z2945 121) u123 123),(R u71 Z368 71)⟩,⟨Z685,Z1655,Z3427,Z685⟩,⟨Z909,(R u107 Z2198 107),Z3868,Z909⟩,⟨Z1187,Z2483,Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1276 91) 121),(R u115 Z2632 115),(R u1 Z45 1)⟩,⟨Z469,Z1529,(R (R Z3184 u58 58) u64 64),Z469⟩,⟨Z758,Z1818,Z3566,Z758⟩,⟨Z1010,Z2330,Z3987,Z1010⟩⟩,⟨⟨Z183,(R u91 Z1373 91),Z2753,Z183⟩,⟨(R u91 Z525 91),Z1550,(R u127 Z3293 127),(R u91 Z525 91)⟩,⟨Z803,(R u37 Z1915 37),Z3661,Z803⟩,⟨(R Z1072 u69 69),Z2368,Z4050,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1455,(R u127 (R u115 Z2843 115) 127),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z632,(R u127 Z1594 127),Z3352,Z632⟩,⟨Z891,(R u121 (R u107 Z2102 107) 121),Z3760,Z891⟩,⟨Z1126,(R u127 Z2418 127),Z4133,Z1126⟩⟩,⟨⟨(R u1 Z398 1),Z1506,(R u121 Z2980 121),(R u1 Z398 1)⟩,⟨Z700,Z1727,Z3434,Z700⟩,⟨(R (R (R Z942 u3 3) u27 27) u51 51),(R (R u107 Z2219 107) u123 123),Z3876,(R (R (R Z942 u3 3) u27 27) u51 51)⟩,⟨(R Z1205 u56 56),(R u121 (R u115 Z2516 115) 121),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1288,(R (R (R u115 Z2645 115) u116 116) u123 123),(R u65 Z68 65)⟩,⟨Z480,Z1534,Z3208,Z480⟩,⟨Z771,(R Z1867 u116 116),Z3610,Z771⟩,⟨(R Z1020 u116 116),Z2342,(R (R Z3995 u56 56) u120 120),(R Z1020 u116 116)⟩⟩,⟨⟨(R Z189 u67 67),(R (R u91 Z1390 91) u123 123),Z2784,(R Z189 u67 67)⟩,⟨Z546,(R (R Z1579 u27 27) u63 63),Z3317,Z546⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1936 101),Z3689,(R (R Z833 u25 25) u49 49)⟩,⟨Z1089,Z2372,(R (R Z4061 u56 56) u120 120),Z1089⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1487,(R u121 Z2933 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z651 u69 69),Z1606,Z3382,(R Z651 u69 69)⟩,⟨Z899,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3818,Z899⟩,⟨(R u7 Z1143 7),(R (R Z2458 u44 44) u64 64),Z4147,(R u7 Z1143 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1511,(R u121 Z3136 121),(R u65 Z424 65)⟩,⟨Z704,Z1750,Z3449,Z704⟩,⟨(R u115 (R u91 Z952 91) 115),(R u107 Z2250 107),(R (R Z3956 u56 56) u120 120),(R u115 (R u91 Z952 91) 115)⟩,⟨Z1219,(R u121 (R u115 Z2529 115) 121),Z1219,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1231 u120 120),Z2577,(R u65 Z21 65)⟩,⟨Z444,Z1516,(R u127 (R u121 Z3144 121) 127),Z444⟩,⟨(R u7 Z723 7),Z1755,Z3485,(R u7 Z723 7)⟩,⟨(R u52 Z983 52),(R u37 Z2278 37),Z3968,(R u52 Z983 52)⟩⟩,⟨⟨Z141,Z1330,(R u37 Z2710 37),Z141⟩,⟨Z486,Z1540,(R u127 Z3252 127),Z486⟩,⟨Z787,(R u101 Z1891 101),Z3616,Z787⟩,⟨Z1038,Z2358,Z4008,Z1038⟩⟩,⟨⟨Z287,(R u91 Z1422 91),Z2798,Z287⟩,⟨Z593,(R u91 Z1585 91),Z3326,Z593⟩,⟨(R u65 Z856 65),Z1957,Z3715,(R u65 Z856 65)⟩,⟨Z1103,Z2378,Z4073,Z1103⟩⟩,⟨⟨(R u71 Z364 71),Z1498,(R u121 Z2942 121),(R u71 Z364 71)⟩,⟨Z681,(R (R Z1632 u28 28) u64 64),Z3403,Z681⟩,⟨Z906,Z2167,Z3854,Z906⟩,⟨(R u71 Z1171 71),Z2475,(R (R Z4163 u56 56) u120 120),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1270 121),(R Z2591 u116 116),(R u1 Z37 1)⟩,⟨Z455,Z1520,(R (R (R Z3179 u58 58) u61 61) u64 64),Z455⟩,⟨(R u71 Z740 71),(R Z1762 u97 97),Z3550,(R u71 Z740 71)⟩,⟨Z999,(R u101 Z2311 101),(R (R Z3976 u56 56) u120 120),Z999⟩⟩,⟨⟨(R Z164 u3 3),Z1338,(R u101 Z2738 101),(R Z164 u3 3)⟩,⟨Z494,Z1545,(R u127 (R Z3260 u123 123) 127),Z494⟩,⟨Z798,(R u37 Z1906 37),Z3632,Z798⟩,⟨Z1058,Z2365,Z4015,Z1058⟩⟩,⟨⟨(R u7 Z304 7),Z1431,(R Z2803 u120 120),(R u7 Z304 7)⟩,⟨(R Z621 u5 5),(R u91 Z1590 91),Z3337,(R Z621 u5 5)⟩,⟨Z871,Z2055,Z3754,Z871⟩,⟨Z1121,(R (R (R Z2408 u39 39) u43 43) u63 63),Z4107,Z1121⟩⟩,⟨⟨(R u71 Z370 71),Z1503,(R u121 Z2977 121),(R u71 Z370 71)⟩,⟨Z690,Z1656,Z3428,Z690⟩,⟨Z910,(R u107 Z2205 107),Z3873,Z910⟩,⟨Z1193,Z2484,Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1277 91) 121),(R (R (R u115 Z2641 115) u116 116) u123 123),(R u65 Z63 65)⟩,⟨Z472,Z1531,Z3205,Z472⟩,⟨Z764,(R u52 Z1830 52),Z3569,Z764⟩,⟨Z1017,Z2335,Z3990,Z1017⟩⟩,⟨⟨Z185,(R u91 Z1375 91),Z2762,Z185⟩,⟨(R u107 (R u91 Z529 91) 107),Z1553,(R u127 Z3294 127),(R u107 (R u91 Z529 91) 107)⟩,⟨Z804,(R u101 Z1932 101),Z3663,Z804⟩,⟨(R Z1075 u69 69),Z2369,Z4053,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1469 u25 25) u61 61),(R u127 (R u115 Z2850 115) 127),(R u71 Z320 71)⟩,⟨Z635,(R u127 Z1595 127),Z3372,Z635⟩,⟨Z892,(R u121 (R u107 Z2106 107) 121),Z3762,Z892⟩,⟨Z1127,(R u127 (R u107 Z2420 107) 127),Z4134,Z1127⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z1507,(R u121 Z2981 121),(R (R Z410 u25 25) u41 41)⟩,⟨Z701,Z1732,Z3437,Z701⟩,⟨(R u91 Z945 91),(R (R u107 Z2220 107) u123 123),Z3878,(R u91 Z945 91)⟩,⟨Z1209,(R u121 Z2519 121),Z1209,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u60 (R u52 Z2661 52) 60),(R u65 Z69 65)⟩,⟨Z482,Z1536,Z3209,Z482⟩,⟨Z774,(R Z1868 u116 116),Z3611,Z774⟩,⟨(R Z1021 u116 116),Z2345,Z3997,(R Z1021 u116 116)⟩⟩,⟨⟨(R Z191 u67 67),(R (R u91 Z1391 91) u123 123),Z2786,(R Z191 u67 67)⟩,⟨(R (R Z569 u28 28) u44 44),(R u91 Z1580 91),Z3318,(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z3690,(R u65 Z840 65)⟩,⟨Z1097,Z2373,Z4063,Z1097⟩⟩,⟨⟨Z334,Z1494,(R u121 Z2934 121),Z334⟩,⟨Z652,(R Z1627 u28 28),Z3384,Z652⟩,⟨Z901,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3820,Z901⟩,⟨(R u71 Z1163 71),(R (R Z2460 u44 44) u64 64),(R (R Z4149 u56 56) u120 120),(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z431 65),Z1512,(R u121 Z3137 121),(R u65 Z431 65)⟩,⟨(R u7 Z710 7),Z1751,Z3452,(R u7 Z710 7)⟩,⟨(R u115 (R u91 Z958 91) 115),(R u107 Z2251 107),Z3960,(R u115 (R u91 Z958 91) 115)⟩,⟨Z1220,(R u121 Z2532 121),Z1220,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1234 u120 120),(R Z2588 u116 116),(R u65 Z22 65)⟩,⟨Z452,Z1517,(R u121 Z3149 121),Z452⟩,⟨(R u7 Z725 7),Z1758,Z3506,(R u7 Z725 7)⟩,⟨(R u52 Z986 52),(R u37 Z2291 37),Z3971,(R u52 Z986 52)⟩⟩,⟨⟨Z155,Z1335,(R (R Z2722 u49 49) u61 61),Z155⟩,⟨Z487,Z1542,(R u127 Z3257 127),Z487⟩,⟨Z788,(R u101 Z1892 101),Z3618,Z788⟩,⟨Z1041,Z2359,Z4010,Z1041⟩⟩,⟨⟨Z288,(R u91 Z1425 91),Z2799,Z288⟩,⟨Z595,(R u127 (R u91 Z1586 91) 127),Z3327,Z595⟩,⟨Z859,Z2011,Z3733,Z859⟩,⟨Z1104,Z2380,(R (R Z4075 u56 56) u120 120),Z1104⟩⟩,⟨⟨(R u71 Z366 71),Z1500,(R u121 Z2943 121),(R u71 Z366 71)⟩,⟨Z682,Z1653,Z3424,Z682⟩,⟨Z907,Z2168,Z3861,Z907⟩,⟨(R u71 Z1174 71),Z2480,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1271 121),Z2592,(R u1 Z38 1)⟩,⟨Z456,Z1527,(R (R (R Z3180 u58 58) u61 61) u64 64),Z456⟩,⟨(R u71 Z742 71),(R Z1763 u97 97),Z3563,(R u71 Z742 71)⟩,⟨Z1001,Z2325,Z3978,Z1001⟩⟩,⟨⟨Z179,Z1339,(R u101 Z2742 101),Z179⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),Z1546,(R u127 (R Z3262 u123 123) 127),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z799,(R u37 Z1910 37),Z3633,Z799⟩,⟨Z1060,Z2366,Z4019,Z1060⟩⟩,⟨⟨(R u7 Z305 7),Z1434,(R Z2805 u120 120),(R u7 Z305 7)⟩,⟨Z628,(R u91 Z1591 91),Z3339,Z628⟩,⟨Z875,(R u121 (R u107 Z2093 107) 121),Z3756,Z875⟩,⟨Z1123,(R u127 Z2411 127),(R (R Z4110 u56 56) u120 120),Z1123⟩⟩,⟨⟨Z386,Z1504,(R u121 Z2978 121),Z386⟩,⟨Z691,Z1712,Z3432,Z691⟩,⟨Z913,(R u107 Z2211 107),Z3874,Z913⟩,⟨Z1196,Z2485,Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1279 121),(R (R (R u115 Z2642 115) u116 116) u123 123),(R u65 Z64 65)⟩,⟨Z476,Z1532,Z3206,Z476⟩,⟨Z765,(R u52 Z1834 52),Z3570,Z765⟩,⟨(R Z1018 u116 116),Z2336,Z3992,(R Z1018 u116 116)⟩⟩,⟨⟨Z186,(R u91 Z1384 91),Z2771,Z186⟩,⟨(R u107 (R u91 Z535 91) 107),Z1555,(R u127 Z3300 127),(R u107 (R u91 Z535 91) 107)⟩,⟨Z807,(R u101 Z1933 101),Z3665,Z807⟩,⟨Z1076,Z2370,Z4056,Z1076⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1470 u25 25) u61 61),(R u121 Z2931 121),(R u71 Z321 71)⟩,⟨(R Z646 u69 69),(R u127 (R u91 Z1597 91) 127),Z3373,(R Z646 u69 69)⟩,⟨Z894,Z2117,Z3763,Z894⟩,⟨Z1128,(R u127 (R u107 Z2427 107) 127),(R (R Z4136 u56 56) u120 120),Z1128⟩⟩,⟨⟨(R u65 Z415 65),Z1509,(R u121 Z2982 121),(R u65 Z415 65)⟩,⟨Z702,(R Z1735 u33 33),Z3439,Z702⟩,⟨(R u115 Z947 115),(R (R u107 Z2221 107) u123 123),Z3879,(R u115 Z947 115)⟩,⟨Z1210,(R u121 Z2523 121),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u60 (R u52 Z2662 52) 60),(R u65 Z70 65)⟩,⟨Z483,Z1537,Z3210,Z483⟩,⟨Z775,(R Z1870 u116 116),Z3613,Z775⟩,⟨Z1023,Z2346,Z3999,Z1023⟩⟩,⟨⟨Z247,(R (R u91 Z1392 91) u123 123),Z2788,Z247⟩,⟨(R (R Z570 u28 28) u44 44),Z1582,Z3319,(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z3708,(R u65 Z843 65)⟩,⟨Z1098,Z2374,Z4067,Z1098⟩⟩,⟨⟨(R u7 Z340 7),Z1495,(R u121 Z2939 121),(R u7 Z340 7)⟩,⟨Z675,(R (R Z1628 u28 28) u64 64),Z3385,Z675⟩,⟨Z902,Z2164,Z3821,Z902⟩,⟨(R u71 Z1165 71),(R (R Z2461 u44 44) u64 64),Z4151,(R u71 Z1165 71)⟩⟩,⟨⟨Z436,Z1513,(R u121 Z3138 121),Z436⟩,⟨(R u7 Z716 7),Z1752,Z3454,(R u7 Z716 7)⟩,⟨(R u115 (R u91 Z961 91) 115),(R u107 Z2254 107),Z3961,(R u115 (R u91 Z961 91) 115)⟩,⟨Z1222,Z2541,Z1222,Z1222⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2331718 ok2331718)
