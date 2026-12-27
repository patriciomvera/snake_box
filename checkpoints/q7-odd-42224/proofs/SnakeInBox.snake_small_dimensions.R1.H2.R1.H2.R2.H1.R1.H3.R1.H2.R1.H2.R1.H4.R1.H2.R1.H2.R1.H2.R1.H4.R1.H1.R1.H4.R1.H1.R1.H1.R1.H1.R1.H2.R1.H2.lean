import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (lf 125905692565637) (lf 35738356211743) (lf 1859683)) (node (node (lf 3288473609) (lf 3211615) (lf 3288473609) (lf 3288473609)) (lf 90671650296583557193433100) (lf 125907840344261) (lf 128108541542600)) (node (node (lf 12416393367) (lf 102265050841116) (lf 12416393367) (lf 12416393367)) (lf 3557187603) (lf 5839167571) (lf 2056439)) (node (node (lf 53330676293657) (lf 126456320278586) (lf 53330676293657) (lf 53330676293657)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3440941) (lf 11074084997) (lf 11074084997)) (lf 100617059360931) (lf 140200686117039) (lf 59930430971941)) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (lf 6936768500368374268044) (lf 15436792007) (lf 16040943787)) (node (node (lf 120409073901723) (lf 109962437656616) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136125476) (lf 14832804051) (lf 8523800679)) (node (node (lf 106113677861009) (lf 125357748158536) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311931) (lf 121510733455517) (lf 141304358772929))) (node (node (node (lf 92919001325701) (lf 3440955) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 1441187619047702560) (lf 57731273482279)) (node (node (lf 14295670941) (lf 3219847) (lf 14295670941) (lf 14295670941)) (lf 16040468655) (lf 1044949476249731208) (lf 139104127639725)) (node (node (lf 14832345243) (lf 123156845821996) (lf 14832345243) (lf 14832345243)) (lf 11437512784544503578646) (lf 1108007568553853078) (lf 8389615707)) (node (node (lf 15235113123) (lf 138552827412566) (lf 15235113123) (lf 15235113123)) (lf 68723570745373) (lf 1826911) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 3260743) (lf 95118293049477) (lf 95118293049477)) (lf 96218878664867) (lf 141300197630113) (lf 1908841)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 11215841098488869093392) (lf 15906513101) (lf 131407411994799)) (node (node (lf 12819112095) (lf 102266795671606) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 1794139) (lf 1711436586065690716)) (node (lf 55528894275589) (lf 139101174472877) (lf 1843297) (lf 3227927)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 34638576148527) (lf 6913024035)) (node (node (lf 11879456905) (lf 3342687) (lf 11879456905) (lf 11879456905)) (lf 103915728511147) (lf 125907571875973) (lf 7449976939)) (node (node (lf 828750302635278472) (lf 117658213859356) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959840803) (lf 14430150867) (lf 2056419)) (node (node (lf 88521357631641) (lf 109964048269376) (lf 88521357631641) (lf 88521357631641)) (lf 103916399583387) (lf 68725987057741) (lf 141304358887615))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (lf 1035923583082487970) (lf 140200551866551) (lf 13134550210374361710628)) (node (node (lf 14295441555) (lf 3342703) (lf 14295441555) (lf 14295441555)) (lf 8707709974640019669132) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 169328817643556) (lf 1761367) (lf 7986667575)) (node (node (lf 7084274890716363292816) (lf 139651399532616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064438813) (lf 123709890928797) (lf 141304291655872))) (node (node (node (lf 110511187435657) (lf 3244349) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 106115691421881) (lf 108203214755541699262988326)) (node (node (lf 954862087519223940) (lf 3441021) (lf 954862087519223940) (lf 954862087519223940)) (lf 12819226791) (lf 181426532859980) (lf 139104127393965)) (node (node (lf 8117414157133615939724) (lf 100067638165556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015642841255) (lf 794711) (lf 8523833403)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 123710025195735) (lf 3514795))) (node (node (node (lf 918828891648401540) (lf 3244363) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167038635) (lf 9445602264933595480224) (lf 7047274569)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 15906611405) (lf 139654017663150)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 6107586587) (lf 1711436585126035516)) (node (lf 125905424130211) (lf 139100905971869) (lf 6510321697) (lf 3195163)))) (node (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (lf 10846928735012546469922) (lf 69823216705567) (lf 15772475619)) (node (node (lf 14027202705) (lf 3424613) (lf 14027202705) (lf 14027202705)) (lf 103915460059277) (lf 1026932878649892996) (lf 8255299691)) (node (node (lf 50031738724379) (lf 1277980) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 14430134419) (lf 1859763)) (node (node (lf 123705863954585) (lf 125357211287616) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150620029082) (lf 51132995575837) (lf 9445881521099734106334))) (node (node (node (lf 13745036271621) (lf 3522869) (lf 13745036271621) (lf 13745036271621)) (lf 57727112241189) (lf 140200551833759) (lf 125909316706469)) (node (node (lf 10537345157) (lf 3252619) (lf 10537345157) (lf 10537345157)) (lf 4228259887) (lf 128107132035269) (lf 68726792429613)) (node (node (lf 51129237069837) (lf 139649252048936) (lf 51129237069837) (lf 51129237069837)) (lf 12685058213) (lf 6376054807) (lf 16577781975)) (node (node (lf 2886000675) (lf 126458065109076) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 139103053717709) (lf 3195139))) (node (node (node (lf 900803498022609028) (lf 3440961) (lf 900803498022609028) (lf 900803498022609028)) (lf 8560118009301034107016) (lf 106115691389089) (lf 131407143526567)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 15705260236) (lf 1135037413930401964)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (lf 9076653869361651925158) (lf 794709) (lf 16980598971)) (node (node (lf 24741763391493) (lf 139653278580836) (lf 24741763391493) (lf 24741763391493)) (lf 139100906021045) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 148437157003280) (lf 3211601) (lf 148437157003280) (lf 148437157003280)) (lf 837765199746654370) (lf 55531042054213) (lf 7047258153)) (node (node (lf 963870386419851410) (lf 125354526933016) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751733905) (lf 1513262256791060552) (lf 974899)) (node (node (lf 8191210140627843104918) (lf 138550679928886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 14832853147) (lf 1153060609606910140)) (node (lf 99517413531813) (lf 9298010295745849426076) (lf 141302345474257) (lf 3375389)))) (node (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 127004935774371) (lf 140200686117051) (lf 1876069)) (node (node (lf 1269907) (lf 3457383) (lf 1269907) (lf 1269907)) (lf 130304812916909) (lf 179226167279687) (lf 16846266603)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 12550824099) (lf 6241820755) (lf 1040503)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 123709890978005) (lf 9445881518900173848766))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 9371806279240076607646) (lf 1044961022799544484)) (node (node (lf 14295441541) (lf 3449251) (lf 14295441541) (lf 14295441541)) (lf 7449468967) (lf 1044949476249747652) (lf 13429720636300764741676)) (node (node (lf 10805813403) (lf 105564659515436) (lf 10805813403) (lf 10805813403)) (lf 34638307581975) (lf 1108007568553951430) (lf 25233899624)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 8265136760400524181660) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 3178821) (lf 42333143965709) (lf 42333143965709)) (lf 58827831877675) (lf 141300197728441) (lf 8781695141208057757862)) (node (node (lf 10256632915856673923090) (lf 3539327) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 35737416605737) (lf 7315628109) (lf 69826438291503)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 9076653868811560468630) (lf 794697) (lf 16846250171)) (node (node (lf 55528088969221) (lf 2064508) (lf 55528088969221) (lf 55528088969221)) (lf 106115557138605) (lf 140202699579551) (lf 3293455))) (node (node (node (lf 11678236816) (lf 3473749) (lf 11678236816) (lf 11678236816)) (lf 59926672416811) (lf 55530505150469) (lf 128108608659657)) (node (node (lf 1677910025) (lf 92369446043676) (lf 1677910025) (lf 1677910025)) (lf 1466419) (lf 123159329734856) (lf 811091)) (node (node (lf 35736342732825) (lf 116560715481146) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 14698569883) (lf 2089087)) (node (lf 125906229469349) (lf 35738356244527) (lf 1153045214564941984) (lf 3490077))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 69823350956087) (lf 6913040483)) (node (node (lf 3288604689) (lf 3244383) (lf 3288604689) (lf 3288604689)) (lf 90673421238057828838834188) (lf 112713432342661) (lf 128108541542568)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 6107603027) (lf 2023651)) (node (node (lf 53330676293649) (lf 1523770) (lf 53330676293649) (lf 53330676293649)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3457325) (lf 13221568645) (lf 13221568645)) (lf 127005875298467) (lf 140200686117023) (lf 59930162274341)) (node (node (lf 14161240211) (lf 3211631) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486564) (lf 1646665) (lf 15772442795)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 169328817643570) (lf 14295916741) (lf 8523800663)) (node (node (lf 123705863905425) (lf 126457259802696) (lf 123705863905425) (lf 123705863905425)) (lf 33539064504365) (lf 139103053766813) (lf 141304224555201))) (node (node (node (lf 110511187370117) (lf 3522875) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 11806208975238779502624) (lf 61029942616103)) (node (node (lf 14295670917) (lf 3375485) (lf 14295670917) (lf 14295670917)) (lf 11745452199) (lf 745549) (lf 139104127590605)) (node (node (lf 10805813389) (lf 125355869110316) (lf 10805813389) (lf 10805813389)) (lf 11437512780695877238806) (lf 6510272597) (lf 8389615675)) (node (node (lf 8338730055520019054755) (lf 125359358771296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714816837451367415836) (lf 69825498701911) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 3342663) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 7121298999747529801888) (lf 7047274597)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 11215908654132681342992) (lf 14832738501) (lf 140203773452463)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 6376104027) (lf 1711436586065690684)) (node (lf 88255274378863047984037892) (lf 139101174472861) (lf 6510338141) (lf 3277079)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 34638576148511) (lf 15504023779)) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (lf 97318390292621) (lf 125908377247941) (lf 8255283307)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 14698586323) (lf 2056403)) (node (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 53332555702301) (lf 141304358756543))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (lf 1035927981531660455) (lf 140200551866543) (lf 13134568224772871192612)) (node (node (lf 12147990675) (lf 3482023) (lf 12147990675) (lf 12147990675)) (lf 8707709976289488437388) (lf 128106595147973) (lf 59930565189677)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685058227) (lf 5839151175) (lf 17114783975)) (node (node (lf 8265006124671624773776) (lf 117661971955796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 139103322218701) (lf 141304157438144))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 106115691421873) (lf 108203214782563847118569510)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 1794253) (lf 1135037413930598604)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 100617327796375) (lf 712777) (lf 17114833147)) (node (node (lf 29140078338083) (lf 139653010145376) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472891) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 918828892453707908) (lf 3260747) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816082649251) (lf 9445602264933327044768) (lf 7047274537)) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 14832738445) (lf 139654017630382)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 14967087323) (lf 139105067180253)) (node (lf 99517413499043) (lf 139100905906333) (lf 123710025212113) (lf 3244315)))) (node (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253730) (lf 106115691405495) (lf 15504007331)) (node (node (lf 7674638256168252833928) (lf 3457381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125901) (lf 1026937276964839556) (lf 7449960491)) (node (node (lf 10404224882845128286226) (lf 138548935098396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550856883) (lf 14698569875) (lf 1728691)) (node (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (lf 9224227824150619963546) (lf 68725718556701) (lf 9445881521099734106302))) (node (node (node (lf 22541129293829) (lf 3359031) (lf 22541129293829) (lf 22541129293829)) (lf 57727649128487) (lf 7084410014100092207262) (lf 130307766132933)) (node (node (lf 12147990681) (lf 3375481) (lf 12147990681) (lf 12147990681)) (lf 7449485359) (lf 114912455598217) (lf 59930162339885)) (node (node (lf 51131384569883) (lf 98967589650476) (lf 51131384569883) (lf 51131384569883)) (lf 846777897163571364) (lf 5839052823) (lf 16577781943)) (node (node (lf 11208532131) (lf 1736788) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 121510330736797) (lf 3219847))) (node (node (node (lf 900812294115631236) (lf 3506497) (lf 900812294115631236) (lf 900812294115631236)) (lf 1400875) (lf 141300197744825) (lf 131407143297191)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 9076653869361651925142) (lf 696393) (lf 17114816747)) (node (node (lf 55528357437477) (lf 1884262) (lf 55528357437477) (lf 55528357437477)) (lf 103916399599773) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 1302673) (lf 3195219) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 55530236715013) (lf 57731139051561)) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (lf 797232803100295312) (lf 123709085556937) (lf 1007715)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (lf 864792845495894168) (lf 14967070931) (lf 1153060609606779068)) (node (lf 95119098552453) (lf 9298023808193998979228) (lf 123709890896033) (lf 3391773)))) (node (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 106115691372719) (lf 59930430972003)) (node (node (lf 1466515) (lf 3539303) (lf 1466515) (lf 1466515)) (lf 130304812884133) (lf 127008023060679) (lf 15906726059)) (node (node (lf 102814874558611) (lf 100066832859176) (lf 102814874558611) (lf 102814874558611)) (lf 12550824083) (lf 5704933445) (lf 974951)) (node (node (lf 106113677893777) (lf 116561655005256) (lf 106113677893777) (lf 106113677893777)) (lf 35738222026805) (lf 139103322218715) (lf 9408965512754617893054))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929608) (lf 1581121) (lf 1062975421309026468)) (node (node (lf 14295670937) (lf 3473785) (lf 14295670937) (lf 14295670937)) (lf 11879702699) (lf 936859236700815496) (lf 13429788191944845393964)) (node (node (lf 88521223397517) (lf 109962706092076) (lf 88521223397517) (lf 88521223397517)) (lf 65424633159703) (lf 999917328870719638) (lf 2056315)) (node (node (lf 12013854883) (lf 125358687682646) (lf 12013854883) (lf 12013854883)) (lf 33538661785629) (lf 9298167940976811344028) (lf 3293443))) (node (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (lf 10994520702001000833058) (lf 106115557105825) (lf 9076843046387410583718)) (node (node (lf 10256777031044749778962) (lf 85772107743256) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 26941055115281) (lf 100344827939109294114897932) (lf 1648378493627318318)) (node (node (lf 6375858207) (lf 1474612) (lf 6375858207) (lf 6375858207)) (lf 106115288719541) (lf 6510157849) (lf 16846119099)) (node (node (lf 29140078338053) (lf 2080894) (lf 29140078338053) (lf 29140078338053)) (lf 106115557138589) (lf 1008928926708973726) (lf 3326223))) (node (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (lf 59926403964965) (lf 55531042021381) (lf 128108608659625)) (node (node (lf 1261025489527685128) (lf 94568469331996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3691421747) (lf 114912656949392) (lf 811059)) (node (node (lf 35736342732817) (lf 117660227125306) (lf 35736342732817) (lf 35736342732817)) (lf 33539064422427) (lf 16846119067) (lf 14093884496544902529118)) (node (lf 125905424130181) (lf 35738356244511) (lf 9445746397716005126304) (lf 3522845))))) (node (node (node (node (node (lf 141839281831940) (lf 3260711) (lf 141839281831940) (lf 141839281831940)) (lf 6641602578041397330052) (lf 69823350956079) (lf 7181475939)) (node (node (lf 5436088337) (lf 3277151) (lf 5436088337) (lf 5436088337)) (lf 90673421238059478307602444) (lf 125908377215173) (lf 128108541313192)) (node (node (lf 12416458905) (lf 109961632350236) (lf 12416458905) (lf 12416458905)) (lf 3691405347) (lf 5704933395) (lf 2023635)) (node (node (lf 87046200935750735069642768) (lf 138550948364346) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559979) (lf 68725718605853) (lf 115457101795695841518534718))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (lf 127005875364007) (lf 105015911309487) (lf 13134568226422340206660)) (node (node (lf 10537345171) (lf 3285391) (lf 10537345171) (lf 10537345171)) (lf 8707655931444491223180) (lf 4899528773) (lf 9224444023324234498218)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 169328347856932) (lf 14832804037) (lf 8523800631)) (node (node (lf 123708011454617) (lf 1638472) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 123709890928845) (lf 141304291885280))) (node (node (node (lf 110512261111941) (lf 3178813) (lf 110512261111941) (lf 110512261111941)) (lf 128104984289445) (lf 1441187619047604256) (lf 108203214782563847118798918)) (node (node (lf 810733705035399300) (lf 3391869) (lf 810733705035399300) (lf 810733705035399300)) (lf 12819226795) (lf 876621) (lf 139104127590573)) (node (node (lf 14832607389) (lf 1409068) (lf 14832607389) (lf 14832607389)) (lf 11437512784544503480342) (lf 712789) (lf 8523833451)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 69825498701855) (lf 3482023))) (node (node (node (lf 774704907479523460) (lf 3162443) (lf 774704907479523460) (lf 774704907479523460)) (lf 102815948431523) (lf 9445602264933595545776) (lf 57731273498697)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526761) (lf 15906480325) (lf 139654017663206)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 6241869907) (lf 1711436586065559612)) (node (lf 95119098552483) (lf 103915996946589) (lf 53332690051105) (lf 3293463)))) (node (node (node (node (lf 10872832132) (lf 3408169) (lf 10872832132) (lf 10872832132)) (lf 56628540153895) (lf 69823216705591) (lf 15772459235)) (node (node (lf 11879587985) (lf 3375461) (lf 11879587985) (lf 11879587985)) (lf 130304007577771) (lf 125908377182341) (lf 7315742763)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 12550840499) (lf 14295916691) (lf 2056371)) (node (node (lf 123705863954589) (lf 117660629778496) (lf 123705863954589) (lf 123705863954589)) (lf 7010609527555859234970) (lf 68725987057693) (lf 140204578693311))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 140200551866527) (lf 13134568226422339960868)) (node (node (lf 14295474323) (lf 3359091) (lf 14295474323) (lf 14295474323)) (lf 3288719403) (lf 110514274869385) (lf 68726792478765)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 12685090997) (lf 5839151127) (lf 17114783959)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 123709890863261) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 106115691421857) (lf 131407277777095)) (node (node (lf 30238247673875) (lf 3506557) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 1925325) (lf 1135037413930598572)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (lf 105015642742935) (lf 712729) (lf 16980599019)) (node (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 123710025195679) (lf 3383707))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 9445602263833815416992) (lf 57731273269289)) (node (node (lf 819742003801809042) (lf 117657945423896) (lf 819742003801809042) (lf 819742003801809042)) (lf 97318390276241) (lf 15906480269) (lf 1007735)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 14832853203) (lf 139104127525053)) (node (lf 125905692565667) (lf 7084401006900703232156) (lf 123710025212065) (lf 3277083)))) (node (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (lf 96218610196643) (lf 106115691405487) (lf 15772442787)) (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 103915728511141) (lf 1630279) (lf 16040960235)) (node (node (lf 10404368998033204142098) (lf 139648446742556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282388643) (lf 981902380739747986) (lf 1126035161941164210)) (node (node (lf 88521223381137) (lf 1572928) (lf 88521223381137) (lf 88521223381137)) (lf 9224218816401005428890) (lf 68725718491165) (lf 9445881521099733975230))) (node (node (node (lf 40133315338245) (lf 3408183) (lf 40133315338245) (lf 40133315338245)) (lf 57727649128485) (lf 9371810785588751483038) (lf 1062977070778040516)) (node (node (lf 14295474329) (lf 3408249) (lf 14295474329) (lf 14295474329)) (lf 3154468903) (lf 128106595131529) (lf 68726792233005)) (node (node (lf 10478020867438799962124) (lf 100067101294636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1499191) (lf 52232641372183) (lf 16577650871)) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (lf 35738221912093) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 1155085) (lf 3522881) (lf 1155085) (lf 1155085)) (lf 32438747504683) (lf 141300197744817) (lf 9076870068535266394310)) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 6241755205) (lf 1957999)) (node (node (lf 6375596059) (lf 123157382692916) (lf 6375596059) (lf 6375596059)) (lf 9076626847213796245654) (lf 5704851481) (lf 17114816731)) (node (node (lf 29139809902597) (lf 138553901154406) (lf 29139809902597) (lf 29139809902597)) (lf 139100906021037) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 55531042086981) (lf 7047028777)) (node (node (lf 18143619768329) (lf 138548666662936) (lf 18143619768329) (lf 18143619768329)) (lf 864788446912544912) (lf 123709085556881) (lf 1007699)) (node (node (lf 35736342749213) (lf 105565599039546) (lf 35736342749213) (lf 35736342749213)) (lf 864792845361676440) (lf 16846151899) (lf 1139548160517701820)) (node (lf 125905692598437) (lf 1564735) (lf 1153045214564942032) (lf 3440925)))) (node (node (node (node (lf 9592613182895642705925) (lf 3375405) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 127005338443943) (lf 106115691372703) (lf 59930162520133)) (node (node (lf 1728659) (lf 3228009) (lf 1728659) (lf 1728659)) (lf 130303739076749) (lf 14362935495) (lf 16040943843)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 6241820741) (lf 974935)) (node (node (lf 123705863938193) (lf 117661166649416) (lf 123705863938193) (lf 123705863938193)) (lf 35738222026797) (lf 123709890977949) (lf 141304359002337))) (node (node (node (lf 9740205143287027277828) (lf 3359035) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10920940892388331913224) (lf 11806208975238779502624) (lf 1062977070777794724)) (node (node (lf 12147990661) (lf 3539321) (lf 12147990661) (lf 12147990661)) (lf 11879702695) (lf 1044945627757707400) (lf 139104127639781)) (node (node (lf 10537361549) (lf 116559775957036) (lf 10537361549) (lf 10537361549)) (lf 11437260579116744491030) (lf 1108007568553951382) (lf 8523849851)) (node (node (lf 15235080355) (lf 126458199326806) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 106115288670369) (lf 9076870068535266164902)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605713) (lf 14027432133) (lf 1648386740300103726)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 101717107974313) (lf 794649) (lf 2072701)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 1144037465621479582) (lf 3490065))) (node (node (node (lf 2214731789) (lf 3277149) (lf 2214731789) (lf 2214731789)) (lf 59926672416805) (lf 11953868503918762827780) (lf 128108608430249)) (node (node (lf 10805780631) (lf 98966515908636) (lf 10805780631) (lf 10805780631)) (lf 3959857203) (lf 123159329734800) (lf 679987)) (node (node (lf 53330676293661) (lf 123157785346106) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 9224371956933029675162) (lf 14093884496544902529086)) (node (lf 99517413499013) (lf 69823350956091) (lf 1153045214564843680) (lf 3178785))))) (node (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 69823350956063) (lf 7181492323)) (node (node (lf 82209907429036952849055752) (lf 3318163) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390292645) (lf 117111478853765) (lf 128108407095464)) (node (node (lf 12416393353) (lf 116558702215196) (lf 12416393353) (lf 12416393353)) (lf 3691405331) (lf 12470404365078758055954) (lf 2023603)) (node (node (lf 87046201075363972919787536) (lf 139650460008506) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 138001528627387) (lf 53332555767837) (lf 141304358887647))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (lf 819750800968704162) (lf 105015911309471) (lf 13134568226422340206628)) (node (node (lf 12147957907) (lf 3309935) (lf 12147957907) (lf 12147957907)) (lf 8707709976289488486540) (lf 40136939708425) (lf 1941613)) (node (node (lf 981871590655615122) (lf 123156577386536) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387141674136125476) (lf 120960574963908) (lf 7986798647)) (node (node (lf 123708011454609) (lf 138551887888456) (lf 123708011454609) (lf 123708011454609)) (lf 68723570860085) (lf 139103322218709) (lf 141304291885248))) (node (node (node (lf 92919001391241) (lf 3195197) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 1441187618913386528) (lf 108203214782563847118798886)) (node (node (lf 954862087250788484) (lf 3416479) (lf 954862087250788484) (lf 954862087250788484)) (lf 16040452267) (lf 876635) (lf 130307497500845)) (node (node (lf 121508719730829) (lf 138550008840236) (lf 121508719730829) (lf 121508719730829)) (lf 93696104730988573316399126) (lf 6510272585) (lf 8523833435)) (node (node (lf 24741763391523) (lf 1835104) (lf 24741763391523) (lf 24741763391523)) (lf 106115557187757) (lf 12913153249393756520478) (lf 3490053))) (node (node (node (lf 918820095555379332) (lf 3195211) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 9445602264933595545760) (lf 57731273498665)) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 13758931085) (lf 131407344877742)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 6241869851) (lf 14020088513050138345532)) (node (lf 99517145063587) (lf 139100905971885) (lf 6510338081) (lf 3522841)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 69823216705583) (lf 15369789603)) (node (node (lf 14027071633) (lf 3391845) (lf 14027071633) (lf 14027071633)) (lf 95119232770189) (lf 954875284611965060) (lf 7449960547)) (node (node (lf 32437539397651) (lf 126454307012636) (lf 32437539397651) (lf 32437539397651)) (lf 12148170915) (lf 14698602707) (lf 1859795)) (node (node (lf 106113677910169) (lf 123158187999296) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150620029098) (lf 68725718556749) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 140200551833775) (lf 130307497681093)) (node (node (lf 14295670931) (lf 3391859) (lf 14295670931) (lf 14295670931)) (lf 3288719399) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 51129505521691) (lf 138549740404776) (lf 51129505521691) (lf 51129505521691)) (lf 12416622757) (lf 6376054855) (lf 17114783927)) (node (node (lf 3422855203) (lf 125358553464916) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 139103322218653) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 3408193) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560118009301034123400) (lf 106115691389105) (lf 131407143526599)) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 1925339) (lf 1067481769849749676)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 7010591510958326464662) (lf 6510256201) (lf 16980599003)) (node (node (lf 29140078370853) (lf 1867876) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 140202833862871) (lf 3227913))) (node (node (node (lf 385041) (lf 3457357) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 1613893) (lf 7047258185)) (node (node (lf 963857191877664914) (lf 123155503644696) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751766673) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 14966841503) (lf 1490998) (lf 14966841503) (lf 14966841503)) (lf 864792845495992472) (lf 16846135515) (lf 1153060609606910172)) (node (lf 125906229436579) (lf 9298023808194401632412) (lf 141302345490641) (lf 3326235)))) (node (node (node (node (lf 2483134469) (lf 3260715) (lf 2483134469) (lf 2483134469)) (lf 100616656707747) (lf 106115691405471) (lf 1053968771944571042)) (node (node (lf 1237139) (lf 3359079) (lf 1237139) (lf 1237139)) (lf 130304007577765) (lf 56630687899719) (lf 15906726115)) (node (node (lf 10404369013426501148690) (lf 94569274638376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282388627) (lf 1744981) (lf 2023543)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 9224227823600260169882) (lf 105180088500219139439820828) (lf 9445881521099197104318))) (node (node (node (lf 22541666164741) (lf 3424567) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929636) (lf 9371810785588483047582) (lf 1062977070778040484)) (node (node (lf 12147957893) (lf 3424633) (lf 12147957893) (lf 12147957893)) (lf 7449468971) (lf 128107132035209) (lf 13429788191944845590604)) (node (node (lf 10478164998020239958028) (lf 102266124582956) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 30239992635415) (lf 122609976631495) (lf 1144050110474928310)) (node (node (lf 15235063971) (lf 139652204838996) (lf 15235063971) (lf 15235063971)) (lf 68723839311917) (lf 139103053652125) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 3547567) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 106115557171361) (lf 9076870068535266394278)) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 7315497029) (lf 69826438324327)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (lf 9076653869361651826838) (lf 696345) (lf 17114816699)) (node (node (lf 55528894308389) (lf 139653412798566) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 46734412128261) (lf 13282128667113555558440)) (node (node (lf 2214797335) (lf 139648178307096) (lf 2214797335) (lf 2214797335)) (lf 864788446912512144) (lf 123709085524113) (lf 1007667)) (node (node (lf 53330676293663) (lf 109963645616186) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 14967070875) (lf 1153060608667254972)) (node (lf 99517145063557) (lf 35738356244535) (lf 1013431976714698912) (lf 3473693)))) (node (node (node (node (lf 1122437) (lf 3391789) (lf 1122437) (lf 1122437)) (lf 127005875314855) (lf 140200686117047) (lf 59930162520101)) (node (node (lf 10403111059) (lf 3178861) (lf 10403111059) (lf 10403111059)) (lf 130304812884109) (lf 15436677319) (lf 16846282987)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 1387141674136125476) (lf 1531274456545771588) (lf 974903)) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 139103053766869) (lf 141304359002305))) (node (node (node (lf 92918464454789) (lf 3391803) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 1441187619047702576) (lf 1892455)) (node (node (lf 14295474309) (lf 3187075) (lf 14295474309) (lf 14295474309)) (lf 12819243183) (lf 1044949476249747592) (lf 130307900350637)) (node (node (lf 12684861595) (lf 117659287601196) (lf 12684861595) (lf 12684861595)) (lf 11437512784544503578662) (lf 1108003719927611542) (lf 8389615723)) (node (node (lf 12013887651) (lf 1753174) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3227975) (lf 95118293082253) (lf 95118293082253)) (lf 10994736881380318601250) (lf 141300197695665) (lf 9076870067985174806694)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 35737416572945) (lf 14832771277) (lf 140203773485287)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 101717107974297) (lf 598041) (lf 68727732019293)) (node (lf 55528357404677) (lf 106115557073053) (lf 1144036915530088606) (lf 3211543))) (node (node (node (lf 2214731785) (lf 3162463) (lf 2214731785) (lf 2214731785)) (lf 59927477755949) (lf 117111747322053) (lf 128108474212521)) (node (node (lf 10268893321) (lf 100066027552796) (lf 10268893321) (lf 10268893321)) (lf 3557187619) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 35736342700049) (lf 125356808634426) (lf 35736342700049) (lf 35736342700049)) (lf 67623924883483) (lf 1810525) (lf 14093884496544902398014)) (node (lf 125906229502117) (lf 35738356211759) (lf 1153045214430625952) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc018803315560cec19c82070196020403f8035002200bc00780030002036c3ef87e10fc61ecc3db87b9102a220c402886104b60974263821309320dfc1bd86070d26141c21e884d109e1f343e0889711a21fcc32281370afe164c2c385c70f0a2b5455d8917125224644978ad312612b5646f88f111c223d447b8ad387ce1b143a5877495772aec540887295771984558c24d155b0dac4ad4a819502255c0fa893295032acc0f889428a0f141c48f89171252237448c83d90c8207fc3f8c333014e2a02283c7f10a0e2ac23f8c57f0b26161c55d4507952204dc3f887cd112e1914330824d0a0e21ca548c36b06da2532283c24f0a0e253417589328a0f154455b44c384a601b401880330216000428380db09860e641e083bb076a0ea45568545102e23ac47388e111ca0d9c1868a90956323a455888f084b301bc0018815098e0962556c92f123224743a8830d072922de18683328d6f25fc559894a8987032c103806d00de00c40198aab06720cdc000850701b6130c19d808100fe00d40098011005e000c35b843d109e21443e087c30fe6207c41488b7026e0a1418f85670d1a096426487b310ca20043d78213113e2ab4568c6630e712b1628086fe955b1a9c5628aad11d223ac47888dd11c2121433f81f90c792ab64d2881d12b521ce4a781f913411ade065820700da01bc018803315560ce419b80010a0e036c261833b010201fc01a8013002a0044017800f000621cc18f8aad105220ac416886510ce1f043e187c50f5e1ecc45a87f51042224c44f8801026e0a14109868d0d6e2b3e30186630c511ade31f8529040e032c56286b711d223ac47888dd090a19fc25084bc9597121431a870f0a4d1ade35b858d125a2b2c330873895972b2c566c36d13292b2e262824d03d20424563898b159302a40064ac7834a271a562c5930d6d21ce03680310002141c43980da95870a143158ac1904222e44484abf8f3a263a55dcabb157e253448c895506da2ae255fc641156e24844c489a71342267c1ee81f90f460ccc3868772956b2ad408444c5898a0422439c54511e6205e4ad858b817626ca262c991034a270a261c08100fe00cc01a803100de01b40098011005e000c00084c3098a162c1d4811704be1fb445288168b172afc3e0884f087a162c18f882b0f861fd44108872957f1fcc40f8873826e1364142458b90e60a1441187c50fee04dc2c5859111e6256c3208abd817626b455c898a957723a447888dd156319fc5584ab9834a0422439c6b30a8a2aea283c06d00de00c40198aab066e020403f80130022000c00087df0fc61ecc3dc87e9102a219c439880504262ab4263811704b20dfc1d4806d00de00c40198aab0672081c040807f006a004c008802f0a0e04dc3f987f70f821f144278823087a0a143598ab90aa22aee4d2895b103a23ca55cc20701962694479895b156f19040848ab51566273a55ac91f034a249a40ec0bb135e2acc491464186d20dac48f450780da01bc018803315560cdc19d80810026004400084d90b220a1440e881f0f9a1f0445688b50c8214b42834ab191ce23c446e88e106ce2ac2559c67f06d62ac60fc824c955f149c05d848512ad190637f86410e71131e263811104bd096643387e900da000408b825909912ab61dd831f10561f0c3fa8821026e0a1426c85670d1a1322555c0030002036410887e3114a2012554c6bd14dd28b61fb8a2c954f28a44054aa582d2049a551c40d0efd2a8603884c90fa623044334a9f86a20d540b580ee953b1dc43b986c1142d2a6e2da877295331d2c3b84a978a1214fa54ac0af001929ae53588d090771f2c41d4a9391a62342548c333151f02bc0fb4a8d8ea21c52545c8b9116d2a26286800c950f182c33d8656950b28bc4594a8386222a06187800c94ff059404f80ec94fb07bc101800c94f702bc53cc0c3001929de2e0877a94eb0c5c0064a738a1214f2538c5b50ee920de45c883694df1b0c2684a6d841a191a535c8d3109929a62d6859d09a1299e2a6899c94cb1f2c4184a638a1214e2530c5451339297631c8a5d0c6d297e2c9876494bb13942474a5b834601e252cc8ad0dfd295e39386470df60d0a52ac05f05551f6e43187bf80e21efc3ed4a53831e068403c4a51839e0c82527c3bd149b07741904a4b8326069c03c4a498f9622f2523c1d70641291650488c894870bf41914a4185560a9c0da8274947f16642d284d0947b28e42204a3b918e213a51cc84f146f231c4624a35945222ca519c5130e2928c64468a2f91a6225a516c72705b2083421e833f14572134514c8d31065289e2208a25916e22e44284a23800a01c43d888c10fa51ed600287b70f6928863138a1f905a2876455889294370bec1914a198f96215250bc59f142b16c42684a13918e21d2508c07300ea10ca507c00509921ed44588868941b0f743b84a0b899e16f2504c7c31055281e3a18762940b1d8c501c739140323144ffc8c7116927f645a89fb918e20a24fcc7530eaa13424fbc19d031a01e24fac3df033e11a20fbc1e703ee00324f9c1b5001927c6053800c93df27bc2a48559133927be4dc854b133d27b62a489eb8aba23b24f4c9ab0a9226b24f3c9e7137226b42a58527090a267a4f3c5490ab226744d589e5890a149a4f1c9cf0cc6274a4f0c33313bf029c05b81e70019) (ReplayFast.packedGroup 6 0x3410b821908b6258c4c9871f0c06198c56186290d62223444889970f9a1f0c1e88833104225d414087e586060df419f445b86d6116a12dc3c10d62164c12d82848f7b0dac0fc8a8306662acc1b5867f03f2094415e82f508b7116c08447af861e0cca320c36b017613142e6c551135d04ce099828686ff201c06d87bd0fc90dee25f84bd09ba124a19dc60f13e10ce63078ac8850f00cc496425b826e208c45587f6826704cc036806f006200cc55583370672081c065808100fe01ec0098011005e003c1bd828711e6004c03f808100da01bc018803315560ce419b89310676081c01a8015005e0dfc4d2825b0cc219f44e986030c52223c3e088b515a1096e556825a8b231cb429e425b849a096c4ef893286ff00d44d2837f0cfe273a261c85514921ce21bfc02f040e004c03f808100da01bc018803315560ce419b893115022ac2143c03111e600bc0088015002601ec0188035006601fc065810b040e01b40378aab001e020419c833702660dec1bf84c3064a20ac41687c30f8a1fd4449828713490a56330867d0c52180c4c94287959a0a1c330867d0c52180c4e94287849a093c439893903ca0a1c1728295001a01e42c880a913151646084819102c2026c4c7838d0b0e25d41d28136898700bc008801300f600c401a803300fe032c103806d00de2aac007808106720cdc099837b06fe0c94415882f0f861f243fa887b1322003c017807b006a032c283810b00fe00c403680150022000440e867f09860db449c81f504960b9403c85cd0a3e04dc2a28569074a036c08b85018fbe13f646087e8898719fc126824f03ea21cc49c437f86fe237c473881311c10dfe1bf87ae86f70dec26183b5087a0a0442788c7103d0dee1dd831f05020dec41544c391e6256c54884c303ce27c2261c24710e626521bdc8b9104104ce036806f006200cc55583370672020403f801309860dec2c888dd0a0224c448c80bb09860dec2c88501006601bc27e8013002a000c09989228a0300cc01888dd122e01bc27e806d15560cdc0098015001e000c32085011231190632081eb13e11646018859111e5204e17581f106ce091a2c8c06f0066130c1bd806d00622aac19b8339010201fc0098591102624c440b481380de00cc27e820700260054017800f00061ebc280c325105a1f1444985008fe3251417589948f5f2a4435d875f05d6091c0f881e5159225423afc94d0176262a35dc933017624f22c8c06f0066130c1bd84fd00da00c45558337040e032c03d8013002a00bc0018591064a0dfc099c1330a0318a4315868d04ba20543d988010cc6084a12dc1f112b504ce261806d00de00c40198aab0672020403f80150006000444788930f821f144278879087a0e7c099825b0a3e205428087b30fbe036a2c8c06f006613f4036803115560cdc19d8013002a000c0008827105a20bc3e687c50f9222b4449887b0c561a3412e8813102a1ebc3d9889f0fbe036c2808ac50a3e1d7c2c886ba89fb000c30186050426097435b880086ff2a441bf84fd03e225342a88109034a255227ec24705d60b9403c8551021206444c7437f952224e449989df10e6091a1bdc4c304a601b4037803100662aac19b8339040e032c040807f006a01ec0098011005e003c1bf89310fe2247c49089171252237456b8923090a13f4192882b0f861fd41bd81370afe149c38787130a1a00340f681c286f7094c085839906f60efc48e892f0ea20e4c2298a9c89fb121455a85e10152003430781ed0c72070c31d86790e0e1c4c35f86c70a4e134427e856b097614f42504ad7923e0c9441587c30fea2b5c2bf85930b0e24bc49386c507c21e8c3bb4ad7826e15441cc837b077e249c48e892f0f461d4456ac6c50ee11fc6009807f010201b4037803100662aac19c833706fe24c42618207006a00bc3f888e911be23c447382eb15a707d433f824a8fe3004c03f808100da01bc018803315560ce419b837f1262130c103803500f600bc00787f10a0d24c61d88931063e2aee4fd884e8a0f26442838943928607d40f48aaf959224f24a1c943135e28ee0f28ac88a0f141c33f824d06da262c49c84850c7a18e426086970d8e1c3c27e8a3f0a4d1fc61bf84c300da01bc018803315560cdc19c8207010201fc01a8013005e0c94414882b0f821f0c42787f512621fc44c8c989134224ec1b682eb03ea091a498c3b108791fc6065807b005e1fc440e867f03ea24e41b6824f10e70ba4430c079031e042240ec99106da20162a884c48fe3042c03f803100f601bc0368011005e000c00085070cfe092c126836d12720b9403c85cd026e15141bd80db04b61f7c35bc8c1102917362bf85930b0e265c4c786c50c6e18f4384870f0c1a120426885cd0af9141e4c8894306da1fc21bfc4c304a601b4037803100662aac19c82070216020403f8035002200bc007837f0a0e248c46e80bb1231141e28388e911be23ac47888e1090a19fc0fa86390c1e2a52283c8050d6e141c2bf89a5150220744ab89510cfe1214557870f0c7120165488805131221cc3f8893a900b2a4440e8a81129a24cc3f8c2eb048d190648f864107b21fc235bc399073e0ee435b894f10e620144bb46b78d6e2a04402895712ba24cc33f87510d8a0e543888636900b0dac45b4507826e10f4263ca3b0fe50dfe2a284c300da)) (q (ReplayFast.packedGroup 6 0x1fd2143c2bb0269044e089828682670a04142868d04bd044e0188a910a0204cc46d837906ce239c08980c111d50de60188a91001e01fc280813311b602040098011018223ac2b4887510ee1f043e1884f10420de41cc83cf07ca0f6c47288df11ce0a041be844286f302ac54181f70665044e099808100fe00c403680010ad226dc43a80d90f821f7c42787b3088e11143f4837902252a4628080b302662442518c74d0e9e13423dbc5b507c61dca280ca310266032c01785010f6e253447e8a911623065c08447eb92062ae448547b78266032c03d8013005e003c3db882f0f9221ec2b487ea9253241405a899a8fd71fac1b68903016a262a3f5c7eb021202d458847eb9206241c49480a9021223fc006818f158a01e433082e9162d1ede099803100da004c0008ab5064a036417e87e102261edc3f545018a02256a56fc31b001926de099808100fe00c4036856910ea1f044278001088a0fdc58e45018a0220bc3e4887b0ad220a43e0884f0266020403f803100da004c0008af7088a0e641d783b30736044c3f487b30fbe036406d84030a5215244db80b51216244c48a88fb0f3a2b7a4dbc907136a25e44db89e90ea21e742d787728ad304cc018806d002a00042a280db0fbe1ecc3f481150ad2159c28f4b1f816a244258ec1130fd21ecc3ef854501b52c6e1d7839b126d2c66210842300f12c5e12781b304a12c5620983529627085c1aa4b11832e262a587c21b00f11406099803100da004c0008329064a0e6c17d850102252c361d98af6961709941514b09875e0ecc4a34b0783320422582c31b06320032581c2c500f12c060f4824c95ff182c31a4133806604cc4964afd83fe2bee362863695f307ac12c47f3918e1fca57bc44715eb2aec1944af38e5e10c41a94af189ca138c3b74aef843e0932518c03111e509661f38332826700c4479825902660ec403f801306520204518882895db1d2c3b74a9d93b2276c3a586c50edd223e39587948a03140406c44c787aa2a7215dc4c7088d04ce4ad8133019600d403d802f001e223c05d899b0aa2267c541836b021206440538079001a07dc10a82470576070c30786130d012bae44987390f8a22ea447c0cb005e0dac0848015002601fc0408259026619fc05d89df0322029c330807b001e2a0c00681f7139e01e410a82470576070c300862910aa223c1cc8a318f82213c223433b8f26276a099c035134a04cc065807b00260054017800f14620cec4ad4ae98eae0e5a570c49b0e6214fa152c0670549277e4e389c58aa226ca19dc36b03e2094405d89c50676277a556c73d0d621d8a518caad001e00bc00a801300f6032c0998ae112b6271605d8109014e07dc006824d042a27140c88078938b1864006837b042e086424a89c50aa226c438d8a30938b25ac4e2871f1463198c3018acf14621922570c259019601ec0178ae112b5130e261844695c310ec05d8ae113be2acc15e82f493bf26bc2a889c3021206444ef8079057a0932573c7430ec90cee541833b06660a6431b4ae58a3e1bd43b24ae38ca61e6a4efc9df12ad2b864ef825095bf1d2c54e4add86a62b6e380839084b300c412c88f295b322ac4654ad7890a18e2560c1e505ca0854125425984b22652524c217062a0d5251dc215048d20163f8825084b3096409680cb006a01ec009802f001e0db417588051492253c560899b147619845628965015200340f28217048d2b1638f82fb064a2b0e41487c1116a1ce251dc2eb06da28ec1284ac186da2b02430c99310c12b062a88ab9133d2ad617d832494930bac40981f107b229240dc89f0900b0964065807f006a01ec0098015002200bc00789e1098a198433e867f100a141a4a1c41f0e5e1e4a283c67d0cfe141c1b688608a0f0db44c98507042a250c5648ac092872b244d7450786da264c17582770a0e091c51d8ac0900b0db455c82eb1286201403c818f083a118c1cc83e10b0d201655c880492870db455c8993100b20142a8896b138a0bec3018ab4898b0db4175827704a2093c0f284c512862b244308917043a2b064b389b105f6180c3318ab5864a2ac650f8628898b0bac1b6825103ea13144304aab8e3e2a0617d833e898b0db41278ab9122e08742a889c512d60bec192882d115613143018663112618a24f0c9e112b5292615082a309da019a4f0c81306da04240c780a713c200324ffc55112a1278610a80788dfb105c03c45878b0e1bf42c989c89327086c48fc91f083626463838356925304240c780a91251255615f893182c201e2494c00d042e0c5403c891f88360d3a48bc2e90436093a43cc7c51059161e2c386fd826e1fd43e1882b10ee0c9c37e851e8ff71f2c3fd481d9156208a12cc03504b226923f6c3dd10a9096612c89448fcb27fc44746bb85d201e222dc36d1572250418e85510d75096609980cb010201ec0098015002200bc007845b04b2256a3dec8c7111d19060f4800c84b304cc040807f006201b4009801100020eec194882710561f343e188330fea208409b82850502159c26c868d0992096443587b30f721f7c3f680d901b6045c39487e488b71ef4320845b0cc22074439ca8310a9207640e899490ab0dac4f0481f83ce0cca40ec39907ba207222dc7bd08b6190240ec9d90d620a14560862c88b7277c541836b049a094419980a70732) (ReplayFast.packedGroup 6 0x290a43cc4711691203e43c880e96d7081c11d4b698eb21d6c2684b67842e2a7a5b2c0d10e520d025b1c41702320e3256cc19b01b1224e17782e700f11f9e56c88928f971f2c3f34b61909e11023e9c7d300e12d7e301864496bb05a40954b5b80c60aa23e2c7c5101d2d660888a0e96af087c1a84b5585821ba2273c4e70c752d4e074835496a30e7c5a64b4f8e3e25ca434c86909912d360bc844096971ef44064b498c0618925a3c70b0e022d16072853e968703941a94b4187ea0d424ebc71b13ad2cfe072836506a52cf633d86369677196c32a82cb0dd1040e081824696731d2c4ed482394621d343858822966f085c1a84b35891618ea43ec1d1047921ae1ce843e8f7321f426487b910d510261058409067d2086385882084eb0b0c0dc82749667122431c47c3905620b43e187c51192224c3b386f30c4d2cc61d182fd14a12cbe305867b10e92cb648281fb049a18dc31c84e50046123a52dc19114b52cae084801f064d2ca60728354964f182c398849b0cf2196a592c727041a0cfa591c67b04912c863998735136215144de4b1d8c4e2c6e37987629623199c1068236960728ac21f466d841a19b411c4ae593fa0c82569c31308260e42566c3bd06412b0604c8abd8ae2049a55bc1a105e20db42354aaf86d222de1e288b6953328043b14a9183f6093253ac1631477023403c4a1f840207b400649478e16251a4f0c48b0a4d26de1ee806e93130f743b9497f8c16121433c8638928f149c3a6874f1277122c268490583f6123431c48cd8b92143c29c489181c201e243dca450fd521de285852690eb07a431b48738c861df2430c60d0c69010e02184870979208e50b882188fe149a40ac08d058201e23fcc0e5093614fa3fbc2fd07360c823fac6030c4d1fb6250867d09391fae39e87628fd322e446447c98d2a1ba416682c7071d1f0624d8ae10e1e196a3c1c1690aee17723c0c7830dda1e023afc7490701170e37886f70efd116e3148379943e0c8218fc82b105e1f0c3e488c910f62b9215dc725081a0d02019c6f70ec90006019800112590a562ec8078850f174403c4281802201e408c842707210046131801084b7098c1bc4143890a18d2089c5b309a101be3cf8a9880db183c31b40358d921342018c86709910006018800111e50046212838e801f1f243fc40018226032c040807f006600d403d8013002a0044017800f000201b405989a500de0dac05d831d02861d7c4838abd026a2a0c3fc87ed0f9226d4466858d0eca1cec3a18979078a0a020a1c1430aa20dac053800d1506042418e87eb131e27843f6818f08b6272403c825b042a2ada0a1c36b0bc22ae43f58109026a064405387f500f207dc00687c3042a224455b8295049901b600080b300d904f6397835280db0004007806d00df0e64439406d9222044c040807f00220a1a000c1130196020403f803500f6004c008802f001e00044a7813d13120db40368b11120901b6037897713120db4084818f00f2264c4b282fb063e0e641df83bb00da24ea09ec2bb120a050c4bb8af7160a0e641d983af134e24ec3a880a5001a09940f2813d0729050e1cd8af6800300040a185c28f67107403c46fd885610b403c45c3819600bc5668109032e26522c3c5cf0e5a1e52280c40d13310c9e18a8a74827b046409e832700f104fe582813f07220de608c807882870004007802f002a004c03d807f0102032c0a1895a85cb1ea43b9414395ee0ebc1d9839902860d94172850100f20de44b74501823202942808971126a1d44582800d0a0f09941ca4501956a20a43e0884f160a11141fa840303120e421bec42b13b50de655a88290f82213c582844507ea100c0c4838f072209ac08d800c85cb0e6c1d9839916362614172897d0aa202d44bc42e582860d944b08ab5105a1f1444988290f82213c0cc85af016a25e40528545001a25ec17280790ba217e43ce84450806261a172c1e504c208541728ac105462b4c33086a70c5a25fa0c4c7510eae27720a1caf7075e0ecc1cc8109031202940a18379160a042409c8501128e1d44410437987322c6c006807903ca0984193c2e5054100064888011002601fc08987e9159a00044ad4281960a04240c7882100f2026420a800d04d60e3a037c2fd074a0c7a000c00f005e0044009807b00fe032c08987e900020e641d283bf0776260c0378945132a0bac23180d9882a1bf2037c06d1272251c5828ab9031e1d444a08079082a0e3c2a8826b155d01b6582887710ea1d444cb818f00f2098c20a838c8003003c0178011002a004c03d803500fe020406581130fd200c4037806d0006000409a87f50fee1f0c3e2882b10462ad419380d905f20bf43ef87b3102a2184099810905021c043a8837906f913162e1877e86fb24d458a893886f3265455c84c50b0e141a140c9b7050224d40ae837c8503208451d837900f2063c2138281127128ee4b18935089a0a061408253072d26de43b83c7132921864b0886112e91fa63f4891090ef2c14084882110eb057404c8079001a0b940f28a3a90430e441ca816116051fa615d895a8f9b0b9403c42bb876204d415d8328827f0294006831904d60e3c09f83968ad310a41a94501821206240a180a500f2003413582e503ca0a821f2c7cd11a21dfa1bec07906f3086c212834e863f04d418f82bb9412))) (q (q (ReplayFast.packedGroup 6 0xc7428b805d05d60b9c17787b300f2047c2bf8bc095bb1c343ca411f81c20d8c1e3831315ba0d4c1a7811f0e6608a400480c896e32f642ab88e480bb17cc3ae85170afe2dc41b1805d08c60f1c5e0cbd91305017618e85170eba16ec2bf841305a601745ec889694d304fc5d3899514d22eb62bf8bd896c7039429d4a6987be2d8c17382ef0f6629a25b1c3df0afe2d8c5ec8a6993062ae45344b638a2e1d7418e82d30aa6155c4d2805d11e52ae6189875904d20e3a478c8dd03ae23c24fac1d7139d25de3ac86950d3625dc3c9498783761c524bbc707071d229620c89da912f154c4bb413f827e1ff62a989a48fa301c43e888bf0ff904fe0a38995174e04fc2f9488f80ea01cc21c413f827e2512419c6df0f2504fe3ae851716e204fc5e68897169d04fe3ae851716e215fc5ec813f12de15145e28ab8827f04fc1778833130e1d7428b8a0b0afe2dc4173888f13ea25ba447c7a10eae2eb42f5888f0f2d1fa61df87e890671d74419896f17822ae2419c13f05ce0bbc41983df1149231607185d10a7520ce1fa80d9106625ba09fc75d0a2e2dc42bf88c5027e2d8c1e3854512de2ae45e28bd995ce2f5e4678bcb90ae20c45214bc5912e25ea5b1c75d0a2e2dc423487a112de15fc4fac2fb1222276c1df873d0fd104fe09f88c513ea1e844b78ab9930620cc2a0c40d13b504fe3ae851716e2167446289f50be22ae41ef813e8a7714ec3828540827f29a43ac80b1027d2ae60248bca930f1d7428b8a0b163203644c388cf10ae20c448883bf0646290c17d8960930f15fc5738bc5130e0efc468c73d0ec9231628b8ab912de0fd4419c2fb0a8a15fc3ae8983178226fc3a183a715ce276c46188c5119e234c46388571066234445a883106821dfc5b180cb0b822f56398849b0a812ae618e875d01b201765b884f70092024c5e5805f00ba15ac2fe84531572025c06448a580f204641c687d784ca2de229ac8a50fad0e4e29a8648871b0e4c386838c969f1c645a74bd38aa2155c4774bd1838a092a5e7c2fb164926e62a88545137115c612d82a68adf15bc2b88390979b1c7438f89689797024c275805f0b792f261fa8468978f0f1c20c8468978b29a44804bc38e86260a5e0c5170a8a155c4df88f316e2225a5dfc325177b203c11b4bbb8eb213425dcc0df0a792ede1a9835101c22c3a5d8c21b06a12dc60cb81a50b751b8601480c8828f051c2ab83bd0afe265447989db0e7a1c643b288c5119e231c42b88b51062154c4d286e116c7274c2a88545138e26fc0d287390cd624b41b6804d02120394466ca1b12dd1b8628b85510a8a271c4df87390e62126c46683bd0eba19845d88ba9009a01242de8b7109a224b437086a114a22cc403c82f913060f245b14bb587ea1b543be4bb38ada15ac29c49d78e32275a5d8c731093623345d484bf16e213442f584f70dc22ecc2a04ba989c6137c25c4a778e62126c30586550a821b5453b42d3883a106c03c41478aae2e9c0a38ba9132a25bc49687a1077a23cc0d28553134a2ed426f84f713f22c6416948978f421cb42e785fd09be13dc4fc8bb085a70bec5288829118e203441388d3112e20cc0e784a3176a17ac3cb87950daa1cac4e9866b05a52ed62fe85cf0fb715144df42d38e3e15141068b250c960d0c11b82390932055c04082d30fb52ebe5ba87c306412eae17d8a5097532e9c2f9899504ee145c3ae831d0f4206941b1841f08ce2ea413b875d063a2eaa5d4c41f06c61e840d2846708d61cbc3ca87930bd6174c1608bad011204240a2809707e2282c56080c906260e5c00482728be7155c4794147974e155c13b875d063a051c39785f31752239c20f8361175e1e54386875713f20d442d6821b07e2292c2334baf8bda174c23586bb85e21aea5d4c365132a069420f8ab708d60ba434f85eb17591a7e39787970f2a1c3434f8351043e1b9a218c42f086201e25c9c0e50211051e5d381470be71e844ca4147974e155c28b814711e626542f585f304ee1d7418e8bb504ee1d7418e899506da2ea4039804717252ea61b68ba916320ba42338145175d2ed62f9836d176a0bc455b846d083205141f84bb586da137c2f98ba909f60ba40268ab91767038c03c4bb196321e520a3c55711e62e9c13b8995034a051c17882e917592ebe3cb83f114161d5c447c88f0dcd2eb62fe85d300f1051e3ae831d034a0db4235846d08320fc40a38ba90f33011c04947978f321c043cb4bab8eae27e42d683f097530db458c846a941713345054ba78aa2271a5d2c6b1139d2e8e07289be8b7f087437186568b7716fc26585ba9523011454847e9864620ac3f4876497431cd438a4b9f8d4209ca5cec1e504ca0a825cdc26503852e66025824e972f1cf43bf4b95917e1eb4002485b9162216a5c9c109012e03c25c8c21f009a093a3e7c8b10f9d2e3e39586130e29264e1b08992971b14fc2a0850f0bb92e2e3a18b898b1a1d92436c86d09912e1e5b28a2b08812d2e301866716222d2c3134b8585fa0e6c1914b8385f60d0a5c0c7050a4d2dfe2cf857c92630d541a982c912612df63ac8ad295cf0e9c5734b7b87ea0d6225ac023096a01425bcc0b116ef02940064b758dee1bec3b38b738fce189a21ec3f7060610f45158b6496d700bc5b54b718936233432a861109a12dbe17d8acc96db075c55a4a43874e) (ReplayFast.packedGroup 6 0x21ae1fe886a8f471e7c3d189ca93332afc4cc4c2b93b61e763ce89c698531dd4613c945184b1b144e74c238f46271a5fcc7310cf22fe21fcc2d707f210fa610c79f13b5307e3628774983b17843d4414f829e05443bf4c1b8d8a2512605c39b181529ae53584409833120433c8634982f01dc03982f6982b1d3435e877498270ff45a84c1187d21dca607c46d08ce10744494c0b970a0ff46054c0d82f22442407c80f0479302e55d844081d703ac29f4c098f8e20b2603c1cf15ed301620284070f75300e30186670c4d30063a483fd09892ffe0e9862697fb1a5437340eb81d6177429c4bfb859208a25fcc49b0c162c9c32a82cb0dd2089c34a81b30c6d2fde16086e6898b1c8c2624bf58e4e083433386030c912fce5688324850b0b6c02b828494df1d343a78a6e97e31b2436084d097d3213c4fd8a508f0f14ec29f878717d12fbe03888a70db52fb618781eb06652fae387853c97d31c3c32a4be7892a14ea5f2c49b0caa2f8e387853890d70b6443540358ee61ddc3a6874f00692f8612a8a2297bf01cc1794bdd8e4a0cfa5ebc72b0dbe19525e3c9c30ce2249a5e0c3d300be0a825ddc24b020e092252ac3d314a92ede39e88b3117a22d45498a19146e2e5c220843f0eca05442b185c7010622263df8888973f1b7c30886a48f1717fc3c585f68f9b0bb43e64b7f862609940f2821703861c0c1aa835101c2109403c804705da091a5bbc413078e0d8c5bf846305ce224c0708b7696ff0bac1b6846296ef0c4c1a783530e021ccc1c7826504512be61328b7109a12ba6286852695b70bec32e832315a327ec41a4ac18eb615f24d4c8f70abe26a2533cac114ce23a2560c54b0abe23b2477ca4111de157c4cf4a418aba156447449e78a7614f4398849e921b183438a48c7862610a457448c185fe0c043da48bf8eb6217c1c848b18232109c1c648af862610a4455c757071d22761e382e705de222a44cc70715b5222e06c807902320e32443c7690ec616142ca873f10d121fe18c839490df23e40eb890c8cbb0bec1a046598cb21c0c32e485f82460032140c3d30501215e18189e690971d3c520481b9096206a404c84b10111fbe42587ee80e3221c0384005910e0012423c8b11139200e45888028fc322c43f0483f9162217a018c8c1006104ae460812a9023230442347dd917e21fa3ecc85710211bfe46386fe8fab231c41f40879116021a00ec88b0039136e45584da8f8f22ac44c46ff915e1bfa26dc86f09b5021e3ee808680e31f6403847bb8faa01c200ec7c7003900163dd800494ef19e453b4a2d86ca2eda140c3130501279e1ce8a2c937326e44f347c18e621f02559c71b15a116fe39585be9483142c5bf47f58cc61fd2008c31300210aee18182ba922f0d8448b49e9809a2aca20dc429083525561878af891a726e44f448b9858e2e7a414c141158115063d08bc680c301842a08828915b13dc03c483d8c06191a414c9110b262f023f4c5cf0bf115062a085f28faf1cc424d86548a8326541e3854106c6104c231454180c215044b7873d05f61ec448845358a6a01c23d8c5930fd115064ca855113b62f1c28cc7a1138d106e397825b8eae1e6a030c0610be5051e38c89da82571ec4002410b807e091a030c99507be0174030836308c6104c20d841d05a6017c0a480a50256133c5eb8a4080c326541ef805d021611a4231836d174e1e84030896f17ae2d3c4c185410a31018603085530a8a051c12d896512d22ddc3eb81490e161c042bd8107020214f4414886715c217bc27286830981096e5bb825b0fae05240e2857b158a219c418c92d105719c44e7414780be051c0a484e1023a20a65dd87d6828f017c0838092821726541ef805d07ea042c58c8b4f17ba051c28cc955074e1d0c17e8a43104e20a441588d3118e22e441e88ad116a23241c0873915ce094c28c82a30dfe029430d8830828f051c4c14bdd828e2f5e353898312ab1d0c1d38bd70ec5210e42b8842887317843d2410b828e0fd41ef807500e6017c21c8149014a042c09585770aa225543d085f892ab25ac4be82fb0e860e9c5218383113f209c143c8d31079051e1ef841901b22d3c02f80a50162227c02f8147125a0a1c39c86711063287c4e74287917a215c418828712dd227e5ce800c811b02344aa48658c1e070a3ffc6fb0c4d1eb6074835283c700140f187ad117e1ffa264c4c910ca22fc44f86b895c72b8c1ac43e58b820f925edc6fb06492f36176807896ef0f4c0318bcc94b3234c52c4a698196081c1a147d787a615c605280b1001a2c14147c265071d01861e98a690fae15c40318061051e2dda2b8c3d30ae205223ebc3d300be1f5c153425b84b6018c1e98a6904b62f36030829316ef2c141c6838f023a2eea12dc3d30292096c1504b718eb20e3a534c3d305560a8c030826516ed099e13381c290cf1b1c35f84d08f6713dc2fb45bb89921b6c43388c111450e2e29e870f0cad0a1e02f8147038a2ad20a3c3d302920e2c150413f83ca003202ec14700ba251208fc2f105d2119c0c5807880bb04fc2bf8a69132a047c5b8805d023e1d7428b85bb05ce0bbc3d9831317b60a1c22f8079178a2f325edc19300f12f362a2855711d92f1639a80eb06a50a1e3ae85170b76017417382ef023e0f1c3d983130ade16f426f85450aae17f414388ec823f)) (q (ReplayFast.packedGroup 6 0x31d659c859f0edd1fe639a87f88da7185463a46cd8d9a13343694cd38e4e334a3e3c7270f8d32be3878d2896fb0d845be4b7f801232ba3c3c72b0f0d03ae39a80ea965b0d945bf488b8792222a57cc31915f12a465488b2c97170eb45c54cd98e3e1ce263ec67919b121e617e8c7c82471d6c091410b85da042a332c66510f1345e33f8d169a131c946844d138e5e344a5a2c735168931d618c8c749833182c60c499997e225124c8c73513211e8e3d18998973f1d4c5cf4bd78c222f5a6a5c1b904512fce17d8bf3068535262b585de9a8f09a41ca4d458d821dc26a1c6a70ed1350652287689a7f03c40844d0d89ba13ea648c39702ca324245fc16f0ae61772091c1230636002c00384cf117e34341ca4d3d8e0618da69dc21f0e66325a683c2f11a0d34e636282aa9a6f104c1898350821707cc0854d358e6a3412548c67f152134ce33f86349a631214430c67f10c134be05f8d2d815a003264bc67b192d34ae35e877099ff0b4c5e2807880a333fc028824c9a53149c0158d27812e0032692c7130a7100fe178803f04a1047e08f84649a47184c10c865696cf002c5b34d2199f2332268fc35502d60d4268ec31701dd346e1248cff05e9344e10d842f06a100861248021049d2d9e18a8b66966f0c5459b4d05813e34125bec31308260f241a983510436085c68982eb05e201e4445816516fa09ca68cc721080a1b643be4d17808a07ec128481f861e207a68ac3b71559344e1e48cdb08c5344624d84bc9a1f118c1678cda9a1b0b141394d0b88261192073c31705a6039c03c4d09860610341a340e781ce0d4a683c04b04a134160b280ee9a070c54111835480a7014c0844d01803e0422011c0230925249e49189270a86249267fc249011209325e6c2bf17992d4e1df83b1132d28ee39e8b8893230c5c5a9464183f619021a7c991069d05760ae8a3a99fb0b1416481c290fb1d54396887c89cf13b427347af83de1eba67dc3a9070533e639f86a90ec533de103824686af0db417882e905a601e4070835699e31cac6784ccb8b0a332a67ac3bf06512f6e0ee86b1159a1bdc3b148918e6622425cac46f17b618a242cc4d7172a216423e4cf380660c82678c6e308421e4a577c36515dd33be24d8c7099db02e40064ceb86ca03840844ab18a4e11bc55883289007200c3dd4ce985660abc3234ce7862a01040064ce5843e1ccc1b2835099c70d54389859099c31bbc37d867103ae2b9439c4cdf86421bec31441cd839a1ed266ec1d70c59336e0c5819b00f133663058b270fde1f5a0b1c41f0e5e119c23281631029335e24d8c7699ab1c6c335873899a72c9410686fb0c8d334639f86ad0ec506060c084468fcf1f9c3f54a23841608245114ccf88de149a666ca29145e0d0c32480cb092a14fa3c3c49b0f0d1b5e10684030e4a1cf417d83b31502331c41a88cf11b227ec3b187650efa2e5c5238a5109b21b5c2b184c8998f0bec50c8a651076331c21f4ccb8e821d92664c7650ec613642c08868998f0cfc11783208307060c5504cc585be060c2234cc38f762b7646083228fff1ffc190416382be058c56e4cc1880a32fe2038aa0997b007c014824c9977287c49b4cb98a7a0d54164816f086932de0fe800c95bb2b741a94cb5876e10fa659c3150e66088c1ac4cb18eea1c2431b4caf8c1e18e431b86c3091d03b629f853902da025c0764cad816e00325c6c53b0a7e2e34389816f178932ae0f882589943328431a4ca9847600bc0844ca78a12149a640c629005e3202652c0cb0a75328e30887149807075c6014ca1805a123a523c2fb148d327e3a7859f0ee500d601a8936993b066c178846c99372b441a14c9981722b2264bc60b0cb5325606585c113cd324e2cf84d099230e5c1c783c9024d05de0bb8440991f0ecc1d0894a991b04240ca80c899170b24165879299130b0c644428f86320a3a08dc31b02360e42643c725190d32260dc8272990f0ec42018ada990b0bec2018340990707c418683cd0665320623784ba962b0c4c58a4c7f95860c8a3e3c20d164a192c3e38838892300ac24841bb8e0e1c4432a865f0cfa06ec1134c7d874a0c8a63dc6f70ef922461b182d306a20d4c112889098bf1aac62f4c7986160d7c1aa4c778e6a039454b4c7584de070a639c2d308d531c62e78a6298df0f7c2364c6d8e1614e2635c3df08d1319e63386b1143a232c3b14c69948a0c82633c6b117fd1fbe1658226822b0e041c1868d022a1fbc4364c5b87b2316a632c0e90a222b82347c68f14b131864e789a518c2274a631c60b13a531860ff8c3a98bf18145ff4c5d8b822e5a62dc46708da0bbc58c414b87f6052c2204c598c1e003262bc2b9056608da62ac743075a297a0a5c14b0705314e15985ba97930b445e44c518c0a1892627c9a5137e313659389d288130c0c2044c4b8b062a82624c2d7080a10fa623c7330c26088c32b40bd86660c4418780bc988b0e841d3894c9887155c4d94c4186062c9261fc3db122130f6206877c85c701c441282e28f730b7c0bf84468b2f1ee42cb413d883e04f261dc60b0cf218da61cca25087d21f62878714806f071c3da803710f9071e0e38209046d30de307863a986b17cc4d94c338b821dfa618c6ef0e710fa61f48910985f1c7c4a44c2d873e2afe0be8440939708dc009823a815702ac05ec0bd0019) (ReplayFast.packedGroup 6 0x3ac004850709a21a9c1e9806304ca21fc08c882115f20fd467e89cf132a24b444e896308260a846bc89d312de07140f5860312b6225431340eb8012141c26886a707a6018c132887f0232208430a8af919fa0c644e7892d05ee20ac07581eb0542070c1688207046e20343e287bd117630c431340eb87a60024283826500c633f441581130632256c0758bc10ef2275a17bc3d30012141c57c826500c60714150808d0632134430a887f0232208421d82f70122070c089892d007626cc1fa875d068a22bc11189db0f4e274c39e87191052154466a89c711660f942fd434586320f4c13280630012141c268861510fe046441081c50386081c57c82a105a233f44fa89cf125a0fd44b780b311e619c407accd9116622f45148a190fb2111419e80f504750cf61a286f106790bde15081c3057a0bda5e0cb9b07a60024283826500c633f418e89f507a60994004850700c633f40898aa71782315c5e64d75905a282450e88c91639315e1d9882b15ca25ba5e6c96313292f065cd892c954f2e6c4968aa707a6099418c86130446070c004850700c633f40e288af12c6044c4ca89db07661c644158b95901e1ce256cca6506512a9e13283190c26088c0e181eb12b527de3998223196604041a849638076018c132800907a6002c44e82a103d6258c4fb8b77018d27de1e980090a0e099444e8b9b00c60a840f58cfd038a256c496896f10562b124e8c9230ce226ba4b1c03b033e277a477c26500c60f4c15380090a0e134457c8b9f1ae91e2e27481488c0b1bec377833e886f2c445538bce82270024283811317e22762089c43713b2099403183d3054e227415481e503d606dc0e280090a0e33f418c8751071e0fd415f892d12b60bdc4158091178222bc4ed87190e7222cc45e88b5152629943de811309a21a9436a877d0dee0c9221bc3d30012141c132806319fa273a089c5b7172a13ba01dcd7d13b20f4c004850704ca018c67e878b173624b418c80c10076258c30989f70386071415386a710560fd431f895b139e03ac3bc873d0e321ce44e888b3117a22d454987d90f7a2e5c3be8c57179a33742b1860509aa16ea075c95b10560fd44ed80eb115e26544b783b315b103ae4558413158a25ca01dc31904ca1e2c30989f70386258c5cd80631afa03041e980090a0e33f4168889d052e023415f811302ce01e40488d7f02ce184c0e181c5001602d441480eb173e1344277847f00762652075c375086e1e9c3998a9f0a1217fc075849b11dd35fe6be89d893ef258c1fa878b1736018c49680c107a60024283826519fa081c0d9822305420aa416886a712b627dc4e74ad98e3e336466388bc93ef19c40eb82371016203451487bd0c4e1bec377833f12dd258e03183d30012141c132828f15f20e343858963036627dc15449639afa2764060895b063203041e980090a0e09940318cfd0f16184c0e181c515f20a3c385838d173624b456c87570e02227405a837506a22d3c4b189fb116a30e6415873892c70ca455a829d8766258a031c0090a0e0f4c031829d15f12e6e10c8b9a95cb336417d8ae490431f345ce480f93fa0ca23c5c3d30f160a3c004850715f216cc3858821101d2f3615382a10d4e07143134b5b8fca2b3a56cc2a713ef13945ad478b853a2f341e980090a0e099467e80c10f160a9c15086a7038a2b623c5c9f704ca0a746be808d057e2274089816700f202443d587a70b521e2a5e6c29d07a62e74176808d057e35fc08949f7853a0f4c54d89f70226059c61c8bcd173930e6060829d07a60024283826519fa30e44fac92d13ea256a61cc0c1053a0f4c54d80090a0e099467e83f515b21a9c15382d1113a24b44ec895b132a274c1d98c3919a92b6656c84291af22f064ad8ac512dd2b666bc89d793ae273c4e987f58e721f943fa49d18e7222d43de8a370ec21bcc39e862713a127de060808d17822b646c2842b0dfa27dc0ca8d829b0b24b46c38d8513ed361e49681611b06065403c8d85884a1b5c4ec4a9b8ea22a6a6c1c9c71b03157447946d793b6256c4ca89d30dae25ba67ec1ed10ce0aa259ac1ed0d8e2cd2089c2650012141c1e9814910fe044a5b2c2fb16c90a7613280090a0e0f4c18c806300be134406c86fd0c2a21fc3ac8167050210dc67e82cd053a1a925e0c2650012141c1e9831903ca2e745e0806309a2185443f8cfd1aff059c03c4d7d8012141c1e987510b6a35ee5f887749aeb0afc6ba4d79925a273c6bbc66713a5225617d8895164935d644e843696b70504293480f84ca002428383d3051e2be41c687510b66018c08c80b50182149c272848b16b60a9c0e281e505a2224c4ca89d9007724b401d89cf0ce6269201dc8f312b626941d9803b101e0ca26b9c77109d21dca6b8c40d17b935be4fd8a3700660c8a6b6c3b10651141e1e9811d0eb62c1428348ab883222aa6b5c415071935a650e87f49acf076c4604d6584de21fa6b1c11d0291358603888a690ff1d6443f4d5f8eb6357608e839096e31a6c5b84bb98a222ee26adc3b30651356668f835103860b1421a41c983aa07243da4d5786c60d4a0c2c7d103093556363863a996f07ac65b4d538b862c925cdc3190c2607945cd4d518cce354244ac83b112932163928c849aa3180c393820d16da30243244d4f8eb21a6c1cb4d4d823a2b02694c70f0c69)))) (q (q (q (ReplayFast.packedGroup 6 0xd9410f8b7b064e0d526d5c365043e0d3a579c0e115e50d5e10f835690671d4c4194da9843e0d5c1274b7396e61d8a6d3c48d040218ea586c0e516292bee0fa8afa8f0f19ec24d804d164e1e1c25e821901be2c326d2c4810c71368e1348b9e9b430f543b84cbd81620032580c217160106ae03a81aa8a9f243449d45478dde1bc422d45438a8e150c2a7899c8a8f26ac2a3899a98a7012403c4c4599de23ca5bdc365043e32f2548c67b152129560208d01011a00a412346538daa194c5bd8780931f1a2462947ed8cbe1fb432b497d8abe26924bac6df0c22197a176c31d05da31141d9897485db36844cb418994aa0ec41cd890082c71e7c3a58162823725ac4c7839903120ec41d983af0736242c4e4894112fa10a4189811b17360e4455c800d023a0a040f982ed09a1062618e87090e161d2c3ab8189132e31144ba4da1873626126cfc98b076626d26cec98b073625e252ac975074a240a176c2ed0d9229526cdc6bd0c75366633d860b120a364e1938714954f16d44884935939e19bc4d248ff8a12145c4b8896111fe2a9c49a874b0eea1b243608d9309a1365e214831306b1365623f84d09b2717546a64d918ab226922adc55b1349363e4e98d8d8c1619e40a189bf155214242cf89e49b171e7c3db4d898c1e1c526c3c48b0d8e18f2677c55f134a051c6be855719dd15a6189856899df1c5c38d871d19dd35d66ba832099df26fc4d98cef13a5361604b80c49b07088c54f4d7f92ce241c49e8979085216dc2d18b9c9afb15744e3429d8eae35f20c4c3b307360a744c281891afb0c4c38a4d7187d6307a6b4c6751349250e38e89be82c7058c4a14d35935a16bc4834d11814215f2687c1b3044d33f61fa858698af1a342644c4b8dda2e22618c5a917bb14244f24a2194420c825e6c0450906344214ec29d12e12f063ab8319171d2d4e5a989130766240a2b7c56f09a12e7655c84d0969716d450b826911f52c8e3208b2280a319ec0284a9b87ae2a6a5a1c02b0a4d2cfe2938af1092101463058641152201422bac5750e292be62878d4c891f2be44d24027804e139c2474b0d8912003257cc55513652bd60158326957f309c4ec4aa792e2259c2da88fe946b0ff451a4a9986260d5251ac39b0881275e1ea877493470fdc21f49638e6a0c4c59f483f907e12624abc3bb143523be06a812a91770fd414748b186a234d41a7489586c6065c231488b8afe234243fc1b9044d20a60e7832890431cd45a147cf87622afa01ec03d0f9e1eea406cbe30cbd060616c81808feb083419e47e783e60094155478b860635c2375c1d704711b5e1d987ea8a0f0b74550443d8cc61fd2202c2fb08062f721a2cd6910590bde0bc843c819b0c1c0668342857b0c0c6b88113946a1ce2083c1d706f2300a07aca9919a903ae1e48c9d01b2047a063c2fb0641018e01d8bc1154e258c5cd861307a60994031831901d61d5c1c783f501ea24b44b7899512b607ac15081c305a2081c06340f587a60994031803b173600242838cfd106103ae01d8bc1154e258c5cd83d30012141c132806319fa0c64075810703d603d2083c9570ce2246207ac0b306e60cca075c03b17822a9c4b18b9b0c260f4c13280630632256c0f582a103860b44103896f125a276c4ca8403018f03d405988f280770f4c01d8319057a031c0f5833306be30d2063c11307a6099415e88af00c603ac45884cd0dca041c06382f707ea0a3c39d80090a0e33f441084d300760d1413283d30012141c0318cfd057a22c441089f4868b0b446bc892d132a273c4d989db12b6101420383b3161a0ca44168a091aea1f1446486a9047a1d9403f8c4a818f0f4c1328063057a0bdc1fa828f0e0200ec18c82a1036607ac1a883590012002c08080c685ef0f4c0318265057a22c441088af01d61334089875d007600242838cfd1af21b9408382f703d60a8415482d109d213843d389951366274c4ed87210e72154445e89c7143217fc0b9844485ef0f4c4fa82f70d4e0a9c168899512b60ecc57a843e85ef24b44ca89cf13a6276c4ad8c0307661f9a083c413020d0af607584cd00760f4c004850704ca018c67e831900160af444e88ab173a0a9c15086a709c207140f586e5020e0fd406c819b0126031c024896f125a35e44e7895b16da209c4168a29143a2f3c31689b108e2268a083c26507a6018c44e82a103d606cc07582a709c200ec004800b1a1e0b3c4458cdb0126041c06342bd81d60f4c1328063057a0bdc1a2808d0dae079441082a902321e2a36bc2bd125910de55d8a1a868b2e7449642f7857a0f4c1328063071a046417b42bd822609941e98319045a10dc15e8345051e1c243ab81c303d61b5a21bc11307a60024283826500c633f415081c503d6265462b895a868b08b41e980090a0e09940318cfd05a20d1421b82a90d4e273c4e9896f016627d45a5443785a20fd41e980090a0e09940318cfd086d0d161e980090a0e09940318cfd068910de0e281eb086d0d1616883f5045a35e44ca89d312de23cc10680f4857b0af411540eb87a60024283826500c633f42688af90c2a1d641fa80eb05520a9c35281c503d60b4415f8345101a1bac457843793a625bc4e7843712b52036075826507a6002428384d110fe046455388ee868b09941e980090a0e134443f811900c60bde410892c81d7) (ReplayFast.packedGroup 6 0x266a4aac8b5146e25545c4895c92ab22f445fca65143206523c1c49b168e1e0a3fcc3d50ea20e545a58d7a8f07039418987f917aa1e0c45f8390927f3384314403b8076271a1fcccd5116622f41438a1914ca0fe40cac3b1032a21be56a83e586020c8a0cacc49161211045898446807726541f28195007602ec05a80b910de24440be8549121b25ec605895291770e7c5d3486f8e6a0394284832719720d4a257c54912a50f960ca80b5017600ec31f84af117621bc2a4892507ca280466a48bb86261cd4072850915320d4c681853d037a109c2ee875b0e2912be0ca80bb016a02e4054803b095a15243a8892512a624246bf800d0cd605f439c8717117a24fc50c83d511761102256c3130e6a03942848a99001a06f454643e5938228ec4844195832a12b42a8892312f226d41f2866b07fa0e840598739144a301a256c1950076234c31f873501ca2e3424f855112f21d241fe83e5061602cc05380b718f20d4c4aa800d037a06cc0d581091b3a12bc2568ab30c7226ba1f2c90d12a106561f2803b11a60c4c31f873501ca2e3454c83531a06127c11083f5084e01e46298109032a154449189b5120e19ac39e83b91b3a1ce21f2c63f0076234c189873501ca2e346818a9906a6127c0058009044206cc213807918a63234080c3d1066500ee4ca855106be00ec080890d12a2252c05a874907fa152447e8953185a1cd4284884d07ca14f2486c90d123a248c60580b502fa23e2486ccd5117a131450c8a65016a2e140c48add12011fde0eb87f68d8b152449244c5917a29944e4403b86be00ec4ad41c9876a311201dc92d0aa20d7c31f8cd5117a28645328101007607245a98c4915220c8c19482ff060207540958cc50fa5072631f8cd5117a299401d8a1911662a4c3a886c5121a0c8c19486f7060232cc1ea84c502fa11040e48446898b241c48480b90152131445d800c921b18fc66a88bd14ca00ec437c5491afd1b163a883130e6a36c419481cf15ba1b120e4c2df03923012362c751120e21bc47d85090d8a24341ea8a170ee936c61cc83af076223ec48380b901521424006853d04ca1e0c1ca403b816a2de401d893d1adb0ebc4144add82fa110422382df1ada30140ea8adc9b5f22f450c88b315262e5c220817d122536862a489be996715246594c4b85be1eea3f9c313189517161d8817d07ea109c212844100f22134427807b15261fcc4fd813706460ca400b86f70b86230468c85c50f75367645988bd152628643bf85e78bce11026c9caa913b1360e1cd8982886b00c445186dc835705840d584349aff254c1d889089ab3110421f808305aa06126a5c12b10020842587cb0f069d2fee5fd8c788bcb17942204955814e02dc05d800d120e25541da893c9a070c4c54c8bfb06a533be3a88da099c70b0c6a54c8f887e110416f8184830733440c18c44880f0ebc16c8c69039e31146248407047a28d603f818487f31d2417e839b146a0fe40a5818507fa020c21f4c4b991e312a659c953121224fc0be83b11889323e1ac81b9071d30b60be8c2d08822e9e0c4894a92672e9c6478933076a23f2647cc69076223ea634c3af05b210fa625c359071e0b0c1144b898e7a0ee45c44c4585b2111a603c44102fa2f1e2a88906974f10fc22082d902fa23ea5cec0a719592cae1b2821f0e66013433e8aef049e07141688321087e0be45a04b1385be3012584c17502f61eea56ac1c906512aee1ea8c1e9523101c0bb49c9970a25e24e1c00d135b1ccc68149a1961225741db8932933f24641d9892e85db323c176895c92d72aa44e749438ea21dc24a0c65b0cb218445aa471785b2301a376c1cf0fee2aec43545478e660894212835886ab0d7410f830b0c26079c6ac42958016360a0a3c0a901720c9c589800c82171c6c4e9871f12de042c0a387170dda087c4a185cf188a03941b28ce282171c7c4b78943028e33bc376821f0216107c1b0834f01ca23ca08dc2950f29042e6228717128603944b586ed06ca087c4c883550e260c543fc896d19da24d41b289c5043e051c38f87190e2e046c4d6899f001a270c23884310a8e042c0ee894092db1c4410f8a91064d1bb6376892c92d731144a180e50dda36ac49646ed8e3e25bc62286ed028e1c5c20f8363128603946ab891f01ca2caa494c8931289242e1f08ad48f1b2f4c47546ed8dda311438f896f028e250c2e780e50b222f5428486ef8ffa26ca376c995174e250c3c68c450e3e1bc437789290dda25b44b3896b12e2075c1908a091192312c58f46ed845a1bb4378890b178e27244e189ad03ae0c842a38a0908de23243b2857f194d242e4858ab1016a24442ac86f11342269c0eb8c6918952ac62ac899a9253367c47fc0b516a51bbe4a1878d188a1c7c47f896f028e1d2c11686ef0e2e03944948bc7138626b40eb85090a7a2ac42ea85b109a202e43088d9292533644485c49b18ee26ca47fc75d128631140a3871f07320ec41d7839b121624a447f8966921726b405a890a925331141d8871f028e0ebc1cd8b9d0ab224a25cec3990e96126c3fc8c770a1e35fc6ce893d0eea10a43648b9c8f1b2e9c3c64b278ff2319433c8b270a1e088c554800d091234a23c6c9431366311438f8717028e25bc28480b90c16039429e83270e2a1e346598ac89b5b1afc31d491f86c6294c112891e96f7)) (q (ReplayFast.packedGroup 6 0x27140c484911292257420185c5127912464e2803b031225bc47f840313b21cf42f14189831210de05d89c4831306244ad42e58922329a0c4c9c5016a06243298403122210dc3e74189938a0ec41d780b5073223ec0c4875105ca1ea450b45e78c1e2b5a2f1c5e70eca178c2f48a6b172d179e46188cf152628642f38b9693a30bec3d849cd816624424e4c60b0fad270e3318b5e937b0dac41f49bb8cf6274a0f9c403116622f45148a1914ca101421f80c7040e0b445e8413f83e604fa4d8c36b195602dc54149af86d60f4441fc81f1739131639e8403098a0bec1d9883f117a233c46c84710eca1fac2b187390efa163c344867109910276201866b19aa22cc45e83050fb202724acc61512b1267e64a877e8f531b043d44901871e24041ca498189ca1b3a4bdc61312b30c64546495582fa0ee4220402d805a00322e2c17d0b1a17124a7c0bb127b02d447e49338ab2253a495c0bb12b5249e3388738921f19c40eb8ac4921b2c7c4e247a98f5233ba244c4890c790e2e41a88d50cba2a043be80cb040e1b541c5490182ce049a47cc0b713e5234e18d8a32907f100c26288d9172d20f6106866b0c96295c24a8ca4904b083441e480d841a1e2a3fcc2af056631ec19f42e180e2209417047e383d62c2a3efc3b108f710dc22041d983b211ea19eca931452126c5ea80cb06791e0e15c833e867b1cc419e8341040e1bdc2e1877d0b821b5440646d98e0e3492329c03b12dd18c6515878a8c0b0b7c0bd84448bcb0b641da843e8b8b0ee451e88d0898b0ecc6634471875e2fa4634439385b232d2183c65b0caa06cc3f74305945e28a4106866b08e21fd43028392813b28bc5148403041a2c9423887f519a60c1418381590db2036c3ef87e3013a04aa256c33f06820354511447b88f618a2238ca291526354a127c40307fa25820d5cab308e22d6a0cac471159d027629a82df139502360ee83288077276c01d8735019100ee01d808d014e0274064cda1138d02761b280e5149232b2046c9c7132a00ec04685e5013a093a046c08d1b4200ec1b2873501ca06542568a49092a127c026810902e606ac1038c99127a15444a88907136a13142c68c0b0b9a25e42e280c8811b2654318865301191b1633d864115dd194e01d85e5049f152410f873306ca35fc484895302fa194c39c89ef0cc20134577824f038a0b4457b4653917a289450c897b08820c4c5a046318076023404e85e5843e1ccc1b280e5132236ac5248a55001912b605285e4811b1524256808c8b0301342a1c4850cfe12f2256c735137d02364ad803b011a160425685430ff2128c1b286030cc62acc45988bd145e28642a48d7f121228940be898308820c4c1fa8351145a081c03d8649107e30122a1c03b06ca12b40728581009a04240d58207011a292464c8195092a131649e86030cc61ce4542864883572a640d5834e895b00ec05285e5013b02d4469408d807613142c0808d0942150c02683650cfe2c0425f84bd0912003419380dd0212023c498408d86ca0394524808d19321732046c365009a039408480c90356023404e8d17015212b2064c365009a03940848353069e1c4c193821b0a7a29d468b409d8cfe0d9402680e502120c4c3a88963126202340478d1704a213040648631013a1c522c0c03b06ca127c0ca89ee898b00ec26280a50b02150c2f2c36501ca292465e458186ca0134052867f160232f22a1c5491375131601d8365093e065405a8542884f1bdc3798a2085db2dac084419581ca2e3201dc9c7007626520c1c253038500ee01d818312560bb41af80a7016e02ec0ca892685db00ec0c1892b12320bb4497899f0aa2248c05a80b9015223e4006817d0b1a0c544fb8d6f07ea2d82176c183123200ec49587330aa2248c05a80b9015223e4006817d062a184c605891d151a142436241838076060c1af80a7016e02ec49e88d3032b03944e14183807606540c182ed098a15442a487390cc226cc05a80b9122205f44868327084e16044ac44c592aa154448080b50989060e18981830aa215642a487390cc226cc05a8911084e25644a98cd7129d109e0be80b516a6109c4df8581815202e439a80e5152e1424006853d0b82311c4fb865307ea29aa213c9c913a9060e18988bd116a255450c8a65146e060c05a80b90152244c48788fd001a0ecc46889f707ea17946d7418392aa2f1c4ff88b5146e22f450c8551136a2de46cf87eb11a2018c6248a9109b216040c1419580761e0c49984270f0622cc45e8a93143229944e888d3016a065448844278f0600ec213893391a61fe42ac85490e7226743388d8d13751fe62a489bc884f1e0c01d88bd130212bc50c8a65016a243c0ca8733015202e405a8313001a27dc30983f5084e2a344998c690a16049c3fc490f92b2065448749818f06234a49ec55113611e0e01d873501ca1e0c05a80b901521424193800d0a7a170449e8981122222ec616884d109e2a4c4fd877f0b861d24191894a93030fd41fe89f7130124f654686130c1e256448789cd117e19c445e87388f0700ec4d78783127926be2a88559135e26c23c1c03b117a15444a889b1117e241c1eb87831561289645e8a65170926be4d7873893a3252c6008952920322f453288fd170a240249ec551098b13144a84183830624f24e4c8bf119e28ea4d7c9d1164e) (ReplayFast.packedGroup 6 0x2c84330883113c624d44df8a5b043e126c4a041958cca09f40ca45719366100c4b783fd1306273c4ff83f507fa31ec4798c7d0ffa1bb44ad83130ea20fd438c8911192a0f5c39c8571117a0ebc0ee8ad88ddb0fd43768c8c8a8f151c5c446ed876204b41898719192a1ce445e8a65117e0ca449681dd0dda251264ac83119ca278a646c3f507fa31f44ad4571922215c44a24c7d8f66260a4ffc7190ef210ec01d89ff11d5151e07285d10936151c62984be98f702ac4d9493f83ae24fa63cc30b06be2082546c73515193176242867f03f218e43078a7a98af163c2644c4b9b2a149a0f5c00d03d62512027c485097a12e4045801f009d263e387861317d125ee4bd898e95bf1a6c1ca498f95be2a322b1c7eb11a213642b1898e985b34641704c078eb624ea322c6890c0e1912600c17918152fce0bc87de933f2a4c5148749133e0aea5f4cb4315292f965a18d2c8b8b100c2e24bdb8d5e33021c5c73d0216209c4fd8a9318ba0e2a5e9c67f179b23fc56b49d78ea2275a55dc75115751e9e16f87a6978f142c05c800d161213425a0c70b0eb21d6c49d8526926f291c5688bce9013136408a40ab8e3202aa0a8c3fd02a11a8e1818a29050e2a4c3c5875f0efa0ae43498b410db6202445443598e66087c1ac46178d46070430b45a38b92168a0a7c14d029e1bdc1a048bb873e0ed445d88e5123a26c449b4b4186061d245a0878a976f0ec450d4ba78df6189242ac30d10a923e64d789488cf719ec47c4b9187ae0f5447d4b8d8b821b5457b4b8981ca2f521c5c7250715141e16a8506907b1c9c41e4b6b8e662daa5bdc3bd17b52d6e3998b5a904b1c9c41242958e660a5245dc43b11752c2e39a8b0a90eb1d2c6c5472989be13843bb438b8e620e2a283c3b70a0d1c8e1d88874895b1ca4256433d8e4a0cf2182c72306091ea608587a895c71cbc5714b6b86c236a215ec72505792a461af8a9093ab0ef44ea4717875e1c5a1aac73306a92da63998d9896b719ec5bd4adb82162b6a412c66710490d5e3998356852b0c5414a4b358cfa2f3217bc39f05ed10f638d843c961b042c5f94a3387aa28ca45dc12d11751f8e1e687e296170d8c586429d8e5e0a724fbc31513ed2c263078b348cbb042c32e40e98e6a03a23c6c5e10f19151e1898546957f1cbc6cb45698e5e15a2419c72b106525d6395897494bf186455f487f858621fa52dc3650cc2278c5c8893491f3182c57d47b386261d441e8835f071e029c47c81008f4f05ec22346ed809a0c4c3a883d500220e4452d8ceb0132049c03c8abd0aee1eca055c0ab13b1160e45e8a65143502ae2ab858312b60ecc58488d10afe1cf452f891101561de421d87a713fe23cc0cc8b0b0dda1ce433085530bf226942e0804d172e23645498a1914ca21cc21f832912de2d1e16881c506ca0942585c8f30156227e44f87da9613160c4ad83b30e7a02ac11689ff0bc2230c4678a93143229942ab854511e626fc44f877d087e11041598083029e06143dd82e10f62359c194489f87ea0ff4201898312c625ba2c1c5830be51bb639e88b315261df445e8a1913fe17842a2843f05662eda2c1c73d16b602ac1b58583119e232450c8a8b0e7219842a989a5014e01340fb80b304a2244416883b9087d160e2f980ab080625bc262c35d15221f6a203c73306a102ae4ec8557098a02ac4968b0907661cf44ff85e1168e054420388d10e72260c2c785830ce20bf43768b85113e2c2a262c3fd1306155c203c0ab125a13144b78b09122227fc2f088f3080e20c433586750a8a274c62780a516c3088c65e440791e6244439c88bd14321f642038b53928a2a160318b78815727645a9895b13a6155c54283b901562442542c8f3125a2a145b0860b0e7a27fc2f08b6914be1fac35381510e7219846b485450c6e01b44df820318fa31940064151916622f45498a1902a21dfa5b4c73d118623245498a8b0efa1ce42a286d50cc235a43eb89be96c30fd41fe8403130625bc186835f0e660d4c5afc0e50fb52a16479873d10562a1439c4b5b94be2732055c3b707422514055898296a7155c5a94b57813a25ba5a9cb5313b12ca639a8b2896a71cf4496895b11e63354542c8b501662a125a5c6cf0d360c341ca8099120102ae03180aa968f230c4678a93143205445cb4b4187022c9e0d8821296272da46ae84d096171cf41c08c570fd50546624844102a2323a584c73d117e233c52f4b01996e2512249caf109252be6026867d093602dc1bd4af78e622f9256eca5b02112b5669d89d2956304040538a7c953307dc080898288870ed40bd844295231cd40728a491739110e16e8442950b28dc4888a5f8772297a541c5830ec92a06014800c94eb02641cb4a6b966e0032527c73316ad01b60f7806c82030c3408049ff8ef210ec4ff40e98a2203a429e45b78b6e293a444c8890b8d00d63b987510069168e2d18af8949f1b0c3ba450799a2141a522c85b08f928ce3608269054528b6306863694431b243ba49ff80762f4a4f7c8c106411e362ae878c93ab293c3588d40927b198431c48ff81720ce201dc03b13b521d650c8a65088e21bc6254873904e286a3d4c40314522a4c43984048497079410c824a807700ec4e34653904e28241438851029635622f1c60d1b3512465278a45155906263078874807726544e280bb0076))) (q (q (ReplayFast.packedGroup 6 0x11ec07b8ada82bf057c6be42d5818223ea0afcc4302be06a62a689be82e70ffc16a8cb482bf10ec079815f134203cc21d815f0b9e14242c880cb02e606a44b786ed12b505ce0b981790fd216a448841a98876057c2e785090b22032c4b7898312b61f74302415f8b9e14242c8872d18e20304327815f147e1d4c2c38791142205ac166807882bf173c28485910fd217d40af81a88c9f173c3968757061a161c3c8871508561a7432786e684b31cbc3ab8259118d1f763ab8cfc8faf03444e047b38a1613423d6c6bf14591ea618d8a748e8f0c5c3d646ed87ee1812371cb9b14f51b6e1fb8b8b147225520d4c08f035119ee27486d08ccb21a43a08cc88ca7077406346318afe2f72303cb6f03b6330a302c441145619720e6c1e103990e764c1839d12891796433863a8b77143c2ea853c8b6f0f9c4a245a385f60bf44b0416182c210ca2c7c1f30de6180c303876518ae1d8a2b8c42906a1151e51e876289a71b8c4e944c595e21b0c57f44ad85f625ba222c49b13c510961fb897087f31a8416386e6878735cc3b8869509a10dee3eb89d2867b15dc552430989a61342105c58f0415096645c879284af1a84644420b8d6a1da2104c75713b507ce3a08a8283970c2412b875e832b08540e1417b8eb22b7a0acc7591a8d05466c1895a813b02743fe414f994218da04ec14f02a202ac4798719000a05644c183fd0e9205ec4ad81950cc219e439c89d3117a027450c896f10d60d7c18581fc832b128c38c81950bca21344288a9315161df466a86d50a8a274c4e489be832b186438c8c27128a2bf40ff8c610e22065412c417b93fe00140a7815913061d241fe81510e3217841fc88bf13a6236433c85450efa1dfc5c689be82b31de44ff800511e602ac0a784a302a21c6430c8159117a286445f895b061a05ec2f28c27128a07f4630819586be2d5a0bdc3f508061ecc4b74159894608b439c8cd50cc215144e98c4f137e2fe424d8225118a22b42a3414f8ffa054405588f3000a27fc496814f13060ff43a48159128a19ec4d889d312b62e146058827141205ec0ba8a9310a230b421f4159809a19fc2f08545137e05644ad81f913d20dac548820704a225bc1688631134505663a483fd0e320bf45c28c0b104e28240bd8175050e2a4c4288cfb0ebe1dfc21f8111055a22220a7c8f3000a02ac496804d0cfe128c44f815912b605444798719000a27fc2f08545137e065439c81cb12de286c64387df104e28240a6817b14522a4c4288405087e081c1578c4f0a6a053c32188850e8e171c3c041cb86ca258c072842515b9065645e858314322b644b78b47087d05661b58ab082a31ff40ca8005015623cc38c861913fe17843bc89110b5e072c45e8a1902b2309c4a283eb13ae307c4c1873b02a1072e251822d19aa15144e98c4f137e2fe46328b6082b30b6448885af087e21ac1fa8403130625bc3a883d7062605620cac553134a02ac002861913fe0654613892d0cfe24444a285af07d607d4658419593fe001447980ab032a15142f08911137e02cc4ad81cb13061d2417e86531709072e2d7875107ae1dd42d18aa8832b0fd41fe840312de260c3a88313122216bc1eb81598b6e3054589414f8e3207cc39c87a910e5034e06981db0651034e3da88c103962b32002c9b3139e23cc0a7800501a624444a280b312b60e6c542898281a70ebc48880b312b500160a780d30ae2131400288f30e32244449680b312b6160c39c866113c624d42a2804d137e126c058837a829f02ac2b884c5000a23cc0a78399076222ec496885512b5053e05580d30ae2131400288f3125a053c4a289b112b6035650d8827141228a4549885101a9053e2b884c5000a24b405580d311e6053c4e98553134a19f40ac895b190e286c06588270a8a28a44df8405040e1f020accaf90fb5053e38c86630e7222cc45e88b50b0628a450c87bd12b610fc220836b032a05cc4d2804d0212032c05382bb1531035638c843f088205ec0ba87f905c1034e262896e800b1c644ff85e10ce21ce445988bd116a28a45498a1914ca1f643de80ab0eba00144b7866501a6053c3be87810dee1bcc3a3874906820cfc0ec820901aa2db41e140d582b2212442287b50fba03542e3414f8e3227fc3388739116602ac00285e114522a4c45e8a190fb225bc06986ed0cca1d7445a87bd029e1bdc37987450e8e1d2419f820b0b761b6c23a88a30c5220440eb83c2829f1c64338873911662a4c3bf85c112de1bb42a9833c81a719c438c81d305b208dc222823d0416053c51a400593fe1c64338873911662a4c45a87bd117a286451485e10c0a25bc37680050efa1e0437b86f30e8e0d0419f81d902b2082c29a8885095a171a002c7f70e3219c439c88b3145222f450c8605116a1ef437b86f30e8a0d0419f81d90416082436d88a9114e1efc06980048fef1c6433887391166154c549877f0b820cf62a289d3134a0cf44df46ed8e320272332c719189211040a78c8e898b273c2b887790e3202ac479866511662a4c45e8a65143213144ad86ed0fee27fc488892d06ca1ff40268b5f160d1fde496895b076210fc22087fd06520c8c0bd81751656077437b8c2d13a51bb65328a190fee22fc634898316a62442262c30b06be02cc48881fd0bca131449641fd928a09640fe80a703d5199639c86630a8a) (ReplayFast.packedGroup 6 0xd644e94af795ee274a5cdcd2313a5293e52789d28497092c4e946c58d8a274a3f9c63f0fe50c1e18389d2972b335c4e949ad935a274a1aac35513a50d5e1ab89d2852b0a544e947878f0e274a543ca8713a525b64b689d2971f368c4e94b8d9b56274a48fc91f13a52b8e57189d2906720cc4e94aff95fe274a4bac97513a52da65b489d296d72dac4e94b5b96b6274a3f6c7ed13a52cd659a89d293ef27dc4e94b8997aa274a591cb2313a52dd65e089d280a301444e94b738c7e35da5b0c63f1af12d765cd89d296af325c4e94b5399e2274a59dcb3b13a52bbe57789d2837706ec4e948919122274a5a3cc6513a52cf660c89d2965f30ec4e94b2b988e274a590cb9f13a52c765eb89d296272fe44e945bf8b7e274a53bca7713a52c1e5c789d295fb2cbc4e9497f92fe274a3e0c7c113a52b8657089d2844b08944e9421d843a274a10cc21913a5088e11189d28937126c4e946df8dbe274a309c61313a5087e10f89d28c9b19344e9472b8e56274a398c73113a519f633e89d28e671ccc4e946798cf2274a115c63f045508a631f82288dcf18fc373465f8cbe274a32cc65913a5195e32b89d28cb7196c4e946558caa274a372c63f0dc9278e31f89e28ca319444e946118c22274a250c63f09411a0e31f86828d0318fc340449f8c7e127a342c63f0d091cde31f873695f30a1c1c04adf85f629340ee834495bb11a423382eb06e12b661d28a1a959b07fc3068dac95631e7c4c44aa585f62a62551c09911bd2a660858c7e95230db41e588c508ce0bc406c47c38d621f0c5ba8a50950b07145e64a8395861fe20f0c6a90d5e042c1f2832306520bfc0f08621141e1ce42c28a759ade22d251fc04d01ca2e4c4c98a52947b0f843a88b770022294a51cca5316ed28d62098313071d28b61f08d4494570fac53849ff87c2307a4f4c04d06da09424e4c1cd10d126c61e587e893430bf41d3832092730db4462411b8e5a2c6408d46a3881a1a8a438c3cb1a15214e05c83290672282431a88c91a85210e1fa834090771d24551458788321d5c3d08586903f1c7c3a1840d09e219c435188c31559200e03980891a7d1b6e39687928c3702bc40f8a788bd31c7c50245e588da119c20e86ba89e31ac4502435396ce29ea0c2c50b0a461792098c35f0616002c06e8bfb06a504be0be83b1088d04563a183a107ee0c0c38f88b3117a22d451482871432186c51b83410706052c2208a050eca02542b3812f1011021e3a183a10e3e1ce430d88cf0ec61d9426c83f706060d0419f80f7109a214c14383830702054c04a8567056a06c43468115141e00c455086db025e04c440088710002084c33a823309e2021a07bc3f706061c7c19f83410e860e843b1876509b2268c22082af0466020c07b814d0bd20b840c28ccb0a0d186e1fb83030e3e286441d88431346110419f838102960abc041823310062c9a2cbc73d05f61c7c50d8827141227ec46488b519f21d8c46887390d5e186c49c8596881f0f4c2078148813b155c04e47ab90ce30da2f2c70f0bc91bfe1dc867103a6072442787bd146e1eaa2b2c5650dfd255650087688c0b1cac3024943809a19f41264941979622f249cc56514b1182e3058b3c828f0d9439a80e5028d23ee668820b03e621a2244c67f0911237e2bb8b5c91b3042c17e874914b100fe0fd803e8a7f144406f853e918b11b423281a101b122ee3a483830ebe04340878be080a7340402948ad8b460c82454c0d115b51f963f28738914f121408581430c7619840e28b9491470ebc046489f97e224e23f2c7e50c4922263878615189521ce6ba84270df62dca435c40d133d20163a48c3c8ce71d0c52c4491877a1242336c1c503ba2012253cb6d105a28743e2867303ae180c6a8866d094e18a242ac759180d158e1fe83a10ac5212603188de8ac71cf438c88b3117a22d45498a19146e2e5c3be8563087d211639885090e2a0c3c5f440d58762100c06a44078626101a2b8c72f0ae119163b1876509b219142644411839e0bec1068bbd1599060e181884310760cfc1c0820703050556208838302aa1dfa408c3cb12851fe617e81dd07460c82207c3d319b6098c6b54385918e338c55f42b784de0e3a138c385058a09c20acc40f07020adc3be409b8132026c0ac47f78996133c36747e98ea21dca3efc75912011f7633887190e7222d451b88bd14321cf41dc87a719962f6c50247ab8d622c72376c72b060d1b761fb8c408c9f157447a460794fa25fa302c75319450dbe3a188b3117a22d41438a19146e0e040a5843f06de1d8a222c7430e72281445988bd050e28641c0814b087e0dbe156827905c100ee0d18a5300750b5638e84970cd219220afc1d7047900864b781a9188600844d083b707720b52010c9451886057c21d80210f5505fe6b086dc8043142407985cf0b2229fc222802108f6256a010c43b01e614242e7859114fe11141b7855f0e5a31c41ff84010042181c0bc817f0e3e18144d2891113f6126c61888b513c61ce2303c447109e27ec50d895a804310041ff80cb0e3e0b4416e895b0c0a269417d882713f6126c51488b506861ce4103866113c6008412481e91a4d11162af80c1181a14242e7872d18e21c7c303885115161ce44d28c5d0889181e22083f507ee260c3ab830d0f361c541cb81c111711816303895a88f7)) (q (ReplayFast.packedGroup 6 0x69404c800b13b6276439e81210d4e04e44ad835b06d20d9c479871901820cbc488828d04ca0614365883109d213b427089d3054222d4227845f08ba28dc1c68761067a1634115c5fb138d06161328b050c1e219c0c288650eb61c5414782c7082a08ac398428d93b21a9c4a286d10d9a0f04272860f127a281209cc9d90132114c08589db0e7a1a9c50287eb0cc2233c5328a1b065225bc0e28361125a20c42f38d688133276409089db0d4e003404c828d09a21d6c569896f015e256c09c83bf03d702b448841c1801609940318900834b265405189d902422c144ed86a7034a256c0f5800d08a6070426886cb0da21d6c30781ed04ca0a3c51a81c307ea25bc1038aab106a28dc3f541c189ca13a426589d901462c140d2895b132a07ac006845313b61cf43538527194e1c2c4df81c10fd624041c78a35118602d41fa896f14522d944794453877e0ef448880631289070608589d90d4e09940e081b5128a1b3431c83bd0cc228120f5cb05034a256c090800b0a1a02640f5845907221d6c22984d083d714340f5854189d2114e272852683d7104c4b7841707ea276c28689d909a21b443ad8893072a0a4c0f58599138e1e942ae88c511e507ae0858ac1081e170448883bf1436209c5498b96834b0ccc0578a7d03d609dc36641239306265400880a3024205a40d28123036f02ec6c041238246285c3f481690ea22c1435381b7001a02a46c04099813200320dbc619036e06f40e08613071e10f406c845508a627d4124824700961a02091c9cf184a25ac30781230019069600889db130626540518121142e06944b5850b139e05a42f089b9139e05a45ee8d90858f1cdc162c97f12f9069650b871902d21d4458286a7034a3682139cb050ea20e444a28999051e217a0d2c5090e2a18643988b8113c6180c23787e482432c1435384cf0d321a5c090896b133205a413988f31256077421e8da102f7142439887148243276c582817b0d361a6451a896f099e02644ec8b050d4e00344808063128a0484060895a82430ef409c40a3932a069409080a3017223cc139c55d02d3271c61185a70fd1028e3538699146a25bc4ec82c512b6276c05f80a3122104e643d8a1a824306944ca81390a820e34012802902d2132c09082730da105a60d2899513b604e42a0838d058a256c4ec80bf12220efc003802902161cf416386a7024e05940b48a350e121c0458a8361140a198431c88308a830b144ad841302d305a418d42c5801229ea0b4c96f02d2276a09cca170fd204e4611427391260a820d2c1a50d36285c3a88009000e150426586c904e601dc16280bf024e0e443898b428a831a6c50b84d104b3142c5a141a5932a096405f81a484b31a6c16389d900120c4c2098a7b08b2256c12c83bf063702fc48842c7891a1394365425993b6276439e869b0d4e02e400f80c311e6256c0858a050cc215342af89bf134a2f7426084e10d950696488896f0012276c0b48a7b12b505a64ec86a701470bec1df87eb119e29941914011932a260c3ab841901460e24008879f0f42271c0d2825902d20e4212cc9c70d36096409c800d10be1344146c4e909ca2ba212cc69b04ca19ec36884e50a92329c4df41a58f42271c455816986320c6c00681398aba02e447940118712265420c8757002222ac1c6870706320c6c3ca800d017e0cf2008c99508321d5c00887970f2a0fe43954011932a1064008838904b225dc2bb816909a213a42728ae9067a030409c80b508ce0694234425988321d5c44c83910f260c6416388b904b20a344e3846914a636021c4c38913291166274856e871326cc4ef85870fb5096614682630a81069635d83708193164c3b440a39306265420c801112de1a9c1cc83c507960f244ad89d91222028c4d985931a82286a051c99513060f2c4ec83c512b6042c1e48911078e1b344a28399083200444b786a70146161c4e3858d0aba1da42c188f3119e1ce453285590cc22dbc54289a4814726544c1841901460f2c1e38757137e1534064854911e61e4c4e38695034a19ec36884e10bfd028e39689bf0a8a26cc05180ef8a962692051c995130610641e587050e0e0f1c36689e50cf6028c6a740c98f4203ba051c995130610643ab869501461e6c3cb872d0f420322077c549138d028e4c18389132a0f2420c87570f520cf2008c9950626004407784cf0146353a077c3cb078e1cbc3ab86d10996028c4638c891a6e2afc22c83630f2a0964479855d02da002c4e3858701dd028e1e4872f06261d5c1c480a3067a32443ca84590ad1028e39783130eae028c04f8abf0ad211643c98c8b173e194438a4011932a22bc51c828d0eae00442a08571138d150652585408ae326542b88d80947315c4479875715a622bc1898b7119122afc68285871af915c618983630ae22dc44578c89058628e245dc3a911750a9619380e506c63402114c3f905961b9c5cf8229099a133c00481b3024e01cc60b82a490530eec4144bc193b6172e2e589c69507042c4f18a82977b0f443f449d38e321ce231fc63f17ed04c631f81308c2f18fc30b43f98c7e0fe2203c40713a51bb637689d28c17182c4e943858c7e0e12422c84513a5181630289d29287250c4e946078c0e274a5cfc63f17f91b8e37189d2898b13144e9497b92f6274a4c7c98f13a50e2e1c589d286b3) (ReplayFast.packedGroup 6 0x126c5d94ab187722d32537c3b9144f289c39c4a3f8e322e5a51cc193034e01e240fc79d0bc11eee3dd881e94631ac421e4a03833e11a2438c5cb09a11116181871f0e720fdc45988bd022a28a450c8b2510e211040418444931f280c5c549798e5a173c3ca462b818e20b45048a1d11922c6c31541cd87ca0732155c7330555251e26c868909911e1e2a689aa8bc317843b9462d8b3616ac268422581ca313424d853b044a1e1a039c0730c59225e0728363158e0424152804905a620822bdc557136615ec2a6855f01e608b466a89db13a619844d2804f809e126c4df48458a1616644f2457b93b620ac4e944e786161ccc38a445f8b820e763988509147d093e3a58ab08407263c422405384062654127805303fe15ec59c875113660e7404e424f967215ec57442038e9e1d342688a6f040615ec12789b2840b13d42ff4203840608143a6874f09a2256c1cc8053038a15ec19489fb116a1bbc66a8938840b117c4964007800e002c102445f946229bc384845f09031204699445f8af61bba1d1cad5043e264424e42ab843e2a1a127c551049d09d61698d56849f308c51c4203928e014c0f7820313e217ca029c24f12b62c342bd874b0e9a1d443848897073228c436184e70c7618dc24084e30eee014c4c183a31289014e380870905560aa4175889305de118422f8b5504ea1a1461a865f093a038c02948978e9e1d3426887090d8618dc330863b090215ec3a88a9905fa225c4bc4b2380ee2f7a586c9950af6093c59c8ae98ea226cc0a8c15101392b0e04e89b2849f15ec561824f06d230d2127cb390e322b0c3848a310d8618dc330863b09c60cb43bb89470e7222cc54984dd0e961d4439d824f13292b0e2bd89b30e1a0ccc1ee83990af62ce404e8994849f1c642ab88f306be0414127877f0b8230742fb49478af626ca2ecc12d018915ee3a68a17128d0cde37d83370c9115d627b84ba8ae715cc2ba45798af215ec38a411b85e21aec17485d90bf6046a542c04d158e042423580e30d75293627b81a70bf9079e1ae830b03ce085c59b8d1f05a61aec02582468f0f174403c8c5309ee12fa376c72d09361e1c33c8c63163a14e437686370c72143c27284d08d4714243028c630d45292e33c8c63028528fe24d8538811f17e404785f4947316ac3bb4a1f8b9e2d8a503c5cf0f21277e41189c78b4e1dca4dccac70bfd11161d08444933f1c944cf47c3839e1f0a278c73d09e105663a4815882ab1d240aa410386da040a197c39f065d06061db81808133068404c48058e4a201241dc7251075264e1b18a3e8bcb0d842f24653875e194a01dc075007517862d38d348b7317842dc44f98bc213e22eec5e10bb9176e2f085da8bfb17f44e345f78bee271a2fcc5f9138d17d62fa89c68bff17fc4e341a38346271a0d3c1a7138d06360c689c6832306444e341938326271a2e4c5c9138d16762ce89c68b37166c4e345998b32271a2f8c5f1138d13d627a89c689ef13dc4e345ed8bda271a2f5c5eb138d17462e889c68bdf17bc4e345d38ba6271a2e7c5cf138d16962d289c68b5b16b44e345ab8b56271a279c4f3138d16a62d489c6833306644e3419d833a271a2d7c5af138d169e2d389c6833f067c4e3493d8d7a050a49cc6c316790a6614c824a918f1cc424d865a918b07d430548bb948e302441248b987762932457c339028522ae32a8b3b0d2a2bfa333c1d70cce21ca450c9c90991227645e8a6510f9060e20681828d730ecc335871b0dee1bec01988c101ea191c45084d90d121ae244cc00b0012031243ec1d719e9026e04d8a1f0f5921c61d089a290c7045443142bd8cd6083415e410394a6086c081899281db1cc424d80ec90c7021c41a89fb1485217e07b873884d309a435f82a88fcb042c1dc86630fa31ce454c88bd0dee29940f08a048f7f198c26447bb8e7a1c6c33184f080731ccc69b4037806e08ec01c87ba8f531cf450247a58432250a3d0c67f166519ce18186728f33068444841878fa2061a39bc48517ba15fc42947038cfa1c0a383cce118cd1c0e0268b6a8dd70ef435881dd0cc621ca365c4e309be1302364cbd303d207ec56446a390fa24ea34dc3bd0d622b7a34cc1c517a519466318714881f2274449828b0232103a064c3bf019118b607080528c0f0e9c50345fb8f2e1d4c31f45e7815e181a29fc49b0a7d04c639781308b0f1c7c3a48c13109a21443518a8b0cc63362150c6c104ea0a822bbcccf0c5905761b08751079621c42098ad308ce0ba40ae4571942e312a0dec703037a0d422aac21f16d2143459144a7839622ea22ec6130e660c5438a445985fa0e94190445587ae29c2229c75114e10cf608586631586228a197c3fb02ea1102163c36d07ea2b6c06584211632294c0238108851b0f2c49c408d87760232135c4a91a5214f20ecc36d08aa1aec0d2c0e1069d0656231839102321aea0c2c365149d04e61118b2b176a0d42090c3bf1475033e0318d2c81030e9c2298982807b0c7430c89f5125a2dcc01e8555019d00f64968b730c060c7430c89f5156a129c413882d14521f1450e81d9041a0bec0858343179e055c58886eb0562020401e40cf841a180c17d810b161a2ad46a88bbf01a2033c413882d093228bc3e2886319d21bac01c87be81470c64135819481330bc43cc40118022260c09189950146))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c4df89a50b9e03945c4853d09fe0fb466a892d06ca29221f6c8b3116a296451b858e82a31cec1f681510aa230aa0a8c5570a2e10ec18e8779000a054404e8c1d0c320ec41d789110b5e2e1a39dc5570a2e2ce4029800487db1cec2a883ec8e8310a46af473b8aae145c002809d0c320e641d78c270ee10fb64ed83ed0b9e1f6a1f6c3ed13b610ec3ed81618e5a25e43c8808f02c217e21f6c73b13b6155c479843b063a16bc2a28553137e26942e789790b7614444b786fd013609dc1f6473b93b61a763b9862d0a8a26fc39685cf0f221a543b8468b89ee01e22decb851146260c1ea894488631e443ca816188621bf416681608b77173c288843112f114460d184f70bf9101627b85fe8137026c20284c9970a260a244c9cb15e110164a284891222018c20284bd80c634ba244c09b176d10164d985570809121e1cd8aa4880b2de447943f98cc2278c418893501be0354387850f0a121444006837b13662cd42ab84d1000a092e36f89da81bf19844f18831126a035424d873115c214e40b6824b02ca231c1bd82cb00f2012c25e84bf090e13dc006855d01be23ca0b2c61102ca32ba125c9b30aa2155c2e7800513b503563098219118d026e4a2871f13f622d406a89bf0e72198404d85510ab215744d989a511e6142414c89e310621cc424d8ae10a7e013402180e3001a1f341254299979a03de0f68c98813727ec45a871f0e7203544df8827152628a44a2809b0806321420280cb040e0a641fc877d0f021cf42e089d914be03da1fcc2070cc21b54321873116b503de33089bf061224b40fa8afb1a7a2faa04dc9fb116a1c7c39c80d5137e209c514894513b61cb42e7809b07f203dc4ec8c2b15390fe633089e3126a126c5f1823281ef2824464885113f622d438f8739104e28a407b898307660354184892d0cc226fc4a2861907f219a44d28bdd1366155c0f988f3177212240068063122227442c980c90d16132426b831e891307d4058848912221a9c06443f996ba318c11989a50aa6157c4d98c9911e508ce11988c6861326fc335882b0cea35a462782339712027e10380cb169d026e06a89bf13b6173c4fd88b50e3e1ce450488c910a2209c51489450afe08cc61589d9076603dc3b4876513061a9c39d868b0e82026c496866b0ce235a45c784c915d20c2204dc9bf0e5a198417d871f0136032c1a083f50f36027c4f189350dbe0596574849b1752134204fc8c503ea19a41fc89a509122c141c7839707a6027c0b28abc81371cb433085910b7614ec28489b30aae154c47989a5009a1b2c24d85bd09a2278c0a2809a846715fc06a89bf13b6173c39689fb116a1c7c39c8a09119221444138a29128a1a744ec83b301ee1d944c1873b12f20fd437e865d155610fc220807b04660abc0a682e08d3b276c3308b390b56166c3c884d10dbe1a7466a89e315f624b214cc66113c61f0449a40d593f622d42a489450e3e1ce42a2854d0a9626cc47989a501aa20ec14c874513b120ee330892d106219ac422848518c620ea3a2c94513f622d438f87390a8a26cc2a688f30a96269450488c910a2209c51480f70e8a260a5cbcb5d193120ee43386348e8b32642988b5c8d9302e458245318d92278a14cc661009a1d7461585a70152208c54e87730ede02e400689e3053103562a48827152628a44a2871f080632142988b97107627644c185a701aa275a15cc54d11e60ae44888545016a26ca34cc3af05f6194c1908699139d0ae61d78aa5075e0bec201871f15b60c8c06b8531104e28245148a9310a22aac3bf878108861d1432182b917dd035638f8bb3117a1ce42a688f30eba297c41580b501aa24425d9c54d11e60bec3ae8a651766297c00280b5176e24425d9c3af064517863a885e09763065c488440f9222251420789829093239446d88491a5d2e7e1e2861a97230ba45294b8b804a05223d0c1fb0f412e1e3a88b9118512e0e631863696e726ec4964b3b86c2308c2f28b3b03261aec2324b658d622d925b8c7bd19bd00e61b0821f00712ad60ea8ab496d70efc6794b6583ba21ca5adcc630cad2d3e0858b8295e30efc0858ad7940a1bdc54c4a1f917a299467a49cb8d5e1aa41df810b0c421ce445a8a37199622841808a98912b104c56988951161155633f8ad685571ccc10f8b69055626ec2aa896d1a3e143416087cd0c82346a477c73505a62ec467f47df87ee0c0c5c347d38aba30aa3d7cb4f0e711b161ee861a8adb09bc3ef44ab8afe2792080ca8f020100ee5c980e5007624c200dc01b0651034e1f280d2876f169c3b7439396b6037436241ef80a60c2c397860f0e2a07bc098876f00da30dc2b6868509562bc42dc8a1f0a2908ee1b481c78f5e2e7203fc3b70e4e0b64335820d19aa130c45988bd116a28a45178a190fb228dc1c981730476272c0e38cd1080201fc0bf87d311de295a5acc0d9071d2d3610386010cbd2cf638c84f095e70c2c579423d917a22d43ec87bd190208f226fc5f909be17f2314c5ab0edd11ce0ef84730c510d1e1fa844d08960424065833119ee0d1a59dc2d3034e1792599c10f16b11efe27185bc82ef0fec0bb468d87ee0c0c3a1884d109e21441438a3715160e0458d876519b21a3426c87be96370eb4665402798c62cbc013863a885f1e543c8842f0dcd2c3624d8686888b0e842224ae98e62) (ReplayFast.packedGroup 6 0x13c4c1886312de031c07b80fb815a03ec05f800c81f70c5414a86a3194d03de4ed85630af5031e085882b12821ce2027c6a70012244400188f3076601f44d980bf015a00343098063128a2e94453897c802701f44d980091222000c479810b009e22f445a8a65146e004c4e7894116f6260c4a28b5d1a5d004e48883b3136602fc00986a70ec6005e37b8322802726ec1d98afd0c162bfc00681c50a1a2684063898312de21545b44009800623cc1d9807d1366042c0bc8009125a005c02788bd116a286453287cb146e2ac42238bb707ca0ca419183f512de06bc17c86f706b21d8c06581e104fa03ec00981e2809f1ce42a6855f137e269428487310936037c2a18b57047e25fa00bc009125a000c47983b300fa26cc3f289cf002e2824464855f0a9a26944df8845090a2f742bf85a50ed213443538860802f000c47987e5139e002449683b300fa26cc19481c5002e19a44d288450aaa1c3c30684d10b4a279200bc3b306461bec37b8329035e21e41f28bb70fca05e408587390986281445988bd116a09f45178a190f961fec51b8d6f03c633a45588ccb128e004c00b864701f604d41088157100213f408b4009800623cc0bc83b3021608b438b813f0c32002466a866b116622f445a8a99098628bc532832903aa08bc51b86b8801308b409f800311e601f44d9810b001227ec45a87390cc235a42a6804e801308b409f83b300fa26cc19481c50589000e1d9807d1366042c0018173001224b46b48739117a22d45328a3704be25bc03f8945016a244445f89db0e5e0c2463180f70916123419389f90e2a14340068bc703da088c13340f7876621bc44386a701ee18ea184c9a500fa26cc24f828398ee066212fcbab0135002603e89b302e6000c4d283b3001202e4054800d0c1e0a0c4b782fb04be152c54c8983137e19a45a08b0502f50a0e4d28365062a085c594819884d7076c507400982e6000c4d2807d136616942d4859909a200244b7814703310026306807d13661d7421d831d013609dc1f9825f13061d64004826b0cc219a44828b05001a05ec28689bf0c0a0ae44ed426b85f60ecc54c425f888a19a443140098012002c582856c8333152c4df41918346064403c417380060ecc03e89b3139e24d45b28199163d000e03e89b3016a000a064c9cf021624b44188aeb127d000e03e89b302160c74488800312de03240b9827704be24b403f813f117a121439c8cd50cc225fc57f80070d4e181c36b898313b610a405c89f70019097e03e89b306ca08a44e78ba51a2a1bac30389db043e260c2148406845301340a3858109420e4a0b9c00312de244403e89b3128a05cc0998199139e07d45e9419982161ce445e8a65091233d20b9c91100fa26cc09f8845090a03dc3d58c9881ef01f407b89b282a319e414c413f925a042c4e78831113a1ce2064c00312de01f44d9810b11922a2c39c80c9128a20ec099c6610a62013457780a9027d032608588c915161ce44678a6500fa26cc03f8531009a0e4c45189ce80ff299400ccd6d1259000e1d9807d1366026c00188cf14ca1a645d5892c8007026c1d9807d1366006400185cf13b62ab44688631139d000e21d875d063a026c13b83f31222128c03e89b3137e01fc15c886313b6260c39586c90eae04cc1d98cd119960bec001401981360ecc6688911199610ec3ae831d04ee0fcc17d84a300fa26cc06489bf0572276c03f88630e56260c36487570266000e4e78ba513aa22e40ee88870b2a20b4504862b10b621b440e885108fa206c0b980030032097c1414133908a25fc63187150a1a240405c89f280ff026c4df82b900fa26cc375807f0942273c2c0892c819301f44d983b30a120324396873113b61bac46884ab139d032603e89b30a1210ec3ae831d04ee0fcc5318bb90a7a126c07186eb139e279442280b90afe169455e84d1001a2b9c6b2898280fb042c2ab88f302a2276405583b313b608a42a883850e7219842a28553137e269439685cf177201f448885931ade2f6441a898307da25bc5db830907f2282418f892d119211bc06486a70c8218f203ec1510156276c2a889d902160ecc11483850a8a26fc2e7872d0aa6269439c86610aae23cc20d8827105a2824514881d10a223240f9820b11f63344423886d103609ac4c1875707da25bc18483f902e624b430c804d0cee066406580e30cba2d3c1fa8401040e083c3cd85071542111c03d807d00f204cc1608bd0833306645dc853b0a7a1c3c058800d03d218dc31c86a709521da42bf85f684d7106c50488c910a2209c514855711e615440cc81510156276c4ec810b076608a41c28545137e173c3968553134a1ce4330885f15ce181c4b7857f0d4e2e940728b6304d617da20dc4c902a227641d982290aae23cc2a880ab13b60e142a289bf0b9e154c4d288cd07db03942148b8912c633544964385917a22d453280d3946e034c47d42298452054405589db0a8a15442e789be845308a404d896f0aae2d7c479422987da260c04d896f128a054405589db0aae23cc21d87db0ad20d9455f841b0eae0c4c214872f17722d8c57183850fe60f4c11443ed8aae23cc0a889d909fe0bf43a187b112220fb465e44ff85fa05444ec87430f6224442ab80a511e50fb60a889d90e86042c2a882fd0156276c04d896f0e5e0ecc2ab88f30a8a)) (q (ReplayFast.packedGroup 6 0x23ca022c01905fa005c1fb8471125a121c33083af00fa26cc08580b519322e1448881ad104e28245148851067e0cbc21f8443040e0abc03882d1100e2eec10981e913c5006600b83af00fa26cc00189d90012260c3a88019122201141db8c2b00c60bec20182b917e611c455289bf11e624b433083f903123262031c009000627644c1875100fa26cc00c80170b4e0c744b7831300c626fc2848ca70e6a2d0c04d88f3018a03a42af85c9134a153c5a3833d139d026e2d385090e6a329c3a88c7701ca326429e845d12b217246ca849e80c7260c4b7831300fa26cc00189d90012169c3a880450eea005c085854b0a9a269447980b900c622f439c8661115e01fe00b83af139e20c44f188a314b6061450482d107ea214421f406394ca01fc2de8229139d011600189d90ea2005c1d7807d136600242d38045139e25ac422850b134a149c5a1862f160a1c54031896f05f6152c54c89bf0cd205ea031c0191222005c1d7810b066a1ccc14e87350cd2276c4df8739153222cc45e86f70df60bfc1808a2f1526299445f8d1905aa0ca40ed8d4a808b1a9c00c800313b21d4400b83af04ee01f44d9800902160c7430c81dd087a203c39c8661106224d4031896f06261ccc10f809b0d9e132c279847f0ae213042868045009a031204dc6110d2a05ec3f640638c32042c03e89b30012005c1d786a703ba203c39c89351062198421e827707f226fc2a682b911e6276c05480b9009a1cac0068b751736148c34a84c109e61b3a00cc00313b21d4400b83af00fa26cc004810b07ae2a6c5388c2b003225ac55481dd101e1ce4031896f07f20ae44df406380fa26cc004800313b21d441eb8a710d4e00644b58aa9025a207c18987c9002e077421e8733075e01f44d9800313b200242d3810b101e1ce433088311736087c5f2870f0cad0066004800313b201f44d9875107ae29c400b82770b4e132c267850b1a9a1b3c2e48845016a299a00bc07d1366000c4ec80090b4e251404d896f002e0e641d8839b1222260c3a889d7050226640ce805f1ac5005e00c810b0e7222d43de8017139e251403e89b30006276400485a7144a260c4eb86a71332142c2938a9908de2e9a00cc01911e6005c03e89b30a9a018a00cc017013625bc4a2807d13660064418813312690066004807d1366005c4e7809b12de251400189d90b4e042c18e8739117a22d453287bd144a260c4eb86a70ffe326459689f4802f251403e89b30006276400485a700a6297c6b88abb076e24444c18c2b05fa300447980a90172003430781ed0c6e198454c40098006276403e89b3002e002402980df117a28642ae88f3019200644a2809b14be25bc515891102fa04bc3e783f5056203ec496872302ee260c1ea8abb1572285a00cc0df117a15744798a650032002406480fb8cfe3642064cd910192037c45e8009002e01f44d98bcd038a0a64572894512de08a403f40c98a92198400189d9001201f406489b281bf002403e89b30006276408587390a921984064c55d0ab226fc47989a517ba02e450b83391279002603e89b3021603244e788bd14ca228c45e8a1900fa26cc00189d9128a026c4b780090f9e0fd451289830ea20f5455c8a170eea266412c8272809f0c5c676403581de26fa004c09b12de22f4532800313b201f44d9843b12222e142da894507d6260c0048034802f000c4ec807d136610ec1cc83b1075e0e6c488809b130625bc54d80098ea2115418989990e823072001c3b3000622f445a8a65146e005c02740038012000c03e89b30216032639c854900c726fc28480de809f0ecc0018009139e156403e8d210eca1d8c42d8589009e018c3108d5a80c7042c39c88b5039a2dc2027c01b08f900260018d91009e0bec4b7807d13660024496800304523602027c04f00060ecc03e89b30216157419088f313f622d439c85490cc215644df87371349013e0e28009125a000c03e89b30aba23cc5e98d908013000c6c8822d009e000c1d9807d1366042c00481cf00c628244fd8851116a060439c854911e6198439b89be80c708b40278009039e356a027c0030766042c18e89cf106227d4064873910e6135c45e88b50d52299451b8321003623043324009928a00242bf807d1366000c1d9855d11e60544009ca7519a9002603e89b300062f746d04003876601f44d9843b063a000c00489110b52004c0278063045a33541ba88bd14ca097c4b780fb134a2f74242884513ca02fc07b8b810e26143454f81b31ada045e3d5894481f7000c2af88f280c7013c009807d1366002448883b3021624b40318ad7018f16a433480bf134a279407b870f03d21552031c04f002601f44d98009122216a435380630cc219a456589a480c724b403e804f00120ecc0858739117a22d45328a3707ca2a644d9891107660bec17e82ff006625bc4c184d90d4e0ecc05f80ad065200340e2821700c630dc3698945091613440ed86ad0ac2283a027c01300fa26cc00489110216273c4f186eb0e7225144a084bd1305004e1d9831d002624b402780c7139e20ac4fa8872818f01f44d98009122216a400188f318c6031c4c180bf16822c140bd81a881ef2a245f240c78876000c18e801306ea24b403e89b3001224442d488f310c603dc07d896e809f10ec001831d00260dd4496807d1366002448885a911e6) (ReplayFast.packedGroup 6 0xb161b0841306261d44569815d032a1cd45e287470af2049a161c3130f1a27b42848a8c826727fc17581f5026613ac1898413146615ba022c54b0aa61564301871b0cde128c16288bd116a286453287bd188a0b0c2618a2705ba157c02242b187a2271a022c49f008a23cc38d82b1059e26ac4b486530176254a167c72d0b9e298c4d942b1859e25cc60284f107fa0c2415842cf8806276a022c3f5059e011447588ed0e6a298c2e782d511ee2384602830983ba27ba16ac35d166e29ea167c92511ba31dc49142c58e361ce2161c66f08e50ae60238c7712490ac64b8891b11c623e44b041cb87521d2467d81cb166508fe185870f0e0a1424286850b14fa18dc31d893b090a1234006849d0d0a088c11f886483071d240c141c78562071c4d289b30572097c4ca42b9936602d46c0429d818226ca0e3c29d136506561b081c708260c4c0ca42b78e9a34aa14ec29d05630f8c4ca429d8ab20a744ca42af8d4e15da14ec12d1846067c0da85e10e9a1d3c26885b50eee1ca4276822b015a237c0a442958eb20c6415b428197222a4213ec7310a721b64387870b0cbe21fc1c742738b9e25e45268b1884bf308c4ef407780ee108436d807f0f2d096651c85f90bfe174c3454251899e2662126cc6312fe050c0e286a710f60c820e6c73d13a61ea445e88b50d521abc5328a37064223440e6861f0aca21a2122c5110df9090e348868e84830ffc3c140958b5e3042043c71f07ee0c0c4268a2906822144545884f146e0a1c3a183a1010e0e0c3b1876502a6025434685671011051e1b5804d028d00162ab8004822b1c7c08a8738847f1a8432f422f98461dda114c6df0f35086e30783190e29084e28585c913ce29fc5604211938e1ddc385874d1302149a0fdc9990eed07963968a96822b22cc51486dd0229078e33f804d01d229a412641e18e3e19ac53641db80a61dca0ecc0530ca10756563889708ce11b420f841d05a602442888d490bfd071e51a831308c2336c16188948207087c33e810283730c546c441b59846271a0d9c79f079635ca0d7c6bb027d06b60e28b8280370c8466f87ff05fe0c0400d8858834b2eb45ee41a38a121c141ae80bb06a50626285852113321dd206ac67d01a906163078554830308345a7417d994e0b9426e85fe80b7016c31641778b3e1d3c2858b3e82e7167c43b41698b4e2cfa02dc76d0e9a133c39588330dbe2c843c8816f04e206fc0058b07037225d429b807f0b4e145201dc0e518ee1cd4284849f017214f41938821165200ec164816f18a5015e02d805702a30c0c25341478cfe094209fc519147211aa09ac67f1b0e1eb442284d082670f8469c412f96863612081c361083a0b4c35d8b9881ff15e42be40fb8b3608aa04dc34d059201e4629809a81df03ec1af830b017603bc07980bb000a0cc40e340fb86be2bcc4ed40ef86660e645614063822204345504047937e051c4e28045808a26fc39a80e506ca018c1938b290436087c023893100f203a40b7849f16c5011e023809b83460422031c9bf008a1cd407283651a0229540d18349126101164df873501ca0d944108713008a0c9c29e8d010ba2068c5874045937e03945c68365069e081c4108713008a180c38d86630e7222cc5178649092a2d12022cd91137e051c1b288210e220c9c3d085cc805719a44d24019803203fc022401980560d94031801901ca1cd44c88a49150100664df85450031018e0158063042e037454040638436294c1b28108806b107c4ed402d96f2244200cc0191366051c0168034808310740d2402d8082051c25080a9122e294c1b2804319d6003435d8b16803300ac04d8029136600b400c80411326128425d836501522b1c27b82d300c617c45c08a6a805b02a44c9802b0482091401684b108fe06d40f2801900822b1c6758525016a17fc2fb806b0a32177c04c84cf05a601e437282ce81bf177c2fb409b9366037c054809b0019037e020802b03f61a0204dc02b03d21a04020404580560d9411f804705a60d3a015c3650136037c0848045013600ac1b28047048631ca074c04d0211037e022821b0056037a022c02b013617941b280450d76112c0d240df81c20d3455b807881372e44081406386ca11ac67586ba8057018c2a5809b01be037410b800d0172026c10d80df01fe038403c80dd0082018c29484a1042e15144cd800d005612ec2a484f681bf026c10d8a5306ca042402689a50a96018e04d821b14a6018c1b28ba30212011c064c8ef137d026e0318365165226fc1b281d9048e0134077407f8ad6176a031c36500c601fc12381030696042203fc0630d76063c6754063862e339a020c365043e0d5c03182470082011c193889080c7087c1b2807d1652018a03ec317062a2a02031c703006901161b282470206011c63940198ab215244d28993137d005e1e581688007026c4df80ef00062764004807d1366018c47980a9008a25bc00c8017075e042c05c800d062a03244e787f913f622d403f8738819302e430c8845067225ac453409b801201f44d9806311e601144b7801905fa005c1d7800313b2169c2848ca70e6a03945a183270a7a2a6403f85c900a6153a031c04512de006400b807d1366000c4ec80090b4e157c2a689a5137e2f744118509139e2a0c5a1845d168e0032022c019002e0ebc1fb804508f6))) (q (q (ReplayFast.packedGroup 6 0x1dc3cf86db095d063e38f866b131e257405d89b4822722f45328ad881a3090c0bf40cd91e6157401bc303116628a4592840b07ea1c7c10683430f161b7445e87d914ca03e436a866b03e6063c089820b13b61c7c18183430f1609ec3cb85cf0836172c2e783030e3e0d0c20488f30e960334068887912a60f744db89891ae617b426884690d820b4401b894482270fd44738113132e034413d874b12f22632105c27904f61e5c2e7820b0826106e3eb88f4882721d461a427993ba24546118b390f6e30d20c7c20d116628a43c589db01f21b5445e8a65116628a436e820d0f160c0c59281f3083610d456383f504f6104c3cb8b310ba6251413c88931226063c234443587ea044c481899704f616bc3a587971822172c4a6876f1662227a20dc8bd14ca2b640f98303116628a459283f5041a1e2c20d811313ba0b544af441b83e6083418188b314522c941fa878b0dba03e436a827b0f2e205c2e784130a8a2632209c303116628a459283f5041a07cc38f8343019622f43ec866b158e104c4ae8369069a0b446544413916628a41818b2507ea0b544ad427b8f4614644cb41f38e3e22cc514820d0f16102445a8a3701f207cc13d841b1282253c4d943ab817623f213dc1f30e3e22cc514820d0f1603e433589db116608341818a290686032c592840b07ea1e2c20486dd116a28dc45e87d90daa106c47980cd01a209ec20989450756334401b841d85b605fa20dc743075a2c6c3b187650d12165421a427b93162634284872d0b9e14f20f9c71f11660c0c5148b25041a0d0c3c584090dba22d407c827b146e31541fa81f3128a276c36a8995082714643cb85cf0ba6224c10583df1405082e46d80d1121107ce1d5820b19a207cc21a427b916a28dc62a88b3060628a459283f50dba03e436a81e5139a09ea1b7c8b314521b744ca427b916a28dc45e8a6504f6290c4a6427b98aa2b1c28c87970ba609ec449827900c223f213dc9451662256a13cc89318d507964598a29041a1e2c4ed41e18b9e2b1c1b48c5b0bf225142bf81e107ea25e42fd834c83c30eac3a18303041a2c9441a88390faa28dc3e283810ece09ec13c823682270fdc28040f983ca03e4335871f022633644598a2f1526078441e86f30b82173c3bd89da8697025c08440f9937e0d2c1b780f886970d2c4df83d70cd603e438f820d0a960f844e781e5134a0bec2428845016a24441df88ff03da25145288827145228bc5a785330c9507b6433863b1b4e07b4564434b869627621f0c825113629945b6434b81f226fc1a5836f92b615142c5434b83ca03e411682fb0006152c4ca89a518462b1c1b7898306962ce44ed83d70b4e277c1db85f90732172c45d896a86df308c00b83cb136600f44e781db056f0adc316434b8cd61c7c406840d0e9220dc3e388d70a5e1e120f2c1e5145e0784379871f1526044c6d0883d0b821dec106866b14ae192c06584950aa226cc54b82e18e5a276a0f2c66b0695044e335871f0225074648883db12b5063e1cc83e114a22512095c483092501de3a5879f07ba093c1b4846708ca294c0c7881500ed03e6479854d0aba19ac38f873911e60b84106866b0e3e22cc45e8a29145e2a4c53287d9019a295c0f0864b019618043798609092a157c07c8499047221740e2812b156a07444ad8945188607942428d5506dd0796533850913ce07942e0877b13510dbe2428845159a13421a9c9bf17ba2692170c9cf0cd62094517834a82670f2c09941b9837229ea156c2d308c9052e0818352810f1be428d85050a06272422d408386060fdc1d08743010e11044d1808306de104c1c0814b055a0b82209c71f10820a1c41b88c310bd101e0fc8da487ff07fc4a2426f84de24021fcc5a7044e288435386c109a218942378172836714242868a89093a19040c2406f879601bc3a884190f3e06cc4bb8c930fd1089e2d3877483771b7c30884cf09360dec4ba81bb0cfa21fc1138b2103821b321f9c5cf14990fb638d89c282c3173c0b043e58cfe07d44f443c78c221cc434a865f161a195a1d8c82b07621984106820707ca35a41eb8c6302860fb41e389db0bce256c17d824d07320e9c00843c7932a318c0a1872b0cae1b7c26983f3128a1b1c1e384d087e71d7413b867b0a92146412c43ed8006179c4ad43e59ad20f944ec43eb87ba08ea1f2c20d0cc20ec41ea83d78a8a26ca1eacc6302862aa41e3c54910890ece2a48c22876320ac103820d0cea313a1d1c50b13c90e6e0f68944872719d4627882a86eb184c006409f813e196a1b2c72719990d660fa894486af138c365864d09750c7e1b6834c827f146409f831f0f290d4e4b68a4e869b2b1c28c846a869722cc66c4349860610343af43418b4e329c39685cf0f3a298c25485f4833b067427b85f6843f0f2c12f40518746087c028433d98c622aa0d7c5d3035d0ce63ab84190f250cce55483b6865f0f1c4a2431f8ba61aea122c2450f290c2606583f50fe90b161b682c514a61084174846485bb119c236888f02d60afc03c42d587ba0da45638c2308cd0b3e1f08944858b119c23684230d750b0e3b98a2d142d0576284886a82672cec1b08019062605742098751146a2b4c0ca88b1058604cc64484cd099e1af460a860d0b720b1469882cf0a9627aa167c55d11d10b0e00c8751146a00e459d86170585) (ReplayFast.packedGroup 6 0xdfa06dcc230e960b1c4bc408582d200944ad898300d224444d9874313a100964d980250be501663b887770e9a18b2012c08306ce00c44d980a7016e07dc006821912861ff200fc08306ce10ec4c1806912220e641d483ad020625143f889d906220c3c0f8800d003e00943f382a1102500c64d98551032a0f5c4c181690236276c206874906061c7c4d9808300d2244461189d9075a164c62a88c3119e232c514828715261fec1a4838302aa0564402877f0aae1a4c08781110b8e220c44088850fc21adc018853501b60164684820f0f6a097423b86b5026e021426d4195936617cc4c181690236276c20689b3010601a44888ac706da06544ad83a5041506561eb89bf137a020c1b6898302d20c0c38f89b300d224441ee89d918aa154c46189a5145201341a38a84823726cc2a889b30ef2046c59c80830a32154c4d282730fb505be28c85cf04e61c244fc848109e613a42fa411b93b2020c28c89b30876046c4ad855700ba151447989bf158e098a08dc9b301060d9c0b787db1366020c28c811b069a17ca0b7c51913662c642a289bf07e61ff20b5c51902d505a64d9816912dd05ae1b0841f1a2606bc34f4169810600642f9410380d224441d483a5075a25144ad8cab13b103de1b0893513c6040c52740eb808626fa041c083138a2654001895b036e020a05fc0bb11e5020e4ca800312b601a44888983073e08b404180bf13b61c641fe89bd11e6155c0bc8b511366213430d835d12de1f7c2c389bf139e31740ae40bf817a2764001895b045a26f447985571366186c1ae896f017e008205ec00312b61d2c3ce89c71366155c4de88f281072654001895b065a02f44d989950aae23cc034891113060e7c04e89db01061cec6158545137e011c39685cf12f205843c88a110b560b3421880790bfa05ac07484fa810726542ab88f300d2260c11689d907de09dc041896f0a8a011a05ec9950006256c034891113060e7c11680c711e605e405e827707ce07c44ec8743010625bc18580c3015e29ec10b80eb0386094c14482490cc203dc1fa83fd166e047e39789da81ef05e41cf8b51144e21343788af881d7000c4ad830b037a183c1ba83f50e3602b2067c61504cd031e4ca8003125502fe13b8082817b2654034891102f2260c1cf83ef0b4e02f44b780bf13b630ac3a580c70a9a26fc284834102d1031e2d38aed130625bc0798aa90b96212c2858a7f0b221f7c4df40bf87ee1c7c034891102f20e7c1168587139e2d443ef884d137e2f740ae40bd80d20fbc07989950006256c05f8719017902fe18585a713b630ac3a5872f15da068c38a8697017e1b3c2728a7b194e2d9a05fc1a3037102f64ca8069122205e4001895b13060e7c3bc83fd14f60cc41aa80ad016306144be40ad93c6289a034c0b111e601a44ca80030aae0a744ad406980d2256c05888f307b6155c05e4069815a02c447980bf13b20f8c121819f184616bc08f8c9d08da0bac35d855f02ce05bc4d28149171608ac2798068817f02c4479855d015a02fc0758983032e26cc07b843b13b602c447985a9033e031c4a287f118dd031e17e89b30922157c2a68353139d02fe07b875d0872067c0cb89b30b52276c39e80b111e610ec38c80ad018e25143f883df08c602fc1fa80cf13060e9c521826d104e157c1698a93134a30cc0ce40c781ee1d7421c8197136602c447989db015a0ef4136819513060bf42488a990abe273c063814b134906561e4819484db26cc07b80b111e6276c096896f05f6165c552855f139e1984063824d134906560ca870116f9065e05885f2828b0ef41c240f7816223cc621819701ee02c4479855d0b52146413640f7816223cc0a2895b000626542ae819e817b02b405e89b2815b02c44798c43015a02c4479819706ce256c21d83c906ee004422989d9017e033c4a283bd0aba16a413780f6815b145c0cb843b038e260c0cb836712b627641d380ad017e0034137c19706ce256c1b0896f05f602c4479855d153216a42af854d134a26fc06a8bdd13c509b60d482638b9e17e2121c0b11b01065e4ca800312b6051605888f30aae0a72058c0b106d60db4089c95b016b000c4ca40b1816a26cc2a880b312b6000c4ca8197016a26cc058811308c61aec2a98545134a26fc07180e8822702c4059895b0006265400c896f05f6065c05a89b3073205141e483231306209c5148553134a03a406582bb13b6146412c82e9069902c6059895b0006265400c896f032e02d44d983f501620e6410540b18166256c0018995003225bc0cb80b5136602c4052811313b201dc105cadb0196082a089c0b312b6000c4ca8019032e02d44d98c23022604f416e820b81d21ff205eca8f01790026004895a83e7014c48541e58c2a085413681c2801716d42cf85b10ea20f2c64c800b063209bc268418f84c6251209ec2810519044e3cf82c4819b0efc6b740818216198c50f87388087126c398867d01aa14fc021800c8077011c4918925124203945ca80b900760c9c09e40778102003201bc66b0e3e1ce401b80cd03ca01dc1b788b3060628a459283f501f21b542a885490226063c489890712820eaa0c7c0b3016a26d44a0895082271d2c3cf86db121221d44d54077806e15444598037019a044c0c78a290dba26540f2874b019a22cc01b830314522c941fa80f90daa)) (q (ReplayFast.packedGroup 6 0x1a9c0368c63049a241457f8085934a2c1442a854b02f626fa036c025003e2e945cb894480cb01a4488873d077e042c012822d0e7228140e688bd0d4e273c5328b73035a0c82015c9af003d009601288f3003e00ac4ec8065135e256a032c02b13b200944798003001601944d9400b932a007c1e5875106ee048c005877480cb000c01589d9004a23cc00f8995027a01162a88c2280570094479871b00d22444032806d12b6000c1df899506da00644b782fb008a2b7c4e780850cd200ac4d289b3143615444138ac701d228a404b86e103c5021601288f300da256c0018995003225bc03489110e360efc2c18738808b0094479806d12b6000c4ca801912de01a448883bf128a1fc402283e5134a19a4552404580da256c4f18044810314644ed406d804a23cc00f836b00da320c4a2406d804a23cc1b5875d003e01a44888277078202140fb80ad001a01b43668aaf0c1e265405180bb010226cc3308551013a297468d819113b6101c0a382170da20bd4505880309ee173c2fb40ad804a02dc4794085804a029c479406d80da020638d8065004a23cc0348911017626cc2c9806f92aa1ce2036c66100da278a032c02511e61a9c032895b00de25145d280a7016e02ec00689b300da19fc3fe406f803e0dac6414065804a23cc034891100060efc4ca801912de01144f18669005626944d98593143615142a88a09137e23240b788d113b5011601288f30006265400c896f00d224441df8aa4804b1c6c0348911004a276403289cf13c601144ad83bf00de02140e687a913a6020418086af0d5222d445085851add021600f804512b6000c4ca855d13b61d5c28c8419010901be0ee808d174a0d12022c065139e180c4f1802513b21c6c00f8069122201bc4ca855702f20ee439c8a27116a1ef451b80ad079a25145188045174a077c31288870ed2135452240ad8aae26cc1fa89d9003e186c1ae896f0806276c3ab8021051e29ea037c01f06ce22dc0fb80af18850196032806f128a310c0fa855d026a25f2037c02513b201a4488895b077e007c2ab89b300de1c4417c8b0515321984482406f804a2764034891112b60efc2ab89b30aba01bc1fa80ad13b602c44ad8003132a0d8407980690abe15344d289bf0cfe1cd44778747007e0312058c96f154a286c2af8661141226944648082815b000c4ca801f0eae1464042c979035101be0018995004a27640348911077e157400f806f13b61d5c0b58519083225bc4bc88a9137d01be01289d900d224441df855713661c6c037873915321ea445e88b506020bfc35a86ad14ca28dc1948ccb04d501be0018995004a27640348911077e198433489a5090a01bc1b08083119e299419481c50a9a341c0644083890a23443f5857f0d4e34a44f2406f80d224441df896f143622a450489bf1192222c65340658aae02144d940318fc62512012c02513b6007c018800312b60f442ae80bc8063276c00f899500de0e22012c779004a007c3a8875d00d22444018843b0006155c0bc895b13660d741e8896f0806019460e822701060ed44a28a5f184e278c30187af116a1ef41fc4083803e1d44018800312b60f443bc8557136610ec0128069122205e41ae896f0806019460e82270b4e03cc38d80ad155215344228213137d019600f800312b60f443a8871b00d224445de84c70ee2285c4a286bd076a02b2018c025132a0d9c4ad855d003e04cc4b783cb00d200c44884025804a310a018cc2300b21fa4353859b12d626641dd8ade804b007c01289950aba005a012c01f0006155c4ad81011365007e018855d004a020c479802b00ca256c4c182fd003e2a62015c5310055020e0188d8100623644018802500863682032c02500ca02fa00fc98300d224441d2801f12b501962ae8031810600c44b7801911e625f4018896f004a260c032871306162bd44ad85270afe169c5ec89d880cb020c018896f06c200944c181030162019453d895b021a198407b89e50e1e2414544410d93060bf454c406581060064479806900ca2262058c083006225bc0b589db13060d840818025003223cc03489110afe169c4ec88d1119e299443c895b14f601960f38735035100c60128083130600c44ad8367003e1b1430d89d907b22514058810d139e1b340618a7b01760cac19888f30f76276c08880650b4a27e413981a880cb01a412c807505d208540f28065048e092425b84b50bea13bc438411181060094018895b06ce1b144ec861b07b2251408689830e86007c49a89d9174a17a2086c03112b607e40128a7b0176061406dc97d11e502c6041803112b600941b3861b07b225144c186c513b2007c28c89db017623cc3dd89cf010b07e40588a7a8063260c0348911074a0c0c01280830646209c514803111e60db4563808513b60aec06580e9134a1c7c0ae8198810b0c7404282c7063d021628c82c5158e0bac35d83f10ba6169c2fc4031863a00c44ed80830a3203cc01280690abe15344d289bf0a12173c139859113f21694097403193060c0c0348911074a0c8c4138a9314520094206878b057622a406589bf0a12157c4d28ae11532190c40240259366155c4d9855113661f6c479808513b200944ad898302d20c0c0348911074a0c8c4138287145200c4041822d0a52036c4ed8749081a1e2c15d834907060ad4593810d021e) (ReplayFast.packedGroup 6 0x2f60678944816f09dc12b40b390ce2512058c28f128902b6584894481572ddc4a2406180c2251202fc05f1289029e148894481470a4c4a2409f84c2251204ec28b1289026e173894480d709dc0354097853e251204ac2971289021635f894480db09dc367406984ca2512032c27705e5016e154894480b30a9c4a2404d8d8e2512022c2a3128900e613b83f080670a6c4a2402f879a2512015c2011289009e1778944804b0f7c4a2402187a6251200fc3d91289005e4d9800b125a310c479801f13b215442a98545134a26fc012896f0e3e0084015899506d22b1c01780170066276c4e7882b0e7a274c4598a93004e260c18683c5007201142318b550eb21a841c74027804e2732022c8bd0fb222cc549849b0e622b1c1b483c50072118c13e846705a217bc11e8b4d046d00e656383f5082a036420b877f18a613dc2e080b3008a17da017cac706d2002c496866b041a03e436a803913b6274c15e88b3117a260c51487d9078a08dc11c82d1005e118c18481088073002c49685190e5a0ce40f089828057310c47989b3003e15442a989a50a8a26fc012896f0e3e002c49680ab13b6173c02683f5005619ac66a88b3145228bc59287f501962f9c19b402b988623cc4d9801f0aa2154c4d28545137e00944b780ab13b601342e7800b125a2764015803913061bf428887890856064427b85f718a61d5c0228ae915ee0f3c2d6867903761342026c72d0b9e013424d8b890a72038c385850f0f3608a426884d309e6064462983570bed0136005892d006e03e44c186d504b5011624d8ae90f7e15d201cc43b06ee045401b843305920e4a015c00b125a10b40718983006e2e22012c30b06be31e444b8b29132a03bc04d40218a8a26fc2a989a513b2002c49680b3122200940158021132900ae19a8545137e154c4d2800b125a00ac01b8033802e2c4a015c00b125a20ac013cc5514023362012c1c5130600945578994804b260c0598911066a2764005892d0156276c2e7872d0eae0914012866b0dda20aa012c9db0772164c38f800b125a0cd439c88b3117a22d45148a19146e1e9c3b2876900661bd439f80250dda03e45928241080205fa012ca130b26273c311851e80431c7c08a83f7060608c419f83a1046a2c0a00fc9b30aa20016010875d188623cc4d9801f132a00944ed8005013a009c52f83b51399009e1cc89b30e761dd431685af12220e7c1da8983128a07fc0138268804b1e7401283e70056016c576402b803e00943b6879d132a1cec0b087da804b1e7400f89950e761a7200fc36907ba308c16a8ac7014e0164236801f0e96058c1278b190c5a1a540158802803f0b541ee836918462b1c23682bf00b20fac00580251312007c6b9862d0b361a543608b4b05e6223c0ea8b9d0d0e2caa012c00b0099008662188f31366002c0108025138a00e44ca836907ba0b54563805908da0afc022804d8e9a1d3c3b584d117e20814179404586d20f7402282d5158e11b415f80590c32002c4c4801f1ae618b42cd86c116960bcc44781d50ff901163a5869c8073271401280210c32002c4968c4311e626cc39d800513b61a741f3894503a606ac4d287db001624b42dd802b12de1b5407c4025804218644d985511366308c61580051329008638d800b125a19ac62188f31366273c1f58995004225bc0128cd9116628a45178a930aa230ac2018b250fea0c142e180cb066e26fc2e08be6804b273c2a8800b125a009401b898280571cb4503402587a20adc3f440218016310c47989cf07d6265402989b301660c2c1af80b7122207f41da809d0aa2276c615872f0262003430781ef12d61af42b9842e803f308c04a40178a321cac2e7849b18da09ca005c00b11e6310c00588f3003e00940108995007225bc00b89d900d22444015895b077e2a9450d855f0a9a198441389a5137e28a424d80d50e6214245708165013d00ae0108995003e0d9c5cf4021802e276400588f3004a007c03489110876000c2ab81790772256c4d9830d004225bc1ae8a4f008a320c30d83f5070e276c4a282ab0e7a2e942a34021801623cc2ab89b30006256c00b89d900d22444012801f066a00844ed8403156221342af854d152626944df845f147d00863718020802f002c479855d001623cc00f802b132a005c621402b803e1d4400588f3004a000c2ab895b136600ac2d38203035100ae015800b11e610ec60e87790fa500ae00f800312b60f4400588f30aae26cc3a8855d138d002e00589b30aa200aa022c429149d002e00589a5008700940218da10055002e005895b0aa6162a015c00b12b601144ca802b13b602ec4d989bd016e019438787fd0016256c1b580250cfa01342df819106960cc43d2800c80cb002c4ad801f061a02dc0128045132a00ac4ed8757160e27c2015c00b12b600ac055858a808b002c4ad801f06d60f1441f400b804a007c001899506da002c4ec80650eae106402280250aa215642a489b301d62692022c72b0a322d4c09f400b8006265400f800b027a01144d9406593b6000c4ca801912de0bec032806912220efc03687eb119e299419081c5010a1984001899506da273c49a804d0cd90216032866100d2244439e87b113660efc012801f18c6093448280850c7101b60018995003225bc17d80650cc201a4488873d0f6226cc1df8025003e)))) (q (q (q (ReplayFast.packedGroup 6 0xaaa0b2c9cf0ce20b4c4ca80c7005e06e40cf816503fe080e61589d883ff23cc0bc82d913b22ce42d381ff12de260c42b82f7040626fa0b2c8f302f20b9c0b283990b6e25c414e871f144d0aae2db89c6805f26540dc80c705a6273c0cf88f3055605e437f86710772130c51382d705be0fd41748983041200bc0588a7a85571c7415542e98e860ee439c806f144e281445a83fb0d5228dc6658aa085570aac4df42e7805e0592063c0c7037101be2ca86af00dd0b9644e894884cf07cc4ae42318bfe18b40118683049502de08f820904ce08c405b839685bb1c2c147413598562ce40f3828f0bf204d412642d58c22092c352418d8452076c0c642d3859207d4166c0c10225099e10482668593145c0dc40eb841203aa08cc9fb116a274a016cbb1004a118c4948119071a01a401642c788da0b1623382c3848224a204ec11901390afe2278060856f093423482471251079664f81e4820b138408241498d2e1a541bd40eb863203aa051c11d00be052406c80a3071908ce0f38232856b229419d42b18b362b1c0db427184ca09c2156cbc104f103a6074818b033624a415642af85e209f205bc0b706a10aae38c871b051a126c4be42438412090c155422784120df411342ab804204641c842a983b60932153c035023e0cea151c0c311122a52150c1e704990a7e21d855703ea067c188830f14f10a76212898485371a5403642998452092c0ed81e10cbd019619d846b046e019214bc10b02c227f44934293806a02042354227831e0e3a0a3c147033d072655989270a922e544924147828e070405d80da828f002c4ec8719139e0a640a38927025d051e0e08823052e089c35385a7139e0a4c479843b117a22d450c87bd0182072453d81470a4e0594237845d16c22d220e4c179039204ba14cc2931b0104fe574813e852f0a4c47987190b6e0fa40978179039221445458c38852702ec0e0415183ce17f2011cba90045018e206815108f2018a148c40d00c50a3e0f382e1049d0a360f382e114c5099e08f826685170c2c5d04289891e154c474428184520cea13ec241047a01e213dcc6309cd09e608f8035049909de11281db09a1008e25c8023097d05b63098986827f04fc0b6839c84e70db45d8846c84e309643bb426f85c2079c539405f80be052200dc8bd116a29943de801a813b052404e838c84db19c444e89d284d7075c1bc8cdc84d307ac18d800c84cf08c419d40eb804201a4075811d07290956284854105c905b60b68254831b1844125824f0cbe079c24e412d89ee024a047c5f9011e063403c4039825a00e2035c12d00d5019e0968066824f04b40934125825a0492094c12d025105260a48910831b063448842658b5e2442131c5ad122109862ce89108317062c488405f80be24420a0c1411221066e0cd891084b70f24488425987c62442052c0a51221095e2d98910823b047448841198232244209dc13b122109563bc85dc84a71de437442518ef2177a127c79113b509363ca89da84931e5c4ed42478ba6276a122c5d713b5090e21689da8483108c4ed423d8842276a11cc5d513b508de26989da846b1e3c4ed42318852276a114c72b13b508963aa89da83b71d4c4ed40638752018a0a8c3a902a104e618a813880af0ea402b41838e4a060a06fc0df0bfd034e1de80d280770d8c01d411183b60442110c6bd078d0866159841c80a307bc0284217877a1f0a10ac053066501161cd804482070b3c08141d586c60752109c6790449084639e877c841f0ef45b2403d801600f2105c7190f5108063ad88d2813f0e6c04f414b86c2052a075c31901d507fe3a882b083fb183449e404186c601020fcc7310a7d07de005883083eb07044c541f3800a256a0f8c7730ee2094431641ef808e2b54294849c83db1c6c33582d909850086010891083cf173c4ed41e592d61dc206fc79d01bd078e3c58ad115b1078643f86a483bf308c1e582b71361071e45a81c7039b164c06641c7917a2994521840e8387142c3a784e6838310ec0dcc0170225050e2d0891081ef19ac330822d106203dc2a889b307aa363a07bcc630aa215242ae89b3137e23cc2428143194e03dc0dc80c8837f0ef45d541bd8b4a27820ddc40d133d06e633c873109362c7419e41b78b9217e20d9c5570f0d06be41183b6835b259c2a989648357259c2a2896880c70e0467d825500c5034e4fd80d2833b005c4ad80030339068e1d989be833f000c4ad419d92b6276402e89b28333042c61740c1818224420cbc485108a045a0cac49f135904ae25c84bf0256008a0c8c34b100506262c68b1e804b009448841858a1215da0bfc2af0edd05be1d783bb038e24420b5cad51376318c5b48905036505a62d48910813f088404f886482cb0dcc0984163833e24420b0c98303ae11620aec92908d103160df80c482b3308c1db4045865e30dc034831910aa2d64013804482ab0f740da41478e16062209fc50915c104f63bc8438826b0b340c8413381560c4c3cc41178736045a098c0c3015e038c0064105820a17fa097c00b1259048e1ff8c1b0c75046e0f98944822b07b44a2411184ee0842086c2770fed040e16189448203369c4a240f785322512077c277164503ae0e0894481d3303c4a2400784ee001a071cbed1289035651e8944819f2b744a240c984ee19ea062c27704e1) (ReplayFast.packedGroup 6 0x9e412382a7000a2b1c14982c100f20244032802f158e005404783dd12b6273c00a802f011e0f2c4c182cf03ba001402a829301022ce413c8247054e0b0403c80910daa003c0af87f9104e20b45178a1d0bfe18b403884a107da2b3c11884a51349022e1a88d1d069d01962d385fe80ab00bc0408015001e019402a4089846e0a02032cb3902be06a202ac02f0102005459c800f02be023c167800511e62b1c23580ef00aa05642d380a9011217fc078807909c213ec08482c109662e0419d4055805e0204002800f002a23cc563846b011e0f744e78b3902be0b3c02a81ab00ca256c01e89b280f7273c3018b610c4d003e4e78015005e023c002808107ea00d4120827d047a1134225800f00f606cc2d38152801f0f741cc8b39010223cc00782b105c2079c14785110bfa137c09a86d50116169c08481ad09a2032c1258adb01f22462007c8f30102003c2d380a90bfe03c40458108801f0f2c1ee825911e6020421d800f014a26cc2a98a60801f06ac479859b001d023e0028015005e023c59c808108ce025c12485ed0ee5023e0178081002a09f40d3800508da00d459c89c700aa06cc03dc1e7011d0156048802f034e02040a888f3005e069c04480058016005459c802f0102001401a836304f20ab4153815f11e6091c02a807b08ae008c0d981590d2a01b427080de804700542d3802280f70054017808111e62ce44e3803502be06ca011c02f0102005401a802300e218b2011c02f0102005459c82790bd600d40af86830942008c2474005802a2ce40178081000a057c03d80a7012609241b883dd141a35cc14d4093802a00bc0408b39000a057c03d809304520dc434184a107ba26244e385eb0256299a049c0a7002a00bc0408b39000a057c03d833b012616ac1b8829b1419029e00a802f01022ce4002815f00f60b3c049859b014e0f0c12440a78102091c2f6815c812726241b8407b802a00140178b390102273c03d8093049901ee59c80810452029c1cc83cb130625bc1b4807b06060564097895b0d4e041a053c9c700f606aa049c02f000a005402a8b3901020cec053809312dd029e0ac85a7020a0a6a049c9cf002a00bc0028b3901020cec5e08247158e01ec03882370c5a01e426884f501bd015600a8b39005e020416781f0800b005459c802f010211244e38055000a0dc202ac015167200bc0408449138e114413e89cf0126144402a82b1051e137c0d6807b014d01560178081002a2ce42248054812700bc1b480151672020422489c7089e114411e827d048222941fa843b139e079c5e0877304ca003c0d5407b936600f40f94055938e049a007c9b30a8a260c0cc80f300f624944a98161074a209c417855315b628a4007899d0812314c27b809301be01542bf8137029a061a0afc2e10541054e202897c802b002c00a405f9546017a04bc46708ca064c40a4015825e0054017808102be054c13c82250aae26cc2af80971349054e0a9801482bf00bc040815f02a609240c88a3912de155c06389b283231b5411b80f912dd057e017827d0102023c0a9c1e70351033e00b895a811f29344be401593b223cc097802f019e0054047896f0072043e05d8016811f023c067802f158e00540408153021e0d8c0e8846682a7273c0e98671005e2b1c3588081077a2ebc2bf85f903ce2c7c093c7db1365043e4e68948811f0054047802e819f005406788f281bb058c0128468819f00bc0478ac70102033c124896f06c609e4149870d03b6009c04d86e71121033e5638081048e24a4235836312dd023e01a896e802b27640978015019e23cc4e7802f011e24ac563867101021a6c10b80710afe17fc2fc81e7178226fc268854b09e62692047c017011d033e00a88f3139e19c4017820f125609f404089b30aa6269427b819d1371023e4e7895b0ce21ac417d8217077a09ac28e89b2802b00544ec40718452076c125833a802b00bc00a88f3003e02045638369058d005609780cf011e00bc04089cf002a01c44948193048e031a038c9cf011e00bc06780dd066a00544ad808108d60dc40408469065e05844c188270102031c1238070818f09242fc86d50b4a166407c80a784961342038ca2f0e3e079c5e089bf0a96269404b80710c062fd4295867280e30204234822900e2064204bc70b03b613446ca85a50a4d01c604084f7009226e404985a5014e025c26881db05a90056338871f08760fd4452827d00f6256c1df82fb02c2260c413882d0e8628a414387c5143a0e0c1c08aab0cba10240878153036201c451182e31032057c12e8015018d033e01780cf01bb2b1c47940cf9366256c040843b016f151402e85f903ce26fa052c4f71371023e19a80cf002e00bc19a80cf004a058c040808f08d224a4123819d0bf1023e0128163066a0204452824104fa08f4494846d06e2067402f80a511be023a01cc081158e0d8c01a846b08ce047c01c80ef04120c4c58a80b7055a03740934065845209f40324171848e05c20c8c079046e0cea044c0890321033e0178163004a03040408b1f06e2033c161846c81d30d8c0744165978208aa010c0210486089c03c410d877e042c3e840c78d523142017c00b025e26540dc80c7033e00bc0b281ff040623cc4ec8b390b4e0edc08681a90a120954151828a83ff00bc101802f132a06e40cf89d91672)) (q (ReplayFast.packedGroup 6 0x940c5819b1252036403c818f00120162031c8f3163e016e00d89b280af1524007401f834224c200dc551001d00560b180dd004a0274494400f801e26cc00a801b02c6273c0978671000a003c0e08001003e1d744e9819d019e00f60e38060803f27642f9801b000200946118265045e266415887da8037003c4d985f3001e005c4e7812f0ce2006c00289d3116a07344ad401b825e003c13389cf0ce2001438c8739117a299400a8ac700020a5c5b680ab12dd00560dc800f80360b3400a812f003600f400289cf0ce21c6400f80bb001e1ce4105806f117a22d43548a19146e31243d38ccb139e19c4002871915421f740ba8a6e807b04bc00a800511e61c644e78927117a286445a8a370ce200f41dc8ab119f201bc66587b9189232fa01ec01b1329007e4e783b90176003a00ac0150037007c58f801a803f007c000801b01762b1c09789cf01560a5c4ad401f800a007c09789cf0ce2006c05d89d3117a0b94532895b077e291a00fc00113b20b3c031401b8036015c04380db00ee04bc000806d003e02bc4e78671000a274c4598a29117a00044b78a7b1602260c187807b101a184a00fc30d06ee02bc00f80c3087629ec580801101c601a4018805b004e113c5ac8067052a169401e40878182256a036c01f00d901ee1d6818280ef006c4ad406d86b604c2031cc230b4e327c0fd401b825e273c33880050a2e075c02b89d3117a299443e80db0946006c18d81eb00ed015e00080db13b20b3c12f403d8e161d6c625402f80f2063c1c6401d86f6052446382cb04a5000600e81f7000a273c00083c11679000600080c1002d008e0d488f2803b00740008005028e265400b89d90b4e0f746118110803b3604087800192b6273c0028093000200f44e781dd005e00140a388f3132a02344168a1d0abe27640fb89a5184630d40d7854d0b4e1a9c0c289be8003273c0028093005e00140a38995158e00f44e781dd001627640fb8c2300020d8c00e89a50aa626cc2d3817700e617e41288c7701ca065464c401d984604bc0ea8897079626fc0b0882d143a15144d981af1046169c353817f014a300c3898890800300bc6118ac7000226942a9854b136626fc2d3817c800307dc09789cf007a0eec4b78bab105a287462f881d104e0a1c17d802f184607740028023000226cc0d7821f0d4e260c213826b050a018a000c1f7025e273c01e83bb175620b450e8c5f105e209c17d802f00da1a9c3598087000201ec4c14001939e1acc1438a2905f6077400287490576103446c829100ae072c30e8001003901b64e7812f007a0eec2a289bf03ee2eac4168a1d18be2074413828714520bec0178c23158e0774002842704d60a1423a829113060f2c03d806d0c5a08841038aab17922efa03dcc231021008e4e7807b00461a9c0d7402f805e256a04bc1c9124100be01e83bb139e0774002871903ee1564017403d92b600144e7803d01271cf409783bd0ce21c1a01ec005028e04bc01e8995012623cc4ec8259186a097c4be4093800a051c097803d132a276412c8265184609c4036808f963e26ca036cc230aa626944dc84f300da1d343b9403d9b02001438c89cf124e22f45328b31002a27644c1803d12de2c2c6d0403d939e001438c8927117a29945d5855102dd005600281471329001600a8004805b050c12b84d080430b8411282390499001600280bf002d001600a8004801304ec1c64005811e00f40048005139e04bc010895b0ce2042c0eb8739117a22d45328a37005a16345b5402d91e6075c338810b0e7222f453289a1130622940164021825e273c338808f045a00f4004843b0126238447883710216043439c88bd14ca268447283130042009c0cd8061109223aa049c95b139e04bc338800906c6066439c88bd14ca075c256832480cb01945d882c4812308a4308824b0cad023e04889d9007a00246108b390205022e01280e8804726cc011895a807b00146c0810f12b600f44e7812f0ce2023a03fc209056900f60028d8101160eec01e800903ee2ce461089cf04520014097822d0aa226cc04986a70ede285c3088071049600d4120824f0ab20a6403f849b1349024e59c82290a9215644df89a5172a14240fc849b12de02e417d800d06ea09ac0b6846f0cbe329c1258a16811700246108b3904b2022c048c9b30aa20012032c46508da066c13e403d800a1574479810f00ca00144e7803d126604bc4ec86b1077a199a01ec12f12b6019424f8005007a154404889a5050626ca01ec22d0012308400289cf1762096401e803506c6119a032c065086e0012032c9cf000a0194097895b03a61c6c33184a3077600ba048c3bb12de273c0ee82fb148e0f8449b8827105a041c51487c50d5606045888157043101960048bb1001600144e7866312b600f401a836300ca023e10789d880cb308412c8466807b25bc032803d18422ce412c89b301172a9c3b940658cc6180c0ee84ad0aa215244b7869b125e26d44e0820d05c214241b2880b104e22345888a4704fe2ffa02acbb106da308412c8467055e09ca017c7390aa2006a004c0050aba0b240fa80bf132a00240024023807a25ba00ac55d0009003e338810d129900160058005002a2ce40178081001e057c02a811f04f20a9c123806511e6022c16580231472054c03c4065805e020400a8b3900aa) (ReplayFast.packedGroup 6 0x6c015403380060d8c0a88105012a00cc23180fd123d00ae007802b0169020e10e812a80570014041809f001e00ac04489d88123063408380908113000c56380810b460ef4044896f021604bc4d28087104e152c51489bf04de079c0658843018d02260a881050d4e07144568a09119202242bf8bc30ecd02260018ac70102050c05285f90e1609f4123808900f1027e0078083000a0c740898111000608a4037820901022b1c4528071049a022412384d100f21694102408381062762045c10b19362dba041c02b001e042c1de808303261ce445e8a65010f25bc5d5812e8107000c0338107020a06240e280fe805700ac4ec406f8a1608040438cec8057003c18e80050056044a02dcbc10b3217e2028c0810412229419782b6805700ac1cc83a7077e260c21d8229022203ac028402b8056064c02d80698b462a6202dc43b045204441bb8209114a0cbc05880518022040406f403b8222196c3f786548057000c0158104800b001409f40298006010c0c0400593b2020c0078005077a1cf438c800306c61ccc05480b900521a9c3f5820b118619845498139001900a600180b906c602a439981510326274c45e8a65025e003459882231a6e260a00dc003000f01a46d04005800a1a9c041800300d2003c0888007163e0efc105819300ce052c08a4007803204f404583bf041615240c980f712490016041800300d205440c9849d02220404099800f13a622f45328327015201bc02d4003803600ec0288005000626540038003132a308402983b7055a0272003c05111e6027c039855b00760144610801b006a01c408d8005063a014c0b58105000e134464f82590052176204fc1510ab5001600d803b00a223cc3998111000a027c039808d0179027e00d80ad00a323cc0078003132a048c007855d063a006c028803b00b200d40408071013e25f4082800709a2032427080290bb2058c2ff4123801e000c4ca803b0036157402c80b3013d00ee01d88f30aba067a076c053154e09643ba40bd89a2142c0e18153053e2532056c95b014f014c0b5814f0321028602980a1015a0c54111815d017a1ecc22e40a18222058408087331512003418b8152807723cc007803b13b20ef4088809f0d4e082c2a6897d0cc200744df409f82a225f201dc03b12f9016e3998111001a027c111805a80df029c0e289a080370684114806f0222069402980ed0b4e23cc61589c7076e01cc0468123000626544d8825909a22f0400d824d1096059c050412380a630ac1db8229022200140c18995053e006a002c0531842256c1ee80048237308408d4097812e048a0d2c06f13b1068604180ed11e6067e0ca897c82ab014c0aa419582a2052c09a817d811a134204bc16100a616dc292877480df1d74007808300de03b404b896f01b607145b78827145204440838233004501be04b80ed0106036c083814b00dd0286050812481bf2a240ca406f82fa0444059806f01be076c12581e1012106564c18b0504121c52076c9ed14821424076413f816a003a041c08313b1021609f80d4810725bc042800f032a071401583bd032e2dbc3308a091192020c0c9402b82ba00ac564419793a622f453281bf025d06560828b1f077e2a940c9cd69025d02164ec8085001e025c0e2896f077a2dbc50489fb11e6232445a855f19b226943308082812f041406d40878eb6055a042c03b01b5013604380970cc21a9c105403b82a200ec026808509a227b40a5400198b200020c8c27b0001001600281e4831f06f40004187842a00020c2c1df0001060e6c98000830307bc0004045808a00020b5c16b000105fe0cb80008247048c000409f813e0002015c02b000105f61ac800082ef0e8c000417591fe00020b0cc1b0001046e08d8000820304040004115822a00020aec39b0001020e041800082af086c000415383b200020a8ca4b0001053e11f8000829b0694000405380a600020a5c845000105261098000828f00144a3414393ca000209dc1fd000104de3d08000826b24e4000413193760002095ca870001045e53b80008223318c000410d898a0002084cb2f0001041e33c8000820b25fc0004103822e000207fc853000102ce059800081e70014322403f807e0002078cc37000103be0a7800081d329f400040e38bc6000206fc93b000103565ee8000815b02b400040bf96fe0002053ccbb000102765548000812f18ec0004093920a0002042c0850001023635e8000810f18e4000407b8c66000203bc1e900010136026800080e71b0c000406f8c6a0002036c60d0001019e242800080c701cc494405b817a094c32f40598102089415640518002052c1b0805080af000461f823a801f256c00780be808f08ec000403b8002318c52586790039006e1128bc10b32142c07f400f92b600042f3897c800b1864000c001001e001438c89cf00b2051c0e0855d077223cc51d855911922a2c02b801b008e249c04b401b92de00140a380590b8a003a000c05b132a019c03189cf00b20004495806f00360354036401b9256006c250800f0a92016400289cf057209b44e0401b800a1c6402c801b139e14a463b8b0b093e0a5c251803a80df018c033892b139e0164000813300db0a5c097406986c6039405489ad19d9019e4b78067025e243c4e740679256018e6c0800e80b3018c2ae800e8013))) (q (q (ReplayFast.packedGroup 6 0x7c0048897024d00260068013001200540934009801200340098003005606140f9896f025e260c10681e2801b007c087800d138a00240078da0801b00344e2401f9b0223cc0098c42802b0024611805303ce057c526827c80270024611800700a6052c0be81588003025c05780c30001003e03380530a12035439a859f0b620074268871500fa038a006cda100ce002406a8003025e285c4ad896f0cd6038c0e28ac480132764009810f0026003c0044005958e00641b180350072047c02c82930156026c013892901ce0012004c009003e049a004c009001a019c021814b02ea0054001871b12b604bc08a89bf077e19ac01c81cf12de021c07c82fb08220834413808b05b60acc06b852d01a1003e009873d0012003c093800d0012225c4d98033019d003e001895b025e0efc33589d3117a22d45328a371116003a009c0131869007e006808103ce293413e802102be076c26884f3033a17d2009c023001a002400a8013018602bc00080af00ce29ec074817f07820132009c0d50afe04bc4ad8003077e004a00ac509031e052c04081e705c22934268827d0551003e0338143017205dc5448829020500366d089d91b0200244e280bb017200341b1802f0e6a0394193801e801b000c0548509017205d402180670b1a003c170800d19aa22d40668c99002a00a2006c2e10a122464006814d123a00561048156801f000c054858d0e7a003c66a88b5146e23443b08c9907821a9c0ae80f0801f246400683bf001e0574026400f8242233c532895712dd002601b805713b200b401b816308760024047800f010202dc4ad400f8006023c097866b001e256a004c003005a00dc097866b02c610ec58f800906c626cc4ad806119aa0b4449488bd008203843ec82ec801325bc0168037163e0094097800901020194047808102c610ec4ad819d008a0afc00a40098006009415e895b001226ca01bc02d11e6155c4d9806702d2329c0d4402f86c61cd40728b9300920a9413a402d921a15444d980c10c9e019c2ae895b13da09a4653814d11ca00b40a0825b1ac900a60018949123200dc4a5401d80da1342008c69501dd001609480e102e1000e00180050ddd003e0a289d2800b003c002801d029200ba005c2891365001600181b9000a1ff4014400780a601cc3144005803a004400280071856041c09a803b04fa08f40d384f70016343c084809d0b360592005c03b185608a408880910cae134411a80fa800f00ac08d8c2b0452014c00181110262001c0868a390076090413e86bb008e002c077808d09a2166c5e08773089200fc00685131a22054a023c13700d6012c096403b985608a4029824d00e2011a005c077017d0016001800b0dde0014017c003024d00ae611805304ca09643b94011805600740178011007627644b78029077e286c2a28827145204444df8553134a041c119403b802200bc4ec80030e7a26cc019c9d112dd00be01780110066002c001801d00761bbc4ec8107000604441de89b312de021c4138a2904661f6a023cbc109a101160b18081008900ee00e8163010208a4028803b008b17e401281630102091c02f892904fa037201dc11104c2098c059827709a2092c0f080908067000c0dc80330016000c4ad803b0ffa259c4da8923133606fc33a8118807700cc4ad802913b200940c989d3117a299452180088067000c0dc81990066256c4ec800313661cf4256812f12de073c0cb80d30762151446a808b137e032c08b403392b62764083896f000626cc0128009074e10342a289bf0716286a007c0031869002621d805d1306103c0308009001e02ca003c229046e020a002c007000900be00181b88057000c00b4029800626ca00ec0031389004600180ce801f0474051819b0316036401740078222041c00e40058e620444083849b060e0422001c005001e00440038003030e308c0894007800a004404e80a68007044c0018007001d004639980530006142c22e804f02a5003e00180bb0226001400180111842003c563801b80b6061a007c005002208a400d800f1842014c0888029093a00ac039808d09a2142c2cf852700f6196c0b6803a8057001402981110ede31d414c8a14805300140338107026a04ec0b984d0801f00146108229001e014c0018111008604c40498055093a043432d806b0caa13e41658099049609f403c84d1048a093200dc005002230840298003022205ec00d802900e602342688239004202a458f884b04820492014c00f000a014c088876f18ea1dc42d884d1049601c406286a480370044002811100a6000c6108229079601bc1e1807e8023001402980030022006c2d38195184605540da8159158e061c2ff81b7073202340b98d0d093a01ec03a82530cb2081c4ad85a30646209c514896f0f16260a00dcda1010a002c002819300221c6400780530006145c088850902f60be400d893302de1ce445988bd14ca294448d81bb1239006e1ee80468023001421d837707960044002801b0346204200dc0030a1202e400d400f800a02840078111000a025c089400f800a003c0b080ed02a2064c0148069074a260a014c1610222040400180451591006e088873112f5003e088809712b5001600780b5005600a4002800306c600d400d8081158e11ac58f8033017600e2019c00306c600a401980628037) (ReplayFast.packedGroup 3 0x14004849f010200d4010800e800b00243ae8005163e1bba00fc00d0026007a010c1e705c214e4385815e803f000c0408009093e2694097896f000603e436a854b137e079c17082dd0a71002e001849f14ce0a340054013801a005400f8009134a27642a58553137e004c4d9401f802a04bc00680030cd6007c4ad81cf077a203c4e9401f80061cf4335871b0012007c4ad83bf13a6082c45988bd116a28bc5498a65146e332c46889a510de051c079888304221dec24b815b0b8d007e001875d158e19ac21d895b13a62c7c4d9819d0079005600480da8027308c1588186801f269c2a589c0801b3644004c00d0026)) (q (ReplayFast.packedGroup 2 0x23cc00281c102f2001c00180010e422764097873d077219ac26180f5144e0b4435383fd1306030c0188a94800b00144ca400d800a0b4a004c0c1000f044c002c005002a005c05d8005800600340048013002a007c00c8685000a000c563836305260164040800900a6001c00d82a7003a004431f40058006) (q (ReplayFast.packedGroup 1 0x12000c005038223cc0018005001200041da8179001d00060008d81000e002c0bf8a7a800323cc0068001000a05e41da8003001f07b40974001801a) (ReplayFast.packedGroup 0 0x3000202ec00340038382)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h64 h74 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,Z909,Z1559,Z2488⟩,⟨⟨(R u7 Z340 7),Z3752,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1097,Z1750,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u74 Z575 74),Z3964,(R u74 Z575 74),(R u74 Z575 74)⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z777,Z4060,Z777,Z777⟩,Z1469,Z2332,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,Z1588,Z2554⟩,⟨⟨(R u65 Z430 65),Z3813,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1123,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z641,Z3987,Z641,Z641⟩,(R (R Z1310 u28 28) u58 58),(R u74 Z2150 74),(R u57 Z3010 57)⟩,⟨⟨Z801,Z4108,Z801,Z801⟩,Z1504,Z2362,Z3300⟩⟩,⟨⟨⟨Z181,Z3593,Z181,Z181⟩,Z1000,(R (R Z1629 u28 28) u64 64),Z2598⟩,⟨⟨(R u74 Z485 74),Z3868,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u71 Z1165 71),(R Z1870 u108 108),Z2788⟩,⟨⟨(R u74 Z685 74),Z4010,(R u74 Z685 74),(R u74 Z685 74)⟩,(R Z1364 u28 28),(R Z2221 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z856 65),Z4145,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1520,Z2382,Z3331⟩⟩,⟨⟨⟨Z290,Z3647,Z290,Z290⟩,Z1050,Z1652,Z2647⟩,⟨⟨Z525,Z3942,Z525,Z525⟩,(R Z1205 u56 56),(R u101 Z1934 101),Z2845⟩,⟨⟨(R u71 Z739 71),Z4034,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1425,Z2276,(R (R Z3179 u58 58) u64 64)⟩,⟨Z884,Z1541,Z2435,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z1564,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z366 71),Z3757,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1104,Z1754,(R u37 Z2703 37)⟩,⟨⟨(R Z597 u108 108),Z3972,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u57 Z1253 57),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z785,Z4067,Z785,Z785⟩,Z1481,Z2343,Z3246⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3564,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z966 u67 67),Z1592,(R Z2565 u58 58)⟩,⟨⟨(R u74 Z470 74),Z3825,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1127,Z1845,Z2758⟩,⟨⟨(R Z650 u69 69),Z3993,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2170,(R u57 Z3015 57)⟩,⟨⟨Z805,Z4113,Z805,Z805⟩,Z1508,Z2368,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨Z185,Z3601,Z185,Z185⟩,Z1018,Z1633,Z2618⟩,⟨⟨(R u74 Z491 74),Z3876,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u71 Z1172 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2799⟩,⟨⟨Z702,Z4017,Z702,Z702⟩,Z1378,(R u60 (R u44 Z2229 44) 60),(R u57 Z3118 57)⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,Z1529,Z2409,Z3337⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3665,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1058,Z1656,(R u60 Z2655 60)⟩,⟨⟨Z535,Z3948,Z535,Z535⟩,Z1213,(R u101 Z1939 101),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u71 Z746 71),Z4042,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1432,(R u37 Z2294 37),(R (R Z3184 u58 58) u64 64)⟩,⟨Z894,Z1545,(R u44 Z2448 44),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z938 u3 3),Z1569,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z370 71),Z3778,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1110,(R Z1761 u97 97),(R u37 Z2714 37)⟩,⟨⟨Z609,(R (R Z3976 u56 56) u120 120),Z609,Z609⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z791,Z4073,Z791,Z791⟩,Z1496,Z2347,Z3258⟩⟩,⟨⟨⟨Z152,Z3570,Z152,Z152⟩,Z974,Z1598,Z2577⟩,⟨⟨(R u74 Z477 74),Z3854,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u7 Z1137 7),Z1856,Z2771⟩,⟨⟨Z661,Z3998,Z661,Z661⟩,(R u74 Z1331 74),(R u44 Z2177 44),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z823 1),Z4135,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1512,Z2372,Z3319⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3616,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1022,Z1638,Z2633⟩,⟨⟨Z503,Z3880,Z503,Z503⟩,Z1182,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z714 7),Z4025,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1389,(R u60 (R u44 Z2235 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z876,Z4157,Z876,Z876⟩,Z1533,Z2415,Z3382⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3690,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1070 u69 69),Z1726,(R u60 Z2662 60)⟩,⟨⟨(R Z545 u67 67),Z3954,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1225,(R (R Z2032 u39 39) u56 56),(R u57 Z2922 57)⟩,⟨⟨Z754,Z4048,Z754,Z754⟩,(R Z1444 u124 124),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨Z901,Z1551,Z2475,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,Z947,Z1583,Z2541⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3789,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1117,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2734 101)⟩,⟨⟨Z628,Z3981,Z628,Z628⟩,(R u121 Z1279 121),(R u44 Z2118 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1500,Z2356,Z3262⟩⟩,⟨⟨⟨Z158,Z3577,Z158,Z158⟩,(R Z994 u28 28),Z1605,(R Z2591 u122 122)⟩,⟨⟨(R u74 Z481 74),Z3861,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u7 Z1148 7),(R Z1865 u108 108),(R Z2776 u56 56)⟩,⟨⟨(R u74 Z679 74),Z4002,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1358,(R Z2217 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z849 65),Z4140,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1516,Z2377,Z3324⟩⟩,⟨⟨⟨Z262,Z3632,Z262,Z262⟩,Z1032,Z1645,Z2643⟩,⟨⟨(R Z514 u3 3),Z3886,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1193,(R u37 Z1913 37),Z2824⟩,⟨⟨(R u7 Z723 7),Z4029,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1393,(R u60 (R u44 Z2240 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z880,(R (R Z4163 u56 56) u120 120),Z880,Z880⟩,Z1537,Z2427,Z3388⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3712,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1080,Z1731,Z2676⟩,⟨⟨(R u44 Z555 44),Z3960,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1235,(R (R Z2058 u103 103) u120 120),(R u57 Z2926 57)⟩,⟨⟨Z770,Z4056,Z770,Z770⟩,Z1450,(R u101 Z2320 101),Z3211⟩,⟨Z905,Z1555,(R Z2484 u108 108),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,Z910,Z1560,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z342 7),Z3753,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1101,Z1751,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,(R u57 Z1248 57),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z778,(R (R Z4061 u56 56) u120 120),Z778,Z778⟩,Z1470,Z2335,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R u65 Z65 65),(R u65 Z65 65)⟩,Z958,Z1589,Z2560⟩,⟨⟨(R u65 Z431 65),Z3820,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1124,Z1818,(R u101 Z2745 101)⟩,⟨⟨Z644,Z3990,Z644,Z644⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u74 Z2152 74),(R u57 Z3011 57)⟩,⟨⟨Z802,Z4109,Z802,Z802⟩,Z1505,Z2365,Z3306⟩⟩,⟨⟨⟨Z182,Z3596,Z182,Z182⟩,Z1002,(R Z1630 u64 64),Z2601⟩,⟨⟨(R u74 Z486 74),Z3873,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u71 Z1167 71),(R u37 Z1875 37),Z2796⟩,⟨⟨(R u74 Z689 74),Z4011,(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1365 u28 28),(R u44 Z2224 44),(R u57 Z3112 57)⟩,⟨⟨Z859,Z4147,Z859,Z859⟩,Z1525,Z2388,Z3333⟩⟩,⟨⟨⟨Z293,Z3651,Z293,Z293⟩,Z1051,Z1653,(R u60 Z2649 60)⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,(R Z1206 u56 56),(R u101 Z1936 101),Z2850⟩,⟨⟨(R u71 Z740 71),Z4035,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1426,(R u37 Z2278 37),(R (R Z3180 u58 58) u64 64)⟩,⟨Z887,Z1542,(R u44 Z2436 44),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1565,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z367 71),Z3763,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1105,Z1755,(R u37 Z2708 37)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,Z1487,Z2344,Z3247⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3566,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z968 u67 67),Z1594,(R Z2566 u58 58)⟩,⟨⟨(R u74 Z472 74),Z3830,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1128,Z1847,Z2760⟩,⟨⟨(R Z651 u69 69),Z3994,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u74 Z1320 74),(R u44 Z2172 44),(R u121 Z3036 121)⟩,⟨⟨Z808,Z4132,Z808,Z808⟩,Z1509,Z2369,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z186,Z3613,Z186,Z186⟩,Z1019,Z1634,Z2619⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R u71 Z1174 71),(R u101 Z1891 101),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z707 7),Z4018,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1381,(R u60 (R u44 Z2231 44) 60),(R u121 Z3132 121)⟩,⟨⟨Z869,Z4152,Z869,Z869⟩,Z1530,Z2411,Z3339⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3666,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1060,Z1657,(R u60 Z2656 60)⟩,⟨⟨Z538,Z3951,Z538,Z538⟩,Z1219,(R u101 Z1940 101),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u71 Z748 71),Z4043,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1434,(R u101 Z2304 101),Z3192⟩,⟨Z895,Z1546,Z2463,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u3 3),Z1580,(R u121 Z2529 121)⟩,⟨⟨Z386,Z3780,Z386,Z386⟩,Z1112,(R Z1763 u97 97),(R u37 Z2716 37)⟩,⟨⟨(R Z620 u5 5),Z3978,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z794,Z4074,Z794,Z794⟩,Z1497,Z2348,Z3259⟩⟩,⟨⟨⟨Z153,Z3572,Z153,Z153⟩,Z977,Z1600,Z2579⟩,⟨⟨(R u74 Z478 74),Z3858,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u7 Z1139 7),Z1857,Z2772⟩,⟨⟨Z662,Z3999,Z662,Z662⟩,(R Z1336 u122 122),(R u44 Z2179 44),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z4136 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1513,Z2373,Z3320⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3618,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1023,Z1639,Z2639⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,Z1183,Z1905,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z716 7),Z4026,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1390,(R u60 (R u44 Z2237 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z877,(R (R Z4158 u56 56) u120 120),Z877,Z877⟩,Z1534,Z2418,Z3384⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3699,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),Z1728,Z2663⟩,⟨⟨Z546,(R (R Z3956 u56 56) u120 120),Z546,Z546⟩,(R Z1231 u120 120),Z2048,(R u57 Z2923 57)⟩,⟨⟨Z758,Z4049,Z758,Z758⟩,(R Z1445 u124 124),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨Z902,Z1552,Z2476,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,Z1584,Z2542⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3792,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1120,Z1799,(R u101 Z2736 101)⟩,⟨⟨Z631,Z3982,Z631,Z631⟩,(R u121 Z1280 121),(R u44 Z2119 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z798,Z4105,Z798,Z798⟩,Z1501,Z2358,Z3263⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,(R Z995 u28 28),Z1606,(R Z2592 u122 122)⟩,⟨⟨(R u74 Z482 74),Z3862,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u71 Z1158 71),(R Z1866 u108 108),(R Z2777 u56 56)⟩,⟨⟨Z680,Z4005,Z680,Z680⟩,Z1361,(R Z2218 u108 108),Z3105⟩,⟨⟨(R u65 Z851 65),Z4141,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1517,Z2378,Z3325⟩⟩,⟨⟨⟨Z264,Z3635,Z264,Z264⟩,(R Z1044 u5 5),Z1646,Z2644⟩,⟨⟨(R Z515 u3 3),Z3939,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1194,Z1931,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u7 Z725 7),(R (R Z4030 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1421,(R u44 Z2241 44),(R u121 Z3150 121)⟩,⟨⟨Z881,(R (R Z4164 u56 56) u120 120),Z881,Z881⟩,Z1538,(R Z2430 u103 103),Z3390⟩⟩,⟨⟨⟨Z334,Z3713,Z334,Z334⟩,Z1083,Z1732,Z2677⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3961,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R u57 Z1239 57),(R (R Z2060 u103 103) u120 120),(R u57 Z2927 57)⟩,⟨⟨Z772,Z4057,Z772,Z772⟩,Z1455,(R u101 Z2322 101),(R Z3232 u64 64)⟩,⟨Z906,Z1556,Z2485,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3503,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z911,Z1562,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z343 7),Z3754,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1102,Z1752,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u74 Z584 74),Z3968,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u57 Z1250 57),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z780,Z4063,Z780,Z780⟩,Z1475,Z2339,Z3237⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3550,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z961,Z1590,(R Z2562 u58 58)⟩,⟨⟨(R u74 Z467 74),Z3823,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1125,(R u44 Z1820 44),Z2748⟩,⟨⟨(R Z646 u69 69),Z3991,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u74 Z2161 74),(R u57 Z3012 57)⟩,⟨⟨Z803,(R (R Z4110 u56 56) u120 120),Z803,Z803⟩,Z1506,Z2366,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z183,Z3598,Z183,Z183⟩,Z1009,(R (R Z1631 u28 28) u64 64),Z2615⟩,⟨⟨(R u74 Z487 74),Z3874,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u71 Z1169 71),(R u37 Z1876 37),Z2797⟩,⟨⟨(R u74 Z697 74),(R (R Z4013 u56 56) u120 120),(R u74 Z697 74),(R u74 Z697 74)⟩,(R Z1366 u28 28),(R u60 (R u44 Z2226 44) 60),(R u57 Z3116 57)⟩,⟨⟨Z864,Z4148,Z864,Z864⟩,Z1527,Z2392,Z3335⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3661,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1054,Z1654,Z2650⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,Z1209,(R u101 Z1937 101),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u71 Z742 71),Z4038,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1428,(R u37 Z2281 37),(R (R Z3181 u58 58) u64 64)⟩,⟨Z891,Z1543,Z2439,Z3428⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3509,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z926,Z1566,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z368 71),Z3775,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1106,Z1758,(R u37 Z2710 37)⟩,⟨⟨Z602,Z3974,Z602,Z602⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z788,Z4071,Z788,Z788⟩,Z1494,Z2345,Z3253⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,Z1595,(R Z2567 u58 58)⟩,⟨⟨(R u74 Z473 74),Z3833,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u7 Z1132 7),Z1848,Z2762⟩,⟨⟨Z652,(R (R Z3995 u56 56) u120 120),Z652,Z652⟩,(R u74 Z1326 74),(R u44 Z2174 44),(R u121 Z3037 121)⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,Z1510,Z2370,Z3317⟩⟩,⟨⟨⟨Z187,Z3614,Z187,Z187⟩,Z1020,Z1635,Z2626⟩,⟨⟨Z496,Z3878,Z496,Z496⟩,(R u71 Z1175 71),(R u101 Z1892 101),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z710 7),Z4019,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1384,(R u60 (R u44 Z2233 44) 60),(R u121 Z3136 121)⟩,⟨⟨Z873,Z4153,Z873,Z873⟩,Z1531,Z2412,Z3341⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3670,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1062,Z1658,Z2657⟩,⟨⟨(R Z540 u67 67),Z3952,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1220,(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z749 71),Z4044,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1437,(R u101 Z2307 101),Z3204⟩,⟨Z897,Z1547,Z2465,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,Z1581,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z398 1),Z3783,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1113,Z1765,(R u101 Z2729 101)⟩,⟨⟨(R Z621 u5 5),Z3979,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1276 121),(R Z2112 u97 97),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z795,(R (R Z4075 u56 56) u120 120),Z795,Z795⟩,Z1498,Z2349,Z3260⟩⟩,⟨⟨⟨Z154,Z3574,Z154,Z154⟩,Z983,Z1603,(R Z2588 u122 122)⟩,⟨⟨(R u74 Z479 74),Z3859,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u7 Z1141 7),Z1860,Z2773⟩,⟨⟨(R Z673 u10 10),Z4000,(R Z673 u10 10),(R Z673 u10 10)⟩,Z1341,Z2188,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z843 65),Z4138,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1514,Z2374,Z3321⟩⟩,⟨⟨⟨Z247,Z3619,Z247,Z247⟩,Z1025,Z1641,Z2641⟩,⟨⟨Z509,Z3882,Z509,Z509⟩,Z1184,(R u37 Z1910 37),Z2806⟩,⟨⟨(R u7 Z720 7),Z4027,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1391,(R u44 Z2238 44),(R u121 Z3143 121)⟩,⟨⟨Z878,Z4160,Z878,Z878⟩,Z1535,Z2420,Z3385⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3708,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),Z1729,(R u60 Z2667 60)⟩,⟨⟨Z551,Z3958,Z551,Z551⟩,(R Z1232 u120 120),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z761,Z4050,Z761,Z761⟩,(R Z1446 u124 124),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨Z903,Z1553,(R Z2482 u108 108),Z3454⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3527,(R Z61 u10 10),(R Z61 u10 10)⟩,Z950,Z1585,Z2547⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3795,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1121,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2738 101)⟩,⟨⟨Z635,Z3983,Z635,Z635⟩,Z1288,(R u44 Z2128 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z799,Z4106,Z799,Z799⟩,Z1502,Z2359,Z3293⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3589,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z996 u28 28),(R Z1627 u28 28),(R Z2593 u122 122)⟩,⟨⟨(R u74 Z483 74),Z3864,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u71 Z1161 71),(R Z1868 u108 108),Z2784⟩,⟨⟨(R u74 Z683 74),Z4008,(R u74 Z683 74),(R u74 Z683 74)⟩,(R Z1362 u28 28),(R Z2219 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z853 65),Z4142,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1518,Z2380,Z3326⟩⟩,⟨⟨⟨Z285,Z3644,Z285,Z285⟩,(R Z1046 u5 5),Z1649,Z2645⟩,⟨⟨Z522,Z3940,Z522,Z522⟩,Z1196,(R u101 Z1932 101),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u71 Z733 71),Z4032,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1422,(R u60 (R u44 Z2242 44) 60),Z3158⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,Z1539,(R Z2432 u103 103),Z3397⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3746,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1089,(R Z1734 u33 33),Z2683⟩,⟨⟨(R u74 Z573 74),Z3962,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u57 Z1242 57),(R (R Z2061 u103 103) u120 120),(R u57 Z2928 57)⟩,⟨⟨Z774,Z4058,Z774,Z774⟩,Z1461,Z2325,(R Z3233 u64 64)⟩,⟨Z907,Z1557,(R Z2486 u108 108),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,Z1563,(R u57 Z2499 57)⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,Z1103,Z1753,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u74 Z586 74),Z3971,(R u74 Z586 74),(R u74 Z586 74)⟩,(R u57 Z1251 57),(R Z2086 u33 33),(R u121 Z2938 121)⟩,⟨⟨Z783,Z4064,Z783,Z783⟩,Z1477,Z2342,Z3245⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z964 u67 67),Z1591,(R Z2563 u58 58)⟩,⟨⟨(R u74 Z469 74),Z3824,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1126,Z1822,Z2753⟩,⟨⟨(R Z647 u69 69),Z3992,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1313 u10 10) u58 58),(R (R Z2164 u108 108) u122 122),(R u57 Z3014 57)⟩,⟨⟨Z804,Z4112,Z804,Z804⟩,Z1507,Z2367,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨Z184,Z3599,Z184,Z184⟩,Z1017,(R (R Z1632 u28 28) u64 64),Z2616⟩,⟨⟨(R u74 Z490 74),Z3875,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u71 Z1171 71),(R u37 Z1885 37),Z2798⟩,⟨⟨Z698,Z4015,Z698,Z698⟩,Z1367,(R u44 Z2228 44),(R u57 Z3117 57)⟩,⟨⟨Z865,(R (R Z4149 u56 56) u120 120),Z865,Z865⟩,Z1528,(R Z2404 u39 39),Z3336⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3663,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,Z1655,Z2651⟩,⟨⟨Z531,Z3945,Z531,Z531⟩,Z1210,(R u101 Z1938 101),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u71 Z745 71),Z4041,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1431,(R u37 Z2285 37),(R Z3183 u58 58)⟩,⟨Z892,Z1544,(R u44 Z2442 44),Z3439⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,Z932,Z1568,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z369 71),Z3776,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1108,(R Z1760 u97 97),(R u37 Z2712 37)⟩,⟨⟨Z605,Z3975,Z605,Z605⟩,(R u121 Z1270 121),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z790,Z4072,Z790,Z790⟩,Z1495,Z2346,Z3257⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,Z971,Z1597,Z2573⟩,⟨⟨(R u74 Z476 74),Z3835,(R u74 Z476 74),(R u74 Z476 74)⟩,(R u7 Z1135 7),Z1854,Z2770⟩,⟨⟨Z656,Z3997,Z656,Z656⟩,(R u74 Z1328 74),(R u44 Z2175 44),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z819 1),Z4134,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1511,Z2371,Z3318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3615,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1021,Z1637,Z2632⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,Z1177,(R u101 Z1901 101),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z713 7),Z4022,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1388,(R u44 Z2234 44),(R u121 Z3137 121)⟩,⟨⟨Z875,(R (R Z4154 u56 56) u120 120),Z875,Z875⟩,Z1532,Z2414,Z3353⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3675,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,Z1712,(R u60 Z2661 60)⟩,⟨⟨(R Z541 u67 67),Z3953,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1222,Z1957,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z4046 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1443 u124 124),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨Z899,Z1550,Z2469,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3522,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,Z1582,(R Z2537 u97 97)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3784,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1115,Z1773,(R u101 Z2732 101)⟩,⟨⟨(R Z625 u5 5),Z3980,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1277 121),Z2117,Z2999⟩,⟨⟨Z796,Z4077,Z796,Z796⟩,Z1499,Z2351,Z3261⟩⟩,⟨⟨⟨Z155,Z3575,Z155,Z155⟩,(R Z992 u28 28),Z1604,(R Z2589 u122 122)⟩,⟨⟨(R u74 Z480 74),Z3860,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u7 Z1145 7),Z1863,(R Z2774 u56 56)⟩,⟨⟨(R Z678 u10 10),Z4001,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1355,Z2207,(R Z3050 u124 124)⟩,⟨⟨(R u65 Z847 65),Z4139,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1515,Z2375,Z3322⟩⟩,⟨⟨⟨Z261,Z3620,Z261,Z261⟩,Z1028,Z1644,Z2642⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1187,(R u37 Z1911 37),Z2817⟩,⟨⟨(R u7 Z722 7),Z4028,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1392,(R u60 (R u44 Z2239 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z879,Z4161,Z879,Z879⟩,Z1536,Z2424,Z3386⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3710,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,Z1730,(R Z2670 u56 56)⟩,⟨⟨(R u44 Z553 44),Z3959,(R u44 Z553 44),(R u44 Z553 44)⟩,(R Z1233 u120 120),Z2055,(R u57 Z2925 57)⟩,⟨⟨Z768,Z4053,Z768,Z768⟩,Z1447,(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨Z904,Z1554,(R Z2483 u108 108),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3528,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z952,Z1586,Z2548⟩,⟨⟨(R u65 Z424 65),Z3810,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1122,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2740 101)⟩,⟨⟨Z637,Z3984,Z637,Z637⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2142 u10 10) u58 58),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z800,Z4107,Z800,Z800⟩,Z1503,Z2361,Z3294⟩⟩,⟨⟨⟨Z179,Z3591,Z179,Z179⟩,Z999,(R (R Z1628 u28 28) u64 64),Z2594⟩,⟨⟨(R u74 Z484 74),Z3866,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u71 Z1163 71),(R Z1869 u108 108),Z2786⟩,⟨⟨(R u74 Z684 74),Z4009,(R u74 Z684 74),(R u74 Z684 74)⟩,(R Z1363 u28 28),(R Z2220 u108 108),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z854 65),(R (R Z4143 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1519,Z2381,Z3328⟩⟩,⟨⟨⟨Z287,Z3645,Z287,Z287⟩,(R Z1049 u5 5),Z1650,Z2646⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,Z1199,(R u101 Z1933 101),Z2843⟩,⟨⟨(R u71 Z736 71),Z4033,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1423,(R u60 (R u44 Z2243 44) 60),Z3166⟩,⟨Z883,Z1540,(R Z2434 u103 103),Z3424⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3750,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1091,Z1749,Z2689⟩,⟨⟨(R u74 Z574 74),Z3963,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u57 Z1244 57),Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z775,Z4059,Z775,Z775⟩,Z1467,Z2329,(R Z3234 u64 64)⟩,⟨Z908,Z1558,(R Z2487 u108 108),Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
