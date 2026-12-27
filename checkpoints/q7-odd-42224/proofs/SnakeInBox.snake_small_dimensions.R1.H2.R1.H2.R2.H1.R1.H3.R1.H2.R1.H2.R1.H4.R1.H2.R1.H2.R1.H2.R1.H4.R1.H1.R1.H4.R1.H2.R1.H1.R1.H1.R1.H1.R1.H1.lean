import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1809668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539273) (lf 155653) (lf 155653)) (lf 7084274890716363292816) (lf 869299194305052832) (lf 1892455)) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (lf 127005875314855) (lf 1712325) (lf 13355938164705535475754)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 4228259887) (lf 122060220711062) (lf 140754200363224)) (node (lf 121506840682651) (lf 12617949332) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (lf 55528088969251) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 57727112224777) (lf 1513271052884049936) (lf 131957302001836)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 48933972287513) (lf 141303889133760)) (node (lf 4228112411) (lf 12752183462) (lf 53332690051105) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063587) (lf 44535120453701) (lf 62129453998121)) (node (node (lf 46731190542357) (lf 92369446043676) (lf 46731190542357) (lf 46731190542357)) (lf 1044928033423917192) (lf 46734814781461) (lf 13577312605488242360368)) (node (node (lf 84122774184073) (lf 1638472) (lf 84122774184073) (lf 84122774184073)) (lf 97318524526761) (lf 123709622493385) (lf 3514795)) (node (lf 18144022470681) (lf 12685058205) (lf 123709622460577) (lf 3506485))) (node (node (node (lf 900812294652559497) (lf 3539303) (lf 900812294652559497) (lf 900812294652559497)) (lf 1368103) (lf 128107668906183) (lf 136904835899593)) (node (node (lf 86321931657349) (lf 109962437656616) (lf 86321931657349) (lf 86321931657349)) (lf 11068262641749675245580) (lf 1761367) (lf 679987)) (node (node (lf 1270064574955216914) (lf 1835104) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 7084346957107568115856) (lf 6376087579) (lf 3358995)) (node (lf 88521357631641) (lf 12819292335) (lf 59930430971973) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 8265006124671490523280) (lf 1153027620231053472) (lf 108203214755541699262988326)) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (lf 127005875364007) (lf 1941701) (lf 7315742821)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 66526426882133) (lf 140754200363224)) (node (lf 121506840682637) (lf 1499191) (lf 1826911) (lf 3457315))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (lf 29140078370853) (lf 14295801989) (lf 62129454243881)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 89464347790445215167578120) (lf 16175079633) (lf 1648379043718709294)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 66526963769369) (lf 3187075)) (node (lf 6375858207) (lf 104465886920854) (lf 12986944728738600517664) (lf 3391789))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436579) (lf 57729796874309) (lf 136904835916005)) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (lf 25841543503907) (lf 51132995510293) (lf 141303419347121)) (node (node (lf 119307280507017) (lf 126458065109076) (lf 119307280507017) (lf 119307280507017)) (lf 132503030849705) (lf 119311307448473) (lf 3227913)) (node (lf 53330676293663) (lf 106115557073053) (lf 9445746397716005191840) (lf 3424567))) (node (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 56628003282983) (lf 128106595131529) (lf 136905372803241)) (node (node (lf 117108257235077) (lf 125355600674856) (lf 117108257235077) (lf 117108257235077)) (lf 97318390292645) (lf 65427317907479) (lf 8121147447)) (node (node (lf 86871888846994) (lf 1867876) (lf 86871888846994) (lf 86871888846994)) (lf 3557187603) (lf 53332555817045) (lf 3227927)) (node (lf 123705863954585) (lf 35738356162593) (lf 13134568226422340206628) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (lf 87650737709102135901454371) (lf 46734143692805) (lf 131407143297191)) (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (lf 1384489) (lf 1941645) (lf 62129722662957)) (node (node (lf 10256777044239291965458) (lf 1474612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040468655) (lf 53332287348761) (lf 25502253148)) (node (lf 8117414157133615939732) (lf 65425170161687) (lf 1576312652513886238) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 179226167279687) (lf 66528037642341)) (node (node (lf 15944596496403) (lf 105563317338136) (lf 15944596496403) (lf 15944596496403)) (lf 97318121824421) (lf 132506252353681) (lf 16108085422)) (node (node (lf 48929945346057) (lf 136352327729216) (lf 48929945346057) (lf 48929945346057)) (lf 62126769446957) (lf 136903762043093) (lf 3260675)) (node (lf 14966595743) (lf 1564843) (lf 123710025212121) (lf 3178801))) (node (node (node (lf 92919001391241) (lf 3424613) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063557) (lf 99135754527527676485877828) (lf 132506789404873)) (node (node (lf 83418980732527781374738436) (lf 126454307012636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745468587) (lf 12544200348022960848916) (lf 9445818464107209818288)) (node (node (lf 720660063086346376) (lf 125358687682646) (lf 720660063086346376) (lf 720660063086346376)) (lf 132503030833321) (lf 136904298930329) (lf 3244301)) (node (lf 35736342732817) (lf 35738356211743) (lf 6913040483) (lf 3244351))) (node (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (lf 56628540203047) (lf 8560262142083443769540) (lf 9150666052579048063144)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (lf 130304007577765) (lf 103367511405016791359471638) (lf 13798705064517816729654)) (node (node (lf 51129505521685) (lf 1966192) (lf 51129505521685) (lf 51129505521685)) (lf 169328347856932) (lf 51133398294557) (lf 3408153)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 128108474179749) (lf 3211591)))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (lf 93469629776035) (lf 1459221259681832964) (lf 130857387475110)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26940786663433) (lf 53331750363153) (lf 16175177957)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 53332287332425) (lf 141303956250817)) (node (lf 1302559) (lf 11437512780695877238806) (lf 15034212510) (lf 3408169))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275589) (lf 14362935495) (lf 66527500738601)) (node (node (lf 46731190509587) (lf 123155503644696) (lf 46731190509587) (lf 46731190509587)) (lf 128104984289417) (lf 6107619411) (lf 62129454063665)) (node (node (lf 10330573015638421454868) (lf 123158724870216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 62126769446929) (lf 123709622509721) (lf 3350935)) (node (lf 12819095703) (lf 12953559221) (lf 141302345490593) (lf 3375413))) (node (node (node (lf 756688309946753156) (lf 3359079) (lf 756688309946753156) (lf 756688309946753156)) (lf 125906229502117) (lf 99135754527527676485861384) (lf 128108608430249)) (node (node (lf 117108257235091) (lf 94569274638376) (lf 117108257235091) (lf 117108257235091)) (lf 26941055131661) (lf 990910679573102740) (lf 974931)) (node (node (lf 972865490711134344) (lf 125359358771296) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751733905) (lf 9150562459341049888920) (lf 3244303)) (node (lf 53330676293657) (lf 12953575599) (lf 6913024035) (lf 3375425))) (node (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (lf 100616656707747) (lf 8560262142083443769480) (lf 7449976939)) (node (node (lf 7822230218758660702340) (lf 136350985551916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 206716307161176)) (node (lf 10478164982626875768844) (lf 169328347742228) (lf 6510321693) (lf 3522841)) (node (lf 106113677861009) (lf 141300197744817) (lf 1062977070777794724) (lf 3408201))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (lf 8265006124671624773784) (lf 1153027620231151792) (lf 61029808136231)) (node (node (lf 2214731785) (lf 3309943) (lf 2214731785) (lf 2214731785)) (lf 100617059360931) (lf 1810641) (lf 1941613)) (node (node (lf 30238650343447) (lf 116560312827956) (lf 30238650343447) (lf 30238650343447)) (lf 7449485359) (lf 1777753) (lf 17181909224)) (node (lf 121506572230805) (lf 12148048020) (lf 15101304989) (lf 3178785))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (lf 29140078338083) (lf 117111478853765) (lf 57731273498665)) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (lf 57727649128457) (lf 1513271053890756624) (lf 1957999)) (node (node (lf 118209782210711) (lf 1490998) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 66526426865689) (lf 141303889002688)) (node (lf 6375596059) (lf 12752183446) (lf 53332555800609) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130211) (lf 40136939708425) (lf 66527500509225)) (node (node (lf 29138736029701) (lf 94568469331996) (lf 29138736029701) (lf 29138736029701)) (lf 1044931881915957384) (lf 51133264076869) (lf 13577312604388730732592)) (node (node (lf 119307280507029) (lf 117661971955796) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 136904298930389) (lf 3547567)) (node (lf 35736342749213) (lf 12684992669) (lf 141302345375905) (lf 3522869))) (node (node (node (lf 24740957888517) (lf 3228009) (lf 24740957888517) (lf 24740957888517)) (lf 30239321546787) (lf 119310502125705) (lf 136904835899561)) (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 11068532859376786292772) (lf 48934106488855) (lf 1666396739890462770)) (node (node (lf 10671595675) (lf 126459138850916) (lf 10671595675) (lf 10671595675)) (lf 8855301943827497287824) (lf 6107586587) (lf 3178773)) (node (lf 106113677910173) (lf 12819292319) (lf 59930430971941) (lf 3522881)))) (node (node (node (node (lf 10872832132) (lf 3293515) (lf 10872832132) (lf 10872832132)) (lf 1335331) (lf 1153027620096835744) (lf 108203214782563847118569510)) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (lf 819750800968704162) (lf 1613965) (lf 59930565189677)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 48934106603545) (lf 25502253148)) (node (lf 121508719763613) (lf 34638307680279) (lf 53332690034775) (lf 3522851))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (lf 24741763391493) (lf 125908377182341) (lf 66527500755017)) (node (node (lf 10403111059) (lf 94568200896536) (lf 10403111059) (lf 10403111059)) (lf 10920940888539839889416) (lf 132506252353737) (lf 1648378493627318318)) (node (node (lf 18143619768341) (lf 125357211287616) (lf 18143619768341) (lf 18143619768341)) (lf 26941055115281) (lf 66526426767385) (lf 3195139)) (node (lf 10805829787) (lf 12819341483) (lf 12986944728738600452128) (lf 3440941))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (lf 99517413531813) (lf 44535120437257) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 109961632350236) (lf 46731190509573) (lf 46731190509573)) (lf 1342130966160048171) (lf 12544200349672429731908) (lf 9445818464107210014928)) (node (node (lf 88520954912905) (lf 131955623329876) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607919) (lf 136903762026649) (lf 3326217)) (node (lf 18143888220177) (lf 103915996946589) (lf 9445746397716005126304) (lf 3473719))) (node (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (lf 56628540153895) (lf 128107668971721) (lf 132506789159081)) (node (node (lf 117110136316053) (lf 126455112319016) (lf 117110136316053) (lf 117110136316053)) (lf 97318390292621) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 3691405347) (lf 6510321755) (lf 3277079)) (node (lf 123708011454623) (lf 175926223028272) (lf 13134550210374361710628) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 55530236715013) (lf 130857454854342)) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (lf 26940786663461) (lf 1062970472298741900) (lf 7584194605)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 66526426882121) (lf 25502253148)) (node (lf 8117414157133615939724) (lf 11437260579116744491030) (lf 1576312652513853470) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 179227241021511) (lf 62129454227529)) (node (node (lf 29138736029715) (lf 109961363914776) (lf 29138736029715) (lf 29138736029715)) (lf 128104447402149) (lf 5839167571) (lf 16040902830)) (node (node (lf 18143619751945) (lf 1572928) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 119311441764505) (lf 3285391)) (node (lf 10671579287) (lf 1564827) (lf 123710025212113) (lf 3244337))) (node (node (node (lf 110511187435657) (lf 3457381) (lf 110511187435657) (lf 110511187435657)) (lf 125906229469349) (lf 99135164195684672269221896) (lf 132506789404841)) (node (node (lf 83418980840616371454885892) (lf 131951865233436) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11611234467) (lf 12544200349672429617172) (lf 9445818464106941382832)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766673) (lf 136903761928345) (lf 3326221)) (node (lf 53330676293661) (lf 1432179870104141854) (lf 7181475939) (lf 3277119))) (node (node (node (lf 385041) (lf 3408241) (lf 385041) (lf 385041)) (lf 10846928735012546469922) (lf 7969930299079227113608) (lf 8855486620552901755048)) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (lf 6936768500368374268044) (lf 103367511432038939215052822) (lf 2039929)) (node (node (lf 10478164982626875818004) (lf 2031736) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 169328347856916) (lf 6241869853) (lf 3424537)) (node (lf 106113677893777) (lf 175926222913568) (lf 130307497435301) (lf 3227975)))) (node (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 1459221260487139332) (lf 1908841)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 57727112241161) (lf 62127843385361) (lf 132507057823917)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 66526963769429) (lf 141303956119745)) (node (lf 2214846487) (lf 11437512784544503480342) (lf 14967029918) (lf 3424553))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 88255274378863047984037892) (lf 15436677319) (lf 57731139051561)) (node (node (lf 46732801122323) (lf 125354526933016) (lf 46732801122323) (lf 46732801122323)) (lf 792726454291169416) (lf 5839151123) (lf 13577312605488510992464)) (node (node (lf 10330573011789929414664) (lf 125357748158536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 91880723694654925561987088) (lf 136903762043081) (lf 3416479)) (node (lf 14966579351) (lf 12953559213) (lf 123709890896033) (lf 3391797))) (node (node (node (lf 900803498022609028) (lf 3408231) (lf 900803498022609028) (lf 900803498022609028)) (lf 125905692565637) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 26941055082509) (lf 120960776315028) (lf 974899)) (node (node (lf 972865490711117960) (lf 126458870415456) (lf 972865490711117960) (lf 972865490711117960)) (lf 132504104607913) (lf 6376104027) (lf 3260687)) (node (lf 53330676293649) (lf 12953575583) (lf 7181459491) (lf 3408193))) (node (node (node (lf 1433759) (lf 3506545) (lf 1433759) (lf 1433759)) (lf 127004935774371) (lf 8560262142083443753096) (lf 7315742819)) (node (node (lf 7822230220957683957892) (lf 1409068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8707709976289488437388) (lf 122060287959190) (lf 1693419988264484952)) (node (lf 88521223397525) (lf 103915996881045) (lf 6241820701) (lf 3195163)) (node (lf 123705863905425) (lf 141300197744801) (lf 127558718357668) (lf 3424585))))) (node (node (node (node (node (lf 141839281831940) (lf 3195211) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 1153027620231151776) (lf 108203214782563847118798918)) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (lf 127005338427555) (lf 1941713) (lf 62129722712165)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 53332287348821) (lf 17181909208)) (node (lf 88521223348365) (lf 103366241058964) (lf 14832803997) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (lf 55528357404707) (lf 125907571875973) (lf 66528037642343)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10920688686960707141640) (lf 15101206729) (lf 62129856929895)) (node (node (lf 819742003801809042) (lf 109964048269376) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695688745) (lf 66526963769417) (lf 141303352131776)) (node (lf 4228112407) (lf 12282282134) (lf 53332555735073) (lf 3309867))) (node (node (node (lf 9740205143287027277828) (lf 3473761) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517413499043) (lf 57729796874311) (lf 108807456308923179341512744)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 1044931881915941000) (lf 51133264076821) (lf 141303419363565)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (lf 132503030849709) (lf 123709622493337) (lf 3178761)) (node (lf 35736342749209) (lf 106115557138605) (lf 9445746397716005191888) (lf 3359031))) (node (node (node (lf 1206980094371930116) (lf 3359083) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 56627600613411) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 117108525703317) (lf 117659019165736) (lf 117108525703317) (lf 117108525703317)) (lf 11068532859376786292748) (lf 65427317907527) (lf 8121147495)) (node (node (lf 10537361555) (lf 131956697071716) (lf 10537361555) (lf 10537361555)) (lf 3691421747) (lf 12765570287955625000986) (lf 3227925)) (node (lf 123705863954589) (lf 864796144030826654) (lf 59930162274341) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 1613893) (lf 108203214782563297027211302)) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (lf 1035923583082487970) (lf 1941725) (lf 7315742765)) (node (node (lf 10256632915856673923090) (lf 131953475846196) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11879702695) (lf 53332287348809) (lf 3113068)) (node (lf 121506572181645) (lf 34638307581975) (lf 53332690034719) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 1630279) (lf 66527500754985)) (node (node (lf 84672462880915) (lf 98966247473176) (lf 84672462880915) (lf 84672462880915)) (lf 10920940892388331929608) (lf 123709085524113) (lf 132507192058031)) (node (node (lf 13745439023113) (lf 126456722931776) (lf 13745439023113) (lf 13745439023113)) (lf 62125695672361) (lf 123709622509781) (lf 3227907)) (node (lf 10805829783) (lf 1548443) (lf 12986944728738332016672) (lf 3457325))) (node (node (node (lf 110511187370117) (lf 3375461) (lf 110511187370117) (lf 110511187370117)) (lf 95119098552453) (lf 48933166948361) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 1342130966160039970) (lf 12544200349672429731860) (lf 9445818464107210014896)) (node (node (lf 119307280490633) (lf 1736788) (lf 119307280490633) (lf 119307280490633)) (lf 106114751766697) (lf 136904298930377) (lf 3178765)) (node (lf 35736342732825) (lf 1564735) (lf 9445746397715736690848) (lf 3522871))) (node (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 30239724199971) (lf 119311039013001) (lf 136904835670185)) (node (node (lf 99516339626117) (lf 131952670539816) (lf 99516339626117) (lf 99516339626117)) (lf 103915728511141) (lf 103366625961301253300994070) (lf 7986798647)) (node (node (lf 18143888236565) (lf 1884262) (lf 18143888236565) (lf 18143888236565)) (lf 3691405331) (lf 53332555816989) (lf 3326231)) (node (lf 88521223381137) (lf 175926223028256) (lf 13134568224772871192612) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 11476967587) (lf 55531042021381) (lf 130857454854310)) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (lf 22542605918217) (lf 1712209) (lf 7315693613)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 48934106505241) (lf 25502253148)) (node (lf 8117414155484147122316) (lf 11437512784544503578662) (lf 1576312102422495262) (lf 3326247))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 29140078338053) (lf 179227241136199) (lf 62129454227497)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 128104447402121) (lf 6107603027) (lf 1974385)) (node (node (lf 48930482233365) (lf 116561655005256) (lf 48930482233365) (lf 48930482233365)) (lf 62126769446953) (lf 123709622509769) (lf 3293443)) (node (lf 12819095707) (lf 1400987) (lf 141302345490653) (lf 3309873))) (node (node (node (lf 110512261177481) (lf 3506533) (lf 110512261177481) (lf 110512261177481)) (lf 125905424130181) (lf 99135754527523827993837576) (lf 136904835915977)) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (lf 95669055742114) (lf 119311307415701) (lf 9445818463007429755056)) (node (node (lf 972865490711134356) (lf 131955757547606) (lf 972865490711134356) (lf 972865490711134356)) (lf 132504104607917) (lf 9150593986187843240136) (lf 3162383)) (node (lf 35736342700049) (lf 1432179319744348190) (lf 6778806307) (lf 3326271))) (node (node (node (lf 148437157003280) (lf 3441009) (lf 148437157003280) (lf 148437157003280)) (lf 10847144907794660253730) (lf 8560226109437932765320) (lf 9150666052579047833768)) (node (node (lf 6641530511650192507012) (lf 126455380754476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8707709976289488486564) (lf 119311441649815) (lf 1693419988264484952)) (node (lf 10478164982626875817996) (lf 1387137825643986964) (lf 6510321749) (lf 3473689)) (node (lf 123705863938193) (lf 106115691421873) (lf 129757943210180) (lf 3342663)))) (node (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (lf 24741763391523) (lf 14295834821) (lf 62129454243941)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 26940786647049) (lf 62128917192721) (lf 16175177901)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 53332287332377) (lf 141303419248833)) (node (lf 4228128799) (lf 105015642742935) (lf 1843297) (lf 3457321))) (node (node (node (lf 22541666230281) (lf 3342687) (lf 22541666230281) (lf 22541666230281)) (lf 88255274414894044026257412) (lf 15436792007) (lf 66528037642313)) (node (node (lf 15944596496389) (lf 131951596797976) (lf 15944596496389) (lf 15944596496389)) (lf 1044931881915957412) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 10330573015638421454856) (lf 126457259802696) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 91882494582086001678942224) (lf 119311441666201) (lf 3449251)) (node (lf 14966841503) (lf 12953559197) (lf 141302345474209) (lf 3424565))) (node (node (node (lf 900812294115631236) (lf 3457383) (lf 900812294115631236) (lf 900812294115631236)) (lf 125906229436549) (lf 110514274869385) (lf 132506789388489)) (node (node (lf 117108525670547) (lf 100066832859176) (lf 117108525670547) (lf 117108525670547)) (lf 59926672416805) (lf 118761551593620) (lf 811091)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 132503030800529) (lf 6241869851) (lf 3293455)) (node (lf 87046200935750735069642768) (lf 106115691372719) (lf 1876069) (lf 3440961))) (node (node (node (lf 11678236816) (lf 3359091) (lf 11678236816) (lf 11678236816)) (lf 100617059377319) (lf 876635) (lf 7315742763)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 1433647) (lf 118761685827734) (lf 206716307046488)) (node (lf 88521223397517) (lf 103366241058964) (lf 12839366271999406669852) (lf 3277083)) (node (lf 123708011454617) (lf 141300197728433) (lf 129757741613220) (lf 3457353))))) (node (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 9445602264933595480224) (lf 108203214782563847118798886)) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (lf 127005875298467) (lf 1810629) (lf 7584194667)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 4228243495) (lf 48934106603593) (lf 16712007896)) (node (lf 103914654638229) (lf 103366241058964) (lf 123160135106716) (lf 3359011))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (lf 55528894275619) (lf 15369674949) (lf 62129454243913)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 10920940892388331929636) (lf 16174948553) (lf 62129856897071)) (node (node (lf 963857191877664914) (lf 116561118134336) (lf 963857191877664914) (lf 963857191877664914)) (lf 62126769446959) (lf 53332287234073) (lf 3162371)) (node (lf 6375596055) (lf 104465886920854) (lf 12986944728738600517712) (lf 3375405))) (node (node (node (lf 9740205152083120300036) (lf 3490145) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905692565667) (lf 44535120453641) (lf 132506789404901)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (lf 1400875) (lf 48933972254741) (lf 141303419363505)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 136903762026697) (lf 3211529)) (node (lf 53328528793625) (lf 106115557138589) (lf 8302034753247350751392) (lf 3408183))) (node (node (node (lf 1206988890464952324) (lf 3309933) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 30239724216359) (lf 128107668906181) (lf 136905372803273)) (node (node (lf 99516071190661) (lf 123156577386536) (lf 99516071190661) (lf 99516071190661)) (lf 11068532859376786243596) (lf 52232641372183) (lf 8121147479)) (node (node (lf 10671579283) (lf 136354743648356) (lf 10671579283) (lf 10671579283)) (lf 3557187619) (lf 1810525) (lf 3211543)) (node (lf 106113677910169) (lf 1581121) (lf 13134568226422340206660) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (lf 6644097059) (lf 55531042054213) (lf 128108608413863)) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (lf 1035927981531660455) (lf 1810573) (lf 7584194661)) (node (node (lf 10256777031044749778962) (lf 136351522422836) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819243183) (lf 66526963769431) (lf 3113052)) (node (lf 6936696433977169445004) (lf 65425170161703) (lf 53332690001951) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 10920940892388331913224) (lf 132505178546321) (lf 16108085478)) (node (node (lf 18143619768329) (lf 131954281152576) (lf 18143619768329) (lf 18143619768329)) (lf 35737416605713) (lf 119311441764553) (lf 3252619)) (node (lf 12819112095) (lf 12819194011) (lf 12986944727638820388896) (lf 3522861))) (node (node (node (lf 110512261111941) (lf 3391845) (lf 110512261111941) (lf 110512261111941)) (lf 125905692598437) (lf 48933703852041) (lf 136905372803303)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 96218878664867) (lf 12544182333624451366932) (lf 8892402629997261095088)) (node (node (lf 119307817394313) (lf 123159664394326) (lf 119307817394313) (lf 119307817394313)) (lf 97318390276241) (lf 123709622395033) (lf 3195149)) (node (lf 53328528777241) (lf 35738356211759) (lf 9445746396616225063072) (lf 3211583))) (node (node (node (lf 11611119757) (lf 3309935) (lf 11611119757) (lf 11611119757)) (lf 56628540137507) (lf 128107668906121) (lf 9150666052579048063176)) (node (node (lf 117108525670533) (lf 1376296) (lf 117108525670533) (lf 117108525670533)) (lf 97318390243469) (lf 103367511432038939215151126) (lf 7986667575)) (node (node (lf 18143888187405) (lf 136355548954736) (lf 18143888187405) (lf 18143888187405)) (lf 1482805) (lf 6241869909) (lf 3375385)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 13134568226422339960868) (lf 3342661)))) (node (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 1459212463588810756) (lf 127558852591782)) (node (node (lf 14027071633) (lf 3375485) (lf 14027071633) (lf 14027071633)) (lf 57727112241189) (lf 62128917192777) (lf 13429734148749317144620)) (node (node (lf 118207768879251) (lf 116560447045686) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 66526426882073) (lf 141303956250849)) (node (lf 8117414157133615890572) (lf 11437512784544503578646) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 55528894341157) (lf 127008023060679) (lf 66527500738633)) (node (node (lf 29139004465171) (lf 117657945423896) (lf 29139004465171) (lf 29139004465171)) (lf 128104447385737) (lf 5704933395) (lf 62129722499121)) (node (node (lf 10330320810210796666888) (lf 117661166649416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 62125695639569) (lf 136904298930391) (lf 3326211)) (node (lf 14966579355) (lf 104466222497946) (lf 123710025212065) (lf 3326257))) (node (node (node (lf 110512261243017) (lf 3539301) (lf 110512261243017) (lf 110512261243017)) (lf 99517413499013) (lf 99135754527527676485877768) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 1277980) (lf 99516071190675) (lf 99516071190675)) (lf 1417261) (lf 120960776315076) (lf 974947)) (node (node (lf 972861642219094152) (lf 1753174) (lf 972861642219094152) (lf 972861642219094152)) (lf 132503030833297) (lf 8265118743802991411352) (lf 3211535)) (node (lf 53328528744465) (lf 12953575607) (lf 7181492323) (lf 3350935))) (node (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (lf 10847144912193109418018) (lf 8560262138234951729288) (lf 9150666052578913616040)) (node (node (lf 7822122132367603810436) (lf 131952938975276) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8707709976289488486540) (lf 122060287959238) (lf 206716307161192)) (node (lf 10478164980977407000588) (lf 1387137825643986964) (lf 53332555767837) (lf 3490073)) (node (lf 123708011454621) (lf 141300197744829) (lf 129757943210148) (lf 3375433)))) (node (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (lf 29139809902627) (lf 15369576645) (lf 66527500755045)) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (lf 57727649128485) (lf 1513262256791027728) (lf 15906676909)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 26941189365801) (lf 66526426865737) (lf 141303889133792)) (node (lf 6375612447) (lf 104465886920854) (lf 53332690051153) (lf 3506473))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552483) (lf 1646665) (lf 66528037642281)) (node (node (lf 29139004497941) (lf 1245208) (lf 29139004497941) (lf 29139004497941)) (lf 8560081976655523119240) (lf 48933972369477) (lf 13577312605488510795824)) (node (node (lf 10330573015638421438472) (lf 131954818023496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 91882494649641645491191824) (lf 136903762043033) (lf 3482023)) (node (lf 1318945) (lf 12685058221) (lf 141302345441489) (lf 3473717))) (node (node (node (lf 900812294652502148) (lf 3506535) (lf 900812294652502148) (lf 900812294652502148)) (lf 6641602578041397330052) (lf 128107132035271) (lf 132506789388457)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (lf 59926672416781) (lf 120960574849172) (lf 811059)) (node (node (lf 1270031589472165906) (lf 136354475212896) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 132504104607889) (lf 6376087635) (lf 3326223)) (node (lf 87046201075363972919820304) (lf 106115691372703) (lf 59930162520101) (lf 3473729))) (node (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 127005338443943) (lf 22146793562) (lf 7449960547)) (node (node (lf 30238247673875) (lf 105565196386356) (lf 30238247673875) (lf 30238247673875)) (lf 3288719399) (lf 999917878962077846) (lf 141303956185305)) (node (lf 103914654638235) (lf 12617949348) (lf 15101305045) (lf 3490077)) (node (lf 123708011454609) (lf 141300197728417) (lf 1062977070777794724) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p1809668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe825bccb510df92dde21385fc906308ac157480990621cce23f873310112dd603782fa96e7010c2958b5b16de04ea5b8c6fd02722dbe4478b6d90921dda5b5c9a50ee52da63de873d8e7a22743894b218c9a2c825b3c25516cb17dc5b1c4890bf527ae0f489ea96c3149437e4b5f8c82125c22b4b5d823a0e925adc52b0df92d6621b864b0c2d2d5e376826b07292d563748b538a4a1bea5a8c98906e52d3e44c870c969b188c13582a682d30edc0d98168969709ac31782aa9693196c5a3c7190e052d160ec8a210e192d0e4c483709683031c1bc4823914a208a59fc1f906b2102259ec3b906fd1ca604582a7055e0c1c03a87550e521e0c40781dd0086127a59dc07507aa2ce63ad886d0fa526364c6870c966f198c12a82c08ec7025403e40d1800a034439388930ec52cd612d824700152cce210864b0bf52cc612a842b0bf52cbe34c86d4965b107c2384b2b8c26185c594c3170d6116ce27b842109ae16cc2384b27823201f2592c6990be92c8e02b841f08f52c8612185f686930d2403e4aa19542108458fc0e909b92c76026842308ed2c6e08b800a96330d7c1a5807c962f0254188807c9007106440188930fcd2c56394880308fd2c4e08e8aa6962317442f44b0f912a1caa104c9c10e19080e101807704112c3625984ee9617115404384509613078403e4b07818e14841b986e1099d2c1637e863712d12c0e2f5899f06e12c0632186fc95ff243c118896695fb15d457b83770dc21c3c2688afb913a2be6445881a95ef1ef457ac73d15e722743874a9d835a2a72570c34d15c12bc62cb807c95c70b445714aef82ca02b2535c2d3076d201653586c28eff201423f47418e821dfa576c3e300f92bae1f98ae70fb61b6439d8819099d2ba63748ae7954a1be2572c61b0de92b8e0b1807c95c308fc15d4adf8a361be256ec3e307452b6e4c486f88e7311fc39c880c95130f645444341868201f256cc27d07c20e7a173c66d15790b3617082e70cfa0b3256bc6670e012b561c0837f01b625fa1f7c3cd07dd16ae25285ce8ac3143c37c455d8ac215742d54aa18cca2a82569c4ab0a9e173a568caab15252b3e3358acd8586084c1624acb8aea16ba564c3d707452b1e13e807c958b27c42674ac385a60bd2560c34905852afe1a8824f05892af62a987089577090c1604ab78dd22ada55cc9890ded2ade37b898915292ad6122838495670fcc52683789563092c557c35105892ab614082c09557214c37b8aa98e7e2232553c43709f92a964d383f295471a543864aa18a92108453882430016036426e4a9f8fc60fca54ec5c304092a6e43c889e953309e41d24a9784f20aea54ac36506e92a4e2e8861f0bd52a461ba8a8f933e17aa546c71f08151246179849105e92a2e3a0888e95130f6c03e4a8790a621e440e4a8584fa29ea541c279073d2a0642488a094ff0c3c53ec1af00f929ee1ee839e94f30d1c13e82c294ef1cfc3df4a758e861e023d6c8790f5929ce4c5884e94e310842fd4a6f868e01f2536c6c30bde29ae4398a699136213a533c24106fd299623c848108ed298e2d78a618e7a210a52fc50914bb12cc2674a5b86fe0e0406b8a00939718c437b83f1934e0fc23f1c7e313961bda52cc57b0e25295e21b861694ab22543bd47a991361ea23d5c7ab0f79294e06b83808f57222c3d54a15942a2062528c6610e0d293e1278665057d29364c387da9497152406c81568f4722543d14a49899e291e4cb8886948b187c37b4a438a121be2520c6250ded28fe21085f4947b222c4284a3b925607f44ac4a398a9e07f40ac4a3781d615240ab4a358c921c02519c9ad0f2d28c62988704945f1f14452876e945b01d423f8757145722544024a2987420e940dc8126944f160426d4a258cb61c02511c6490e0528864dc83f2943f21244234a1d8dfe17c426e4a1b8a961c1a50cc5a9142f226450ac89b1081284e4db88729423037c1c047cd8e861f32507c57703a616a2506c1d307dd282e1bf838101be25fa504c88b1111281e3268614940b26bc4424a03839a0fca500c24904ba002a3e4c88b0f9127fe140861693fb09ac30349fb86e627e63a187c293ef1eec4fac89b0ee127ce341870c90fb1b8c387887d114a225a4f8c9bf0f8127be06c84da93db15ec38749eb83f601f24f4c87d0dc5279e03a80470eaa224c3a249e581e20e124f1c3c10709278637686070dbe0e624efc6830ace1c524eec06b05f5276e3fa89d980ea1ce43af49d78af216a24eac22906e1274e035809893a308dc1b849cf83d607fc03e49cd8d061c4a4e5c7431121272632d89c4938f1a6c12c85f6938b1a6c2fb49c384620dc24e0c993113926fe3a0881e937b07641f689bb8e1e26e63ed89b7913622624dac54b0e0926ce122800a936326b444249af914a21624d6c8a50f8926a628d89a8935719a438149a98df60fb44d3c889134b222c3ee49a3800a01d439588950ead1cbe002872f0e5926862f4899f8f7e267643c885293370d941b949998e861f8a4cbc89b10312656002847f0e5a220440349938e7a1ef24c8c70d131f1bdc4c6c8991317226c4434989910e261e44d87ba930b1d5444987b093070f0c1d782f6930307d40f2807c92ff0904128800a92fb194c14082c292f7103c265497984e21a9c303456d8ada162c2d449778842135a4bac33107d5) (ReplayFast.packedGroup 6 0x125424b86d90dba157c25b84b3034616544a08957106e14ec440870708e61cb430d866d0caa10b400288ef12da099430448538772282a2aec59909ed0cee38c89aa830b02bc2ae88d701e2244419d8567030a1c1c26b861b081a214c47786570cc61dec4b689690e1a174460c4853881a1c1c30d8c0f0f7a1efc4458879113a214c386842712d21a3c11889710bd6193c5d74c1f84c20ab2607c379046230262138968945308c44b4477b8cd2198c60f897089ab1c34167ca130d8506162ae88d701de037400580f1122204a405785030a62151c26a854312ae25044b081851266076451483ed07e60f34180877b0eee212445087c10e1a0de41b982dd059e23ea3bdc13f027200fc3bd42cf86ca248c16983c3059d28a609487db1812226c47787bb06e60d94491818784f228a20c2c9570a06002c09480af030a061c47d83c9181e0dcc3dc87bd114a222c3e2889d0e1a1a0c61083cd1846248c51483dd07be085c109807d06a60bd2611c1070dde0e5a610c683080210141aa86ff12e217d460fc68f12d130761ed8c1b82c60eda607c3c906ca248c16983d7059f0e8c1db8163024d061e60b870d11461f943e18379043608a411b88ef12d2198c2fd4185928204a405781bf030e06140f981e300b601f416788fb182e1c3444c8c0f11360d1c3b88b9311dd305e34a869312d22d244b84c0f9132228c44d87e50ee21f0c09f83790086086c11b88ef058a198c4b442cf86860b3c17982f704361a0c10483788677157446b80f1122203bc06e800b025202bc19d85310a8e303c4a04c1183e62a22607c9570e1e225c45188a50fca21643e183730db61b7c1b289231452098413c828711de25b43178c0d885e18225dbc35309cf0d0c03e433b8e0e1c1430d833b12c21c5c2c0897109ae103438788a3113a1f9444587c310a20dcc36f842712d21a3c2f3433b8e0a1c1c19d89710cd2199c38c88ef128224cc021852703b21c3c540813e86771674383861b0e0a1ad439283e7067623bc5db89410086125c2738b9b9136226438744e78a4e1dc43fc88410276115c2d380fd085a139c27e89568677186c14886570cc619b44b68969128217443478527092e1c2c44c889d1136222c420887310a216bc36186bb0bd2071c0eb86a7046e0cec4c2c98500e91576057855d11de30344b88c1b0e1e226444e889b111621044288c170e0e186c32b86630cda25b44b489410ba21a3c2f3840d09ae2e6c4b081cf18212e6e383866d1282195c21d8705181e16d449984f7039a255c28a8b9a9837159c2bc89610a861c1c26b861b0cae198c206896d12d21744347870d18332a6c2f34c178a06151c2a1894112c2125c609c1cf0b5d30362ae88ef015e19a44d587070e2e1c64281853112c224cc4ab8579039e1c3c5cdc8991146226c3f287db0ee21e041f683f3027205e418080810ef706943b9c1071675157605787731266073460483ed07e60c041948333066a25c42ae89610a861c5c382455d8af21c3c44c88a311361f943b888410f0205cc0bc81a100ea1d7c3aa87570fae224c44a88150e9a1dec0338001006e058409f855d0a4e12823b9cc0f12c215e40e78bb71282010c5cd8c130a4e1dbc3bb877312e22294424888b16921c6442c88a10f3e210c4b48703146216bc606863b0c9e255c24a870b055e25b4375842f0d060c742e886050d461b425dbc5470e0e1984333896912e230343478bb7182b1c2c54dca9b10a5304e6078961039e2e6c3b9888b108630462938bc6981f150c38d8704981b086c116823111f62444605c3c506fd2e6e60587050e3625842938b9a9817140c2a18b9b12c12a06540877698131f6c3ee889b111622643b98c0b1282010c09b813f01fa140c28a85270e0e255c4b084fd087619244b487050e2e3022605c5470e0e19843338969181325c4603c68f0e193016445877298070bec47d4c0186ea262437e4bff81e2235a5fec891027e1d0e3a1877897f70cc45524bf98eae01d25fbc9f7027d2f461948bd097eb03ac1c04bf396861bea5f8c0f107012fbe2e7848109ad2fb6116896897d719543804be980de0be2554caa90f392f9e2a98704974f19843338655174e25a44b8896d0fbe0cd45a6873f8e7e1e725f2c3a312452f8e4d886fa97c30a041d04bdf83a62a9655286fc97bb133436e85e897b71b9c25986fb148e13325ecc9a5055d2f5e445879a97ab09641c24bd38c8e17da5e8caa516012f3e0608b9a934b26943cd4bc7892e16ba39dcbc70e76221c37d86d70db217ac54384ce979b04841d24bcb8dd2248a403c80708fd2f260e683ec978f20644278baa978b27d440c4bc38bde2f065348798977f12cc2654bbd8ba2179a5ddc11d09f92ee62a987068b43168409c4bb78c3619545d785e8976b103c31985ee976700d41574bb18aee2e825d7c5d112d92eb62e886910bd12eae2f586dd099d2e962818ba497532e642664ba18a322e825d3c6670cda25c4477833507e52e962a685371282255c5d1c40f14b92e8620784d2973f0f341d04b9d8a7e1c125cdc1cf17252e662598956972f19843804b958a422e4e021813e97231b944b64b8f823a0e8a5c6c64d0bed2e2e06384ce97131b9428f8b878c561bea5c2cb510df105160a282ba970719ac36a4b81822a002a5bfc5f512d12df637286e912da2c4c4914b7b84f2)) (q (ReplayFast.packedGroup 6 0x2fee2bc870e8b8b00d42e24a8b835e06b45454757835e06b4545818503d201ec4c088d712822dbc45f81bf006a05fc3ab891096df14ac29288bf0ebf27ac4b04185835a06c403d818512e61d7c0f089eb11ae258462a857918922bd637c89cf95ea2222406c80d08fd1d7e45f875f030a25cc0d781ad03622a2c4e7817e95171ba45f2417f8df22dbc0bf475f922206b40d7818512e61d7c46b81e1117e07944b08529036206fc01a8c550df222443f28779027a2fec4ab810717c91d7e0c28973087e06b40d8819900f606fc54588bf00ae27ac0f388ef12c23154499857918921be45738889066a0ccc191888b00ea210c3af85af0fae20542504c498a1e314a545c18512e606b40d881bf006a1d5c4e7c51718a51d5e05f8c5b18921b6c3bb8a8b0df11716294857918922a043874185835e06b45f285c51266079c45f807b139e25840f188d7035a06c40df8185004600943ab891106fa0ffc381846f0e091d5e01a8365017e316c2888c52830b171449981e7117e06bc0d6808f037e00d402c866d030a244462c87570e0d06160f388bf0e061c641ff8971030a0e02635cc59017e316a3abc5030a8e316c063894c8b8b171402b866d07ce1d5c10187c58a9a1c1a3abc5c500ae22fc0d681af009e0e8c49181ab036206640df803503ca25845d3891106ca2fec4ab81070a22316c09e80af018602cc3b78777015a2294424800b0f8a1f841058c2307e600141e7872b112a1d5c03a832f11f60f0c5354c698a3a031c62d4ba787822b522e2c8ef011e2e9c631892318d201640118025004e00846348c6b0a9a31a445f85c512220e1e1df838698d722fc1f381bf006a25841018c670a06151c29d846f129a255c3818575020e1c9409e89df0eee25a442487e111420fcc38a831d0786313a634c3e700f6154c4f58c678e0e319638286670e49318e0d681af074531861188635055d27d628e80c70aea27d24efc69b0bfd17160d8807b037e260446b80bf0b8a1c5c2de897109b20cd44a683f3156615ec3ed8231113625a444c8661139a17fa2e2c5c504622e5c4b445c586f22acc3de831d066a222c4b8889d0cce12ac36a89df0b8927d609f89f517512e9e0d781ad07462e9a62fc26107512e9e47788fb065206fc01a8923174e140c29d855312ae22fc0838c5d827a2dac1f94ba791de2e9c4914bed8ba2188c5a68bc10bd12d3e44d8b4e974f23ec0df87070cc22fb45d34c5b827e27dc1b94c5986ca2f9262bc365073131563738c5397f6255a53ec49908ad27ce1d283a3062a29f20bfc9f302fe00941c14c419132262e4c586f8840318c4347898d0df905fe4f9808f037e00d445f8059027a05fc1dc838082ff023c07e8c5304020e041c1817f1881314e0d58383188302b44bf4bfb89f6118c2804b5584fa0e824f9c1bf006a311c45f446998520ae657d870e831306fc01a88bf188e023c2348035117e2d54237818900b2009462581bf188631244a688d7056f161426c418988de186c0df8035056e0ae43358971070624446218c49129a235c26c8c410312062c4f9893296ab023c234803500b60184006802500420ae462588bf1282186c0df8c43189204f44a688d701fa2fec49981f703c6258403e82fd150a248c5aa8889110e222c44d8843109e137c2b3818b14c625c42d7865f0ca612644b4896d1842313c1138b1097f72fec628c18b09bd2fee30d81bf18a225c44f9c6fd1112222c44e8bfb11f627cc17d4c518c36197c329896912da1b9437d8889111622743868c4f8d061a546014c4d8782235a625c3831221312605f813e94c7125c37e8a63111131060f781f308d200d430d81f712c222fc0df86650cd619b432c846f12d225c44b9896d0a521b9437a88910fca1de46208c47815e04fa620c1f712c207bc45f85290dca1bd444887e50ef206fc620894d18862444622c3c706f9310e063813e988307dc4b081ef117e14a437286f51112222c44e84d90ace30fe347871488d3009c234805a987b086c15d4c3b83ee258261cc05703de056c5668c3781c203540054c358dbe30ce3898c31953617a2617c4b30a0e103c2678a870bcd30b602b84769857175c2ec8994985315d42664c278cce15343844c1f806a307a612c36506e1308608180ff134530661188a94982f09841d24c0f84b223ea5eec3c106fd2ef62078bbc975f103434185fc97531eec40c8ba586ea29de37084cc90b31624280483790461e5a3cec69f0bf91e0632b896c8e5b29dc3ce41a38e262bec2664185830a253405781a3014e036c46b857b0e5a258428e81cf0f0223ec41b8899113a226c4458841103616a42d784cd0b12125c259894112ae14ec27d4781878a0dfc10d824b04b223bc4b486350d1e1e02396c57b0e361cb438289570a0615342598941099a207c42488a110aa20dc47d83c506fe086c12c89690d1e2ed241bcc170e25068e0c2894d015e068c46b80ed078e002c1bf8ad50436091450088ef11f625a460b86350f02258438d87050a9a2e944a0881f176a212442a47818a3a15d4385889d1116206c4288bdc8e5b1c6c2afc5370e09068e0c2894d025202bc0b5857b01ee00340178023005a0dfc1e288fb182e1c4c44b889911462274452889b0fca222c42c88410f02206c0d189610e361c1428185371751068e2bd851d039e2b2c26685a902e6) (ReplayFast.packedGroup 6 0x2bc0c68ba90436273417d4a6b8a36148c45c49d391f6329c4e98053151212f463d858706aa0f2453549d391f6329c25e8c7b06aa161c1e489d3151229ae2c38cad01aa060c0708a6b001532b62468cac995f0d945ab4cad8b0e123c0c78ae305ed274e25789d2994f12f438e88fb06aa329c63d8caf00a632b2653c567196207dc6538c59196b148c45f4cb186aa1c746584cb3819a235a658c3bb081532be1aa84ab0e3a31ec6548cad951232ae1dd84069953123c04c4ca7819a031c45347bd819a0d9437483730f761ef43e0889b11162124443889d103e1bec26985e10e2532964d886f899470dd439682a699432d34396837499331bdc39ec73d111131a620685fe89831b7426085ea90a31a0c2ff45f9849e17e240dcc69103621444994c3989661332428c8510ace22fc4a0851f1872248c6508c9911dd32864e78b009933147c2b3835b193232744be896d0c56327e4e786f4993b014464dcc8d158f0e8c1d08119158d32663738b91190a255a61cc51f15e31ba457a4953877a235a428c85115e2254a428c6e7172222fc4ab865110a12bc62b389ce92a722fc25e8c7b0dee1be430d85030a3614244a9894f10a2256c3168c3892a71424281861b0e3a12ac2e68c8915e218b4255871d0a12186c64489530a12140c30d8c95086e255a4a9c9530b2e2c6264bc3d7081130e62c388e70cd60d6c61c4c89891a1b52578c35b06960d7c57888e4990302bc15cc2b9099931ee0f781fd0b0d307601680fa9037206c4b84899877a307240dc5671036226428f894091331a4c38a88991136221c4a0863d0df928e614083a49037159c6448a391036146c4b0481b947225842b38c5311de159c6348a39091a320440d865912ae214629e8c969037314c34987151132226c4438c7d113a222c42888a9116e206c4578c7b05022d6445d4c819722258428d8c80947331a445f8a391265325e21b8c95890e120c2384c93879a324607e83a69473159c51c895719131b9c2848c809473153c0fe85670d261c5445187e50f86322402b815b015e266c02b8a39023a248a646c3df07ba01f2644c567191a3224647c11d159132362b386930e2a226444d88870dd231c44774c8991ba322448f4c8b86ca2752644c6930c7e1c5444c88a311361f9444387c30dee1b6c4ea4a6f86b229ba643c11d02b132161408b5c9907208c4424c818d263106620871498ff014404c4c7b8c6217a436b86f490372274445881b1132226c443851b043608dc63d88bb0c3617fc20684cb0db21be263ec6e90df131ee44c889b110e1bf263cc4b309e131de24b86c298eb2bdc1b84c5398a631ce57b89d498e318fc37b4c6f8cba17d2636c6db0db22dba634c0c70a46159c63487c11092207c2668c6b8dc21b645c24c698ace0dcc36d86e1099a262e4c5881898b3314c62acaf706e5314e36d8af498a308fc16982f298970b4c10c4a6182ca0642423c35d104f015416147eb95b62a523cdc4b90b1613aa3bcc6e70de91dde03581ed032d1d264498727000913fe44087ea856b0f341ca420381fa13c20c2c0ff027505fe4408748829f154c336805708f501865308826804306c40d68185128205fc4b9802100c225840f488bf0a2a13fc4ab40618a06143415a4021830a06bc0d681b1011e1e6c101802100c2053c5f286ef056b13ec4ab40218f36080c0bf8973035e06b4010814f0e0e0ad432b83a705bb25b4376892280431e6c0c2877904061b6c0bf89730356023c0df8035117e016c01280270042312c1be891118b602fc06388d7129a07940ca89610ace0b744248777108e04f42d484e912ae14c426e4c4b830a1de4047805b004a312c01a81bf0f36080c36d81850ef222fc047805b004e316c05f80c711ae31444a64c4992ae1bbc4914c038cae1c0a3cdc1850ef2023c49981e700b6009462481af1266078c46b81e7035a06fc45f803518d51de604780230296016a101c185035e06b403d808f037e00d41018961130207a446b88bf00b6008c012838318d6244227fc53709f5080e0c2808f09fe016c0118025189613fc45f81af035a06fc01a8c5918d225340bf8973035a06c410189570a6213ea101c035035e061427f88bf07ce1674101808f00b6008c01381ad18b200840128be5037e041c09e87771092137c16ec7c111421f840df856703161c541f983710d060c7416e8c0289ff05fc4b98185035e06b40d8807b011e06fc01a814f02961de402e8007004a0e0c488870711de25043cd89710c3623bc4a0865b0c9e25a44b6843b051a08c42e884ff074e255c491842f04d62d2c30489af0f2d1e6e30d8497066a0fcc3ee87df111621e43cd87fb10ee318415684570d8225a43018c4f8c9225b23bcc1e111ae053c0bf8973030a06c40df80350e0e15e43bc4b6f86e62a2e4f884cc8ef3250430d86690cae25c44b6843b092e16bc421888b0ff6115c21784f712ad1d5e392870882ff06144a0807b16de1d5c4b08a8b02fe07842e2c8d70af22bd20c4c6f9110e226c40c80cd14ee2e120bfc7570b8a24cc545807b030a25045b7808f037e00d445f805b0406008c0128027004205fc4888ae70df20c74444889111161f9444e87790312310c4a684df0ace062c38a8683189e17fc4b445c58eae25840c2808f037e078c0f388d7117e016c01180250b8a312648883b906f9))) (q (q (ReplayFast.packedGroup 6 0x1cc23ffc88110c51e4e44087928f1f22043c7476991021da23b2c8810ec91fce44087f28eff22543bf472b912a1caa3f4c8950fd11d3e44a874e8eab224c3aa47e5912620ca108c7e504211e863f287a08f5f1f943d746e391161b8a3fdc88b0ff5159642485648ffb2124415478b90921ffa3acc8790eb11e2643c88768f0f21e442e476190f21ff2340c8a50d011d76452875c814b229405246f191061bc2371c87f0dc51a0643286808acb20bc2b2447f901611fa108c78b04211d763c382108eb31e2410840a58ec2029203ac75d00e91d563aa80748e6b1d6403a40058e6a0012398c73100091cde39b80048b0f14342c34bef866a32da5e7c519179d2f6e2848bda94c718f453145b38a6a16ca07dc50b01f51de62878778963b148c6214b0f8afe2fba521c6e7148529163728a4492f31bb44bc48478cd6211a569c54916392afe30f8b10953b025c54e4a8d8cbe2afa47bc717184d0ebe2e88606805300a465a83af0af62d421d7c3af11ad03ee259810709dd00a649983bb11ba0ebc07d8028900710dc616475b8eb601d2241c005161e1d9a07dc6db0dd223dc463402992660eec1d7818d0de612f41b7848315a6140c28f8509100610045468a8900a225044ab815902b612b408b80fb00520262569cc4111ad120e46b89230af63104241851b1282258438e8ad2988315ec0c4472786d20d9c117872e875f0ebc0c684bd06de1c9a515c47f145620d2395c72b00092cd602482ba9307103c22a43af92660f241d788dd87ae10021d7c93307920ebc200489b84d60aaa427c6390c7e259240dc0fd09f91f0e2ba851b18810ebe499818d07922a245e5806b0eee0ebc0c980af01aa086c4c1868318fe245465d87c30e3a32c23e1c06b075e23743e18c710dee18e459a89648f8701ac1d7821b1122221c3f2889b0f86213c40d8375123e1b7c59a863f0bd2247246ec21b11ba23b455b8b350c6223a265dc21b1236239c55b8b350c72256248ac5750a36245263fc48518fd29fe04a8a7e95c70c341d047398dbe17a2393c3c30e7201bc39347398e7201bc5714727832e064c016816501f108ee002823b0e4e224c3c64cb98c861bea47bc57b11ed2b8e1e18ae3032e064c0b280f90046121404c49e9914a27a21abc357068a01f2571c3c303262b8c1794cb180d61ddc25885cf029a026240dc3c300d61ddc1d780af04362a521d7c3c303260ebc179418d9036063447d4cad86b20d1c2028c7b83c601f20c6c18d18f624ca654c123074531ee6548c7b06a60d0c1eb807d02320e8a40cc891110e1f9444d87c3103229de53b8372891f123424782f698f731ec654c567117e148c0638c5898f712f463d83d707761002572c88715c9329e08e84f89753015c0ad4a8b82b2014c6464a6b8462259248acba91136221c37c86db0db22a2c1ba481f8dca189437a47bd881a277a3ddc6370df5120e28f83650dd2235c06687bd06e625a43dd87c10d36226c4248887103e1bec269861b0c8610342fc88ee831b06342418a6b122a147c2b38583118e2d460668c5894d706342418a6b0a3e0d942b3858311ee232a535c18d0ace1ba40c4858311ad274e25b84b5132922be26084ca831b206c0c688fa91130984161418d979606323c1c78300e9161e2d3844109d506362418933097a161c0c6888919761bcc1a9834306aa0f2403e81e31971222644484bd18f60d4c1a185870792329c65e418d8906222449984bd0b0e0f240c68ca7197e32b2455c24d0015222628f851b12711e0e3aa88930f051ce61e18b7489cf1a6c2fc4483903624cc4e9848309ce2f2c2b385830e72148c457836514d51ce637c81891156222444388a711a62304445889b018e227440c8ba9099a08bc10f84b7096a001438587370d0e1ce2535c52311ee229a455c6f90312222444388a711a6222c44d80c7113a20645d484d30436103438586830d1e233c33285fe89cf159c27388f106ca160c47b88c289cf2f2c27388ab13a60d3440148f7819a3152455c4e706860d4c54483c9097a31ec65e44e789ce0eec25e8c7b0801200e491836512e2235c47780cd16a231c2273c4bd09ce2a223f5c0fd02a9139e63d84ad00a632a2241c81b1266274c21f8567090629ac27388f111ee22ac3748c7d018e222444387eb1116226c44e8819099a134c25a801f0e161794343880308fd139e5e584bd0b0e32ec6608cc503c6139c6584cc5997612f42c383c90de632e2661cb150fcd32c665d8cb1198312f42c383c906a632fa65dca6b194f2a2425e8587079207cc1a9806b1975120e2418ca699731c7c2024ca7903623ea241c4bd126631ec2c383c9194e120c65c8343097a161c65ec07d02c60edc16982eb186e063a65cc81b1266274c25e8ca70b0e0f2463d86f30e3e101a65bc325066e2ce61e98b3900e91d6e436875a994f2a24241c4bd0b0e31ec1a9805300d6120c04c418d831a1be24e9c567097a329c2c389d319720d541e48cbd196e32fe0f98400997b2a242b38ca713a632e425e858707920d5453581f300d62f2c65dc6f9031a063c2468982997329ac47888ab0dd231f40638889110e1fac445889b0436227440c84d3081a1c2c34185e511e619742ff4cb786aa2f2c658c4bd0b0e0f2453586f9031a32b62c383c9195a06040f1807d05a20eda0c6c88711362224445889d0ace) (ReplayFast.packedGroup 6 0x7cc1ac840a9bdf031c4454a87950e132a6f6c22916821cb46704ac5818e2b126f5c5430e0933de2bb84970a32074c67b4cfd89de33f409c4de9839e04e267bc5af19ee1b0a6f3c33519c12f665ec83f29bcb14945ef4de387a207241f6473187320e5439881a50ed6043a6f0c66d0e0d377e3c487de9bbb14c427b4ddb8e561fc42184dd9881e18ec5d08a870bdd31060618ab307e6004c620435d84720dd21a4c35d0691375e38b87010c9e199c21d4dd5849634861df837e960f261c4cb8b06958b08c469086df0dba2b141ba406782e605e40d080670e9e2fe2690c2311a4133ee67d83a295732ae41b947cb8f0e1f2a6e9c57f1ba312a42e74dcf89ba121c26d4dcd806e02f409f4d8d8d1636326e5c1050202268a6e4c22d065a1a445f64dc786d60db43954dc581d60e1a6e1ca210e29284e50986bc9b831a3c1188209168136fe44e870c9b7b275411487bf0e7e2d2a6ddc3551b730f242034db7933a227c3864db58d1e08c46d9c70d1b6327041b84daf827a04fc07e8da5815e0e941c1826104360a9269cc5190aea1c3c44e8a3d15f2225c207863b174236946ca84cb0d121b8436c84b70982203469c82330e6d36b61958c209b570d541e2840a862f1a54684428b8c2e184c18b828a9b5314dc3804da7899e2f165e2813a9b4b103c31d85e70dba132a6d1c717095615342e74d95896a15bc6ca870e8f8b19843e24cd58966142c2ba870b113a2be426680c71221333666688c291a323440768cd49b43351c4634a5d8a1629726cfc7611039280e19a8a029b3b142c61c4d9b8a3a12740eb8aca9b33147461449bd8aea26f2596c6e7172225044ab84ab0a6a10dc5964d97931a1be26c9c51b1b25365644e8af90995364e2ba8af49b2325844a08957095614d42e74d8f927210dc4a74cd599aa23424eec35313b936362e98d089b17066c0d385a89b130c2418182a69b0f1aac3604d858ba6179a6c1c6dd0c11360640385d50e5d35fe1aa80289afb0e341564d7b850e18525d5c0430831219e12c8c0a8f6b29a44cb841504662eaa19fc0750f6a0cfa34bc69708fe219a6bcc089027d35de25a84ca9aeb0ccc6b9c1d507e535c647d83cb11ad35be0e381030279202629589348afb20242be4d6d99ae23326a6c5d51a9935ae41184f09a67102c69984049ad3359c3978831806e20c26b3c21d04c60a9a6b2c395197e0e5a6b1c1d50e69358621886089abf01b40194d5d838a0fb26adc2af041a0ab26acc06f0925355e13486069aab12a42e54d53807a072c09f4d518dce2c326a7c87f100d353611085e898bf0f3462f4d4b807a075409f4d49854e004c1564d4781da002a6a2c5d90c11350e25085ae87e318fc19a83f10df93506192888d0f1222443d08043092e0ab418486c09a7f00dc00f82ae9653192c5944d3d838a069c09c4d3b896a156c26641df8f06077a69cc2210baa13044f44d37882a1caa69acd290efd34ce1ef8b189a6312842d642a997820aa2695c6551a552e5e2a68b969a5f1f6c1f54d2d8cc234ae29d87068f271e4c13b4d298d0a174c2f44569896a15a42664c6f883e31ba693c41f0c9617d2692c07b00ee0d8a691ca4d06e134862f5885710aa27e44df83750dc22e2a68fc40b080a0f7c5db4ce58a42339268ecb4113ee2e5268dc4a90da9346639682ae9a2f2e2c00c80648abb157427e4d1584522aca689c5d10c4617a2686c4a1162a203a5e7c0c10aee34345e74d1188aa17ac687ca690ff134363b889971741342e3d087431a0d342611685e89a0f0abc156821b04c20e0c1d280af1a0b03f409d4d0387420e940dc8d01814e049a4d2c9a5054d33fe2778cfd90461dba67dc3a5062a33e6109828c8abb048c2ae4cf7943e21ea67ac315051933ce32485f6965310dc5ac8b290c2529b61968691092e29b2678c6a30d7933be39a87f3086533b6376826b0c4633aa2d0c107096614743dc87c110462db44df85a099d717443044ce984c20aaa2d0c0fb0b421332673c53b172d339631d840f1755338e01e81d7027d33860218641055d337e09f8139007a308266ec0370555029625b80ff0149336e25b84cc99b31e844004cd781da335606d800a99a7031c1b94bb58d222ed2668c6550a761c02667c24506fd1dd63b08774999b002c665c0db0701260e31d89829993193c3814cc7886e11ca662c04316bd3306021852716bd32fe1338263184132f620884d299770cb43614cb79842099c18f82ac996b098c10e82aa9963276c21a4bad845a2eb263fc3310d85310e3248b6498832dac09f4c2d8c9e1c02613c22d055d306e1e1806b05e52df6193868714591fae13087eb07312dce4ec883c94c70b4c11f82790431229606c81151092054456c805100f922561a68400912722fc294896091170d944198373130e1f1a441c9610a1e255a440c8bf0a56250243fc36706d21cba43cc86d091e0bdc43bc48b09bd21b6246848909bd21965c882870015218e0b183e3076d2176024809886870eec1a18353107521260898167015920ee5448c1b00f920ce1b28396905f0d941ca4729833a1ca2415c52514c5202e3218b728faf14f45be40fb8dde03ea39bc7d70e6d1f563eb87d48f6f1f5c3db47958fae1e523b6c7d70ed91d4e3eb87528e971f5c3a5447f907611fa03ac83b00e9001641d80048fdb20ec3f6473190da)) (q (ReplayFast.packedGroup 6 0x32a66468ca900f93d2e27a805b05813d2613e83e10741388e71184ca9e8f08dc3488df49e8b3a54298865708761572656ccad08053d0e130861699d718846754f418242140279fc49903b616ba79ec3c302ca0652606c6210ba2303279dcedf1cc13ce620785ea83730e940dc83a09e6f06f42804f21919e03b47904f358ffa2152799c527092e3ca2798c23706ed3cbe2ba8c151779285e2bc81d3142d3cb626e84db081a159c795cc150bcd3ca60e78579142f16bc50b87109e171a3c6db8f0a80930d3c024824d0589360e6c184f09e33013c2128474824f02ac0934f079e0e243216ac3d7077a0e8413e82791e320d341ac82d5107516a60e985770b513c9e1e088c89e3f03b478f4f2587820e020d1c0c10af6068a791c0c10af60ae2790c00b01b6233a78fc25106f93c7640784a09e370f1c1c04f19877a31ec2004f178d1e30547854f159e1224ca789c401063631ea788c4db01be002a787c3d708053c361e38cca9e171a3c6fac5d10c3a17a22d4cdf50b513c2638c89709e0b1c1c78287029e0f240c483890512121a3c66a411f991a047a782c54d0e4922de1e5837c823f047c03e48b5916a22dc4a28511128522de28e850b129d22d645a88b90a0a22da08fc11f07453c0e3368f0180ae0b1277fc055058906ce0ec8ee6824f06cc09344618c2a118430c4efd81ca152426c4efb818600e409f4ef9850e0e9277bc05d02b13bd60728e929de7055401181589de315ec6ce4d8f9b1e22e44a288e712b22b16290863b158913d615e80910581118e32b82810c2a0a041d083a5037213d432b87071de20d244be84630c2d28662bc8a189de30e8418c86b09ddf0954121800a89eb195c38382811dde13d41d24eef85023bb632b861688c7118c21c4eeb866a0faa774c1ab0ec53b9e0218527027d3b96124837e9dc70d943748bf29dc30f2c4f24edf8d121c3276ec695046e3b1c76dcb430df93b6626786dd0bcd3b1e36d86df1d8e1bea6c0c5d31b013b5e1ac8347191a01f41d3c119074d3b5608a8a4a9da7047429984fc9da315e405f852918b13b3e29486f89d9b15cc3874e3d86f20dc405b80c906ce1c3c397870d0ae638f2765c2a715532aa437d4ec98e921f9c20b4ec794e617a20c4c51b0aee0622762c7db0fba261c50483730db61be2761c11902b13b060ad81ad02ad3afe14082c31d7b056c0ab81ad06912a3e26d84d7015e103454783789d770c042d785a9011a06a439a4eb9879e1cd275bc30305fe181a75ac6d70dbe18e41188b430ded3ace113823910fe1cac758c0b706e53abe1b886df0bd53aae1188eaa9d5b089c3974eab846e0cf2754c2310bdd3a9e32389c698f707cc63d4ea586a22dd2751c085010e1b0a750c01508353a7e372862d0ded3a766c184ea9d372d5c13586df0c0d3a66502860a9d2f26dc3894e958a621c1a749c53109b51ec61e783d113b21d543d8870f0ad62df4406833d1d231a34386488991120e624f3c1d907e5110e22189e69d1f15d471f4e8d936e3a2e2ba870e99ff071c2c78cff02793a2641a85909d0f099c13189a29c9b0dcc726870e9d0b03f421684fc8f971bb40838515085e3a1427886e10dba0e643e586089d0b1bb441688290f9a1e1c1cc86df0c113a0e28e85750b513a066e38bf89cff153438b84ab08e211e40138059011e02446448da29cfb1b8427841bb8a62377427e81bb0b3139ee3448221132939e63768107085e31e273bc7171b5139d61568a33073539ce09d8e71816a03143954d7d8e861e846be813c9cdf0f441e787cd0f420aac156823304420ccc6108bf91b8e0e62149c365133227e43e6829307d539b607284d89cd7179c68784509cd31e6c72ace550e1d399e33487190e11399633187069cc715ac3874e618e1e397e2b5880685270e5414983709cbb0fac1f98de3079e076c5164e5b8c921c1a72cc33303b60fca72bc03502b539564db882480c301842d34e538b1e162c5164e518f0e2072727c32d059d2fde5fb83789c9b02bc2b384da9c970de41b88e49818621fa723c54715ad39165fc87350e5621fc05983728e731ce41b84b118d1e08c45884e1183e6078c6468e108e2b198c38142cf859e1c52721c65b0e05390610d87bc9c7f031c38788a3113a27e457c8a769c7b1a244034ac5881e2b1271dc2610c1938e6057815a9c6f08c46db85ee9c6b18d411882a69c6718a435386c09c6319b47164e2f8d0e1c325becb7d0e1938b62a387068e4f0de439383729c5712cc234c57508d1286650c870e992726643a183ed192604f2714c023005a0b02713c663049e0af2712c1cf13ad388e6cf84589beb37d44204e218cc60d3412782c513ba17fc013805a9c3f14ec6f04e1d813a043270dc627085e115a030c06109d538662b3870e8e7b1cf437a4c338706086c6194e17803a034270ac58f1675384e07583829c232edc2014e0f892e16b2092c4fd09ee06ec05381249c1b212c4cc83f2942b28542654e0b882621fa704c0fd09f1381e36e86049c0b108c58f4e03893a28b2700c305167537fe4d786049a3b031c68e46cb8cb617d424086d50d960c443594d138462344a6f9c6210ba237ca6fec365018e16846694dfb885e18126fcc4970c821b026fbca4d06e5270e1b289c297d7151c5f54df5932e13326f9c825105229a43b087870bd6115414a86089be3) (q (ReplayFast.packedGroup 6 0xa4c448490f8c7208c415387970f321cfc4d68a69111a17a436f86d7072a31c448f48799212243c47e88ff121a18e437486f7139622144488887135a1e844db839b055a04bc38588ad0ace03943bb486d840e379c03788ef00be236c1e182d31ebe0edc0b1887904260a1c17982f9063a0d5c341848910da060c05785031222098458b896715fe24844b783650c6a328a58bc007001221946cb487991b6244402f887912e52b6e00a844b1d9121e61e182d300de3d7c1038219043616141db8de711de017c58b82f710f2122405781830a060e845e58adb06f12c5e1e183b702c60d5c58b8197015e0e845e58379130e221c63886f70c72259258bcb1702f6185426d84df08ce19da6f3c27b189523a67c183651685081e16983c3040e0edc037816311d22f0e477834f98a20d061a7834091d30b4c1e18207076e058c5e188db11d22e446f380af1f76258c48586391f713eee5e1896911d218b446d83c3040e2f0c16983b702c6379c0578b9112223ee637b823113120de27dbc2f705e61a0c10d85e89bcf01bc2c283c3032e136c43684df10f206fc28182f9081a107418e834306ae086c68c8de694e729cc5494de797221bd44438a691bce2a4c46f896a9bcf2b9c49548e980be25ca103c06f11d2081a535c8ed14d62432608c585092523a61e182d300de3d7c46d8a7f11d23e8460883cd107723bc4b889331222379c4b6405f80be151c41d448b88f611cc32a843c80bf017c2a1848a9ebf091c34f82f89bcf3bac3ed8a69162225a202fc05f0a96122a0d9c711114627e41b88365186a247202fc2d30786017c1db806f02c606cc26ac3571f4106ce5e181b309a92f0e123869f16ed13564b0894112e225a424b868f0c6613520d9c8db00be0f0c16983b702c62f0c499806f063a21e462882f705e602bc34f821b0366306e473833512b906ce4778335117a24344b281b31c921dc25e1cbb710f205ec200405f80be0f960378a7f040f0ecc0d741b391da22f40d9893e835f0f0c2c2819280bf01bc1698007078623a402f82f705e6084c2c28489035e121403c8077013231ec41d84df07ca14c468083a4835f2a241d98193035e081a474c3c300de314246dc2451dc120ee60d848a861f0c3c41d48b19162236c4b1862912c9236e311863512d522c647488ed0c3a23aa41dc34307c9060e26b818309b9122e458883b05a60f0c244848709160bdc53f83b3032522c616983c3076e373c2c2806f02c602bc07280f109ae1034244842717d20bdc10d823f063a0d5c5db88b11786236c47088e911da18cc46f899f06f12f0e5e18d199a3218d4320893a9a33259431d893e97872f0c45688bb1ebe22f25e1cbc3121a24fc0218d1906f12f0e5e187991bce24047af893a9787261c53488df06f2242246fc68f0bdd22c649788b1124a24ac46f863b0d1e2f0c6704c1b883a20ee2c284d6842f084c10b8285183620ea7dac42301de13727d9c0bf039a2aca7d8c53f0aa610e27d7c3eb149a270a7d6c04114f937d6064887e8f6b03143da4cdb816a336a209c63f00862d6c44888870f4229a467082ab1bea17bc6a6832508261cac3c882769f5718fc51e8a090bd21b5c6384fa987b20eda536c40f14d93e9e24084d89f4b3a441118fa38e5e39827d0c69d05ed3e7e30f86f49f3b0964770473d8aea146c39e4f9b8aea134a7ccc1d7007a04f27cbc07510dd3e561ad840a87b7102c20283db16313e4e16882f29f231d6c3b581109c93261c4db837906e2392479d4f8f8af612cc28382b89f1b038c7924f8b8cce38b27c4c22f043e1cba3c1c78303b9312e11f8c4a984f18ec6134a2f827a28bc1cd4b4b84d61bb40218e6f1695344e0928dce9767188c2e882310e7e267468985eb0d06103436a847b063a2eca5a5c26b0dda010c3e687a116ae0e6c5a582ad06d608cc199832318413e1e02881509c430f2471046cb8d321b2a536c22d14d9126601f8498814b02d40524b7d86722df275fc6531d7d36f61b28dbc94db19045364f778dd63dda24cc52709313cbe3108f2e9c230f247084e9b8dda3a6a6a0c6411a81381e3758e069e33095478c4e2b8a0a38aa588c6291621061e004818690770ef441d4021811e00827c2c53d162538ce1928e329f071ba437b4e798a0e39e2752c69d1d493e0637385609cff199c73f40a586da029259ac34f16692ef63108bbc98df1a6463749dd879227726a8c5091aa121964328bca9093036442441918786065c0c8806d02ca002a7bfc21705192b561e38ad49efb18a419a82a69d0300f401b8e809ef719844b44f798e3624cc19a82a70e5b1cb41b84e518ba212cc2178507081e182472884ce9eef141c21784b30ba2188420785eb109a2154411878b137e13c422a84cf01fa00d405781569eeb196c4b84f7392e23c547b8c6690e11126624c81d708ae1dd409e4f6f812601627b6c42109b9008601082049bd3041c2888de89ed7125c31384509ed3196c4b44f678cd21c5c3844f6384d63d8a7b2c413047217aa7b1c62f0f953a3e28e8e8e9ec300340054f5f8d1e38da7aec5d10c4217a2703c823135e381c2784f198cca109478c84850bfd3d6e1408f509eb30f5c1d04b35849a2cd27abc65914ad3d5606e800a9ea732b46f88c8c9ea3193430b4f4d94f209f41a38f4d004a0af27a7c43916553d3603c805b14f1) (ReplayFast.packedGroup 6 0x31123aec5d50eb9241e08a83a491ff08a41bc48fd808a23b60bf873491c7030c09f801306f122e612c838691630ca44f348a983b6276244cc575139d21e6135831090db086c1be486384960df2427c0f11e3520ee11882aa900b02741cc46c7865e28b233bc61f15562afa339c77f06420cbc5fc4489865208a4171445b86da03fc1cc43938c66125c402434f877a37c45448cac861f3a54716843885e306e47a4807c851f153429b8438842f0f0c66780f9042e244207cc3c3199e03e20d9c1a5027103e61e182d3036601bc43184d50d5e0a3c22d831d061e0f341db8f5f069e017c47780f90cee159c17842f9860e2cea178c9331162082c488870f114626644fc87a107e60de41b882af054e0674008836901060c1c4d140f985a60f0c003806f1ebe06cc431834f09aa116c477805f0d5e0a3c18783cd0012086c17c82f1091212342428091012a065c07c86730786086c17c868307262bfc4c68e9e8ce70e8c08e81430e0e122c3394677916223bc4b8831d126624441e68677032e02bc5598379033a1efc4c9873f113a0abc153870d0e1e38bc04183070d1e28b42b789468cef2b8c774445b87860b4c03781b310c6135418783cd05e6084c1d0430f878601bc16981b310c60d3c7af86af051e333c41d428f87ae0a3a0d9c05f0786001c169806f1ebe00240d9834318a20bdc179848f0d061a74242821b048a1abc14783cd151207cc04c8197015e03e4029892311de22c4187890912c60d941ba839b0f710c3e4888c190f721efc4d6899d195e17bc4a4840f12790a3e16983c300de0d0c17982131e2506ce1e182d300de06cc147830f14fe116c11f834f05f2058c4e5445b836623ba1f2ca4d13350c3e62888ee851f06cc1e182d300de0edc0b18bc283670b4c1e1828f03660c3c1db816306ae25c20d9c28f0522017c1e182d300de3d7c17b82f30d061a7410d8245116225940d9890c861f0a3c14883c305a601bc7af831d14fe0c3c1f282f90d06123434e819712ca25ac48f80e314d62fb21f2ca7f063a0f341e182d300de3d7c10d82450766064c0c78567015e0f9447f892b125a244c1b28ca087cb2e6c697430f94fe0c741e6828f00be0f0c00382d300de3d7c004830f05f2086c12280f907ca063c0b18356861f0a4434e8d25061d0a3e14883c305a601bc22d824505e60a3c10c445f8aea3a5a147c30d051d116e1e182d300de3d7c22d89690462244222dc3c305a601bc7af845f05ee1a0c499833508b62c5c48e89630c3309ac1b2872d1ef9117e1e1806f05a63d7c02f831d08b60a4435a88b112d21a3c0d943e592d6247c4b283e51219116e484890b11fa1a3c5f6439b935a32bc491439392c608c4485431187361b6c1c942f185e608641868362842f0f0c169806f1ebe0c4451483c305a601bc7af896907860b4c0378f5f00be0bc4188821708b6117c34181b30c6a25c20d9c1b31c6e08244e183790992245a22fc06f05a60f0c17c8213156d116e22d896f12ce24841b28db488b7213c474891f123a1a3c7d58dbe842f085c02f806f05a60f0c7d0831d06ae058c34e83b705f20f3453f821b0426063c0c986c7015e116c498818d124d116e1bc89930fba0faa188cde711dd0bc66f388ef07860b4c0378f5f12d20f0c169886310da0d5c4b883c305a601bc143821910da0bc455b867710c60d5c10d868f0c6a0c446bd861908b6117c24985670e16227451e8a090bd21b5c63889728cef19dc1e182d310da0a1c10c82f100de3d7c6f388ef156e25a233bc3c305a6218c436835700de3d7c6f38677062235ea436c86d10f20b4c1438219048a0f0c431805f00de001c004850107c20ecc03e819503da03e243cc2d30786123a436c2d30786123c1e1806f03260ecc280c2870741085e10b82d3078601bc1a1848f03260ecc20042178786001c16983431bce01bc17982451f42086c7af805f05ee122434182171132082c0df81f703de31ec0f98599090a016417e83d9076e21e42808127075222a2280c4e111c6256448388e7128a22e46c7886d0c6a031c28084f712be03f42818b7091c70bcc10d82f70d0622fc48888ad129922d607e8b70915b031c2ba851d0e16228c44e89f915f22e9243cc96512962434476895d117a031c66a8ac5122a255449f887912dd22a645a88ad193227d447188a919aa23924fac8bf129a031c4fa8037169d326645a895911ce251448d88b9129e031c0838c1913ef27dc09c4b4f8aea335474b89190ee2337a456cf0711592c5e31a82d30e1a36d444e86df147a3eda55bc3c305a601bc12282f70d8e244410d89710c6a1a3c3868db5113a1b7c51e85e89467159c60a46c78c9e18543638702939712340c9490f8dbe1b5c1ca431186221ac243cc53b198d21b64a28d8f1172185c56286551271120e05d872a87cb2d345198cae840f120c70e41af8e56204424f405f87860b4c03783e51f4225c446d8911040e379c03788ef07860b4c7af805f10da06bc10c821b07ca3e8417b868312e6213c1e6890f10f224ca487c3d715122f2c49181f319322adc0578567032d0f961f2886c90f33bac142cb4f0fb506be43683cd040e379c03788ef00be236c1e182d31ebe09841098285050e0bcc17c831d068629fc34181af036a01f41ab8879121e259c4908faf1261243e487892b12ca247431f86e91f06))))) (q (q (q (ReplayFast.packedGroup 6 0x3bec55283711aea0fb4191821f034a3912475c00512e61b9c4ab852f1be1239e31f86fc91cb1b6c118863918011576499896103b200144b9812911261b9c4ab8b91179615744a0864316c2010c448888f0e861e2c09e80fd09fa10b43918cc108ae2a946498971092a0c7430786110da5157600289730dce255c5c884370aba2f2a272c969129a25c44b0890b128106ee2728940800b001438281bb13f600140dd87030cae288c32a8961128237ac27241bb800a1c1428181bb146223944a641bb837631a2472c0c70aea31b2470ce111a3d1f9e4a0866d11dd06ee00287031446195c3f381bb09cb23bc4b48ac5129906ee3f3800514461c0c327865709ca186c49988ef12e225a40dd804318891f9e00287030caa2502272c0050e0a1b6436d84e511c2253c48f87e711ca14dc4a48cdf12c5239636c86db128a2f0c55547e7800a1c1427288e1123e253c28187030c361b6436d85dd0e2a390c47385371292239447580c719a62dbc02183350fcd239e36d894511ce306c4ae80c71c7e334c02187e6923f2eac49c85371279238600287030c36195c3278a23123e195432788e1127e2adc49d4aab928a2aac4ac494f8a6237ac4a749fb92c225b429b84e8923f23bc4b8896900860cd4118872c89cb0014272896d0dd6255c5188df089cb001438287030cae193c511865503b2140c477894112e225a448f8ac509ca2534298895688d33144499400588d2248c376896d0db627ec0028469195a25346698993113a1c3434187c1137e1b6432b87070a062fb45c5840d0bea25a4555894093f73a3c4a68469195a00123bac1a5027911a600286d913f624cc38d8c510eea11a44a64cc785aa235a3bace310eea3d14634c4e912d927ee00286d90db627ec4a68e8f19a625843e089930e2e26fc44e89710e1a1a0c3bd86930d1e1c1c47d89690a06093c6348b8a93f700144fd89710cd20c3c74a89570dd627fc4b649fb800a38c44a083e70dae1b6c35a87250eea150c4b68e650e0e189c4b4877b13f61c32656c9230dda1bbc4b68cad12ad2a461808e448eeb195c1408cc6800b00143ba89230dda1bbc548894d11de25844b689571bea14dc4a08e5b158a25a2548c9230dde1bb470687070c362a42628c71b12c12a46477896d12ae396c54889689467086c2fb4775800a23bc49186ed0dde25b44ab8d2b128237c40ddc9230dde255c376896d0b3a1b5c0dd85311d2a10b472d861b0c9e25a44b882310d1e330468785e8800b001451986db11de25844a0871b0e2e010c4998afb12e2235c6da83350c8225a43ba894d018e148466987e71c7d1dd62a18d8e800b28cc4778df10b3a1b6c00286ff0eea25c46da896918a210ec4b686eb0aba255a3bac61b0cb6193c4b4896d152213a63758956800b2504293804307120c3c74a89570dd625b40028f150d6a3d3a002c6eb12da16741f381d90e4a1ad400289690462392457187db0ee20ccc67444e58a4e010c27484e5027a1dd46604a339b9628cc6fac8ef12c21c6c38b8f0512e237047bd4dcb8db228cc234c0c70a3a11a269fc41f0bfd28ce62d86610caa199c477894d12e225a44b6868f13421bac58880af1466255a62dce2d12992fb629d854d1bed1f9e62d87c10f7e264c2b781d5038a26fc39f87dd113a0fac71787e6929325243758942975714ec2a6894e9557148455547e78db22e2c5168d3f162a0c1c3f38bab0559124e037858309251bc6206848a800b076436d8c5b0166030c2ee8bed0c2e0ccc194832304c2372c10d821f1f12001437887349b971b6c62d80c30dae0dc43e087bf13262db444e813d0e1a1c3c6e5856b0eb219f434b4af3815e37d2548c6db04622a4249ec93d0dd624da548c37115e62a425f6c1d9168a2fb457149fb9e5a228c05789fa9c6f1b6c4b5c98712b726dc72648eb92d61bac4aa48e591d61bac472494f92b61bac4a7496392a21bac4b14e0d8a62150c6fbc94f0dde246a6fac5671d2517de34185f68de31bcc3008cf30de21a0c082870d150204f26f8ce8f129936fe75d83ec938b093c4e24d8f8b0235ee21384d69a5f109c2fa4d259c32136a57dc93315f625c2691c64f12d22adc4b84cf98b023262674c32307da04f40d28b3a92171b64247c57512150bce03782f3091e00b40cb41838a62060a66fc52119be334a5b3c64d16cd337e4f88aaa99ab135c01784da96cf3bbc5b38f4a998f0c3c30b4cad8cae3a52470c6570caa2382651c6570e0d328609d813f0336022419f4a918a621b5c36d8e9309ae02bc2068a90946728cc74943fb87f60e8a64cc52f12ed31463248e951c5a3d3a622c2310dae1a3c2f488570f4233a47ac4bed84361a0c67949a18dae1b6c11886350d1e26841ba4bc393e2334a5e0c6d70d2218d46844af39326159c5794ba58cb639da5a7cbc10bd52c5e212800a95ff194425584708e5b1b6c39682ae95f71b6c05f8df714052b8e36d8d2307e52ade36d8db49557103c5c54a6b8cae286a514c42f1ed5287604386c0922f076c19c83f2912b07bc44a425184a2245a4fac0b301861cda014c34d0051272e0838dee92df18c47c14967885e13aa4afc20d134524c6084872a925b1a4c386492783de1002490cdf506f1247e0ec83351c1a383a48ec0eb143628741c1491781ce0df2489c65519f1242e207868f09962bec385490981c6) (ReplayFast.packedGroup 6 0x37e401a830b1962115a581c1f70dce255c00287d7117d2a2e618870c91d701bc24381968e3710ac12d85fc83ef07dc4b944e5806a02bc0a8438f83f2079c03e41f7800a07dc1c788eb117d0fee24a8458871f001445f89b50e0a140c2a8855314461c0c32784e483ef0e3c00281f7117e31a416e853f023a13f421d83a307f62a2a0fbc005071e1c6438d81f71606140c45f85530a961392581c38f1e1207dc383865712d22adc4774aff81ca373a57dc68f1b6d07de00287191cb619240fb88be95c71fe422840198032019a55dc0e11abd295e387856f0f0928ce29f8708944f0f3c19383ea9443074c5108bfa94273e2475c49fb892e39aa4d0c34912f91e16717880683bb0cd400286db06e21cb457187bf1326010439f87dd113a0a9c7758e2f060e06743ad8a2d0f0a3b340ee4965850e185a4a7c279157501a612a80690065252636d8977084225224a2c6d70db62c0a405c80b0a0a146449b480b9286143449a405380a6202a415c05300f9202e0f6815a9013284c386438f901225cc16e8c49000a22fc29f8ca305ba23bc415892311de0b74499880b189236a473b8971156e25a459489410c820e3c10d8b6319e50e3e36d8f79184a0e3c4c987dd1dd5202e477880b10571924691480b924625844778005117e312436d882b128a228c4fc89c3184a27544b4821b101623ea4a2cbfb0e1e235c2b385751dea2532415c005117e312429f8756901320ac40489729273012c779815714fe00b415d4809800a24e4404853f023a13f4383893b8cae19b421d493998d2195c14088bf19463ec430b482b905625ca449c3eb18be0a92415c82b10121544382882b0e2e20242a888ef12e22adc4b48e5b0e0e1984634843b177520ae4158809112623ae5ce8c68912726d436d8a2311de25844b4894d0aea08c463a482b800a1c9441588bf18d214fc08e84fd0876199c383482b8e4a1b6c32788091436253447789610aea1c3c45189f913aa0dc447d821b046225a4405c69b19e5202600288be83ef3ec45954005800a1fa400281f70d61104e291880883ef001436c86db12e607dc4a680c70a46334c5bc87c11326186c4df889d17161c3420686830bc22dfa0fbc00512e61b9c4ab81f70502104c094852d1eae2504440880b0b6715fc2d9480b92722c123f4cb9112e51ac65e589728c2b06a459d45ab8db61576448888713f226dc1b88a330e19049609284dc890312044b28637127d14be2b3882a890318f4318893a882707dc002897317962e441408f5912c200144b981291126104c4b486e712ae07dc5c88bcb050208044b886530902295c4a04481882625a400289730db62c1431b894e882737c40028973172207dc5e582810c9a185449981d90db6104c1d483cd06320fb435887db1d8a27144c389b7018602cc47d8fa506e1104e00289730dce255c5c88bcb03ee19340908eef06eb109c2fd41f791de16ac297855d07ce001409486db12e62e444b486e7046218e44ab841303ee16042b388d7017e26841ba89710f821efc5b488eb16da1cfc34a89411102010c3f44413800a25cc37389570b5625a431c8231172214bc4a681bb018e148c29a843713421cec4b8840d15fd07de00289730dce255c2968413101602bc05f84d911ae12040fb85ce901700144b986e712ae14b41188b9102521b6c4d0837512e21f046e988eb16da06fc4a088811725104e00289730dce255c29682310dd21c744b8868f134202bc05984d9082610744a045b38a5a35ea2d5c52f0aba0f9c0028973101616cc4a680c70a46063455588d703ee16ac4a086430db62de22d5c00512e61b9c4ab85350b5516ce2d9894511ad16ce002897317221b9c4ab85b3128204a444086db017e0dcc4c38887160116ce32584370b65251600289730dce255c40581f713f5202e00289730db61c744b8863f10162534063852316f1202e00289730e3a25c431f8bcb128a235c1eb880a928b00144b98b9102521b6c05f894511022de2405c6e712ae14b45e58cf90b02289c4a08cd5015e0374405886519212aae36c86db11c927ee2968b0e91cb15ec5b7452f8a5e27ec29180c70db2258448a85751b32239410d8af9132e25a444e88870e162c0437e86831282186c69f47e98e5a0aac17f8ca08a5f27ec09486d712c2224c4a68ed111ae14bc4b482310c72239437e80af110e29a42f5840d0b0a137a297ced111ae25343738957172204a436d85dd0a5e25045808891110e27e44db87e912e20dc4386821b0d062f4a3f4cb01111e1e2c44887430086190c37386e5092e35046628459086a1fc43f48aab0186106a555cce31dce071c65849fb800a25ca4b1c4270d3e17fa07ac0a701e9242e19a890a929f2de444380c3016626dc7248ead1e7514be210864b0a5e10dc23b84711f6a3dba4a4c4dd0ace02bc62a49458db6192c5998a3f127b086c3418db2921718fc552455d8252001436d897311de157448588811282190c49e894d018e2de249ec55d1216250400289730252220437389570a5a2c0449cce37110d242e00289730db610fc485894d018e148c5bc88e50c3618fc48fc969165a25c2485c00512e61b9c4ab8b910db623ac4b88afb1b6a235c67c896891d714d421b841d15fd15760028973126604a436d8961112607642ae88eb1282190c5b08043112226644fc8743027a)) (q (ReplayFast.packedGroup 6 0xd5c17d4bc3874a33d41d14837865208a45e1825f079a0e8c1d080fd04c231e441b82a697871f643ee882317ae31e415380fd182d29de4c3899714ed0c4e1898f7e975724cc4b0805f1756244428186f91122223c4cc89f9143e23bc4b688d70c5a074c2bc8bdf0f2624846df4bab922223bc28186f9111e1e2c4488999110a26bc411816b00be0e240948bab1b2625b44ab894d0c5a2aac2a48941085e13ac2788fad0b1e028c3b5875b064609a41f5830b0c152eae2998776974307840c748eb81061e0a12fc32907d5017e02f88eb04be24ca5c5c6390de92ade06b80e70015097e12f896093533b347488b63101a070c0e889d884bf26a455b825f12ae3e0446b8b7f910e2de64db8bfa9433074c50c4b6386520fca4d4cab704be0474299853d07460f344b088ef11ae25344a081d30c8626a259ac0fd1aa12ade7c6805f80be24ca52bc577019a30e202fc96100be2adc12f82810a061be44488887111e26645348a1f190a2c7c21c8f5111ae255c4a0896914ae074c31b897107e60fb47078917064e0c741e68e53075234a40a48c3c956f097c02f86f30a061be44488999163e32142aa843914ae25c40728281128a0e8417883cd12ea23ec6258ab6963f0a0402b865905860c745cf83ea956f2cd4005405f80be24ca555c6f9112227e437084bb170a0dc4117821f01a1017e02f8960942b070c0e8873492433e241d9479386d202dc5c2405f84be017c2a487779b262532051ce1d021a028c5c2405f84be0e2402f85030df222444478999143e23bc4a088d70c86074c4eb85791bca0fb40d48f3f06462cea1d9c92106e10be6110872e80bf097c02f89110786140c37c8891110e27e43d089b711de250447d864318a63a44194822913aa0abc2b58793100d017e4888a1511de097c28186f9112226641c48941129a190c2c2805f11f60ca41148bd107d63b2c0e481db05f1017e072894500be002c03687770766065253dc9a70df928566c9825e8907120c5fc43ef881e29a44cb88af1741097e12f83ef11d70a041d2811502861b164bf838287df097c4b98f8d11d624cc4b0854b1f62154c4778941129a235c0e9857707de34e44b443ef8c9e1c0c4b28ea70c2623ec362832919e609740058b9b022a1f6c1f783a291d724cc7c689610aa63ec42a589eb0a7e140c4ab8941129a235c4b489710966074c2bb840f142a2f1a12fc25f11d625ca52bc2810ca6185a475c2811f623bb212fc72d12e6244412f854b0a0625844ab894d11ae12cc06685770571097e2a58fb10aa623ac4b088ef1282253469c89690c92288c4f5861312ca1b1467985f500620f0c12f48eb8a963ec42a9891112c223bc4a0894d1a7225a43248a2313d6259430986c519e617d410d840d00622bf412f80af129223aa4f5c64916550ece0b1807d07660a241d04949828e16ca4a2c11515dd1e4e01d887e8e5b14fc4b946db865234522dbc9f106f116ce0f689f28b57086c157832911f6091412b800a8b531c1c382864f0e4914be012803108e907de488800583ee00145c844c39532002a226c0cd0b5107761858b3a800b07dc3738005179622fc4ab811d14ae07dc5e58005117e1b9c4ab811d03ba14bc22684c28a5f0e3c1448a7a898707dc0ee8005117e1b9c4ab84c30a5e25a431c8231128a10342d5894d081e1f5c4a045ab8dce255c5e5811d09f616dc36d84d88a5f07dc00288bf03ba130c0f888d7179627ac14486e712ae2d644a0852f129a033428f8aaa8a5f1b9c4ab8bcb023a13ec2db84db19aa16ca261c5ab03ee25840ee81bf0dce255c00288bf179625244b8852f129a130c36dc0e90b6514be0fb89330a36242a261cf8509b614bc4a041dd898607722d9c6e712ae2f2c08e80d910ca0e92261c1f7000a22fc3738957191e2f2a0eec1f70dce255c00288bf1796321447781dd089b140c299853d0a7225344a089610c862ada0eec1f703ba25a449986e712ae001445f8bcb0dd21b9436d8639046225141b8840d0f7e264c4c382090e7e227444386890e1e1bf42b384c3129a13647c280d901d203944a0800b11ae113410585730e5a0aac40383230f2516ae0fb8005117e1b9c4ab8bcb023a258452b81f712d2001445f86db0c7208c44a28371081a264c4c3889d110e3a2c5fd870f16c2253446b85671dfa25020eec1f703ba25c400288bf0dce255c5e5811d0c8e28e4477894912c22cb432185ab0b6625322d5c1f70a3e16ac37e49498c8e07dc36c86db1292253428d8e8b0aea228c44e8c5313f22be447d83711c82132a4a4c1f7129216ac582c9411607190c5b041dd83ee1b9c4ab8005117e077428185330a7a14e44a6894112c218f455bc8990df907760ee83cd03ee001445f86e712ae2f2c08e8a5703ee24cc36d863f1dd61f6c3ee8987136e28241b9870f0dfa131471b894c94af28e447741dd83ee001445f86e712ae2f2c08e83a911de18fc0ee85030a6614e437e894d113225821d4c281073d07760ee8ab712d107760fb863f1796001445f86e712ae24cc36d8b05160625040ee821b045223ec1d4894d0a3e1bf45bc8887017626dc307cf8914ad0ea608e8ed312c6183c1d44b0f88562c7a582c1f70c7e24cc19a8005117e1b9c4ab8bcb023a1b9436d8b0312821494580849716f2242c448888f111a02bc0e481db13321e2c3c481531dd6) (ReplayFast.packedGroup 6 0x25844998c65088216cc37880af1242255c46b857703a61c14383896d0d0a20dc07e83a504c239447b487248de3258446b85771266074c63280490e0a1c1c4b686850706055c0ad844d043603f454e8957096620dc4a08661091625a420685d1150d16ce7c68441929a2444477893318ca258402483890882235c2d985051242255a2d9c577019a074c53b87db10820fcc1f68a0f06660c8c30a444191de25b44b08aed0b6610f42ba89570a0a12cc22080af01c21334005882113f2180e10b88ff11f511064ab850509661a140ab815b1d8203f40df81ed00fa20dc17e89410c061102342c61b0e0d180e4128823132e20fc26586f10b5d11060ab80fd12ae12cc27884411096210442287a1132e1e24265840d091611dc24a86670cc225c44b483351c6a180c360444182ae03f4586858b0b1e056c0df84b30b5e110424a84cb08f220743338661133a25c44b48ea90d0a380a41bc42f18f2208c41b883f12d22f1c7ba87068b6704742d98158990308dc1bc4441881a055c0ad80fd037e13c42d7842d08821254239894098cb2584086cd9312e5017e615810d00be182262fc4251577096c55d4c5581d6373a1d5c27916f608661d582189863035c08a8156840f10bc31081290966141c2078f7708aa089c11c87f70ff2208c4cb8c7909d6133c0d3809d040d2abe3348aae8a5f09e4297494981ca25240aa4a4b949630c249cc64d1dde2ab21d4c281023a2f341d48a991272002a59bc44d01aa2cda5d0c0570cd60d245698ba098a7015c61ec4210cca11da618c0e900152e86566800a929f015c332894f08f211dc212800b022a056404b89f2966f0474618844c95db045406a815695cb093c7524a3f8a0a283a378c4950de124863838bbb18ca10ea42cc7250e0920a619981db15cd1e1e0b18ba08ecf24841b48eb08d8b174431183168987108432e8470889b0474047c15702aa023c4f940f9823a03e20d8c65d147d03e627e843b09f6137422e85990362054a050c08d0b590256211803280d30ccc39a405f8ece0994395404980be03e44b0893312da21644ab8049012a244403480d701ce050c2614069812a24442a5894d0966154c4a085030706086c12989690c42306c034857711ad02564998553128210bc2a5894d0a060e24094809511ae01a40a18c3c80d3154c4a0842f0a9625342818aed01fa052463c8825105229a43b08787014201a44b485d10c42103c60685eb04c2314a034c119022a253c0058255166e0b141ce8349158e25c4034840d1ed50286331866912d225c42078f6a812b12cc0e980cd0aee1134266858b0b1e205c410882314ea31e40b980a1021a1d9c52a81608093017c07c893310b2255c4b689610a0625cc024891118aa152402b894d0966025405780d701c6039c4bf88d7001615dc13c8ae4812b03e40248911012a0454362409581f20124488805f12da24cc42c8c5500ae05444b080f900be25b4499885912e601244888c550a92253402b8f8d11ae15dc28189f3012a317c1628253139e3e7c4b44c5f8c3619ac33286f512e225a4443868f1d2d31564b9895712c2140c4a085550c5610bc07583830436092c12988fb12d2174437a8885110e208c4d78a690f3630343028abf06121a443458c298efe21a43544049926625844b9805f01f221644ab896d0a0601244a6854912822c2428189730df22214411896d129a15244a0842f0f3618ac447878b135e03f408c814909e2381c37086dd0c120984614896d128210bc15d82c1069225c433784971ed61a942ee8e1b19863a82614c21b17e52c2637c8885104610bc315889113f226644d7838902522c2446b81d30f260fb41e6839f04c2182436f86dd0bb20dcc27584f10192163c1034b0998be2532024c93312c225cc28186f9110e29a44cb88911332017c07c885912ae10f44b684bd096606242aa88d7009202bc6144acf8cd619944b88f4712d114be11f83410575119e4b88f4711f50126499805716120454024800b16f60f3453188fb12ea0fac4b8831d159d012608c80571e3225a4233852f12e23d1c47d8049049a01f413e82c08a5f046402b834905860b141ce852f095e2b1a233c66b08ce25c47a388fb049a357a584c15112932b64584485992da2584281811d0a7e14cc29e8973129a10ec4a0862b0dea223c50f8c551292235c42c8a0e98ab25844b9811d1222062446b8c3d023a2bb2584cc5516112b9626682c1132e2b9263ac0e707052526071894898db012c0708c551612054262fc0e515db315456c8aed0745315602881ed02a1314e10d82c09897354464186f8988b3b141f54c3d81aa30c607084c2929304741d183a512920c540a880511e6e01f207cc05f0a0603e44b08c310a7e154c2a58957128225342598575190223bc4b6862f0706086c60d8969049209740058c39822a2f0a618c05f12da23bc499896101f2140c1c489730c5a1bf4448888f13321e2c50f8c31129a14cc2a48957128210bc7d68f8d11ae074c6f289d707da0c8c70a4c3180be25cc4b0857512da23bc3168503139e1bf260dc5d1081e2a1e54385ea9757084c1d240f99266258407c8910906f103c6f940f99756017c4b988ef12da14fc2a9854b12ae25044a6842f0c5e15d460088d711de140c41b80f911f530060668e2a81f3140c07c8bc301fa395463c4bed8d36))) (q (q (ReplayFast.packedGroup 6 0xfcc3b3806894e71fc42194a4b83860eca11fc23f04f60afa507c0d70705275e2998c5487672fe439a8eb30765119629f8464936718cc348849718fd0d76067841506ba27c4269483f817620fa1aec0cf06b909465338a5304a2002a1c9c69106620e4c5da4949927613f20a6c14d0705242e075890a92431434317842f1d39242e749848709b922ae0e983ec9153039c4d948598caa2ee2425c635045a1a446b38d370bdd211621c80c8907f12dc5b7483784d618b430589e1085a38221d7c26b075d1f861228ac287cb03341f283ec80bf08cc02f47df9a9201121c2c25707091d060268c5e875303541d446f184d63032342c0cd133519260e488a88883109c26f40c98c9203221d4c11715dd0ade04587828403086c2f540c98516185c1098c4281430224050405f882a17aa024cb89081e29ca010c05f00420124029c9b50882286a024c049004224cc4b0897300a6235c0e980c905020ea44ab8f81112226645cf83ec819324cc024805f00423154488805311ae25840e9897312da032402b820112ae220c21e8f8115ce2244443831d13f229a415b80af01b203a41bc800b04362a5a15bc05718aa24440ab815b1d820454102809708f211cc567842311f614bc005420180ae03e608e844d1532292a064c96d18aa24440e98941087614943158ed30dea255c4428891085e208c4cc83ed079a032405780d901d22e1400586e104062a0a064cc551222074c31585250dea22444cc83ed111e287c4fc8885135e208c21787931bca12f458480fd09e21b8436e84db170a0dc43048567019208343978eba80a724cc024805f004225cc4b0805305020ea44a489571106045408c8f811122221c4cc89b7163e10e47a88969154623ec07c804b1bce002a07cc9a1040225c2029c0e502d631544888961097a25b459b8957110610f407c894100ae014c61e8aed02b63b0403e8969037e2e8413e861f154a25c418e8331057623ec11f88aa81f33e0444889f9110a26bc41181290c5610bc58480fd09e21b8436e84bb170a0dc4304801b041a0342010c05f1266258402488ef004203ac1c080f912e626d450d891d0c3625a42d483bf12da23ec2e88695186615e462640f981d60e04226896111063e3446b81d3121625c407c86430c7225040f6cc6f12d103e65ef832901470efc47d40218092244405185a91222028c02f8a1b0c36258449988ef097a25b407c88d703a6008421f8f8b0cc225c44b483350ba208c41f98bd915661f6c00880b7130e29a41b885eb06ce3b22010c93311ae25840e9896d00be286c30d8049128210ec5dd89570a1a10bc0f689710cb625a42e882310af21bc40578685006a00845ec815506660c8c07e82b70f72082441186891ca613ca378c23115661b6c1bc8b9b06660c8c3e087bf0fb61d044ce83ed1eca019a342c23102ae056c76080fd040a01fc15b87b90f7e08244118e070e7e1a242798d891ca50ade71e8371112e1b846b541ed885e14340e98335092e0fcc3ee87df0fc21fec3c48a1f1f5a37e43618e331c1e19e472940f980be012457f40a391de24cc02f804912e6028c34288d701f200d40f680e512c22c4c7698941085a14943218b61111e1e2c22a840d056d1a164b081d30d0a220c37c8ae71122223c4cc89f9143e0fb43b385791d751a160e9811d1626250427d85250c862d842c4888f143e275a07cc05f009203e40f6c04900be25cc44186f9110e26dc0f0c0e51a4903e6072811d02a613ec0f08598814725cc499896111de017c024896d1d3e2244447899913f2287c07c888312ae028c01a81ed12821a1441b41ed926625cc4b08e9f111e287c3c5889113f2266444288230c5a10bc7d6845508ae1bc446b81d307e60fb43b383231d761cd42cf81ec8de310344b98e9f110e017c02480e509b2159c5cd40a3926625cc4b0896d1d3e223c50f889113f22664051843f0de220de46b81d307e6242c3b388290646204c39a858f1a611bc6051868592e625b474f889113f2221c534862d00be12f4024812902d61a144b4823115262fcc1bc836706d2385a342c0e51ed903e6477896112da3a7c44889f91332047427d80f911ae074c1f9876706660c8c39a81990b3103e607280f8814724cc4b9896112da3a7c447878b112227e44cc8885104618b402f8941087614947698957085e3eb405188d703a60fcc1f6876706461cd42c781ed834a13ca051c38912e6258474f88851046017c25e8049025205ac0728aab09d613c42c780fd0146054c3b581e103da1d6c17e807c80bf01244a68c6500be11963838705088319a439242079776255a02fc94d18ca01242d48049129a31946338961129a0124632844100be1c1c2328bbb12ae141410388d70aee24cc0e9802111de25b43428941106e03f40aa83a5015e098472889690cb62162232c4650875081e383896d01c60e0c2268c6710b2086c4ab89410cb601867bb896880bf1104024894d18ca2444490895711de24cc0248c6512da00d44b0805f0e0e199c330897112d20cd4630879914d22c4202fc4b30a0a23bc4b68685071204a44a08207085e25a4383865b12e215d424b8b5f1c4601843fb87f90822163c2c58823135e265c27884cd0176017a220c049129a31942d4804912c22534632892112ae14144a6804918ca11042d9cc67128111064a688ef0092) (ReplayFast.packedGroup 6 0x222e002888a970b00145c243af8c460eba401c53d1005272e37789ca8cef1b9433b4a738dd629ca68ac0051bdd27fe37589fe9a1f03744a24c0d8dd630323f0c3bf0fc1271632389c49a0f1c647ca4cf983f23e1a0c4c005031120ce0028832905f00144174cf5878a218a147c28f1bad33a636e84d099bf02ec662c36906e532b631f82ac8247048c03e4ca1867207460e883f29927371c1cb4c919a7a34ec5164c8581fa31e2641cf8d1baa230a63fc5230df12e8e4f688d295cb14dc38342018966103c2e88ae5040602bc426820107052b962598ba3102e080e217882304062b92639c7171805319e2a68de0942707145094c6586ca334a525c99913f20fac1f68339064e292a5a7c5d1065208b45a78b4c9153211429b8a3485f307140ea8e871cea0c8c45482f9173d22a67438bf911520aaa449c0430a42031c5a08d1d0f821efc4c983e916da1cfc3ee889298c3086c4e44c5f84ae0e1a61ec3a106260eda540c1cd01822a044f64c17921e18225cfc1c51ac529367758a4d16812d866028bd71a0d23ce4698217173d233e46788f3042e3c845b04bf39302064a5f6c04305592f6624f86be9743007c43f48939a0a224a5cfccd716c12e26317843086c70b441b14b61870e095c0058583166f01bc79e4b1f818e2c1c20881e095032a0409c41e1936e38bc0f04b1b805a002a589ca03137326e44f64b0f8cd60d24587827d05792c3e33583491dfe01f2586ce291e952c264db89ec95ff1a3c207870d113a2be451e8ed895db01440ad4ae5935e305c6754acf8496120a55dc51f0de927fe259850712cd195e32b8ca3051e27fa555c56f0e1d2a9e38b8cc894e7188472845638966142426641618ac612dc0b04a1383aa2fe24ebc37f07460e041d0802d014e2616109800a92f7085c6d048f991f222dc46a45a9818a16a24b5c25b17d9242e0218643055d22a63cb8799135a1ed445448c19182236445bc21719ad22a66e38d64907f0ca4613481595f213323bbc51d09a616bc09f80870896128402386f18e962052363ce910d8d19ce4db8e9103c116a601b813e83c3261c5cd83730ade353a0edc985067902861b4883e80a721fc1b840218042248c050897303b6152c02988ef03c2244450d890b0e0a319c2d4861b12ae24744a0896d12d21744378885b14d2220c18b88fa83c3008449180a112e6076c0f088a313f2266c05785b38a96373a0f0c9610e1e15e40f088d688cb378c33941e1814225cc0ed854b03c1076e050897312c225340ed85030a3216ca0edc961126602844b9894d03b62444745889d15f2228c4cc85750eee25a444188fb1f1a235c0e983f306520cc4477897108ca19a44ab8bb9096625ec4a04883877e2146529838111520dfa3bbc8a313321d5c47d8f8d11ae074c1f9831d06520cc447789710cd2094c732814d05891d5e12c8d208907038c45b41db929a25842ba89bb129a25840ed85191282140c0108923126602844b98483114627e4612899b043602bc05d877711de1f9c78180571d7a1d5a241ce8b12c10d7610b83a90e82002a0edc94d12c215d449980211246120c4dd83650aea0d7441f8de31d16225c45188a1135a27e450f8c251336089c17f872f079e1cd40ed8ebb07e5120e0108923126625344b08575014225cc4b4848311f62e6c3ed88511106228c4fc899b019a0f0c46b488392c224cc0108923014225cc4a68969090623ec1b28575107e214445189f9184a266c06688d70eee23bc38a8ae50e491dde6f18e590eed21464b08e8b12991dde509829289070d942ba877711de399429f855312ae25042598b6f1376120a414c21b10a1120e2ba870f1bc6033c44b88a3114226b44fc8a1f184a3cfc17f8223079e120a339c6731cb91dde1b2857518e502864b089330042248c3bb80a1122203ac44185670af215ac46b8a970df2224444389d7133226dc4b48de31dbe397441488ef04a20f2c4b588fa93af0f04075825111de275c522cbd511f5275e44389b71122266474883291cb9220e3bb80a112222bd44eb8882905320a4539496b86422aea050c7771266008405089228b470f0c47d42758846002a050c4bd12c2168c555896912d6159c2bc856b11ae039454b88d711de0d9409486f9170a22144488887111e26b4411899913f226dc50f8de3184a274476f821b0472089c17f88fb1cba1dfc06883cf063a1ec45be8791106a026c04f809d014225c41cc82170b2a098413a800b09e2012c21782bf0cd625024b5caab12d2168c4b08af50a06220c292894106ca2b0c47d8e0511de25ac4438a4512da379c58d8aa692d70d944b54ac393a21a545b44aab8b4623bc1b28aab170a2bd4057856708812aee6f18e910d8e3972555c961153b140c2928aa112812a1e025842b15750bfe00d8833013a0bfa2d1ca870b4625a4118863911d12a1e25e89610252159c2bc88d701ca2a1c54bc50309b52a1e2b5857906ca1be45c28829110a2244443899913f20a4c4db8de3184a0f3c10f822f145a034404f89e90cf61c322d1c9610b4623ec57a85030a4a2504587842109ba03645cd800b110e091c37b861b0bf5168e1b2822913aa23a44c989870c36190c31c87dd113a221c4a0896916c61be421085f50b4627323bbc77712c129ce1918a2c92bf29cc63c42ff87d60fb4417808905fe257a034c99913f2)) (q (ReplayFast.packedGroup 6 0x6603a8b090fb6006418083f2803301d42bd80c116121f6c1f980190596228c53a817302f206840408b3a80330f4403a857b0182019c199875b0efa27b4451889d14ea2be40b9817902c20064268406780ea019c2908503053223bc4a08de112e50b2e4f6807480cf0a842bd80c113da228c3a18a75027e05e4042800f00cd0a6614c8301054326e41f942998a462a040d2857b05320a7c4dd83f2853f15ec06083d50fa62e6c3b8813f010a1d6a14cc5230af62bc203acd71079a01d41e78e1d13ae0a6214ec02d13090a6647888b7118d01d61e681291c46133c32288ef00ea06641e881a50352057c70e88f9053e142c14e833507e61f6c4db88fb1ae20dfc12c8c0705310a7e0948139180a1f741f98335053a13846808be4853b35c447d839106fe09146b687170e06157c32781271231057e74688411d0501d61e6864511de388c03a850b02be0f5470e8b3b0fa235d401e87690fba301409b80fd02220e8c04d88f112f6231a0afc4cf00ea19144778e23053e23e416588c11c46133c03a829f11f20b2c28e850b0c8a23bc47d8391053a0a641c5889711462274450899902be0fca14ec65b05410a66467895882bf28f43a189ad063a147447d839102be04dc14e829905463a041cc86d70bd21a0c3f08c691ad90e46479895c87172aac71542cb8a16147432288ef1aea00f419987dd180a2f5c09b838d055a0a9430d821b054218d45b289688543255c4b08e7712e10a7e32288ef1c4635c415088c100ea14746b88e230c8a23bc150838917aa38b444b88a3113a22844d689990e860fcc0af813705323a041cc89610d6231a44b8415f8a1614743ad88390b261df40988391071a0e2c07f8e6f02be0a7c165856f0ac90b2e51e8a2d0d12174c37184bf0bd90a866ba803d06661f746028bd710da04da03ac64511de388c4318075167508462c480fa80eb388c32288ef1186218c6b8807513b21e943fa87ff0422225c451889d135e26643a18a3d07e604e409f85a9172a0e441c6810707160a8c610843111f6082c1658f210542176c6df8a2c8543082c30488d11d4e25c2108c4cf1ae2388c32288ef1186218c3ad88390eaa203c53387ff11f227643fa8aab0b2218341f987d90fba208c4d78c0501f604e409f85a9172a23ec1c8838d071630842188a2d04163b7c10885db1e421c3410d82a10d0633cc30488d08c1b1d6c41c8aab0b2223e44ec87f50c8a23bc18e867d02721dbc41189af01f623ec5168edf0e1a1a0c3f08f2104b233cc468826b0dda183233ec31d155623e44ec87f50c8a23bc1c8838d020e0e2c47d867d0ede26bc516860d9dbe1c34341867b0cf21f84790825919e623443068b890c0d19f60838aab13b21fd409f85a9172a0a742188c21145a08461058edf0bb63c8438682590d0619e433e8cf304222344430860c94cf218c2ba8e8d0ee221045ca8d429187218c460c33507e61f6c4db8aab1c691ffe43180750f4a38b444b88a3113a26643a18a3d027204fc2d4838d071630845ea83f305970a74151875d1a9a1a2416546459ae237545338ccd1e3e230a267ce231ae2148c32281a502722dc43b88b6d132e26dc44786f911ae1b6438684cf0bc223ec45b8bd48c8b148c711864510c61ffc59d48639a962dac6ba47ff8a4619147118d710dd22ba437c8333110a22444438743136e04e409f85a900ea0e341c5829d18421e9447d820b0eae1ffc7908bd48fff3b7c165875c8c8b148c71183cd1c6e0f543e887d30faa1ffc431875b1182148c5fe8ae707e62bac55286e50fb61f746df89b7180a1c3409f880d0bc200fc717864497fb148c042813f16da223c37c86e51baa385a431c75b11de218c57386f9010a2ff271bc5230dd22ba437c8891110e1d0c4db813f155602145be81da9c6b38bc5164e2d95562f54715cedf145921b61c6886d0549218e3728d7110c6385a5eac8fb17aa25a2714cdd511f5388e0578e1d9ae20e0270bc8f117c223d25d0cba116812fce6bb8d810bd639ec2f3434581b62bba177c2ef068a2fca708ce0d019e08d41bc4e0d8e5e21fc1118370956319ac5584e058c6e144c37a4d778ade35da701c0cd06f137fe31b851f081e1bdc443899718d731ac2674ab180ae2ac26fbc2311d6a17aa6facdff110937ce210866504a617ea012c5470cc20092489c37f07021c1c681807b122537be1188378804b108423b8471012601640128a7080f7340c03d83151a020e8a6f5c0bf17ed37962b58dca97bb094c5ee4dd78a422e542d48dd3816a1cda6e5c68d101936fe2b784b5057127961e089e489471d5440784a2824f049c1d14db78bae18126dac24f1391368608389ad1046368261ece4b1f1202cc3934127824e30f26cccd9909b5065e07781969b4339f46114d9999aa3d525f8c3c117e1363e2988d129ad7156c25c84ea9ab312a434e8d5898d31c5c553855f18d1359619981d09ac7191c5e985f512ca357e018800a9a9f15440fb80209537188c2e885eb15361c3a6a0c0e704ba0e0a438c79510e134fe15b86c28acb12d42b24d3786421b1a425c32d109520de37688368757090c1d543ef8a320fba60dc621183533fe2888cfe875f1bb41d74a578a0a295a401c65910052d2e31d8b4a9a4715ac73449218dd62482149c005052533fe0828cfe9a43154c6f04793800a1e4a0c8c2170321) (q (ReplayFast.packedGroup 6 0xa844b8817900c60ae47918dbf05fa0c2c18083050ace235c4c081a302e6201c00b820111f6301c3868217078601bc4b4868305c507760f083890032244416f89731d1e2584172897103ba14844a08c67094a23bc6e082c7162625a447d88d70d3e107c24941dd80322444747896105be25cc0f082e512e214dc1c480c702f238fc0ee85670af623bc46b8dc1058e0b6c4b488fb037e1a7c10b83c300de0b8e0c983b502ca2fa412d800a83c3006448882df12e6248c0f082e312ad005e180850b0966005a1c6c717018e2e5c32d8941172a34743b8821b04522c1c3de88fa85430f3400c8911018e3a3c4b082df12e60784491838d11de0014259850b034212f471f88630ace15ec59d88d705fa0c0418289810542368c47d894103763184449438d8e2e31cc38a88f7074225b44b48941070b098453941e18032244400280c70966142c0d08e8f079e0d94632810716de1ee43e0856f10462db407d81390b2207545b941dd8712031c00283cd1cca2dec5f083a3074225a44b6812104c218742e8800b001a078442d87710c0e06cc0ee42e58a6e031c25e8129174a1c5c4b48f6711de06ec6f784ab1cfe199c21b87bf176625b2171c01912223a3c4b084bd12460f3c1e88c65132602044b88ba505c60a4447b81ba85c71c5c47786691b510b7e7478961018e00142918c590df2159c2bd8891110e235c4fc8997168231ac00f840d03c219cc4b88d5911f5020644e8080854338fc2bd856f018e218c11482a11b962d043a987c10f7e26fc3d68d1705c10b6e19a83f315660b663ed822f03c10b1e34982a1818e1b6c15081c503aa3802150c22909121eac5a0406382f22cea00bc693002e38bc03141a18352068214fcb1f104a27fa14ec6330a422bfa040caab0fba227404041b3833a06ca14cc9f91879083e55589948403031c451889d13f22be46698ba114b9068e7178687112e228c34089f90dbe334a0b9c0c702e506860ce81a519f905e606381d5067205ce62083f303c21f6a0b0c0c718ca142c08389f682bf1ee441180fa80eb23dc6348aa70e2e390c4a0896d0e06157c4b485210c3601d20aec8a3113a26643a18a0907e604f415186fc826f021462340a99d2234dc6b98a2c810338bc5168b7d1ae501d6100895680cf03b41c24019803206fc0e681d900ea019c291801907d207640ea81c5039a0f344b081371676248c18380a91122221c3d089b701021c34349869512e225a463789410c862fb209bc3cf0dd22fe437c8887136e2aac748877e81531be437e8b910c362f84477863f160218e448f4067803207640e681bf00ce01d66b8896111f6235c10b858300de06440c980a91a8d019e00c81cd079a019c49188d707420f04665837f053a0e02033c06700320fa40ec81d5038a07340df83cd079e01d409b8aab13b202966e5870c80eb1d5439a8bf90e9a258446b897312ae0f0429b858300ea25c4349870d112e228c44e87af0f4228f40af82c7076e05740528d69109618a4320896912da2ca44a040758e2e3742033c019039a01d2031c3050616203458a87330ea6203c41c815f0b221e9c3d4882310e613ac35f86bd088a019a00bc3050616142c2598693112e228c44e889f10461ebc57c878905ca0b8c35f86bd002e01943a6874f0fca204403180671b2a29742228591025613b20afc2e505c6005c0324137879e07640ea81c5112e208c07d875b1072164423e86ef020e142c25983cf03b2075444b88a3113a26b4411874315f203ec2b48c91142615bc0628e711b8e083c43e407591de01ce5d388d680cf01cc1858bd880c701cc18586bf0d7a112424f40198532006403a8e8d02be1f6c0d483f3065e0c04194806300cd01d614c82a10532006418081370a4601d454081a5053d04de00c832906620e42031c3010af6030444b88a3113a1d0c53a8af902e605e40d082d905be0b6c03189d917f21d5459d87ef14aa371c3a28161034613442908419008e04dc1c6875d18410a6600c844307e61f6c4db892d08860fcc3ed8e8d0b26142c25f801908860fcc3ed89b715561f745eb8c0505320f342ed85e90782133c386897112e61a5438b8aa70d9625a22f4c8d3119a231c46a88f71b5e010c46545db87e6142c3ec8823079e0f4407d81070b22317441c803d0eb5164e22183f30fb63a3422183f30fb626dc14c80190e1a255c4b0897112e61a545d289688ad30f4407d85659456164225fc44307e61f6c74682990721110e221801906520c041978331053212fc1c8870f1142287c30a8e82899f275c48d444380320ca4180832f06620a641e884cf00ce225c451889d10461d0c57c85650966142c08386ef1b3a13c4265813d018a110a2b2c8a1143e227457c8c4d0722147474189d9107a16542b480af0701083e36b820f0731133e00c832906620a6425fc575072323bc4b0897112e61c5c4d5429980320a640398301060a0fcc3ed89b701020fcc3ee8c050a4616a45e887db136e1c3434a8e9115561ea46e588070ea613fc032841905c22bac10e8dd28533148c00c829907e62b9c55287db0c3626dc3868e8b0d261a540408bd1123e258214cc52300320cbc19480750102228c3a18b3b034a04e4057829881031c3447788d70d2a0202165c6e718950a6679288d681032f744b440758a461ba41e886f9110e26dc033caab0d8d) (ReplayFast.packedGroup 6 0x1cce00b894d12ae28c44b946a79b661b7c54542698d4e09a430546e380821b5e19b82ac8d7308a415340ed81da1ae2368c42f1a211b2e01f81d702791b1e32e8a708d7f041c2598885104613c407d88910e8626b41cc8c2304c609ac13381a919de10cc01e8e730fe103160628cbc8bd318bc5f645db845217a222bc4570bb51ae66658ee500151a8e5cd8ae28d031a4c388467d8d121c2a339c4ff10250ce619c83270f05195e3528db68c8b3b341f583ed03862df230ac6310d1e2642309c3c318f60b447d4460d83a60fca2fcc61f15a117b633185f88b6f16dc6ce45e980862fda03dc07b1a05176e0608de88b6325342c9c017117d15a629f8e648abf14ac3dd44d18d1e1342276c6310ded13ae298843889a300143188990899f18d451e8a0917821bda25fc53109ad00661968018894b3a4473043178c760c5a1c3c0df070d0a8e2bc8c9e82e718dc2958eda82bb00142948b430df102a62bc89cf01520b5c294844313ce0c042bc81d90dfa2fec50c88a10352287c2d7808d0d72076c3aa8b011e3902a6294844313ce0c040ae832f01521be43748615143102a6294844313ce05741808887111e26dc50f8ecd1c4a06a4054415d8886279c1808579079a273c294844313ce15e40ec86f90dfa3e0437286e917f623d447888a311421d0c50f8be10b5e236404682a302ba05cc058813e88872de43ed441994022cca010c1fb071e00821c8c6e7085e18ac304438d84620aba1c5c19d0ee90d867cb86a885f30f446ae41dd83ba08d472542ef879e0c841f542ed8dca2902172c6e903b214a457486f9065e22444438999136e1ec4171c1d907d90256126806d01290b7e036842900650b76598800a85b314c474a893b1a2502560278094857319ac127842113bd016e215805a853f15e42e8862118650a663478f32851f109c59242859c8e14c4616843b1b1d080612182bc83bb21fc0ee41e1846e30920eec373016638320ddc987136e266c5798710836f088c61241a38d2a08dc7ae41a184723ab20b9cd8b1f2102063418e9680eb103c6d34073800a148c31b840f0df62c1c443401780ea148c00b807311de05cc4b48081122200140638c450df2110c191889105322e7a0b9c0750a46005c31c86fd1122221c4cc89b707da0fac6ba81c506460e2a040c173087e005c03a852300e623bc0f089710346258432e8b2d010205e64e388fa82e7005c03a852300e623bc0f089710832235c4a08b011122221c4cc89b707da0fac6ba825f038a0c7419188fb07160f2c4b4869b04b22dd2039c07500e60b7c4884073883201ca040c0750a46005c37c84431122221c0e2817280eb005c03a89bd12c101d603a81a1122206dc00b808112ae068448889cb1246031c285807512e225cc32b8c6712da250414f8b1f0fb61dc41f683eb1a7a05e20d0c07512e206ec47783350102255c4b9801702523bac3ec87db0fba265c4db8c0517ae11245558e2f11ae1dfc40681a1124607744a0854d0782244a0eec641040106863f889ad0a16005c08382e3034221e421941bb80ea25c400b82851c51020603a81bb122202040dbc8ef018e25c400b8eeb05b22932040c1bb010225cc29b807512e21c1c0ee81b68103244403a892318ca264c3ee80171a2a040c4b88a27010106ee4b9853700ea25c400b81bb0e0e186c0ee81b711de0cd477587db0fba26dc10089410f8a0a3a100c52100862d820dbc2910cae39943bd81b70fcd06ee270807512e225cc00b892303ba06ec4778eeb0fb21f6c3ee89ad135e26dc6028bd71c5e2aac3bf880d0fe206844a0843104022ca4147cc0712d10806491896d05ba18a41358c1683430cd432080431ab6068415641bb8a6e37845728e65194625043bd81b792d22ef44b641a184ce284c6eb407592e6129417c807512220b944ab87170d6a12f41f389ab11ee23bc4a081bb071a06fc0e688d7040225b40db80770b3606820dbc7170342196c14786130d5a01f438b8a250b6206dc34c8cf31a360d8417682ee840307540e280430a161674317842f05720c8c1008d9f07210be617c84a58346258217cc923002e23dc38b8c69051e25044d5852111de010c25289570966041c7b1896d0c9e22a44b4840f0c76369c05a80c505f23d0c51744a591ee25040218521051e1c5c00b85371cee2e94616861b12d225b42078b4b04d62d3c400885710c223ec22c8bbd075e125434186a30da20c741ab8e750b2e3822251c7f3086631e20eec01710ae28f44cc889d03b9124e3ed89b7180d11d650286fa88af1dc44cb844981823bc2222c4af170510660e680170831110e00b83ed134e31fa20cc9b907d90b8e3778da080ab015423a42b9885e18bc02185210b3a07141718997072209a415687970f3e208c3c582b887231bac21784b30a4208044ec87f7107a208c4ff84f10b2204ac69d42e38c5e1e643fc82ad04d20806251845682f30c9c0bc8201173d0b6e55585d10bae1a5c38642c78c522eb215cc1bf09661bac21789ff09e2115c2c4812b092a36742b385ca80f701ec14642a1834e1642142c3310d260a141f541e1866a18fc53d83ea83bb0fb41f581c502f1068e00b89bc8343160c6aa417995562df20b9c999136e0fac5558d3680c712d426640198c6a08b41534017803224447478961018e00140f0838903ba255c259850b0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c62788ef12e22d862b7896896b71ea43fb4b59842e36625a8c2310c461a9a1f8c3cd07e11c7e38f8696969f3b4445f41e78776079a5a6c6471a5d1c9e1c589a28d670f141c0460f81e6317a16fc84b032e23c416f84de8adf1a3c31a82310d4d0f6628a8e1a8687261c4db8cdf0c1e3092029c7271f12033c02941e38776078c63d8bb71f250ba61748342876b0eec1a981e318f62edc1ec840284cb265c26686dd0ade134c4db867d081e0ed43bf82650fe23582248cc350d6505161c7827d028a2a12169c2d3092123a62bd8af685ff0d9400286f711d226144428891135a266417f8396841f083c0684b4b8cd63c025a1c95913212cd64db8a58966735a4156803d0e6919ce20b8673093d2cb61408f5895db07e45764b2b8a923db2594c7ff110d29462a98a50908f0a044238c8d15152c9618586a8930300144c048e5819a2392590c2610c2d2c7e5128fb113d529060028a40962b0f9c2348714962704643ae4b07950230545de4b0184922d9257fcc7500152bce5128fb101912ae608a8ab895e3094c59e44198832037c7b64aeb845a2ed208bc437022d2ba63218b5a9493292437d4ae58dce142437d8ecb110a09844118b3507492b8e299844c94fb01440ac49bb871e05624bec0f908763b4a4a4c54912ed23f6140897d074a00d4682483b991a102235cc32d0d710fe61fc83a714dd20064cc83f30452200217fc9bb05fd0406080813a8edf00fc53e47638a62252474a46a1904626bc6c141ad880a0c340d68762810b09ac1b28005073232bc0d28b4d10760c0404288fc83cf0d4c3b781e7176d0b7e077842b0062009c16f86a095a303342bd850909662dba561c513170d17ee62785fa957b148c37d483d88623512257c7a10e86354c021883d02750ed64cb87b50ade336c4ca41818786058c0c08bb7076a0bca214c4291821015633584af00a91ace5b48376891f15d4319840f0d1e123c36e8f2a8c03180435948938c02224a4b6ccc912d92ae63008cfa90b321644b64ab3971a25b203dc60100f50b06160896c883310644b641278c02049a556cd6312d92a9e7ad896c847f08fc4b64aa58c022f0a49cc93912d92116422896c93d727ac4b640c9819225b2548cef912d9281e503896c95172f844b649c5938a25b24d0c9a112d91fa630087e892cb25944b64803900625b251cca3912d91406280896c94d729ac4b643138c020c4a540cca312d929ee5b3896c94ef379c4b6446188c225b2539cc4312d9118e231896c94cf3a9c4b64a5d965625b252acd2b12d9293675f896c948f2f4c4b64a3597d625b2517caad12d928ae601896c944b396c4b6428b851625b2511cd2712d9284e668896c94032c844b649f7966625b24efcb5912d9275e51a896c85130a244b6427f84fe25b2308c61112d909ee13d896c850f0a1c4b64437886e25b2356c6ad12d90a06140896c8ca7194c4b6464d8c9a25b232cc65912d9195632a896c8c97192c4b646518ca225b2146c6010519185e30b896c8d5f1804357443d8c0210f2338c6010ce119be300866e8877180421d497d92fa25b2323c64712d9193e327896c8ceb180433a49c7944625b2247c519091d267e4e8899f1e8d26f6114862d1dc515be2b780629377066c1f649b99d960214155489b8086226a4d3c365130b001455c487190e21aaa4c0c6f9170a224444380cf017627e44db88f68f0b1d9c766878492f715ec2848b508d670c64359484b80de2edc0b1884a92bb15ec53b4959817e1a2400287a906e60de41b382390bc6265437b8573139d249e02b811d07b62a141c74921983e0e7a04cc09900f9247e450870a915b1a3c45647258b3a1c9248ecaf713350c9e19383e9178e383c2b581a91459246e1c78147150924662a48c5292270cd430648f9819e31ac00f837891ef38343ad411f99f22a64542838f023e0544025800a8e3f0684403440b8b3a1c7a1edc53d190d05ee0bd861286a7102c202835315110d2e3498e4e83e70ef41ed81f318f62a241a548f5936e3cea0b9c6371d8e05ca479c3bd07ae249a100c279040123c663d861305a205f417b48d98a66136a46ac1db187a1cd2468c37306ce0de400281d9027204fc1f68ae7034a02140098a90919f0bbc4d448cd910e26dc44889990c89231e48e89b491871a4c65d46ef8dde145c6cb48c18a761c121a5c34b080522a6205840507be29ba2b1c57b0ac5110e5238562815302a422188aa9127002461c487d8a963152436c5290df2269c171419780da065a431c68f0d4d212e1e18613032520f665a8cb6907315d456148118aa6015c760480f8e1e379438648018f4226641f582a7055e067418388ea8fff26dc55147f78342392a3f2c68f0c66179a3e9c1cf1bd51f164cb8a690f6a336c3e241d783ae00f42d7808d055d1f162078bf28f7b161420e8efc8efb190c373826b085e24841c8879b0c16163c2eb890f06161df23ddc58508811eae31f80050f4d1ea60598cc4841f337c10747a78d2626423d2c217186e0642160c0570cb20b0207cc0570a6603e23adce911556201a27ec325066e1d6a08bc11709f91e7e2bc86808efb3eb45164775885609742fe476f8816100c0fc8a888ebb3bcc77b474f8cce2af218bc3170d2a3052087c399072a0694087474d81be373a322ca2703a20f4432241d19c5e3b345168b7d03a1) (ReplayFast.packedGroup 6 0xc8c1e783ea927328e408a893897ab18ac391842f1be92f4e255847283eb07d403e40c9974e0322498c3c701db03b478d40838dda0ca4316826b1d3e2a7c4428891110e26b44d789990f4226dc12f82ef055a35246b38e9107a2020c1b08bf9126227825e8c3b91a663c3c6318b18978f07c40ad4bc38d2a370a3f6c1eb0b2e1732355c66d0a9a1c22339cdc9065a08b437486310d223e0c26786731122221c43a87a114d21b0c35e82af1b1236342f78497002a1aac20b87ed10dd19ce31886f7099e224444388750f4229a4348822d065a0abc2f786c31d460054225867283ff07ac0ff807c978323344b74bbd895611e25dac26b0086226c2f48cb504560c7c6d645c18962170441d48e1879223825d9c20918490d4e1dd8353080607fc5444ba78a9a14dc21c409f800a06842ef836913d2027c1b94b838cf21a5a582c54f17051f5e3eb8ba716092e0e08e89df086e13e41448b82960b239c45f8b0503da2ae437b4b9f8842160477e4ab98dce2ae44ab81fb023a27ca589c0eb09b901de03b8b128faf25a431c87d70df92ae600286e71222255c29c8bb28faf25a431c88e7117e2e7c55c894d0a12255c3eb86f6957325a431c8b9f0a062c1455c4b9f8a0607b447388bf1282144c28f8957129a1bdc002891101d611320f6c6f30d6207b44a086430ded2e2e2bf8b9e83db1bcc3588c7112e21bcc35886f70c7207b2582c8e7117e2c145c585250a36143c4a0894d12ae3a7c37b8117086e186c31c8ad312d2002c4fb821313bd2e2e5c586f512d22e9e31f8643174e25c2582c8e7117e1b9c4ab87d716092ece5e58b5d023a113477980d710c92dbe2bf85ce91cf2dbc47389690c721bf25d6c3c7187634ca574c4ab0ca214d421b86ad192a173a473c8e715d22e9e637894091cf2dbc47389708d5b1c740ff81eb0d592e662bf8c9896df148c2948503025225344408ab98afe2ae2580c88112ae29cc4b84ab9883a135a539c65116dd1d5e114832d174d0c5e3ab89711c8e0cec4a088ef16921c144b689690a8617442bc83168eaf1d5c4a085470e091d5e3498f33059f150c3824207840e29cc58f89c704b2269447d42079282231c4a68207059e14fc4ab8757070602bc0718f8f11ad1d5e6a0824904a62ae400542cf87ce1c14383865b0e49081e4a08551144a10ec16789230aa2399451288931a82002c12488c7129a1c1438b8971070602bc07188d70af61d5c44e8af91742081a3abc57b0d02126e3ab88fa859f1544382871712e239944778335118e2534383861b144a09ac1678eeb0fb21f6c3ee89ad136e2f5c5ab8aab1c5e35241b5836d13290b3e2a88a251cca23bc13587050e2e25c419a88c7129a1c1c30d83cf07a23e343ab88d711f615ec3408693059e228c44e849b0f422be45fc8d671a920ab4395844f089612dc26549a59f1a1c5c50688d703a62692506c94112d23e3446b8a0d10fa2532506ca0d12e20cc4319869119ee15442bd8681160e22744778a3d15d5283620787170a3215dc34a87111e5e22743278af90e0e132c29f8b98934b250432d89a51a822c0400549a5918e1bcc507821b04a623bc50683290c5e224c491826b134a0fca506c8ef12e625345d685b106522bcc4e38b1f022a0e8c38b83cd0aea3e345cd88d70fb628325d6c94d12662d244e3897108d21a4c78688d70f3e227457c8bad175f2c7c45f4bad88923ccc4ab8d2d12812e9e6708cd9198121de34c8968832b21dc0ca4ba581d62ad24c6c6931319268e2a887048ffb0cc447d44bb885e125c3c587fd1c3613c427980390976163c4d14ba18966141c266428d84260a325cfc4a90b9d281e5538281179a10e240fc281140d1fe625684728b271fe422c400981c6164a003c00704a612f45b2864d103e221c4db800901ee2e6c2bd892d19052e5e2bd8997166a2ebc2694b91892e11643c5888f103d2e3629a805703fa0564204811b14dd2e2621b853508e12e1e1298a0e970714f42cb807d105612b423c4b718caa1c1a5b7c4ab0a8210dc20e847096d707f40aa44198a8210625b4c5370e091ab603e8b190d5a1b4a561c54f03fa173a101c6eb0405247e347891e95670f9c6bf402987ce00a2550c0051bfd226e317889a92cf1524550476f8a4e1dba4b0c6eb12cd1c8e3758ac284d318a413446e38c821b8a365c5270d95045e29e811680f31c643a7402180f20082273c65f09cd16762ce87228aab16742aa42058b3a08122abc59d0aad16662ce85988b9b17344b045c78b8e25822e5c5cb12c117262e489608b9f173c4b041fb83f625820ffc1ff12c107960f2896083d307a44b041eb83d625822dec5bd12c107f60fe89608a5b14b44b045398a72258229ac53512c1153e2a789608b7716ec4b045c18b822582258c4b112c116fe2df89608b87170c4b044ad895a2582255c4ab12c1165e2cb89608b7316e44b045b58b6a2582254c4a912c115fe2bf89608b07160c4b045818b0225820f8c1f112c107d60fa89608e3b1c744b047178e2e25822a2c54512c115462a889608a6f14dc4b045438a8625822a0c54112c1101e1ad8406946b10dc30b486d849e2aca2a6c54d12c10c9e2958b8682ff397c75d4047800a14a437c88911332245c2b581d9111e287c3a18887136e2b9c43688d11cc20c9c5be80c302fe011c1c544eb946a13ac3804b678f02)) (q (ReplayFast.packedGroup 6 0xb941be87dd14121be437b88810a2e37cc4b4896f0c3e2c021bec2911246001c45f897305ca0734358814d129a0fcc17c82ef06620cbc1be889d14121be437b88810a2e2c046f984578c3e25a21bece911d9a28b218bc14d129a248c00388bf052228c4515870508ae1c544d5870312ae3124281854312d225c430d842f020e0c5c49987cb093209bc13884bb10f626cc714431795aa235c00388bf062e38a20a6c007117e005c0a685030a4614744b9825188d21c120a6c007117e005c499814d15e225a20a6c92305220534207825108ae0df2260c34f11ad115e3f3870284a3248c0a6840f128209441bec97318fa221c00388bf002e24cc56a88d70af63a5c34a8e2884a3001c45f801712662b542348e1f0317235c22b8956829b062c57c889d04a2221c491814d11ae0df426085bd12e61ac456f45bd800e22fc00b893305220cec38189710b67123c3f344c1800e22fc00b893318fa25cc7848dd50f3e23ea1bec251110e001c45f801712660df438e8c5112e225cc35884ec86fb09444438825000e22fc491837d12e61aac5b48a2b128239e44ab437d979631fa128c9970317001c45f818b029a235a0c5c0c10b79053600388bf002e2b54499411f8e3a36aa003c5b31282001c4b485e1023e25342d9894100ae062c281814d12e6146c3bc88d70af61c2c0a68973031616cc4a085030f3609444c7418b84a205344b9898b0b66250402b811f129a13040c5877911ae15ec1be477981c62f1a1bec5b3128213043cd837c8e7b19ac255847a86fb09440a68973000e25a439e86f4831716cc4a084c10f36047c4a6800712d2062c20a805704a205344b9837d11ae15dc37a8887136e19f40318ec102b61c440108695040a33d447d4063815e2adc03184cd041612dc4ca43db87b604743e144c18b6625042a7853d12ae13043bc49e382a21f0e01089f28ef3047c4a6837d11ae15dc0a68973000e25a43bc873d910e26dc38885e18d2a1a3c47d8ab112e10df6128814d12e6047c4a6837d0e7913062d989410a9e062c128814d12e6047c4a6800712d217843e1418b8b66250408f894d031613043cdc0570c36001c4b4814d12e6187c31889710d1609443cd827b156e3b04484c15b004201f23cdc14d12e6001c4b4863112e2187c30d805705820b0c4bf834901ae3b02345c27f158113062a7853d0aea2efc4ab418b84a205344b9818b0d16235c26080e3000e25a42f7821b13c51a2e0c5800712d2047c4a6868b0bce1e6c76c468b84a205342608972831709440a6897306fa235c0c584c194d2221c37d437d800e25a4567869511f5062e0038969023e253448484cb09a612d425b80af0982032c10d837d01461a2c0c54909823e194e2bd894c8b67194c2d9479b8bde361436e85d5003602e426587370ae22032329c887136e047c4a6800712d2273c2bd88d7159e2a8c47d45bd8af6134a2d9c14d12e6047c4a6800712d218dc55d8251829a25cc37286e717960a045ae8956844b0c241b0418b844a26520a6c11f129a001c4b48d211282062c12888fb159e235c2bd85b312e22abc334814d0e0d16ce247868f0b6509461288933000e25a408f894d1a4225042078a0d173a1c144d58a2b12ae140c2a889710c3a1744217869113f509460c58251023e001c6908941129a25a448483c50676235c47d89710af61a5424785b38aa22c1a0c5c25103160ee4499418b849623ec10d811f000e34844a0894d12d2283438289ab0aa20e4c4b8411f81d6047c2d98972823f384c12588fb12fe086c075800712d2062c08f8c5515c6045449985030a8a15244ab8a3912821bac30f85d1085e38144428887111a208c4d78a690f121e6c6068605157e26cc18486791851062e00389691c26092c47d80eb1796062c4a08dcf0c6e140c59486fa8317248c5e58a611266001c4b48e13049623ec4bf821b04a203ac02b8a370a92044c4f784dd02b6159c20681bf0316008446b82050b7616f45e18bc1063a25c42fc8653191129861dc82508cc70a8c46b400784a6001c709894c800f001c1298b64800f2e1c1298aff0cc625cc33289410a3e197c4b882530706038c003411f81ae045408f49c9939223ea272c42f112e227441187fb15f231e470d8ba101fa139247bc5511cc9131600f801d06f10d761e08a608237046c3ad83e3130e221c3eb88ef002e22fc00286f90a3e250428489570dee2b7c397820b098a25c455189691c320d72262c6250c62045c4018b1712d10f8e66f8e108237001400b88bf112e228c44e89ad13f228243eb86f70df22b7c47785030a12147c4ab894107c6005c45f80570c36001405780cd11ae07c40a9811d0236248c1b28c2503c21fac10d896913be0afc312834912e10f8e30d8c8106f2266c4b4821b12462c145c7862507c62c3c4b8435d800a261c44386f90a060d744bb894c86bb264c44e835d0e1d0ea61d4800a86bb1e9428f8941095614244ab8503002e22fc262857b11ae07c42e38597164623dc1ae88fa964719744c388870fae2c8c47748f786f2266c47f821b12462c3c47747a5802e22fc00286f91122221c4fc8997136e337c47c8be10ace15ec46b81f10f4a02bc47b8be5832223ea3d2c0050df222444fc8887132e23e44db8017117e2e1443f875b0f4a23ea5f0c00515e92f764ab850912992f666f18e590e6a) (ReplayFast.packedGroup 6 0x3e602b80f912320d7621e8938868f224444389f9136e0f8c3ad43178a3615d45f042fb865e0c8439a4033878610ac03680330d3e10a45f48b7501260d8a17bc27b14690bce07e82d2857f1fac15f42eb8a8212ac2e742e98e3a07ca16fc71d080d0b664858043063e0cac0ef813c849b153c5d441e387723c9a0d5c347071d064e38e81fd0811063e0208333071906062a28c5482fb24cc2e886dd0dbe001c5358781122225340bd857502fa140c2a98fb11282185c207848f04fe132c4b8838f10422be468389f9113a1c4c34a85df11f60ddc1e48cb282fb24cc2e8878114d625340bd8575000e244436f8f73091e1a3c4a0871100ae228c4fc817d069a29bc47d8811015e3cc20bec2c3058a09fc10d838f1c720dda0bdc4690aa21c220bbc6a70d12261c53489b706e23abc7058e6082eb1a5416c41738e3225b20b2c2370d2a05ca0b1c22f01862a5207fc10702061cd461087f31079032e6e38c93072a03fc131872a8133032c20a8ce900bd02060bb8175017a04cc0e08e87055501ae4cb84d3081a02042fe4023877601ac425817d02f6085c037819302ca058c005802d05e6008c17d82d1090a02620bec06b042e0eec0c881ef0c2630ec0d58c7b02fa22fc0b282d103c6002c26a825704b609344b8891112d223bc16f8317129901ae24681810c2616144a68217077601ac4ee8a8916ea0edc175818f19ae244461b88bf1d1e160a035c3bb05d20d74544806b07620bda1aec3bb05d223c42004181842e05940c0800a862f08c445642e58466337216cc2370d4d0b4e0028c568573302c47d403d807a1b5a11fc4ab03e2153c2e7404f809e08fc499429f817e00142bd852310322af2125c54116dd013e18b88fb009e092c10d823111de0d3414f861b0c6e18c430f894112e2211c7808923117e0d9405f8ed1170a148c28b8b0112990a7e0028990809f0c5c002868f0d120b643478971062e23ec002804e847f001418b88fb05721a3c4b882e5009f0b4c4a6835d0fae1bdc37c88ef0c3618dc30f829f1282013c11f800a86bb224444389f9136e38f2172c6890d1e001416cc5e30dee221c4db8ecd0e3e0da405b89848573001412582d91282185415c897085b3001431b8990857308c4477821b07ce0b5c16c866b0572187c45f8057145e248c172894d11d21a1218bc2370d2a092a172c0570de60d4453b82bf0d3a152402b82e50b3a12ac23c86110d9d0b9613f86cd088a184403e8ad31092002a15cc017129a0ae44b4861f002e253400280a914e6255c28b86f91122221c4fc89b712b21c3216cc8fb000a1bdc44889f905b222fc00b894d05722d0c4b442d9800a1bdc44389b7112227e447d83510cd6015c1628a8d043638f44b4423f86a208fa027c0050df2140c02784230e7a11dc2b0843712ad08fe13d823f00ae28d445f851712ad0b4e066857b15ee0de214fc18712e2001414f8987110e1bdc37c861f0c6e250416988bf169e145c58042d380ae036400286f90a061bdc30d88490d16242214fc18712e200141b88e3d06f20d9444e80bf1246282445f86f71092187c31b89a104a7015c4a0424b830e25c435386770c7218dc477894104120dc41bc8365015e033405f8923129a22fc2a480571499061e3188862826f1c3433d867917a9001e00388bf05a6005c4a68bf105a60b644b98137000e22fc00b894d030e25fc718874d0a8625041298969049623ec34a8a0b06f6235c14f846285b3061c1298969049623ec34a897f0436001c45f82d3002e253409b867705022a2c5e683cd12ae145c37386f9112226645f88bc911ad061e09b8007117e0b4c00b894d14160e0c07980df0016061c1d58968830f04dc1698007117e005c4a6838301e6037c005827907ce0b644b984631c62061c2e8843b12822c34518853109ee19a44b887250b6a135c2068afb0fc90b6609b82d3000e22fc00b894d070603cc06f800b04f203c446b81cd015e0b644408b7b03720f3458783ed092625c216cc1cd05b21f745e483cd15162a0c30f88b485b3301450481390dfa03f430f8a3885a724cc09b83b9167a0e0456480a712fd06566468b551951053638e85c0826f05344a6837d062e05344a68007117e0f9c16c86f31796167439086b5026e235c16987dd14121bdc37c82e51102145c58088fb0572115a09bc31707ce0b64379859d029a25340788581152e065409b42d385b21bcc1ae814d129a235c1f9831d032a0b9447d860f04960e1c169800a85b3001c45f835d062e05344a6892312e638c416c894112ae312428a810717e2375446b88fb07820bbc17c83f3063a1ff4197897113b22fe433487170af216f444e88430e2215b46e545bd980a1f2409c813d017a00d46e388888783001c45f8923029a253416c8957020e38c44a0851506ba1f6c3ee89b7180a04e40578dcf0706150c129857912d21a54388435d829a253400388bf037e0f0446b8ad5126607642c0835c878305344a68007117e07341bec85312650d7607889e506ba25fa18bc317029a214c4a64195877e0f041be4137829a253409b88d701e227944bf8165032904de4b98923000e22fc49986b10df222443a18999052207345e482e5119a2b9c17c83cf03b604dc1c044998b02235a18bc933062e05344a68bf11baa0df646b88fb05cb248c00388bf12e61ac40a6894d0522))) (q (q (ReplayFast.packedGroup 6 0x1b9c2598cb9110a224444388230f42265c5348d510b56132c2f5855b006a00ec02085d50ba626540ad80b90042235c03e877905fa394a024c973081e086c31c851f0e7602bc0248189157214e465c8957110a224444384b3104626643d0899714d2132c2f585d3035603f46a8855b0efe20d42c8819f03520fb20d5c3a504c20a24155807d006a07ec0a8418992e618e458188870aea0fba018c18912d221f44a68031128209043818705173a140c2a8895704a6086c0a1838104f203f424789710c9e13a40d5427984360e8c1d28315051a193c1df8971072623ea0a1c14304ab2eac55b4253941e31d41c1800b015e050c1d28385152109060c481b5941a0812018c167031225a41f385531772199c3828031023a2e3c5ae8315036a01f439281fa8063216444988ef10fa25342a987051772199c1f3824100162adc0268c750062056c24587250b8509065dc866712e206244b4885904a60dfc12080a284a7091447d8241858e1a4451e889d0e2215ec103cf8d11ad06d613088ef0aa621645dc81590cce00d44b88335036a081644188fa836b188c163822d05510626528820682cf046456e414f8fc60fb208dc7951019025e02b854f177900b64ab802d0a7a025c21d828116b9025e4ab802d0a7e25cc4ab802d012e06d45e6816701ae0a0429e811b01aa244204bc957023a2a640058957023a053c6368096829f255c13e8b5c812f255c0168533129a025c46b82150312052e0038910812f255c396802d92ae2eec4ab8b5d05020814226814b087609044ab802d023a2a640058205089a052c6188b5d050210ec4be89f3012e02bc0da8a7f042a25cc781814f043610344888afd129900b64ab8bbb036a081453f8957089a052c01682c516ba0a0421d893b12e6090637283da840b06d44ab811d02b2015c0288b5d04fa0a04102807c842b06d44ab811d0a722d7413e8281040227cc03e8123040b06f421d8ca6840301440fd8158836b2e3c4ab4167889a14e408e80ad1e8206d42cc411b805624ca06ac94100aa1b94148811504021bdc448888713f2265c08d80d502cd06e61c88c0d0bb208ea06ac09b015e036406a894d11ae147c70188f903722e1208dc0550dca1bdc44889f90136081405780d906f2253411a811a840b080408a816782ce02b2100c11500a21b94010815102b2036406a8503129a235c0c487a483732a841b3823a832b0d9c47c823a82cf059c56c807c80c3008410240558c562502017c279040206e41a4402b993a01545ae802f0056094c08a8061163600ac5768c9a80c300ac5968055072a29bc161802f042a0184335819506b20f74357831a832b01541ca8a6f005e09040ca802b04a6045425e825480c300bc1218b2d032a00ac10d895700c2250212ac8f3183900ae02a8387120e00aa0fcc467122100ae48d8055072a29bc1618145032a12f459686f3005e002c12a802b191a0ddc20485550cd60a82015c255005611ac2aa84b10cdd015602a802f04fa2b2413c811516360d6202ac02f056209f41c78ac9073a2cb408e843d023201f413c81151abe065425e81450de6015420481450de600bc20585bf001600ae015885c80ab064c02a8554832b06544a683a7028a00bc596897d071a0aec01681f901fa046453782c304c2255c1bd8940874f00bc1098ed715990e561ef83a685770aec005438d965a25f421e82bb14f20e3c2a48ad31d86002c5378acc870f0f5c5bd4195832a00ba112c6a1044a381a1bec1fd0a8a056a15dc11501b207e2129ca85137505164b98253028a2502159c5751e2d094e5968057124e19b42a9843d14c907e6542838f02a105166478973159204540178eef1592051459684e90a96140c07e802f0436255c4b4894d035710bc63c8f3502ef17443108f38828b32740a281f919350516017815b005a2b2408c8a6f022a10fc59681770356002c0a28acc835700bc383819585663d620bbce6712e5051600582430cdd05066478956805f00bc564412380ae153c0ac402f824609f40178140824700bc09188a902ee29bc1fa83a6828304641ce8b3f00f9048e0d58144805f048c15d826104f209f41ac838f028200bc4ab8b2d07ce25cc7b98469156e30dc732891111ae25a42bc868f0e22225c44e89af15f230344a08a571c622532017c123057609f41c78141005e255a0a0c11d14fa0652017c37d1282048c15d827d06b20e3c1be825302820464537807d022a2cb413c8b4b09c210f4005802f08e60a84256425384a605621becb2d02460aec13e838f04c20dec07e8c9d02b10dee289842f0c561b9435088850de90d661c78aed164e055215dc3f9193a0aea091c3d702460e8c08c814914de0b1437f89728247048c1ac8c9a8247048c48d88dc82470ff4091854f16960a86379840a82470fdc5c783fd0de6140c1bd84bd0aaa064c4a08b8f165a1b940918abb110a221c41189b71556255c4b889ff085e38bc3bf8c79106a0a821bdc3f7171e0ff459686e50a060dec1be814905760b14130861b0dea22144d78957128230344b4437d87ee0e8a1bdc3f707fa0dec1628051158d0dee32f86f3081615144a643778326153c337417785760514028883a824712043158aa71272207c51c8a8b0872014418c8122813f001431b86f71322221444888870d1227e44db8177013e39821b1c42709b1) (ReplayFast.packedGroup 6 0xb32127c24f11f50eae31e8b52874f163c0ce85ac85df22444cc82ef111a1e2434983310c7a23341f98c771a7d045e08b800a874b22147c1439f940e0a0453d439d8d061a4c71088fa824b14c409243958c7614843e2438f8d0e0c621c6c26b0dda26b44d789fd13c217646104271885e1e2c3b786eb0f96041c137827109750e1e3478c76870b0d5447d437b877623ea1bbc5670af23bf446243618e322b5a0ebc1d71a190d66255865117110c6e3c08a5c83f307e44b443199986106a082c42f12c213cc25c810514590c564e984ca84e70c1c13943098ba233ac30283090d520d84434858d0efd0b2e2a082ca85fb00141a38c7e83eb07940fa42f784c20b4a178c52d1b9d0b2e2c08976858f153c0fe815a858b15e460940cb8c721ba413583af19da116c21887f101961cac6e3830b04420e644dc80fe85871ba476742bb8842192c2fa42b18ad62bd2154c52d09b50a9e4d789ad12f209c41e7890e85430f441cb401d8fbe32b200ac417003a005409f428d93f226645258ca1144e0f441d9428784d63a7c4d882d282a31ba40a8815b01fa140c652883285073e9c2e7427d896e2fca13cc01100360aaa12fc36d1009095618e82ac84a71ba4316847504831ba431689fc814f029c56441eb8e3a10140f58402835b06b420141eb83d62c62024c2810cb2012210cc71d1876160417541fb8a5a135a0dec605037a18220e9c57f09ad06f61848272808b19341408907008a0bc20d5c30100860ccc1c58b3a8313196417b41578956150420c843d098505262a38f6c8287151c5b840f584d60b4a05cc29109c210fc7b18844815b1a9440440998a2a10bc6b584f112c21dfc0828e88811f04742998ed3087613ec5c78b5d07b60c540de882a80fb15145b540638e3a07fc20440618cca258a02fccd501ea136a026c6010da501261ef8c8d14de209a022ceef09e901063e087bf137e267476c402191de00c44b98021129a03ac5fa83830082012410d80a30fae22443d08999110e0ca412f83cd0089012607586390c8625a45958940808b1ffc153896904c235045c0839e808303ac1c18249048a25a447d803b96521f5a010c8ef006225cc0b3802112d2350401d8ab90082283c1c1800b015e038c46b8049008a255c03189410a3e32e45cb888680930dfc14382190a0101161c180af0c5a15ec5ed40419572350410d8259049223ec55b800b065201044ab8509008a153c4a086431d9609844834045822a023a020c539089900ee01089691a8200c44b988ef0076092455b800b070204541d680ac8077283c1c1800b015e038c46b857703a600ec4ab84431f0100ee08e8b8f16ba2a441e688650c5a053a010c8ef006225cc0b383890c720084020804d0a361bf4448899900920f3401d8957089a038c022403b8a361bf44478a1f1122266401d83ea8093146c31c86fd111e287c44887a113322214411888707ce0e245c789570dce012401d805f1282018407e8c79085a01f413083a080fb103431c86fd11221e8476582ad045a179401a88fb08e6120c24a8a1711ad01864908060809b059c4778031004201044b986390bba2ae402f894100c6255c28486fb110a221c4118049081a01f41f083a312e6142455c80fd022a31e421683a105120a0c005804d08ee11cc255867080fb01f441581fb0ff205642168c8480c72e3c5ae83db062a20aa02fc51f081e32e444389970092255c22680af01c6134c2bd88d68093265c52f80af070501064b98041009214e41298956809325cc020843f097a15545818189171e224411683cd133223ec24180459156235a020c5030c720e244a0854f0a7a255c37e8891111e266450f803b008208b447d848317be235a020c3890c7225042a7853d12ae140c37e88911332223c50f803b110e29a43d086e702523b2c1578e5915ca010418383ea8083163c72987550ba61d1402f804480770ca4191833311f6120c46b88ab1c2a28fa010c03112e623bc31c81670252086c01d89410082140c2a7853d12ae1bf437388851122221c4d789990f4229a401085d1157e017c341804900c603f408a82cb0b56163c2c58e59008a1d1c3a2877f0eaa19e46ab406384aa278a024c035105611b42378149055e0aac18e833504c225c41cf83190d9d00864a0853d12ae153c2818143004220ac0a48289074900863738941043600844b8865113c618e437e888714d2221441186e701fa04541658c790b1610b421989650fe2002c3bf82571b1a23ea010c6390dfa221c534888510461b9c19a8d2900422b940a8858b01fa128c403404182ce23bc018803b1282086c4b9863900922ae405c80fd022a04744ab85090df62214448888710461e844cb8a6918f216ac21680350ef2299446b81570082194423e857112e20264010806302b500860df802100fa0a241f883a082af17745498671081a2f4a05cc255011d0126477803112e618e428d86fd11221e8402480b915222adc04740b9806225cc477863902ce0f9c3f48061006a224c2d5406182ae05640718060809323bc01889730a3618e437e888714d222443d088851046059c01d89410436177407e8115023a16ac4ab80350dce0b2c63c858b085a299402085f90ce2103425384728083250421986510fe234d44b8403b843625cc31c851f081e1cec0578049089a023c4ab80fd022a)) (q (ReplayFast.packedGroup 6 0x9042ec82db05c30d941b8899b045e0c0a16dc389130e221c0f640858956197436a406986ca09ac31686e900d223ec16d89bc80d302144b88069047f1ba4316826b03be2502034c03d001a09ac31686e90a9e12ac26182e1135a26bc11f82d3195e0ebc0d283cd00d224ac38e83c080d31ba431686fb110e26dc4488365001a04a45c283cf0e1e0ecc0b88068878300f4006892b14760842170c389026322140f6408592e21ba4316826b03be003409482e1010a04c411f879685c325c41f182530ba204c216dc9d50f7208fe4d689af05a6138c305413185b604c44a38509047d0b6e01e862d0e3a3e0c4428887135e26dc120893305b62532098c6e90c5a09ac0ef803d0262140c28489350956197423c803505560ab4114831d05c104c6374862d04d6077c01e800d137a23ec34d823f126a153c255865d08f204c436a423f937a23ec374862d0df622144d68caf079a221c4db82530dba0d9413581df007a003447282db031a08fc0fe82cd1b76232a16dc08305b508fe0c688c9047e2492042c26b075e08c443089f90f9a1e840428c18874b18b415183ae83bf10bc74c8722810b09e4042403d874a26bc374803d0a0609540ef826b0c5a2784742860a83bf0954135862d074a26bc4f0803d0a1e090436f86e9001a04a4292860b08621fd43b6810f013a3e0c446878911221e844fc8377034a0ebc28d850312a2250c49b84211626241454a821b0d8e077c4aa43a58c5a0e921c6c0eb1ed90dde12a862d1d360a8e4d783a484ab18b437489ad00b3221437b403d98fa22144d6862d135e3a6c02c83cf0482175c13589e1034a1ba444889990079077e31682910de6077c180833713b21fd4218843f092e19d42fb86ba83bf37e43608431093a1fd43a5801c826300d412a412d86020cfa02ccc7d110a26bc12085d70dbe09ac4d686e9110e26dc44889f900b2266c1b8825f1f12398202cc62d0dd2016415189531265016602c8c7d110a26bc4d6888f0f16221c4db8823001a18b43748d9305461c3c2b38a5b1206231407288d9120a1df4480842106ed02360d28b3880b30f6c63e403d85623964516400d8dd222fc01e800d0a521be444289af04d618b44d689e1117e1ba401e800d0a520f8c30588910e86116c08182410bb23a6c1e1830107c210c45da889b0086223c3c583c10bba04b40468b91003e0e3201ec26b0c5a1ba4083851707be2f8c4f0400d917e239c45f803d07821774135862d05221ba44428891111e26b44d787a10f16116c4f082410c163a6c08185d9085a0f0c180812d0a5604c421882ab0fe21fd410d872b13b20034115807f11f601640ef8881054f10843ce41df8a46140c209894b0956197423c412d8c5a09ac3d083c30602040c3a1812d08621fc43fa872b13b200dc13c8d78825b0c0408187a10e8609ac316889b176a0234096833f07d22e4a046c043011202345c9845904f21cdc3a487ef0f1a08f4063841a807b09ac31686e918e222144488887111e0a9c4d689af0e861e844db878b13c2090474d803d07de040c2ec85d70a56010c2f4889b025a04fc19281df071a007c22c86b7145a15cc38543f1957a25321f7c62d04d600f437489ad135e116c120860b13c217641e1843102060c944ed43e38c5a1ba455443e18fe21fd439589d904f2338a153c33504d6221444882a70f4200f46a4838c87bf26bc44286e90a2e1bea1e0c8bf07be09044d783c085cb0b9422d84310fe2371c3958399044204c415543df8ba225a21eec62d0dd21bdc1edc885135e0ebc4b443c38bd235246ed412d8f4204b409582791afa0c0461043c1910a239a1dfc9b70f090ece1d9836504d618b437482870dee26144428891110e02744d789f90f4226dc12089d504f2176416d80d087670d94135862d0dd231c41438985110a2244443809d135e27e43d089b7048209e471785d9041d0d5613c825f01a10c0e12f87308093012454542e18daa0a6e34d88fa848f1b0c18186ba83c7078c31c896903c618fc1238970852f041c738895e848f31bc0f18643128108461aa8caa83c70b841d983bf0422244412380af07ce253406081e30701091e1df894d12e60ecc30d870318a21c1c170829b052e14ec4ab8575048d0a5e13589730c360ecc381817304c20e241488d19108a17742708f090c82003a108c3bf07660b844b982111be23142133c1070a1604ea108c3bf07660b844b982970c3609ac1c48291129a031c54a87b91046099c06489690c6a18ec4b8894109562ba42a686ad0b9a08444ab40c98192275a133c7c1137e1e2c5b683bf129a0b844b9829b04d6099c28e85a11ade338c09f813b12ae32c465f8a131282031420885a508a50efe1d983e704d625cc30d8261077e25043208f1509d6185a1dfc97304d6050a1d9c2e1025209ac4b9861b04c20eca1ddc8fb0b0a2d621d9c9330b620ec61878616875b29444a042e184d625cc1c488bf0c360a445dc894115e618ec4b442cd89562b0a123c1070a162f146ce41c983b2041c2888c5c80cb091c47d400f92ae25a44ef89408007000c1948e5907d618341148305001e227c3df8e9111fe0dc4008836906ce3e8a007c2290f5a0b8400780650ea21d4c43f8db1101d000e19483f3039239641148bf90e6a1e8c001887f06e2264c44e83f30c92203a001c0030022003c1bc87bf0f5a) (q (ReplayFast.packedGroup 6 0x5c78a848f128103de09482d7020603dc0ae82db19ad0b5e1958204848b0cd45a242059266040c10285b08207028c05cc37f05b628440d2800a80eb0b5c03a854d0e0901d616b8399000e24cc4778941059e1c145b48159129a140c2a8895705b622fc1c080af00ea091403d81031a0501d602184b3124602e4083807512d10e6616787050aa216c2142c8bf1246193c1428f6312ad0b5e628893301460b5c25e835f0b610b5e38b8971014625341bb8bf505ad0e360d68d5e86ef1604078836d8a86136a16bc8d7000e11a445f894d11de280c2a187db136e301c4b4842703a5020e04188fa801b003447d4211842223ea030c06111f507e616b81f88047008c47d435386a623ea1afc85111f50d5e38d88fa812b025447d4351966e23ea019c03311f50d3647088fa86832e9447d4337876a23ea0f3c1e711f50cae35988fa864b2a1c47d43038c1e23ea17ac34111f50b8643688fa85b7333c47d42d1956623ea166ca6711f5065e0cb88fa858717b447d42ab8a5e23ea153cab511f50a8e27388fa852f3e7447d406780ce23ea144cdb511f50a1e4b588fa84f31d0447d426792c623ea12ec9c511f5096e26a88fa842f085c47d4259917223ea12bc8db11f5095677088fa84a7389c47d42459a3e23ea120cdbb11f508fe43388fa847b298c47d422b95c223ea111ca8d11f5087652788fa80db01b447d41eb869a23ea037c06f11f5077e34f88fa835f0bd447d41ad848a23ea0d2c25711f5064e12d88fa83230d4447d4185879223ea0aec3cb11f505661e288fa82af0f5c7ac8ac9077206b2098c8fb078a2142087c575132e29a44578f9a82070a240ff40ff8dd209ac3168abd110a26b422d88910f421d0c4d788230002148c0878103055626e46c4803701fe21e41cc8dc70261040e135845b0456087439587f10206243c1888609020e10c2081c21d04d6116c115872b061604c41cc810318420cac599413186161f3c3f880170dbe182421880fb03520f4a087c26b0086226c5da85e9196a08ac43c832b063e1c9a05ac0b5030904264488743110a208c08386bf18f20dac1b68433052e1fc413380370e55038e31b89cf1575004e29480050df2223c50f8887132e22443a180c7122a15d458e80130eed02961b280050a520b0c0ae82b1170a221c11189b713ea0292043c981005300a447d408387922252034c42f0a0a12cc2ba840f0c42132c40b881d15f2208c4d78761113a27fc585867d061100f616888fa803b2534374862d04d6144c7c18885112227e44d68129003a00f4048890480b3021c47d403d9222140c21f843b10360a1a00ec50318a900365db8db88003000431686df1f0628141204001810600f402c85b90b6a0e941bb825500d20034000853904d61ba41cc80fd034a25a4071894d003a24cc1dc8ee5156e055200ec62d01063e0c44389b71122266401e85b90b6a00741bb8069001a04a413583cf13da07ac46b88fb116e0642071c0eb0551016612a800d007a000429c862d0dd220dc4d7805881070f74071893300d2003401e80010a7204a4135862d0dd209541bb801d07a20f3c37b88851122221c44689af133226dc3c4860b106e020c2cb81eb12e223ec34d88b906ae1f8455b40e384aa003401e81fd000214e4135862d06ee00741e68409063a0ab401a815901fa0a8c4f0406980d2244204ec43b09f102461b282e1043e0dc2034c00d00021384094826b0c5a1ba412a8f83110a22444d789f904821764170401f8842266c05784dc803b18b4374873f111a1bda000c06900020ddc12a826b0c5a1ba46388885135e27840d2888d0f12182c0068129007a22443d08bef003e1b04223849f0de2007200fc33714390006006862d04d604a403483770dd231c444887a1110a26bc12a89e1034a09042ec86df13f20e9415582ad065a0cdc27e83250e6a1dac3c7801f021e000404e899b0479021e2c08b58803f1ba4316826b00d231c444289af11221e84156832506ee09544f081a5066e1cd419688fb0556086c04382410bb2221c4cb83a5001a077c0848f890e5e09e400f8a5f12d225041538903078a296a043c62d04d60034094806906ee1ba463888910f4222343c48885135e182c12a89e1034a020c12085d9007a24a40ef8109010e2fbc15640878dd231c4446878911221e845f786c11a92021c0d74083879e0cd436082ad010e111c476801c80d30f74048895700d2003431686e90262243449786f7110e26dc04188fb04b2371445c894b01c62e8a098c957007a003411f854f0262255c21e803d095619740ab8471081a2534135862d0dd2142425983e30df6094c5248279110a221c4d6899704be35dc615413180d22442048c069122200f4034895707ba0b6c374862d0122140c37d8253110a1b7c4d68b57079a04c2048c3dd001a00f4034895705b61c7421e8291059a0244284894d01d60e0c1be825d00ba13741af84b10be217cc36a4091801a00f40fe826b0c5a0a4437486fb04a6221436f89ad07322d5c07e83cd02b21d740488192859b1c7432e8c9505990b6e006803d03fa1ba4316826b03be24fc486854f071a252c28486fb04a6221444386df135a265c1cc80fd02aa02bc071856311a5047e08f88fa83d718b41948b63055a26a44754131877207aa034c389026210f4034800d025209ac37489ad135e) (ReplayFast.packedGroup 6 0x16c4b4807f0a4e019403880431e76228c4cc874313ce0b8c6ba838b06461cd2038c06500fe016c4b480690b623e2c4a088bf11de19a40038e951222255c03888f50fb501c647787b30a4e076435a89e705c60f341808079067a01c407381070d961dc460289b710863b7c0bf40e78fa20f5203cc17505f6188417c810480cb01a42d88f8b128222fc03f805b12d21ad403c80e711de19a400380651d2a24443e087bf1326255c5b6899d113a279c1718e631dbe0f34180880d0f6e1f5407b833d0f62068c082ca8b124503de18080710d96041c1ea40e780f201a42d88f8b128222fc03f852700b625a4021863b116201d44888231187a1a9c3e0899313ce0b8c6ba868916da2274191838b02ed01fe38b839880f3016c4b480690b623e2c4a088bf0fb61f744c38bd700ca23bc021883f00ea30f4488406580b625a403488bf000e2d6c488405b80d222fc03c80751222016c03287db130e30f403f406580b6196c03c8075122201a445f87070a0616c474a89571c861c5c7c5894100ca01fe14488ee80cb0b8c4f3830103b2010c6ba8c3d0f822db409e838b0ee5016e32d8069117e1c1c2818e430e2e16c47c589410f6601944f382e300b601fc180833300861f0439a8b6d0715019632d807900ea01a42d88e9503ee390c38b87070a06255c18785dd1f16250435a87d90fb626bc4db8b791cc6235c730870d170619ec03288ef03220974129842f1c7501963ee8c050fb226bc03488bf00ca0a6c0ec865b0522010c77380f7027a02bc1458aad016703f4577407f8f66196c03c8075122201a42d88e9503ee22fc4ab8e430e2e3e2c4a086b513ce0b8c180805b008635d446a8cff0dc20dc410d89c880b701a445f80791c861c5c17189e7060216c47c586b511de0cf411182a300fe016a03cc069117e390c38b81d90cb61c1c28185b11d2a255c7c5894100f224440fb80b301ce279c17183cd020a077417d819905f2163c4918a190746235c68087ba820b0f34180832f11de1ee44c98823113a3a443d88e531246041454540e78fb61f744c389b7180a1ea47318e911df6383440340b383b222c419486db0fb631040598987136e036e70684a480f3076400388ef008622c41948c5d0fba072407e8c0517ae248c6d28ee680d301a432d807912661c0c3838a511a9e269403a4079969201a606d814b00d20d9400280db0cd21ad44b48a1b129a039c4998f151ee605f40bd80791466140c2ba894112ae103c25984cb13d2205a073c0db0cd20dbc1f380e681b7036c3338bb88217042c15040db80d2036c38b8719126625a44a088ef02e606d448841738c76270c1188d3902ea1efc4c986a7129a1cfc3ee889d0d12063c6f18173079e05de7318a2c82e7270c4c987dd11560fb446b81bf01ca16145f240db934625a447789411a72062a034c0690e2e268a034c0690c9e036c49980e7000e00c2073cd4f0e0d036e0b9806981b61ad40738969124623bc0038669005a353c50d84e1129a10f40348941028f015c53240e792460f5c38c8ac902322c6420481470e09036e14886b501b624440188f1501cd036e4918969034a1d3c0bb818b01b625020d2c23106de188c2e887191a9e2d440ba868903e62a6c0d285670aea15e42b5836706d2253446b899513de085c7b041f386de1c646a7840d040a07cc2b385750af2253473688d683e70da41b386e10e321ad478a8b510d120dbc6a78231000a188c38788971146228441189af133227e450f8e5906f213140f980af10fe26544a6844d1026103c26389570942162c2d342058e32188c1b78d4f046217440d241f38d6a3e2c047894112ae10bc1848586834b0dc44c9889d0e1e159c2ba8a8f1299062e4da894c82ef2e744ab40db8c5e036c4b440e78e0a26d42a9853f0e06253430d894112ae01d4073896880cb01944e4414f9f122f62001c22906520dc43df89930e7e1f7400182ae82633a4423240f78c5e37ea06dc23101b5039e11680db82ee21543c5884d1046103c2178f770a0e12cc4ff855108a2167c60d40d79266035c4d588ef12d208c406d874f1f160d8445f894d0a76031c2ba85b712ad036e4b689410462036c45f89b5173a25344ab880b0aea12cc60d40db8462149c02187d303e6235a06bcb49126502263eb8887136e1c3c2bc8952809b0134204407b8462089c11c85d10c3e001437b8885135e22444cc836910fe1cac3d9886b0f2201ec1f5814f1d6e0224755407b964a09cc303407585ae039c06b82d7040a056416d807b19ae040c4a680af00ea229c15c821b01b622cc5d8881d133a05dc0b9848f1179036e03d82050572086c08180db00ea035c4a687030cce195415988bc81af01ec102815905b60b5c15c823f034a22ec06b800a80f701ec24d896880f701ec00380f680f7001c06d82050e0a04a40ac82db0206253416b80750aae04a4381865500f6335c0c5892281ef036c46082050206036c4a68075066e23bc46b8bcf128101a6375806881cf039c06b800b035a0e9206dc10301ee16c449980db1246029e0ac82db05ae0ae40d280a7001503de71480db026224cc018c0311245036e16b80db01460b6c55b88be81b7036c07b81a5074b028c1bf40db8206253400b893301b60cae11f896881b701d400b82d701b60cac2ba8f150d6a1c9415c821b1e2e29540c5432b80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x37c52240378d6a004c02d897312220054294803d016a22443a1888f143e01944a6803701fa019c084893280cf02a446b815d04ae019c1a2800a806f24444a688070eca001c47781391f3204f40578043006e250468682c50b5e235c069856704ae026c13a84de816b001c039c7d711dd019602d8973002a004c488800711de239c44389b71cc500f602d89730026244400388ef007a25a4473889113322d8c49980651262235a032c01500b625cc0098911000e23bc5bf88e6807b016c0098911000e23bc4b98b2911cd00560098911000e23bc01e805b12e6239c05a889113322d8c499871d17a2248c0818887136e1e843a1807311ae04fc00a85730e261a544b4814b1282190c021813d176a2d3200ac05b12e6004c488800711de01cc46b88e711221d0c01e80b513322d8c499871d17a2248c0818dcd0f42005434a868d12d2052c4a0864300862e4c65a80b11329005609f80131222001c477803d00b625cc47380b5112226645b189330e3a2f444918103110e26dc53487a10e8601cc46b87130ace00544b4814b1282010c5c9813d015e052c4a0871d00b625cc00388ef0552255c083892307061dd410d82491e22242c26f831d0be2019209fc05b12e6004c488800711de02d44738891110e26dc534874300e6235c01e86830e26159c2b98877002b12f431c822d1b1a34242f78807081a13fc0fd89570a2e373400a8d8101622e4a084c15907020ae407980df035a002a081c05b12e61ba444887a1110a26bc4d681290d6a145c29588811602052c316826b12d20b9467640ff85e2255a05ac0131222040c01e40738026244401e805b12e6001c477858101e2239c4488999109e24cc5b1825509be0d441c6403d80b625cc0098911000e23bc4a680170a4624cc38e88e7110a22444d687430f4216a401e88d7175a30ec5e5892300e603dc3218043172604f405a810701fe0dac65a8263056a090207fc00711de010c02d89730c86239c447878b110e26dc291872b0fe210d44c1845512d210342648647139a17d207bc01712661c7461d807300b625cc47385230212160c6c8407380b625cc00b893301fe008a01ec0131222001c477805b12e6239c443899711221d0c44289af0a4603042bd8563172a04fc26684d312ae250401a86d9081a14d4255835908f618b432e826512d1004e02d8973000a03dc01e8ed10df2235c44889f90e861ea4009893311c6001402d89730df2221c4db889113f201ca009c05b12e603dc002803d0df222444fc87a9111e287c44389b70e86266435a817d002625344778ae705c601e44688969018605fc0c5c427054505fe7488e0d02fd05f601e80f700b625cc35a80050df22244443888f133227e43a189b7143e05844998ae705c60c8c1998c3d0e6a204c5ec81a9035634c20b0c7a91da2235c03780c300e7036c011406f80e60de201ec0f700b625cc01e894d002e031c499806f11de239c448888713f225745a088d700e708a4011406f807a253400b89330e3a016c4b9800502c225a4039894102fa261c44383f10c3e2ba4423806f12ad05f600b893306b6031c0b94161807a253400b8933029b1c741ad81058cbe00fa037c161124500fe2548b2e807b00fc499803d017e0ba446b403d820a00f40378969029a250407b85db11de197c697410580de21da031c35b0cbe3d34031403f807a01bc4b4814d128203dc02d8973000a2b9c37c832f064222444cc89f90e860fb477d803f167606dc722403f80b625cc00286f911221d0c08281b2807b01bc4b4814d128203dc02d8973000a1ad401e893315ce1be444889990e860fb401f8105815e02fc46b8581088100f60378969053605344a080f70e3a0e1401188d7017e04144cd83791246086c1eb821103fe0dec01e81ae820b016c4b980050f82261c5b6888717260c9c12e88ee80df05344a080f700b625cc00285dd0abe22444fc806f12661c740b28385020a05de01188d6820b02fc082406f829a016c4b980051282157c44889990c6e03dc57383ed1dba016c4b980050abe22443a186b5007e02bc05f88d70b02168c5f281e503ea00f4037825a807f0c045c9813f036600fc0ed41738e3a04120a6c41d0a82074a0a5c5410956130c5cc843d0d32288a07bc05b12e604a429485170a4622044ab894d173203dc03dc12900b625cc44085290a46253428b895714e601ec4b4410592d232041a9407b80b625cc30f80050d6a013c37b89a7130a235c4488887043227e44db893306f23b7c03d40f78252016c4b988810a52148c4a68503015e02fc46b8581083a1362073c0750652288203cc9870f52261c4db87f71e7501c6063857b09a627c46324069924623bc7b1894080b701c402d89330e3201a445f8b4912d201e4167894d0a42103c073861b0cd2193c47785d100862b14488807516d208b4368895681cf016c5a3893280f3016c49987190e06016c499871900f228c44a68575169225a403488bf00e219a44778ac5122201d434a822d1bb202bc06080d79e36235a03cc05b126601a4038871900f22534381833b11de0a1406b807f97a2244203cc95700e201a445f852700b624cc5a48969087e1c6425e8575081e12cc2ab84cb1ee21c2440e88ef0c9e1d84021842f130501c602d89330e322504333870280cb053436a405b80d216c445f8f8b1282) (ReplayFast.packedGroup 6 0x221c4db8aa3004500fe02d8973002a004c0ec81cf11ae24cc4738887006e244401e869508be213c4a6403d804624ca01bc8e7110e26dc44889f902c1005602d8973002600544b4803f11de18e44738891110e27e45348037126600f448882310e720de434a80bf02ed00f602d89730026005401f88ef006e24cc38e88e7110e265c44887a1110a26bc4d689690c7200f42b38067129a148c3da8395128202a446b80630892248c4ab80cb15d1019e2bf803c80c71c745e8403d80b625cc0098015007e23bc01b89330e3a239c447878b11221e843a189f9110a26b44b48639037e04a435a806311ae07040e58067129a0bac4a08881008601344ab8071020e00f40b8813a80e324cc0df811f00fe309a01ec7430162072c0e087a114ea041c09d816f02da02f40408e87007a08b4096831080cf016c4b98013002a00fc477803712661c744738887132e25a40df857b08920e546c8406380b625cc0098015007e23bc01b82e9126500de4738969037e073401b8062807f00544b48013037e016c4b980071222001401f8933039a00dc03186f9026a01ea031c8d7002e253444389b715462f9410b85a3032e3d5201fc007122200544b48013037e016c4b983e70e3a00fc491806705be018c21f84ab049625340c685cb1b2201962c4806480cf001c488803f12460d941ad805b12e6001400a896900260f3403389410abe221444889ad13f20e5c095817280cf0f3401f892306b61c740038911002606fc255866b0da61804125894d15d2272c4ab406382522504440816506f500fe1ad871d002606fc64b4015825200fc4a6814b00e2248c042893300c60214499871d00e2248c00981bf00b625cc473889113f2019c46b8015122202fc47f83d704210056094805b12e600fc4a6814b1102250402188e711221d0c00981bf002a0214499871d0c86223c3c5804d12ae019c46b80b1039607043d089f900e2047c03f8831007902c6058810080ff24cc38e8923063e1cd43b3807e80cf016c4b98013037e005401f894d029625040948881010a24cc38e80430c86239c447878b009a255c37388910f421d0c4fc8885104605ac49889110046019c4ea822902561b8416c819f09dd021602d8973007e253400a8013039a235c04288ef11ce22444fc842709be02d605780ef01e2037448886030015021600981cd11ae016c4b98071124604a401f894d0296220400a86b5000e244400286f9112227e405a821b04860de46cc80af0a5a137c2068084816b197c01f8375129902160948881000e244400286f9111e1e2c44389b7110a07140ea894112ae10e4553862b085e04dc22a812f044901c6094805b12e600fc4a6814b1102250400986e900e224cc0ea81c5039a1be446b8885112226b44fc808511de001c32f8b31122230944cd821b02560bdc7a5408592e61ba449986f9112227e43218bf112223b8c0b1821f1c8a0f3c149407180b625cc094803f129a052c4408941002a004c0df871d029a23bc47380430c86223c3c5804d12ae3d8c323828e809b14b40fd85cf081a0fea01fc05b12e6004c00b8523126600fc0e081cb018215ec02680851222257414f80a10ee2186c321862b11de02d4491836518ca01c447287bf1326103420886dd096a227415187130d061a342ff8995145a086c164826d0eb1013601f801712661c7400a8013037e016c4b989411b2212ac32e84490b96205c4cb85891046221c07d87d712460134477403f802e24cc38e8015002606fc02d897311ae00fc4a08d91015212ac32e89110b96031c2c480651246013447788e7131201ba026c35b009a211a032c15f18c900fe46b80171266016c4b98129087e01944888005018e019c4c38887064e00fa05ac35b11f9019e4cd806f1246018e47783d700c500fe21f801712661c7425e8015002606fc094805b0c8e12a401f85cf0b962c642cb855880cb005c4988932802b004c2b3803712660054488857f129a019c032808580b625cc00388ef0c86010c29188e7110e265c0628cdb110a26bc44880130d6a07040e58449018200f426686d90dba02141668eb7067d02163a1804302760c7c2578f9080cf019c02d89730afe2534009803712660054488800711de239c443871d128202a404288d70d062cd2033c57f129a016c4b98013006e24cc00a8911000e23bc4738887132e1c7458c8067128212ac05488d70892255c29a87ec8153001c477871d00b625cc5d68bcb01ee248a033c013006e24cc58c8199063a016c4b9857f129a148c2b380151222001c47788e7110e265c66d8891018a010c321803d039601962c188d6807b1e8400388ef055a3a1c6858922806f005c0e684991299005602d897307ce06342bf894c802700dc009891100ca253402d8973002a02d444389b714d2001c477803d12d218e43448d850cfa10342b3857917fe137a01ec05b12e600f400a85290026244400388ef059a019c3f4862d02ba198a032c05b12e6004c4888015007a02d444389b7002e24cc2ba867d065500de35a805b12e6004c48880150a5200f405a888f143e221c4db899711221e843a1800711de019401b85a90aea16bc66d899501521a5c38540a98aea14a431c83950442075a033c03d0536004c488805b12e6005405a88910e86001c477806706ae002c1538179015e1974773894080cf)) (q (ReplayFast.packedGroup 6 0x33405f894d117e26d42a58a51144a25040478957085e09a401d83351aca3bac1f9819d167500ee02d8971126611a41ff850d1cae2d7a018c0071222016c2b78970804325cc02d8971000e24445b08007122225cc02d8971004200c449980150fb6244c1cc403182d60a4405589c6804325cc0b58291007600c4010805b07ce1c942bf403b800e24444b9805b12e205ac148803b0b62005458f87db1dd60f341d183a1022a0c4c0b4403b800e24444a6893308d23a3c6008141117d00860b58291004200c649980ab006d008602d83e70e4a00662a18d7a802b261c1df4009800e24443eb8891110e27e44db8785000e24443eb8971110e26dc02789690e1e159c2bc8653002622fc2a28d7a800f001c47780150fae22444cc8031003224cc0048923004222fc0098a0312e1002601880191266005400388ef0fae221c4db8891133200244668971002622fc4f6894d01d6233c12c40198062005400388ef0fae221c0048019117e00ec039894d0a4615ec060806a80e7001c477801500121f5c44389b7003222fc0098971007624b40ef8b768077005400388ef003222fc00989710fae221c4db8009125a303a00cc3b9003100c610388d7002a001c47787d7001222fc0098971015a24cc00b894d131a0a5a00cca5b0013005400388ef0fae221c4b487ff0146002405c894c8013001c4778969002a18e43eb888700622504207851f0076006449987ff1612002446b403b94d2265c2ba810f099608cc13e4019802a001c477807b002a00ec4b884bd12d200640538bcb0c29006600a8971000e23bc03a80188077005400388ef002622fc075818101120e02018c015000e23bc4b48031007601ca056c015000e23bc427807b818a253203ac015000e23bc339897080e724cc0ac807306be253400a800711de1f5c44389b7117e004c4b88023017a235a039c0a700e600545e5815900f601d4079842309bd01ee00a8341117e004c30a897080eb01cc00a800711de1f5c4438a6902b218e40058a5301be22fc1c184df0026086c20688df12e101ce2b38015000e23bc3eb8887136e01cc0ac80d080e730fc4b8403192d200c403a894d00e6221c4db807b001227b446b4009802e22fc00481f10137160c5f2407b80ea253444c8073800e01cc00a403192d2001c4778075129a005c01888be80eb001c4778015097a01d445f801312e201ec339801880f7005403a88bf002625c400388ef066a12f431c87d71122221c44689990f4229a43c48a0311ae095c4f283030016086c04d807b055d01d62a48015000e23bc31c802112463e0c44389b701d63492018c0150042248c31c8b291f05005600388ef12e6016c03a8971002a22fc06e8933006202b44b480cb1b922162065c00711de25cc03a80ad12d208b400a88bf01ba24cc02d8971128228341cc89b507262532056c973002a22fc06e8933000e23bc018805b12e229444638941163e2534135864100ea0cb434980ad1f1a235c2bd86810696228c44e87a115f20ab46b38d490896113c18a401592e604a400a80d312d2032c2d880cb06ee235c03a8543000e23bc02d897114061f6c4db86810ace35ea034c05b12ae10e403489ea8197001c499846901961c144e389570a9a055c03440d3802a25cc03a800711de016c4b8832d045a034c2348705059e15344a6894115d6215c3d08ce081a725cc02d8971000e23bc31a8075045a005419687ff0fb61e644398eeb07e6280c39488c2802b04a44b9805b12e2001c47780d3126616c406b88d701ce00544b440e781e201d400388ef00b625c419681491282190434988b11bbe31da06bc0d31266001c47780e712e5034e06b897300b625c403a80ed12d21a4c3cf8f33113a250457c8a3d0cc2034c62d40ed81ae25cc00388ef00ea016c4b885790f3e0a6448f889d128226fc51e80d30d8a050c4a640d792e601d400388ef00b625c419688d7078e03b44b4822d0c6a1a4406b80f119ae25341bf821314da250422f82b316e221cc678846081bb03dc06e820681ef31444d140dd80ea001c477805b12e20cb4349879f113a227c51e878901ba25a4528894101df190463b40dd80ea001c477805b12e20cb431a86c5070e21644a040d380ea016c4b88693000e23bc224895701963ccc4a08d2d14aa1b144b440cb98a22da2062c7d7110e032c4b4823f01a622fc00989710d260ee407680c481a70ee452d40cb8fae2ca40ac80cb12e20346009835f117d032e3eb8b29110e1a3c01180c5966a235a00cc22d0c721a4419684cf0cee21d435e87d70d2208b444888870f4229a400c8d891b1a35344388276817b1a3c52c40ab87ae3d645648313076e02ac0b440b1933609ac1aa40a9892e149422c40918dca18943d340859ad615f2040c78303ba1cd2008c22911fe27545b182af00220da409980d080ff0a6c523407b8c7e1a3c3618d4d15b6237a038c189022d014e66f8aab1c5e014c4034067868e1be201fc1a70ac900063728f89000209ac657886b01222c9433f8390806f313c02d830f13d5005634782448027004c00a81d91266016c4b9806711de00dc48881cf11ae0f1c01f80ed12d1019e01f8969002600540e788d703b224cc02d8973000e2444747894d03160294031c2d5124500fe0098015039e235c0ec893300b625cc294803f11de001c48880050df2) (q (ReplayFast.packedGroup 6 0xde440386e10ed221fc38682351df600e434182e1038204ec04c8110807f002400c88bf002625c40088973000e24444778923004e25a4332803f11ae02fc022893300921894176829f1122221c4a689f9136e1084386882906f1011646b88bf004e25a40038911002e253402289f701220182022c21b049e0cc47d9403f802225cc00c88bf002625c40138969006624cc00b82cb129900ce004806311dd009e00384d1122100660088973000e244400488ef1246001410a80270a9e015c00c8969009e235c0f8824d1d86039461b894d055614240334019801223bc01380191245009e0138007122200444b98923001223bc10a80051282144c37c8b8518b2221444888870dbe0d9c2b38823135e27e44db803312d2011402a842f026e06f46b5811a8067001c488804f1542320446b894d03e203945f24027800e24440088973124600244778215000a02bc01989410a261be444389b7004e25a40278aa311ae07c45f2856717c1009e0038911000a00444b98923001223bc10a80331282144c37c8887136e221441180af008a10bc09b8027129a27fc63c8aab007d009e2a28026806702bc491800911de153c0134019842a13842a7805706ba253a008c00911de248c00888bf0aa2006405780279e921d7c0ad815500a22c9a00cc00911de23dc4b4802700b625c4347800712223c2c11b800911de248c47b8969004e174402d89710c3a0854270843d000e3d2411e875f00662504617894d114a002c3798145003100ce2a8866d028d009e2a88a808033012c0748072802300244778923000e24440948011126616c416785431c622a043838e65128210ec30d877b12d205d401380190a2a255c3b18ddd024216d466a805f042e002a013c129002224cc2d88543001223bc383861b1cca25a43bd8a810ba200860578f2c8033001c48880190ba2150c383861b059e1c3444b889d040628f44ab85e71bba10342da84be80331b8410483728023002402d897111de001c4888c510e2a0b3c3558969129a2504063829c8013001c48880090042004445f801312e2006434980330e1a228c4cc89f90f5e25d45b18d750912071418280808033004c4b8800712222d8446b807511ae001c488801312e2005c4a68033004e261c44387d7003225ca03ac0071222004c4b88017129a00cc01380b500da1f7450487d706da25ca036c017129a02d4013801312e20cd41f981bf17c900ce19a89e70fb6261c4db8c3d1c5e3982013c0170b0a2532008c0210012248c008807512d200cc528894107ce001c6a78a250e0a235c03686b505221c940f88077004e085c00581151549009e0f8800712220a4400280e11de6056c07e811d12ae009c217894d0a0e31e4416882513f226dc029403391ae01b4003891107ce00144b98c711122221c4fc89b700a62534072807b03261ad41488007122200cc029894c80f7235c10b8945001501d601089230012004403680070ade2442039cd4f02b501b60948007122225c402d89730fae224444389f914d226dc0368969046218e47578edf06f20dc4262836706d2083a036c8d712e201744a0806f129a03942d182171a1e002c0368787050d01be4b8805b12e6001c48883170a3e1e9202ec9710536001c488805b12e609e40d8894d062e1e9428482170752255a008c00712220084004832900ba25c402d89730fae22444438347133227e43d089b7129a2754551836712d21c3400886830c8606c44a0405d800e2444194812907ce1ad43d5856f0d2625cc4b48d4f0e0a0174392880111461c3202ec63f0c820eb44b940218012248c4998021000e24444b988d7006e22fc0f7806b129a017403786b50f56102c1a6406f91ae25c44798167163101ae3eb8887136e22444fc800712220d1c02982d112e101760f7800712221f5c44889f900de02bc4438a6905220df42c0854500fa13642268119081a009c4b486391bed009e2a2858109b2009c5cf805d0b36024c2e3403791ae001c4888973002625c43d58022804324cc00488d71246001c488805b12e2008445f803704a211a42a68543069a25044a6832d1bd900de003891100b625c445f856f12d2248c00488d705223a3c4a68037077a3d641eb8313024e109c0c183b68077016c4b886930045008646b89330046016c4b88693004211a4386805b12e2001c44e889f147a1e2401d894114a2154c0fc8b7080770cb434980ee8043016c4b887050e0626d45f385510c3625344a08575092e0d2a004c00912e6016c4b88007122200140188969004215e42bd894d0a86094419a8075002a1f6c42d879910e6359477583f31406067445f8073167500860048973006225a402d897100d6186c3148641128201d401080370e221c1c52a894d113a00ec28189570966205203ac05b12e219044a0861b000e244400a87db12261534383406b801225cc018896900b625c40038911000a01ac01083e7066a00543ed885b0f3221cc6b28eeb07e6280c0ce88bf1676353c039ca51060e0c2c5128941055a1b04223860a804300244b9805b12e21a4c491802106f624ca035c00912e6248c01080071222016c4b887111146227c4cc89f90f1200ec035893311fe0dea035c3351dd60fcc3b386bd0616285201dc89d0ff6228c4cc8897135e00244b98923004200c44b4805b12e2001c4888005015e) (ReplayFast.packedGroup 6 0x61c3908885046e26b4016402f800e2444002803312e200bc30a8968805f00cc4b88007122200ac094800906ca00142ee800f008e00fc02b804b128218f437b8985110e02bc4db804d129a0144499802f0ace0a0a028c009000e2444002863d0dee0bfc46683d111ae0bbc02c404d800e24440048365130a001437b889113f20dc400d8885135a02bc1488347019a02ec46b823b0416083400580b305a5011e1488971001e17740038911005600241b280050a06153c2a285390df22e144a0894d12ae22144488887111a18f40438347019e02ec4d689af133226dc3c48ee3126608ec0858e2f1556289c106847f16fa28b40dc886f153e022c6c3403f806625c40078007122200241b2803f0c7a38e44c2403f806625c40078007122200ac0048365128200fc49982c7024602bc07e8b8511160f345c6896717b900fe4a08971001e00fc4b3894d008e255c024c071084a200a023c007122200241b280050a1225ec5c2806711ae02bc5f2856715e900fe4b8800f000e24440048365000a29044b38625110a23344a68985135a235c1a380af0fd609e410e821702a60bd4089800a801f17740158009000e244400281f103fa1d7c46b8933119a290437b86f90c9a09fc31e85031282003c02b8a43129a10844a485bb08f500ce0158007122200cc0f888d7009e25a40f48349020900ce015803300ae153c255873d090e173a019c007122200ac00483650066140c2a28539129a255c56888d7007e0d3c499403f800e1e94488403392821ad40158033126601bc5c5894c8073001c4888009133602bc002804f03c2235c5f285670b02038c4a6403380560024003891106b610241e68033000e2444004899b015e2bb454440338f7226b441980fd04022a22016c1ef0012001c4888083079a20bc0a88261045630da015c00712220c5c4a68007122200ac02788d7005a1ef44a0402d800e027c488402b800e24440048365000a25a401686f905622244443899913f226dc1b8821b005625c418b894d006624cc098865f04cd00ce4b48007122200240158317129a0d94002802d0df222444fc8371043625c432f8b850036221c4db8885135a0d6c15e826104be036c133402b800e24444b4802d000a1be444389b70de61ad4205802b126600bc2bc84c0805f1c4434981e6805b146c2928019129900ae4b48007122200146c9894d153a004200cc9671281004600389110012001437c82b11122221c4cc89b7122e289c6f18e348013001c4888005002200ac4a6810d001223bc00c89330056253400b88bf0022001c02d8d4f12e21c9473287030b6625a2015c0110032001c488800911de0014015802d12e6016c71889710e4a1c0c4a089b50e2a1c145158a310c3622fc4b4850312ae1ea403c842f0fee216c6918657100d00b60158011000e244400488ef1246001401c88bf005a143c2e28007122200644998923001223bc0158039117e00b401984e10872011c4b48aa701aa00bc4b88091007d00be00488ef1246197c01782dc807f0c9401f4047800e24440088033013e2502019c00911de248c0158039117e001c488801100ae03e40198ed512d2221c02789b711ae2a8c0728095007f08f40054039800e244400c89330022002400280130a5225c437c8887136e273c7178046805700440038911001223bc4918005130e221c0158941006622fc7188ecf12e500ce01680331c6225ca019c0050ac100ae4c38887002200244778923000e2444002802b117e00b4286803312e2016c37c89728067004400c80071222001435a83ab0e4a26d44b9402b8022006449980071222264c44e8e63130e221c3ee87c1143e0014009852712e21c9417189e70df2125c39983a716f9006601980110012248c477802b117e004c4b8803f1282125c2938019000e24444a68575018e123c5cd8dbf12d221044398e65058a2b2c6cd85a7073e155c46b81c70c4e13841ce8595048e2dca019c01912460024477803305021e041d84033897a00cc0088009124623bc01588bf002625c401f8941092e149c00c8007122200140248e9512ae10bc69183d9145200e46638f3305320e3a019c0110012248c477802b117e004c4b8803f1282125c29387fb108600cc16288d6809300fc4a080190022002449188ef005622fc00989710ef63ccc6634045858a2de4420403f80320044004892311de00ac45f8007122238c46f840198022002449188ef005622fc0098971000e24440028973081614a437c8ed1110e235c4db8f53125a0612008c007122200444b98019117e004c4b8803f09a225a201fc0071222006445f801112e6001401f88810df222444fc87a9110e265c00485dd008a253417e8cd3032a2d02022c04511ae00fc00488ef124616040248aa7087214b46bd4049808a235c2ee8009003222fc0098971000e2444002801112e600fc44086f9110e26dc717889113f222144118941009a01241bc404d91ae160425e80071222001405782a912ae10bc042870e809316040098971000e244400289730df2221c4db8e2f112227e43d4888f0f161d0c44288230c7a2e1462c86e106ce1c343498099004608ec4ab87211df600e40df804c808b002400c88bf002625c40038911000a00444b9803f11021be444389b71c5e22444fc87a90e862214411894111de02fc7668b8518b2)))) (q (q (ReplayFast.packedGroup 6 0x25cc02d8971000e2444499801511de38c43838e6512821dec4b484970a4e3ca40ba8176802b001c488800112e600344a6800300120a4400f8969002a0094010843d19323db42b380af12390086003891100120d9400dc9f7127a0aea00ac011000225cc001801f12d2001c4888933117e016c4b88941092e149c02288d7002a27ac2168757004500560038911000225cc006894d0022000c02d89711282125c45f8527008a235c0218291003e25a4004838900d224cc21d803b024a06ec2068592800700344a6801b000225cc73288ef002a235c0088007122200241b28013004224cc00183ba80432504003891101ca00044b98e6511de002450d81ef16ce056c01a8dbd00450056008800d129a00044b9805b12e200240038911002600544a087db0f8e1e6443984971226286c5b3826b195e03d471986e30119006e4b4801b11de007e000803112e5006e008800112e600344a6805b12e2001c488800906ca26d453585d10d1e1c944cf802311ae15e438888a313f200844cd4011801a2534000897300b625c4003891100120d942a1801108d2006c46b801f1326266c1b880b7004e1f6c4db80151c5e3b3447788071cca06844b44027801200044b9805b12e2001c488801f1326289c32288a3051a25a473288ef066a1d9c50a83f2803f1f7444e8644803700044b98007122200344a6854300b625c4004858100b200644c9899b015e136a00cc89d12590046006894d00020b3c4b9400d801a22fc00089730022154412880071222004400688bf000225cc02d8971001200743ed801b144e00640e183d107c90076000897300b625c4003891100120d944c389b70686266c1b88cdf155638bc47780cf132a089c47b89688037235c0038911117e00243ed87c7003600741e8819b1065006e0f8800112e6016c4b883f30662006a00ec00112e6016c4b880090fb6289c43988bf11ae07c419c82b70d861a4c00dc217186e026a00cc68513820742008c00d117e00044b9805b12e2001c48880111282004c4b4868f02ea15bc35388ef04360b9c78181eb0e49004e0008a5112e50046000897300b615d40038911001a22fc4b88009091e14644b4891d0142033446b801111de004c49987250686271c3ed814f0c31004e2ba800112e6016c4b88497000e244400688bf0012247406688d7002223bc1a58022802300044b9805b12e2123c4b484970a3215d40038911000a1c542b48b1f0e4a255c0f7842f09ca1a8c388840d0d061a4c161400d801e005c000897308d2001c48880c700b625c40048c65001a1c54355896912821a3c290840f008100360048007122231943df899d0e7e1f044df87b90022235c00b8933187600044b98469018e016c4b888ef001a25a43478b110462339424889410ace284c2a6895700ca1722006c8ef135a30ec000897300b625c40048389000e2444064839b04d603d41e686b901fa041c00689570b2e339c29b809c8023001c48880090af62bdc632400f800e3a3c488400b802e24cc0008973000e24447478b148003000445f801312e2009c00088bf0012001c48883650016031c2918b84801725a4008894d000200240038911071200140058987110e07b437b86f911de186c440824f14e1002e003891112d200444a6800f000222fc00486f306ca00141b8899b0f52006c05780bf11ae16041548957020e145c37c8885112226b44cc82d3041a08ec036800a802325340078001117e004c4b88009000e24443498011133602bc05f88d70b020aa43778956802300040038911000a264c4c3889d110e1c4437c85670a0625dc440400f800222fc0048007122214a41b28b85000222fc00480071222004c2948971017e235c05280110079002e01b89328003001c488800b11de00241c481ed112227e44e189691916221c4db8001129a014c18b868511ae07c4035893300de01744a04001800e244400588ef00120e240f6889113f2270c4b480011282152400f4001800e244400588ef00120e240f6889113f2270c4b484bd06ca0dc410f821b19161e8444289af135a04a40028643001e25c403f80b1000200743c9400f801623bc32184bd000e2444004838903da22444fc899b015e0d941b8821f045e270c4b4888f0f16221c4db87a1110a26b40948005002a38bc46b8355052a003c73183190151003e2a2858106c5002e0038911000a00b44b4800b001e253401486f70c7a0062014c007122200241b2889113f2002c35a802d12d2011c007894d12b6221a007c02d12d2002c35a802f0de61c840078009000e24441b280870052142428f834712ae25045208048801700b44b4802f000e2444015800512e21c7449980330df2140c005894d00de250402b841f0e79002e015802f12e2001c488800500661bdc01689690cbe052c01c894101b203a4315800b048609ec50086c9057900e60158971000e244400280330df200b44b4814b1282144c07f4033805a25a44b8865f000e244400483650ab900b600389110056001402788d703e200b44a086370dee22444fc8038805b00ac00480071222013c46b81f1000a015c2a7802d12e219ac04b80330dee1be430f843712ae14244a680e50b022f9411b8695176500ce1b28005110a22444d689f906e2266c4e8821b015e064415f402d800e2444017804f11ae1bcc00286b509da) (ReplayFast.packedGroup 4 0x264c44e8c06802300344a68005000225cc02d800b175d003600280071222000c000897300b625c40048365001a250431989690022086c127837113260062008c003000225cc02d8971001a250431989690c4e17ec00089730006016c4b8800d128218cc604400d800225cc7188005800e2444001800112e6016c4b8800906ca23bc31a86410c5225a44a0801b000600044b9805b12e223bc32089410c5218d44b480090c36297421b895703c6001c4888365000a25340068701002211a42d88335002e0d0c3ed87c70f320fcc513802702160b4c0df88eb11ae03f4152821b045217ec10b845d186e054a008c007122200246fe8013117d003600089730012001c4888ba70aa637f445f4003800225cc006894d0022000c28185470a9614c44a088bf12ae10e400a8009020e00044b9805b12e2001c48880210f52007a010c107092e0d943dc87c1132626b45b68a1f113a0b4c61186cb1c5e398c18383a71459007e000897300b6001c4888b6712e200241b2837116420b4c3e389b71c5e39847c4831b11dd0056004800d129a00044b980030a9622fc29889570022016c4b885471282140c0038911000a10bc13887cb10be1f0413786571a46266c3d480c31329000e008800112e6016c00183e70e4a1c12001c00d129a004400188bf0002)) (q (ReplayFast.packedGroup 2 0xbcc0914015800225cc002800300b625c4005801112d218cc4a080131e0600344a6861b000e24440048365126605ec41c81ea801700344a68005000600044b9805b12e2187431389691282002c45f85531cc9003e45f85b1001e15342348708802700044b9805b12e200444b48007122200241b2821b06e2) (q (ReplayFast.packedGroup 1 0x25a43198941001e000c000897300b625c4005801112d218cc4a08013001a25340028007122200241738f0305820c34130801507ce1c9400e875f0f8e) (ReplayFast.packedGroup 0 0x112e6016c4b880030c3600344a6800b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1809668 : (runProg 6 (evenMask 217) (s1809668,get4 s1809668 0) p1809668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h58 h63 h64 h92 h93 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u62 := (R (R (R Z4167 u63 63) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s1809668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3660,(R u1 Z5 1),(R u1 Z5 1)⟩,Z805,(R Z1653 u92 92),Z2594⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,Z952,(R u102 (R u101 Z1932 101) 102),(R Z2722 u61 61)⟩,⟨⟨Z497,Z4022,Z497,Z497⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨Z682,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2368,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,Z868,Z1752,Z2650⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,Z986,(R (R Z2034 u38 38) u39 39),(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z535,Z4047,Z535,Z535⟩,Z1184,Z2238,(R (R Z3312 u126 126) u127 127)⟩,⟨(R u7 Z719 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2439,Z3515⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,Z892,Z1819,Z2666⟩,⟨⟨Z453,Z3960,Z453,Z453⟩,(R Z1020 u92 92),Z2126,(R Z2884 u64 64)⟩,⟨⟨Z574,(R (R Z4113 u63 63) u127 127),Z574,Z574⟩,Z1209,Z2260,Z3337⟩,⟨Z759,(R u93 Z1532 93),Z2479,Z3569⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3792,(R Z192 u67 67),(R Z192 u67 67)⟩,Z917,Z1852,Z2687⟩,⟨⟨Z477,Z3987,Z477,Z477⟩,(R Z1097 u30 30),Z2170,(R u57 Z2928 57)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z4152 u63 63) u127 127),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1229,(R u37 Z2291 37),Z3401⟩,⟨Z785,(R u93 Z1590 93),Z2553,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R Z1657 u92 92),Z2618⟩,⟨⟨(R u7 Z342 7),Z3860,(R u7 Z342 7),(R u7 Z342 7)⟩,Z961,(R u102 (R u101 Z1937 101) 102),(R u62 Z2758 62)⟩,⟨⟨Z509,Z4028,Z509,Z509⟩,(R u7 Z1148 7),Z2226,(R (R Z3103 u92 92) u123 123)⟩,⟨Z693,Z1341,Z2382,Z3483⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,Z875,(R u102 Z1756 102),Z2654⟩,⟨⟨(R u65 Z418 65),Z3940,(R u65 Z418 65),(R u65 Z418 65)⟩,Z993,(R u102 Z2051 102),(R (R Z2830 u39 39) u63 63)⟩,⟨⟨Z546,Z4071,Z546,Z546⟩,Z1193,Z2242,Z3318⟩,⟨(R u7 Z725 7),(R (R Z1393 u89 89) u123 123),(R Z2458 u64 64),Z3528⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,Z899,Z1830,Z2675⟩,⟨⟨Z457,Z3965,Z457,Z457⟩,Z1024,Z2135,Z2900⟩,⟨⟨Z581,Z4135,Z581,Z581⟩,Z1215,Z2264,Z3353⟩,⟨Z768,Z1540,Z2484,Z3575⟩⟩,⟨⟨⟨Z284,Z3820,Z284,Z284⟩,Z924,Z1860,Z2691⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,Z1103,Z2189,(R u57 Z3003 57)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4157 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u57 Z1245 57),Z2330,Z3425⟩,⟨Z791,Z1614,(R Z2563 u58 58),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,Z833,Z1727,Z2639⟩,⟨⟨(R u71 Z366 71),Z3864,(R u71 Z366 71),(R u71 Z366 71)⟩,Z970,(R u102 (R u101 Z1941 101) 102),Z2766⟩,⟨⟨(R Z519 u3 3),(R (R Z4033 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1165 71),Z2230,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩,⟨Z701,Z1360,(R (R Z2406 u39 39) u63 63),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,Z879,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2658⟩,⟨⟨Z441,Z3945,Z441,Z441⟩,Z997,Z2057,(R (R (R Z2856 u103 103) u117 117) u127 127)⟩,⟨⟨Z555,Z4076,Z555,Z555⟩,Z1197,Z2252,Z3323⟩,⟨(R u71 Z740 71),(R u125 (R u93 Z1488 93) 125),Z2462,Z3545⟩⟩,⟨⟨⟨Z184,Z3778,Z184,Z184⟩,Z904,Z1839,Z2679⟩,⟨⟨Z462,Z3975,Z462,Z462⟩,(R u93 Z1051 93),(R Z2142 u58 58),Z2909⟩,⟨⟨(R Z593 u92 92),Z4141,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1221,Z2268,Z3375⟩,⟨Z772,Z1559,(R u57 Z2490 57),Z3609⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,Z935,Z1865,Z2695⟩,⟨⟨Z485,Z4000,Z485,Z485⟩,Z1115,Z2194,(R Z3024 u63 63)⟩,⟨⟨Z665,(R (R Z4164 u63 63) u127 127),Z665,Z665⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2336,Z3433⟩,⟨Z797,(R (R Z1631 u28 28) u64 64),Z2583,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1735 u33 33) u38 38),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,Z976,Z2029,(R u102 Z2791 102)⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R u71 Z1175 71),Z2234,Z3308⟩,⟨Z705,(R Z1365 u28 28),(R (R (R Z2432 u103 103) u109 109) u127 127),Z3509⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,Z884,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2662⟩,⟨⟨Z447,Z3953,Z447,Z447⟩,Z1015,(R u57 Z2076 57),Z2878⟩,⟨⟨(R Z569 u28 28),Z4107,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1202,Z2256,Z3328⟩,⟨(R u71 Z748 71),(R u93 Z1527 93),Z2471,Z3563⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3784,(R Z188 u67 67),(R Z188 u67 67)⟩,Z908,Z1844,Z2683⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,Z1079,(R Z2165 u105 105),(R u57 Z2921 57)⟩,⟨⟨(R Z597 u92 92),Z4147,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1225,Z2273,Z3385⟩,⟨Z777,(R u93 Z1581 93),(R u57 Z2503 57),Z3614⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,Z945,Z1869,(R u37 Z2703 37)⟩,⟨⟨Z490,Z4014,Z490,Z490⟩,Z1127,(R Z2218 u105 105),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨(R Z678 u30 30),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u62 Z2345 62),Z3439⟩,⟨Z801,Z1641,(R Z2590 u113 113),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,Z807,(R Z1654 u92 92),Z2613⟩,⟨⟨(R u7 Z339 7),Z3856,(R u7 Z339 7),(R u7 Z339 7)⟩,Z954,(R u102 (R u101 Z1933 101) 102),Z2753⟩,⟨⟨Z499,Z4025,Z499,Z499⟩,(R u7 Z1139 7),Z2223,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z685,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u102 Z2370 102),Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z869,Z1753,Z2651⟩,⟨⟨(R u1 Z401 1),Z3879,(R u1 Z401 1),(R u1 Z401 1)⟩,Z989,(R (R Z2035 u38 38) u39 39),Z2806⟩,⟨⟨Z538,(R (R Z4049 u63 63) u127 127),Z538,Z538⟩,Z1187,Z2239,(R (R Z3313 u126 126) u127 127)⟩,⟨(R u7 Z720 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2448,Z3519⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,Z894,Z1822,Z2667⟩,⟨⟨Z454,Z3961,Z454,Z454⟩,(R Z1021 u92 92),Z2128,(R Z2885 u64 64)⟩,⟨⟨Z576,Z4132,Z576,Z576⟩,Z1210,Z2261,Z3339⟩,⟨Z761,(R u93 Z1534 93),Z2481,Z3570⟩⟩,⟨⟨⟨Z264,Z3795,Z264,Z264⟩,Z919,Z1853,Z2688⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,(R Z1098 u30 30),Z2179,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u93 Z628 93),Z4153,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1233,(R u37 Z2294 37),Z3412⟩,⟨Z787,(R u93 Z1591 93),Z2554,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3668,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z811,(R Z1658 u92 92),Z2619⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z964 u67 67),(R u102 (R u101 Z1938 101) 102),Z2760⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R u7 Z1149 7),Z2227,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z694,Z1353,Z2383,Z3486⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,Z876,Z1758,Z2655⟩,⟨⟨(R u65 Z424 65),Z3941,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z994 u28 28),Z2054,(R (R Z2832 u39 39) u63 63)⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,Z1194,Z2243,Z3319⟩,⟨(R u71 Z733 71),(R u93 Z1475 93),(R Z2459 u64 64),Z3530⟩⟩,⟨⟨⟨Z181,Z3764,Z181,Z181⟩,Z901,Z1831,Z2676⟩,⟨⟨Z458,Z3968,Z458,Z458⟩,(R (R Z1047 u5 5) u29 29),(R Z2138 u58 58),Z2906⟩,⟨⟨Z583,Z4136,Z583,Z583⟩,Z1217,Z2265,Z3359⟩,⟨Z769,Z1543,Z2485,Z3577⟩⟩,⟨⟨⟨Z287,Z3821,Z287,Z287⟩,Z926,Z1861,Z2692⟩,⟨⟨Z482,Z3994,Z482,Z482⟩,Z1105,Z2191,(R u57 Z3013 57)⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,(R u57 Z1250 57),(R u62 Z2332 62),Z3427⟩,⟨Z794,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2565 u58 58),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),Z1728,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,Z971,(R u102 Z1957 102),(R u62 Z2768 62)⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R u71 Z1167 71),Z2231,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨Z702,(R Z1362 u28 28),(R (R Z2407 u39 39) u63 63),Z3501⟩⟩,⟨⟨⟨Z87,Z3750,Z87,Z87⟩,Z880,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2659⟩,⟨⟨Z443,Z3948,Z443,Z443⟩,Z1000,(R u57 Z2067 57),(R (R (R Z2858 u103 103) u117 117) u127 127)⟩,⟨⟨Z557,(R (R Z4078 u63 63) u127 127),Z557,Z557⟩,Z1199,Z2253,Z3324⟩,⟨(R u71 Z742 71),(R u125 (R u93 Z1489 93) 125),Z2463,Z3547⟩⟩,⟨⟨⟨Z185,Z3780,Z185,Z185⟩,Z905,Z1840,Z2680⟩,⟨⟨Z465,Z3976,Z465,Z465⟩,(R u93 Z1054 93),(R Z2143 u58 58),Z2910⟩,⟨⟨Z594,Z4142,Z594,Z594⟩,Z1222,Z2269,Z3380⟩,⟨Z774,(R (R Z1577 u29 29) u63 63),(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3827,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z938 u3 3),Z1866,Z2696⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,Z1123,Z2195,Z3052⟩,⟨⟨(R Z675 u30 30),(R (R Z4166 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u62 Z2339 62),Z3434⟩,⟨Z798,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2586,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R (R Z1737 u33 33) u38 38),Z2647⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,Z980,Z2030,Z2792⟩,⟨⟨Z526,Z4043,Z526,Z526⟩,Z1177,Z2235,Z3309⟩,⟨(R u7 Z710 7),(R Z1366 u28 28),(R (R (R Z2434 u103 103) u109 109) u127 127),Z3510⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z887,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2663⟩,⟨⟨Z450,Z3954,Z450,Z450⟩,(R Z1017 u92 92),(R u57 Z2080 57),(R Z2880 u64 64)⟩,⟨⟨(R Z570 u28 28),Z4108,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1203,Z2257,Z3331⟩,⟨(R u71 Z749 71),(R u93 Z1528 93),Z2476,Z3564⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3786,(R Z189 u67 67),(R Z189 u67 67)⟩,Z909,Z1847,Z2684⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,Z1088,(R (R Z2166 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨⟨(R Z598 u92 92),Z4148,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1226,(R u37 Z2278 37),Z3386⟩,⟨Z778,(R u93 Z1582 93),(R u57 Z2506 57),Z3615⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3831,(R u71 Z330 71),(R u71 Z330 71)⟩,Z947,Z1870,(R u37 Z2706 37)⟩,⟨⟨Z491,(R (R Z4016 u63 63) u127 127),Z491,Z491⟩,Z1128,(R (R Z2219 u105 105) u123 123),(R (R Z3076 u28 28) u58 58)⟩,⟨Z679,Z1331,(R u62 Z2348 62),Z3443⟩,⟨Z802,Z1642,(R (R Z2591 u113 113) u122 122),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3663,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,(R Z1655 u92 92),Z2615⟩,⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,Z956,(R u102 (R u101 Z1934 101) 102),Z2754⟩,⟨⟨Z500,Z4026,Z500,Z500⟩,(R u7 Z1143 7),Z2224,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z689,(R (R Z1339 u89 89) u122 122),(R u102 Z2373 102),Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,Z871,Z1754,Z2652⟩,⟨⟨Z410,Z3881,Z410,Z410⟩,(R Z991 u28 28),(R u102 Z2048 102),Z2807⟩,⟨⟨(R Z540 u67 67),Z4067,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1189,Z2240,(R (R Z3314 u126 126) u127 127)⟩,⟨(R u7 Z722 7),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2450,Z3524⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3761,(R Z163 u3 3),(R Z163 u3 3)⟩,Z895,Z1824,Z2670⟩,⟨⟨Z455,Z3962,Z455,Z455⟩,(R Z1022 u92 92),Z2130,Z2887⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,Z1212,Z2262,Z3351⟩,⟨Z764,Z1537,Z2482,Z3572⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z3801,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z921,Z1854,Z2689⟩,⟨⟨Z479,Z3991,Z479,Z479⟩,(R Z1100 u30 30),Z2187,(R u57 Z3001 57)⟩,⟨⟨(R u93 Z631 93),Z4154,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u57 Z1239 57),(R Z2299 u61 61),Z3415⟩,⟨Z788,(R Z1604 u127 127),Z2560,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,(R u1 Z814 1),Z1712,Z2620⟩,⟨⟨(R u7 Z344 7),Z3862,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z966 u67 67),(R u102 (R u101 Z1939 101) 102),(R u62 Z2762 62)⟩,⟨⟨(R Z514 u3 3),Z4030,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1161 71),Z2228,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z696,Z1358,Z2386,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,Z877,Z1765,Z2656⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3942,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z995 u28 28),Z2055,Z2839⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,Z1195,Z2250,Z3321⟩,⟨(R u71 Z736 71),(R u125 (R u93 Z1483 93) 125),(R Z2460 u64 64),Z3531⟩⟩,⟨⟨⟨Z182,Z3775,Z182,Z182⟩,Z902,Z1833,Z2677⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R (R Z1049 u5 5) u29 29),(R Z2140 u58 58),Z2907⟩,⟨⟨Z587,(R (R Z4139 u63 63) u127 127),Z587,Z587⟩,Z1219,Z2266,Z3372⟩,⟨Z770,Z1553,Z2486,Z3579⟩⟩,⟨⟨⟨Z290,Z3823,Z290,Z290⟩,Z928,Z1862,Z2693⟩,⟨⟨Z483,Z3995,Z483,Z483⟩,Z1113,Z2192,(R u57 Z3014 57)⟩,⟨⟨Z653,(R (R Z4161 u63 63) u127 127),Z653,Z653⟩,(R u57 Z1251 57),Z2333,Z3430⟩,⟨Z795,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2566 u58 58),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z843 65),Z1732,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z368 71),Z3868,(R u71 Z368 71),(R u71 Z368 71)⟩,Z973,Z2011,(R u62 Z2771 62)⟩,⟨⟨Z522,Z4038,Z522,Z522⟩,(R u71 Z1172 71),Z2232,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨Z703,(R Z1363 u28 28),(R (R Z2408 u39 39) u63 63),Z3506⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,Z881,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2660⟩,⟨⟨Z444,Z3951,Z444,Z444⟩,Z1006,(R u57 Z2070 57),Z2859⟩,⟨⟨Z559,Z4105,Z559,Z559⟩,Z1200,Z2254,Z3325⟩,⟨(R u71 Z745 71),(R u125 (R u93 Z1493 93) 125),Z2464,Z3550⟩⟩,⟨⟨⟨Z186,Z3782,Z186,Z186⟩,Z906,Z1842,Z2681⟩,⟨⟨Z467,Z3977,Z467,Z467⟩,(R (R Z1072 u69 69) u117 117),Z2158,Z2911⟩,⟨⟨(R Z595 u92 92),Z4143,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1223,Z2270,Z3382⟩,⟨Z775,(R (R Z1579 u29 29) u63 63),(R u57 Z2497 57),Z3612⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3828,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z940 u3 3),Z1867,Z2698⟩,⟨⟨Z487,Z4012,Z487,Z487⟩,Z1124,Z2205,(R (R Z3073 u58 58) u64 64)⟩,⟨(R Z676 u30 30),(R (R Z1312 u28 28) u58 58),(R u62 Z2341 62),Z3436⟩,⟨Z799,Z1634,(R (R Z2588 u113 113) u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,Z865,(R u102 Z1749 102),Z2648⟩,⟨⟨(R u1 Z389 1),Z3876,(R u1 Z389 1),(R u1 Z389 1)⟩,Z982,Z2031,(R u102 Z2795 102)⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,Z1182,Z2236,Z3310⟩,⟨(R u7 Z713 7),Z1384,Z2435,Z3512⟩⟩,⟨⟨⟨Z158,Z3757,Z158,Z158⟩,Z889,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2664⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,(R Z1018 u92 92),Z2117,(R Z2881 u64 64)⟩,⟨⟨(R Z571 u28 28),Z4109,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1205,Z2258,Z3333⟩,⟨(R u71 Z751 71),(R u93 Z1529 93),Z2477,Z3566⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3789,(R Z190 u67 67),(R Z190 u67 67)⟩,Z910,Z1848,Z2685⟩,⟨⟨Z473,Z3982,Z473,Z473⟩,Z1089,(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,Z1227,(R u37 Z2285 37),Z3388⟩,⟨Z780,Z1584,Z2541,Z3616⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3833,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z948,(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨⟨Z493,Z4017,Z493,Z493⟩,Z1129,(R (R Z2220 u105 105) u123 123),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨Z680,(R (R Z1335 u89 89) u92 92),(R Z2351 u38 38),Z3446⟩,⟨Z803,Z1647,(R (R Z2592 u113 113) u122 122),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,Z1656,Z2616⟩,⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,Z958,(R u102 (R u101 Z1936 101) 102),(R u62 Z2755 62)⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,(R u7 Z1146 7),Z2225,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z690,(R (R Z1340 u92 92) u122 122),(R (R Z2378 u109 109) u126 126),Z3477⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,Z873,(R u102 Z1755 102),Z2653⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z992 u28 28),(R u102 Z2049 102),Z2813⟩,⟨⟨(R Z541 u67 67),Z4070,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1191,Z2241,Z3317⟩,⟨(R u7 Z723 7),(R (R Z1392 u92 92) u123 123),(R Z2456 u64 64),Z3527⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3762,(R Z164 u3 3),(R Z164 u3 3)⟩,Z897,Z1825,Z2674⟩,⟨⟨Z456,Z3963,Z456,Z456⟩,Z1023,Z2132,Z2894⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,Z1213,Z2263,Z3352⟩,⟨Z765,Z1538,Z2483,Z3574⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z3816,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z922,Z1858,Z2690⟩,⟨⟨Z480,Z3992,Z480,Z480⟩,(R Z1102 u30 30),Z2188,(R u57 Z3002 57)⟩,⟨⟨(R u93 Z637 93),Z4155,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u57 Z1244 57),Z2329,Z3424⟩,⟨Z790,Z1606,(R Z2562 u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z827 1),Z1726,Z2630⟩,⟨⟨(R u71 Z365 71),Z3863,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z968 u67 67),(R u102 (R u101 Z1940 101) 102),(R u62 Z2764 62)⟩,⟨⟨(R Z515 u3 3),Z4031,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1163 71),Z2229,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨Z699,Z1359,Z2389,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,Z878,Z1773,Z2657⟩,⟨⟨Z440,Z3943,Z440,Z440⟩,(R Z996 u28 28),Z2056,(R (R (R Z2853 u103 103) u117 117) u127 127)⟩,⟨⟨Z551,Z4075,Z551,Z551⟩,Z1196,Z2251,Z3322⟩,⟨(R u71 Z739 71),(R u93 Z1487 93),(R Z2461 u64 64),Z3534⟩⟩,⟨⟨⟨Z183,Z3776,Z183,Z183⟩,Z903,Z1836,Z2678⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1050,(R Z2141 u58 58),Z2908⟩,⟨⟨Z590,Z4140,Z590,Z590⟩,Z1220,Z2267,Z3373⟩,⟨Z771,Z1558,Z2487,Z3608⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3824,(R u102 Z293 102),(R u102 Z293 102)⟩,Z932,Z1864,Z2694⟩,⟨⟨Z484,(R (R Z3998 u63 63) u127 127),Z484,Z484⟩,Z1114,Z2193,(R u57 Z3015 57)⟩,⟨⟨Z663,Z4162,Z663,Z663⟩,Z1288,(R u62 Z2335 62),Z3432⟩,⟨Z796,(R (R Z1630 u30 30) u64 64),(R Z2567 u58 58),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),(R (R Z1734 u33 33) u38 38),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z369 71),Z3873,(R u71 Z369 71),(R u71 Z369 71)⟩,Z974,Z2028,(R Z2776 u38 38)⟩,⟨⟨Z523,Z4041,Z523,Z523⟩,(R u71 Z1174 71),Z2233,Z3307⟩,⟨Z704,(R Z1364 u28 28),Z2415,Z3508⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,Z882,Z1799,Z2661⟩,⟨⟨Z446,Z3952,Z446,Z446⟩,Z1012,(R u57 Z2074 57),Z2875⟩,⟨⟨(R Z567 u28 28),Z4106,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1201,Z2255,Z3327⟩,⟨(R u71 Z746 71),(R u93 (R Z1494 u89 89) 93),Z2465,Z3551⟩⟩,⟨⟨⟨Z187,Z3783,Z187,Z187⟩,Z907,Z1843,Z2682⟩,⟨⟨Z469,(R (R Z3979 u63 63) u127 127),Z469,Z469⟩,Z1076,(R (R Z2164 u105 105) u122 122),(R u57 Z2920 57)⟩,⟨⟨(R Z596 u92 92),(R (R Z4146 u63 63) u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1224,Z2271,Z3384⟩,⟨Z776,(R u93 Z1580 93),(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z943 u3 3),Z1868,Z2699⟩,⟨⟨Z488,Z4013,Z488,Z488⟩,Z1126,(R (R Z2217 u105 105) u123 123),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨(R Z677 u30 30),(R (R Z1313 u30 30) u58 58),Z2342,Z3437⟩,⟨Z800,Z1636,(R (R Z2589 u113 113) u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,Z866,(R u102 Z1750 102),Z2649⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,Z983,(R (R Z2033 u38 38) u39 39),(R u102 Z2798 102)⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,Z1183,Z2237,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u7 Z714 7),(R (R Z1388 u89 89) u92 92),Z2437,Z3514⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,Z891,Z1818,Z2665⟩,⟨⟨Z452,(R (R Z3959 u63 63) u127 127),Z452,Z452⟩,Z1019,Z2119,(R Z2883 u64 64)⟩,⟨⟨(R Z572 u28 28),Z4110,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1206,Z2259,Z3335⟩,⟨Z758,(R u93 Z1531 93),Z2478,Z3568⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3791,(R Z191 u67 67),(R Z191 u67 67)⟩,Z911,Z1850,Z2686⟩,⟨⟨Z476,Z3984,Z476,Z476⟩,Z1092,(R (R Z2168 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4150,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1228,(R u37 Z2287 37),Z3390⟩,⟨Z782,Z1585,Z2548,Z3617⟩⟩,⟨⟨⟨Z334,Z3837,Z334,Z334⟩,Z950,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R u37 Z2712 37)⟩,⟨⟨Z496,Z4019,Z496,Z496⟩,(R u7 Z1135 7),(R Z2221 u123 123),Z3095⟩,⟨Z681,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u102 Z2366 102),Z3456⟩,⟨Z804,Z1648,(R Z2593 u122 122),Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1809668 ok1809668)
