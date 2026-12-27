import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369446043676) (lf 57349) (lf 57349)) (lf 95119098552483) (lf 141300197744801) (lf 1957999)) (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 13826097346) (lf 141303352131776)) (node (node (lf 6641530511650192507012) (lf 15435874383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 712729) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 106115288703129) (lf 108203214782563847118798918) (lf 3408249))) (node (node (node (lf 872488965) (lf 10470015004) (lf 872488965) (lf 872488965)) (lf 6641602578041397330052) (lf 680003) (lf 13577312605488510992432)) (node (node (lf 1695903) (lf 14362001466) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 8707854109071898083468) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 131956697071716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 15101304989) (lf 3227973)) (node (lf 35736342732817) (lf 33539064438813) (lf 7584161895) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 11275321384) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 8412634141899923931268) (lf 811059)) (node (node (lf 1204243) (lf 12885934144) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 101553901350691461298454544) (lf 3195163)) (node (lf 1269787) (lf 103916265447573) (lf 6510338141) (lf 3391835)) (node (lf 106113677893777) (lf 1564735) (lf 132506789404873) (lf 1105999))) (node (node (node (lf 40134926082057) (lf 12080070708) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 128107132035269) (lf 1941693)) (node (node (lf 86321931657363) (lf 1032259) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 1605780) (lf 3195179)) (node (lf 88521223348365) (lf 11437512780695877238806) (lf 59930162520101) (lf 3178861)) (node (lf 11476967587) (lf 69823216672799) (lf 62129722662989) (lf 94568200896536)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469457948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 141300197695665) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 58827831877675) (lf 7315497029) (lf 3219847)) (node (node (lf 30238650343447) (lf 1032271) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 598041) (lf 3359035)) (node (lf 10671579287) (lf 864792845495894168) (lf 131407277777063) (lf 3506553))) (node (node (node (lf 2483134469) (lf 11274764328) (lf 2483134469) (lf 2483134469)) (lf 8412526040113556504708) (lf 1613893) (lf 141303419363565)) (node (node (lf 3288473613) (lf 16107044922) (lf 3288473613) (lf 3288473613)) (lf 103915460010125) (lf 778319) (lf 3211535)) (node (node (lf 84122774184073) (lf 16107159664) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 14832738461) (lf 3342663)) (node (lf 53330676293657) (lf 33538661785629) (lf 57731273269289) (lf 12080701492))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 127008023060679) (lf 974935)) (node (node (lf 1812127763) (lf 1597519) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 132506252353737) (lf 3440925)) (node (lf 10404224882845128286226) (lf 103366442524836) (lf 123710025212113) (lf 3408225)) (node (lf 123705863905425) (lf 69823350956091) (lf 132506789388457) (lf 15033171975))) (node (node (node (lf 92918464454789) (lf 109963242962996) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402149) (lf 1044945627757707400) (lf 15906611389)) (node (node (lf 10537312403) (lf 117661166649416) (lf 10537312403) (lf 10537312403)) (lf 62126769446957) (lf 5839151127) (lf 3375405)) (node (lf 8117288054694580748428) (lf 104465954168998) (lf 107598382910851810972958756) (lf 3244399)) (node (lf 29139809902627) (lf 105015575691422) (lf 13429734148749317144652) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 9445602264933595545776) (lf 110621361574202983892762670)) (node (node (lf 647199) (lf 131953610063926) (lf 647199) (lf 647199)) (lf 11678343330) (lf 14832771277) (lf 3285391)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 12765570287955625000986) (lf 3408193)) (node (lf 14966579351) (lf 11584834534455804051482) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 10000343173) (lf 109962437656616) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 13758963909) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 109964048269376) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 1827023) (lf 3326223)) (node (lf 101715631349909) (lf 33538661834773) (lf 69825498701855) (lf 3244363)) (node (lf 106113677910173) (lf 106115557073053) (lf 7047258153) (lf 1105978))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 1646665) (lf 8523800631)) (node (node (lf 84672462880915) (lf 15033172035) (lf 84672462880915) (lf 84672462880915)) (lf 16040452263) (lf 8855378520966094717072) (lf 3178785)) (node (lf 10604470418) (lf 846777897163456660) (lf 1153045214564941984) (lf 3375461)) (node (lf 8264866511433774596240) (lf 69823350956079) (lf 1049465172316979368) (lf 15435874311))) (node (node (node (lf 110511187435657) (lf 123157382692916) (lf 110511187435657) (lf 110511187435657)) (lf 128105521160359) (lf 745549) (lf 1720444884563640382)) (node (node (lf 10537345173) (lf 131954818023496) (lf 10537345173) (lf 10537345173)) (lf 62125695639569) (lf 52232641372183) (lf 3522861)) (node (lf 8117414157133615890572) (lf 104465886920854) (lf 129757943210180) (lf 3375473)) (node (lf 24741763391493) (lf 1441187619047702576) (lf 132507057823917) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 9445602263833815416992) (lf 131407076245678)) (node (node (lf 1433745) (lf 1597498) (lf 1433745) (lf 1433745)) (lf 59927477723179) (lf 13758931085) (lf 3416479)) (node (node (lf 118209782161559) (lf 126458870415456) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 15101305037) (lf 3522881)) (node (lf 35736342749213) (lf 35738222026797) (lf 1908841) (lf 3539327))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 88858040197222780681601030) (lf 125907571875973) (lf 9445818463007429755056)) (node (node (lf 11879587985) (lf 123158187999296) (lf 11879587985) (lf 11879587985)) (lf 3288719399) (lf 62128917192777) (lf 3277079)) (node (lf 828750302635278484) (lf 1387141674136125460) (lf 123710025162911) (lf 3178833)) (node (lf 123708011454623) (lf 12685058221) (lf 7047028777) (lf 1597575))) (node (node (node (lf 22541129293829) (lf 126455380754476) (lf 22541129293829) (lf 22541129293829)) (lf 57727112241189) (lf 99135754491495030974873608) (lf 2105581)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622125) (lf 14832672917) (lf 3326247)) (node (lf 33537051025429) (lf 65424633159703) (lf 6913040483) (lf 3539301)) (node (lf 2617548835) (lf 69823216705591) (lf 7449960491) (lf 1032199))) (node (node (node (lf 7379382255801213173892) (lf 12080627764) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 876635) (lf 17248952545)) (node (node (lf 99516339626117) (lf 15033172047) (lf 99516339626117) (lf 99516339626117)) (lf 97318524526761) (lf 14430027926) (lf 3391797)) (node (lf 6375612447) (lf 106115288719529) (lf 1062977070777794724) (lf 3482023)) (node (lf 29140078338053) (lf 1441187618913386528) (lf 15906676909) (lf 125354526933016))))) (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (lf 99517145063587) (lf 106115557171361) (lf 62129856929895)) (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 1679437) (lf 3162371)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 794697) (lf 3408183)) (node (lf 10805829783) (lf 101716973658265) (lf 108203214782563847118798886) (lf 3424633))) (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 811075) (lf 111225344864161882050265136)) (node (node (lf 1695919) (lf 15033172026) (lf 1695919) (lf 1695919)) (lf 90673421184014633310388236) (lf 1695823) (lf 3211529)) (node (node (lf 1253401) (lf 15301853284) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 1810637) (lf 3211591)) (node (lf 53328528777233) (lf 35738221977645) (lf 62129454243881) (lf 11275395112))) (node (node (node (lf 7231862348606289805445) (lf 98967589650476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774371) (lf 1630279) (lf 1666396739890462770)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 123709085556937) (lf 3244315)) (node (lf 32437673631771) (lf 101716973625493) (lf 6510338129) (lf 3178845)) (node (lf 123705863938193) (lf 35738356244535) (lf 132506789404841) (lf 1695879))) (node (node (node (lf 79790579942186610048679940) (lf 105565196386356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824421) (lf 1044949476249747652) (lf 1810621)) (node (node (lf 99516071190675) (lf 1597566) (lf 99516071190675) (lf 99516071190675)) (lf 26941055115281) (lf 14765555860) (lf 3244331)) (node (lf 103914654638229) (lf 11437512784544503480342) (lf 55531981545509) (lf 3244397)) (node (lf 11476983971) (lf 106115691372719) (lf 62129722662957) (lf 98966247473176)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 141300197695649) (lf 69826572574767)) (node (node (lf 253969) (lf 123157516910646) (lf 253969) (lf 253969)) (lf 10994736874783114616866) (lf 7315628109) (lf 3227907)) (node (node (lf 47832447000599) (lf 1695870) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 6241869851) (lf 3522875)) (node (lf 12819095707) (lf 33539064422427) (lf 131407143297191) (lf 3539321))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 8412526040113757855876) (lf 55530236715013) (lf 141303419347177)) (node (node (lf 2214731785) (lf 1032250) (lf 2214731785) (lf 2214731785)) (lf 6936768500368374268044) (lf 909391) (lf 3244303)) (node (lf 101715094462613) (lf 3691405331) (lf 1826911) (lf 3490121)) (node (lf 53330676293649) (lf 106115557138605) (lf 7584161893) (lf 12214255623))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 7896134315035445444742) (lf 974903)) (node (node (lf 10134659219) (lf 1695939) (lf 10134659219) (lf 10134659219)) (lf 12819226795) (lf 123709085524113) (lf 3473693)) (node (lf 10404368998033204142098) (lf 103366442524820) (lf 141302345490653) (lf 3440993)) (node (lf 123708011454617) (lf 35738356211759) (lf 128108474212521) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 12080242740) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222823) (lf 1044949476249747592) (lf 140753327849660)) (node (node (lf 12147925139) (lf 123158724870216) (lf 12147925139) (lf 12147925139)) (lf 62125695672337) (lf 6376054855) (lf 3391789)) (node (lf 8117414157133615939732) (lf 104465954168982) (lf 13134550210374361710628) (lf 3285391)) (node (lf 29140078338083) (lf 1581121) (lf 13429720636300764741676) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 9445602264933595545760) (lf 132507192058031)) (node (node (lf 647215) (lf 12214845494) (lf 647215) (lf 647215)) (lf 1417261) (lf 15906513101) (lf 3293443)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 1810525) (lf 3440961)) (node (lf 14966841503) (lf 11584834533905444192282) (lf 127558852591782) (lf 3359103))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 125907840344261) (lf 8892402629997261095088)) (node (node (lf 5436219409) (lf 12885549120) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 1958095) (lf 3178773)) (node (lf 101715094446217) (lf 33538661720085) (lf 69825364451359) (lf 3260747)) (node (lf 123705863954589) (lf 12953559213) (lf 7584161865) (lf 12885426183))) (node (node (node (lf 1630343) (lf 117659287601196) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 40136939708425) (lf 7986798647)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 8855446076609906966672) (lf 3211559)) (node (lf 1286173) (lf 1499191) (lf 9445746397716005126304) (lf 3391845)) (node (lf 8265006124671624773776) (lf 69823350956063) (lf 1080992018976014504) (lf 15436144742))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 128104984289445) (lf 876621) (lf 1720444884563509310)) (node (node (lf 99516071190661) (lf 13422805064) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446929) (lf 14899929286) (lf 3244337)) (node (lf 1302559) (lf 106115288719541) (lf 129757943210148) (lf 3408241)) (node (lf 55528357437477) (lf 1441187619047702560) (lf 16175177933) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 125906229502117) (lf 1597507) (lf 1974385)) (node (node (lf 1302663) (lf 13422362682) (lf 1302663) (lf 1302663)) (lf 33538393350181) (lf 15906611405) (lf 3449251)) (node (node (lf 118209782145171) (lf 131956428636256) (lf 118209782145171) (lf 118209782145171)) (lf 8855301943827497320592) (lf 1843421) (lf 3547567)) (node (lf 35736342749209) (lf 35738222026781) (lf 62129454243941) (lf 10200743943))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 15369609413) (lf 974947)) (node (node (lf 14027071633) (lf 125357211287616) (lf 14027071633) (lf 14027071633)) (lf 4228259887) (lf 62127843385361) (lf 3408153)) (node (lf 828746454143238280) (lf 1387137825643986964) (lf 123160269275294) (lf 3244369)) (node (lf 88521223381137) (lf 12685058205) (lf 132506789404901) (lf 13422362631))) (node (node (node (lf 40133315338245) (lf 131952938975276) (lf 40133315338245) (lf 40133315338245)) (lf 10920940892388331929636) (lf 114912455614661) (lf 2105565)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 1802436) (lf 3424553)) (node (lf 85835946946058649289785356) (lf 11437260579116744491030) (lf 7181475939) (lf 3359079)) (node (lf 2885984291) (lf 69823216705583) (lf 1941613) (lf 1106046))) (node (node (node (lf 7379454313395251101828) (lf 12214288438) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 17248952513)) (node (node (lf 10537312389) (lf 15034081376) (lf 10537312389) (lf 10537312389)) (lf 106114751783085) (lf 122060220711062) (lf 3424565)) (node (lf 2080595991) (lf 106115288719513) (lf 1892455) (lf 3359091)) (node (lf 55528894341157) (lf 106115691421873) (lf 130307497500845) (lf 126454038577176))))) (node (node (node (node (node (lf 286725) (lf 98966515908636) (lf 286725) (lf 286725)) (lf 125905424130211) (lf 141300197728441) (lf 69826572574827)) (node (node (lf 918828891648401540) (lf 12214460470) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 5436448837) (lf 3187075)) (node (node (lf 17044108140563) (lf 16107044943) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766697) (lf 6510157849) (lf 3424567)) (node (lf 12819112095) (lf 106115288604825) (lf 108203214755541699262988326) (lf 3449251))) (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 1614019) (lf 13577312605488242360368)) (node (node (lf 927837191354318982) (lf 15301640250) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307602444) (lf 663631) (lf 3227913)) (node (node (lf 10330320810210796666888) (lf 131956831289446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187603) (lf 14832738461) (lf 3227975)) (node (lf 53330676293661) (lf 35738221977629) (lf 7047274569) (lf 11543830572))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 98530627489893313900199942) (lf 1040503)) (node (node (lf 1812111379) (lf 13423370312) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 132506252353741) (lf 3277083)) (node (lf 32437539397651) (lf 103915996881045) (lf 6510338081) (lf 3211615)) (node (lf 123708011454621) (lf 35738356244527) (lf 128108608430249) (lf 14362001415))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168335525) (lf 936859236700815496) (lf 17248919741)) (node (node (lf 10268876947) (lf 13422420040) (lf 10268876947) (lf 10268876947)) (lf 62125695672361) (lf 14765555860) (lf 3260715)) (node (lf 121508719763613) (lf 105015642742935) (lf 13134568226422340206660) (lf 3162479)) (node (lf 93469629776035) (lf 106115691372703) (lf 62129722466349) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 141300197630113) (lf 69826438291503)) (node (node (lf 385041) (lf 125356540198966) (lf 385041) (lf 385041)) (lf 10994736881380318601250) (lf 100344827939109294114897932) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 123159664394326) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607917) (lf 6376087579) (lf 3350935)) (node (lf 14966579355) (lf 34638576050203) (lf 130857454854342) (lf 3187075))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 55530505150469) (lf 141303419314385)) (node (node (lf 3288473609) (lf 12885450816) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486564) (lf 1712335) (lf 3260687)) (node (lf 88520954929289) (lf 3959840803) (lf 69825498701915) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 106115557138589) (lf 62129454227497) (lf 12214919222))) (node (node (node (lf 1122439) (lf 109962706092076) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 8486430125394151096454) (lf 8523800679)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 132505178546321) (lf 3522845)) (node (lf 10404369013426501148690) (lf 101167217803412) (lf 1153045214564942032) (lf 3490145)) (node (lf 123708011454609) (lf 35738356211743) (lf 132506789159081) (lf 15301640199))) (node (node (node (lf 110511187370117) (lf 13893009460) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824393) (lf 1044949476249731208) (lf 69826438225983)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 6376054807) (lf 3440941)) (node (lf 8117414157133615939724) (lf 101167352037526) (lf 13134568224772871192612) (lf 3309935)) (node (lf 55528894275619) (lf 35738356162593) (lf 16175177957) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 125906229469349) (lf 9445602264933595480224) (lf 131957436235982)) (node (node (lf 9961593105864873607174) (lf 12885426234) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055131685) (lf 14832738501) (lf 3326211)) (node (node (lf 100615985504407) (lf 14362329174) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 53332555702301) (lf 3473729)) (node (lf 1318945) (lf 1548349) (lf 1071984270166769830) (lf 3383707))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 15369576645) (lf 9445818464107209818288)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 1433647) (lf 1712209) (lf 3211543)) (node (lf 6789122479188201341064) (lf 11363464594523139899412) (lf 69825364418591) (lf 3342667)) (node (lf 106113677910169) (lf 12953559197) (lf 7584161833) (lf 12886007872))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 44535120437257) (lf 7986667575)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 6107619411) (lf 3227943)) (node (lf 18143888236565) (lf 30239992635415) (lf 1153045214564843680) (lf 3424613)) (node (lf 8265006124671624741008) (lf 34638576148527) (lf 7449976939) (lf 16107044871))) (node (node (node (lf 110512261243017) (lf 126455917625396) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289417) (lf 745551) (lf 1720444884026638398)) (node (node (lf 10268876933) (lf 14362001487) (lf 10268876933) (lf 10268876933)) (lf 91880723694654925561987088) (lf 122060220711062) (lf 3326257)) (node (lf 2214846491) (lf 101717107974313) (lf 127558718357668) (lf 3441009)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 16175177901) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565637) (lf 565315) (lf 62129856946225)) (node (node (lf 1433735) (lf 647226) (lf 1433735) (lf 1433735)) (lf 59927477755949) (lf 14832738445) (lf 3482023)) (node (node (lf 118209782210711) (lf 15033417824) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497287824) (lf 15101304989) (lf 3178821)) (node (lf 53330676293663) (lf 33539064504365) (lf 7047274597) (lf 10201653272))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 13758931077) (lf 974899)) (node (node (lf 14027202705) (lf 126456722931776) (lf 14027202705) (lf 14027202705)) (lf 7449485359) (lf 62128917192721) (lf 3490073)) (node (lf 828750302635278472) (lf 11363464594523139899412) (lf 122609909481630) (lf 3195219)) (node (lf 106113677893785) (lf 12684992669) (lf 128108608659657) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 11543756844) (lf 22541666164741) (lf 22541666164741)) (lf 10920940888539839889416) (lf 128106595147973) (lf 2105533)) (node (node (lf 29139004465157) (lf 16107044931) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688745) (lf 14765555860) (lf 3457321)) (node (lf 85837127663781805736280084) (lf 11437512784544503578662) (lf 6778806307) (lf 3424615)) (node (lf 2886000675) (lf 69823216705567) (lf 62129722712165) (lf 85772107743256))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (lf 8560118005452542083208) (lf 1695949) (lf 17248821441)) (node (node (lf 12147990677) (lf 15301640271) (lf 12147990677) (lf 12147990677)) (lf 132503030849709) (lf 794711) (lf 3473717)) (node (lf 6375596059) (lf 101717107875993) (lf 57731273482279) (lf 3252619)) (node (lf 55528357404677) (lf 106115691421857) (lf 15906480301) (lf 131951596797976))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (lf 99517413499043) (lf 106115557105825) (lf 69826572574823)) (node (node (lf 918828892453732493) (lf 13893025846) (lf 918828892453732493) (lf 918828892453732493)) (lf 32438613270563) (lf 7315529805) (lf 3195139)) (node (node (lf 30238247673875) (lf 16107823216) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 794649) (lf 3522871)) (node (lf 14966595743) (lf 864792845495992488) (lf 131407277777095) (lf 3473785))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 8412526037914533249156) (lf 1630403) (lf 13577312604388730732592)) (node (node (lf 1187857) (lf 15435874362) (lf 1187857) (lf 1187857)) (lf 103915728511117) (lf 647239) (lf 3162383)) (node (node (lf 88520954929301) (lf 15436071014) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 1810589) (lf 3260743)) (node (lf 35736342700049) (lf 35738221912093) (lf 7047274537) (lf 12080021511))) (node (node (node (lf 188423) (lf 11543199788) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 974951)) (node (node (lf 3422724115) (lf 1695811) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 123709085556881) (lf 3391773)) (node (lf 50031738724379) (lf 846777897163456660) (lf 12986944728738600452128) (lf 3318163)) (node (lf 106113677861009) (lf 35738356244511) (lf 132506789388489) (lf 14362402902))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 92919941079177) (lf 8560226109437932765320) (lf 17248788669)) (node (node (lf 99516339626131) (lf 13893173320) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 1761367) (lf 3309867)) (node (lf 121508719730837) (lf 855785096552431766) (lf 13134568226422340206628) (lf 3211631)) (node (lf 1351717) (lf 105565935485086) (lf 59930162339885) (lf 10201022488)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 7121298999747529801888) (lf 110620845065368920025317422)) (node (node (lf 647185) (lf 126456051843126) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 14027432133) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833297) (lf 6107586587) (lf 3375425)) (node (lf 12819095703) (lf 11584834534455804051498) (lf 130857454854310) (lf 3219847))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 11953832472922519257092) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 1695943) (lf 3293455)) (node (lf 88520954912905) (lf 1482805) (lf 69825498701911) (lf 3195211)) (node (lf 88521357631641) (lf 12953559221) (lf 7047258185) (lf 475143))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 8486466157489704943750) (lf 8523800663)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 132506252353681) (lf 3440927)) (node (lf 87421711769747) (lf 103366241058964) (lf 1013431976714698912) (lf 3514795)) (node (lf 7084274890716363292816) (lf 69823350956087) (lf 1080992019110461640) (lf 15301927012))) (node (node (node (lf 92919001391241) (lf 117659824472116) (lf 92919001391241) (lf 92919001391241)) (lf 101716168335497) (lf 647245) (lf 1720444884563640414)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 5839052823) (lf 3457325)) (node (lf 8117414155484147122316) (lf 855785096552431766) (lf 13134568226422339960868) (lf 3342703)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 132507057823949) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 9445602264933327044768) (lf 131957436039342)) (node (node (lf 1302673) (lf 548922) (lf 1302673) (lf 1302673)) (lf 59926403964965) (lf 15906480325) (lf 3350935)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 1567305453124927564) (lf 3506497)) (node (lf 18144022470681) (lf 35738222026805) (lf 130857387475110) (lf 3441023))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 13490495621) (lf 9445818464106941382832)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 3288719403) (lf 62128917192781) (lf 3227927)) (node (lf 720660063086346376) (lf 1387141674136125476) (lf 105784551419033653416149022) (lf 3539277)) (node (lf 123705863954585) (lf 103915996946589) (lf 62129453998121) (lf 1105987))) (node (node (node (lf 13745036271621) (lf 125355869110316) (lf 13745036271621) (lf 13745036271621)) (lf 26940786663461) (lf 4899512329) (lf 25233899624)) (node (node (lf 29139004465171) (lf 15302418532) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 12470404365078690807826) (lf 3260711)) (node (lf 15944730714125) (lf 34638307581975) (lf 1153045214430625952) (lf 3457381)) (node (lf 1335331) (lf 34638576148511) (lf 7315742763) (lf 16107233392))) (node (node (node (lf 6198790635083801870468) (lf 131953475846196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 876623) (lf 14093884494345342271550)) (node (node (lf 12147957909) (lf 14362992726) (lf 12147957909) (lf 12147957909)) (lf 91882494582086001678942224) (lf 14899929238) (lf 3375413)) (node (lf 2214846487) (lf 101717107974297) (lf 129757741613220) (lf 3457393)) (node (lf 55528894308389) (lf 1441187619047604256) (lf 15906676941) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 581699) (lf 13577312605488510992464)) (node (node (lf 1433759) (lf 1695802) (lf 1433759) (lf 1433759)) (lf 90671650296583557193433100) (lf 15906480269) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 126459138850916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691421747) (lf 15101305037) (lf 3195205)) (node (lf 35736342732825) (lf 33539064504349) (lf 57731273498665) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 131952670539816) (lf 13221666949) (lf 13221666949)) (lf 96218610196643) (lf 15369543813) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468971) (lf 101553310987325458780586000) (lf 3522841)) (node (lf 828750302635262088) (lf 1387141674136010772) (lf 1843297) (lf 3277139)) (node (lf 123705863938201) (lf 864795044384964764) (lf 128108608659625) (lf 1695751))) (node (node (node (lf 22541666230281) (lf 100067638165556) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 110514274869385) (lf 1941725)) (node (node (lf 10182728842672787832836) (lf 16107724912) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62126769446959) (lf 1802388) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 11437512784544503578646) (lf 1876069) (lf 3457383)) (node (lf 11208532131) (lf 69823216672815) (lf 62129722712109) (lf 92369177608216))) (node (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (lf 8560118009301034123400) (lf 1679555) (lf 141303419248833)) (node (node (lf 12147925125) (lf 15302516836) (lf 12147925125) (lf 12147925125)) (lf 106114751783081) (lf 712777) (lf 3522869)) (node (lf 4228112407) (lf 106115288703145) (lf 61029942616103) (lf 3375481)) (node (lf 55528894275589) (lf 141300197744817) (lf 1080994217999302828) (lf 10201579544))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212c3d2801d070a27e24ffc8bb10ae1f3c46b838513fb08044fdc01d13f3039409d46438c8627de2e589f5886a15d24f9c8b111da21341c28305042209da4f8c3a507dd27be13f89ed85fe27a605281b5027927163c786e0938717e42b946439176215c1c28642937f0a34045808d00ae016411c8357045a040c05680ab00b6008c01080550a2f145c418883b0fbe209421a80f709c1145e28b87ef0fc21fe4372c4350b9608442ba45178dca145c2878513137e26f6434877b8706271a372c2990dca22c449e864310991b9614c89c908e2218c4218643860a09da311c39b1051180e41586e90afb0eac1a4456987720d2228bc39b0a2e226a287c15f07de13a64b686c688e311c44398211108511c64e2820d10ad0a661c1838510c50a36045808d00ae016411c835506b20d5c116810300b601540028003000215f408784e708e213a41d483a707420a6441484790d121b4c11d857b137a1f9c2ac822d015e02b402c805b011a022c012802700aa001400189cd0b3615a43a887530d421a643bd87730c46180c14686e50d221b140a6850f0c8526f64de89c910ce21b43d489e910d126f63f7874393861fe223cc08d000a1b8423c89bc8a2f22944e2886089d3040c116808b011a015c02c823906ae0d5400080030afa043c23880ad0156023c01280230042001c27483ef0e221a6436386eb02be0a9428585d708f61cb434287430a2d272e2ce865693771324235451789fa145a49ec869042a23b2397c87311ae080c49e44e9820608b4045808d00ae016411c835706aa0004001857d021e11c41ac80ad0156023c01280230042001c00289cb066a26ec37b86f90df61cb439786a10d321a6c34286890ef61e0437687610da60a9411d85d713da1564274864293db17a44f5c5a10cad275e21a857093ab13242ab49cb820608b4045808d00ae016411c835706aa0004001857d021e11c427380ad0156016c0128023004e008402a800513aa142c4de86890da608ec2bd89d7139615642f1859b054a278c2b449d793ae2724433886d0f5221a441289e990e6113c4f3c4350b9611a24f2c8c50f7a25124f1c6ed13c31e143aa49df91321ec400e49d582be1b2c34e86ef054a27542f189cb939627364e489cc93bb0ebc4cc49d58bb6275c4e48869104a21cc21a85e78b9615c2238c0ad0156016402d8057011a022c012802300420154002800308e211cc2f383a1029a0a34362876b0dc9179e4ed86990e220fbc2f383350df61a6c36486ed13a9276e36386eb13ab057c24582a48bcf179c15286ef0d3a1b2c0af851513aa1fa43f6879d0fbe1f8c1d7837f133127564e489d493971fbc3f487df0fc61ff41bf85cd13952736434882510ee17344e649d981ee13924ebc7ef0ff21f7c4e1c5cb13852756431882510e2274e1c289cf839604f239ec67d0aad15f6045808d00ae016411c8355015a02ac04780250046008400380050006000435a86b90d121a4436086e10e5e1cf436b823b137611e40a689bd0742022c046805700b208e41ab822d020602b4055805b004a008c01080550afa057c36386cb0d321a7438886ef07de0a942f3c5e70bca273c4e889d313921fe42e387fc93a721cc2e3887693a320c447685c911e1273e4e189c9139b218c4128877070a272e189827e9393271c374c381070620aa2bec08b011a015c02c823906aa0d6405680250042001c001848b054a1ba437586a10d321dec3c0857d09d2135a4e3c0f70275270e3f487f90fbe1f8c1bf89c2938b172c1c189c3842a09f24e0c3130c6d26fe26f84db01ee10d4439457d8c8615f432b447988f2051c14649bd8e5e1b04047808b000e000c0a6828908f526ee1d483350df61a6c36486ed02be0a94245850b0bae11ea11cc0050006000408682390d721dac36b49b987b219ca4dbc09508f61aa44dac78f0e5d26ce1b4836d031e04824d8c42909c126be1f9896592ca0d7a4d6c51d09bd26ae1e7896792ce0fc23a6c74f0e9926a64cd8770934f03ac1a549a5872a0d224c6c98d0f25264e38c89930ce51d763c2875c934703dc1d7834a9343146c26f47078d3e1c1a4cfc3a5133b06941f9499b8f2a1e4a4ccc349069603ac4a249978ce60f2444d49958f0a1e0a4c9c69f0f311c163c28704932309242c9498f887612024c6c7950e1d262e28088e88dff1a7c37f498981ca137a4c3c1c9014926163bd864293070c4c0da8416930303f41a7435181ee0e0c1a846b18e521a5e04a86970d6125fe0f7833692fb07ec19b497b83c6094a4bcc69f0f1525de0fb833692eb06a41f9497386420ce24b8c2b3055e0784148496f8a3212024b6c7910e2125ae1d7837f082125a63ca875a92cf0d744b2c70f12c71e5438049618f061e14389495f80120254343878f0d512576004868b8d1a1a2a4adc6fd12b31de43ab4957863e0ce24aac69f0e31254e291848092a3002423d868b0efa1cc24a7c69b0df5253626783150c6d252e3c8878092931e044a3c7910df1070e0e181b30149251610182130039250e2e1824904fd250611a85830c820d7249fc38306920d2c49ec2131277038c00e46098a52120211bc2370c12160a49cc93909fa140c4744939921a13fc475493789fa141c3fa4935886a136a499c88909fa222a498c92f123e1684490492f8b561674492492d87320f0c495c2e907e1) (q (ReplayFast.packedGroup 6 0x1b5c2cc8979107e170441e85590ad61d4c34c87110c460fba36bc059107602ac056808b011a015c11c835700b620c441a882f06b201544bc883f000a28dc41c400584720d641ab8005000600041fb87130d361e0c36b46038cf2155a2f8c21b13fa270a28bc05900ae1f7c045808d04720d541ac8103015a0094011802100aa007c28b88230c0620942f8833b0df21a643c0883b144620aa51cc4c90cfe11b426c8556944720d441783b30cae16ac41f867b13c717d42fdc9530cd517c602c801f00aa008c081808b011a015c11c83590fbe180c4128355004a0cec37c86990f02288c02c882b00ae1f7c02d88310f4620d44178103014e015400f843508da15d42b882090bf617c400e84d301ca072c09b46e1899219fc31c46038dd21e8c41786030276081c49d45178dc2272441242a3851a022c046805700b208e41aa835906ae08b40a08103015a02ac02d80a7004a008c013802100aa007c15189e313e2145c3f787e10fc628e451e85cd147528f6106827b061228ee4bc87fc94731f8c3f0820d0fde1fe4518c5cb1385145e0118025015602b4045808d00ae016411c835706aa27c41ac822d0206016c0138055003e145c5028869109a0e0c1068277061225e44784a05940a16642e685c512f22494512c5590ad628863a986990f02272a502ca050706219c3d4884312f2288443b4a15889211aa502ca0504f925e62d58978940b285442587a5144a210a4fec59912f30fdc38cc71912f2195a28bc055045a008c01280ab015a022c046805700b208e41ab835513e2040c02d80210a2d15e621a857893c7007c02a8021004e008c01280a700ae016c02c80ab015a040c0a0822d0116023411c835706b20d5414682a313c627f43f787e10fd20c1450287f906761be437e86990d3a1e043ab8a01145e015c3f987ed00b61fbc02a8a310fee28de2648a3588da28ce21884809463022c046805700b208e41ac80050006000436bc6570b3a08ec36b86910d7213f40874a2f94521ff2516c5f50c7128062cc85c50ad615643fd49fd80aa00840138023004a029c02b805b00b202ac0818141045a022c046823906b2007c056835706aa0a3415189e314020cec37c86fd0d321a743c0875713fa22c44268385060a288c13f49fd93fa0e1451685990b8a15ac2ac88bc945b27f41c288490f6a22bc50f801d040228ae13d8a17145316ac32b4a278892164a4fec9fd1447166432b49fd84fa09fc51188af0f6a27f44244a23860a0bfc3d2885113d1280602a8021004e008c01280a700ae016c02c80ab02060504116808b011a08e400f80ad06ae0d5414682a31401286610889c293df1ad43c786c093c7284c3f087e9143a1f8a151c6e1054626fe1d383ef053e1c443a1c7910dd51b861d48335053e288c37d42a385461fbc3f487e30e8626fc2e686e0937f0dfc13f83130dc3289c3fe450f81d60342151ca19054621a428785cd144e21da287c8630f5221b414c89ee85470a6428788c511ce1ef445886e10b320a8c478831304ee26fc4a242a38bc60a8a287c29913c6080c28785990b9a0a8c2f188bf0fae237c00e89bf875e286a287c203053209fc513850f115e1ed44df450f86260bfc2874a278bc616ac151450f8fae237c483850e944b2514071813a8a1f143c00e49e384ee09f42cc85cd0546178c45f82ff13c50a8e151856e93c71f5c48389e88547278c1514a238f0a1bb250cc2990ef621b43d4886910e6218c2e589ee8dc309f413f894505fe143e071838b814a06d409a428d8116023402b805904720d541ab80ad015600940118021051a0e2c50c87df0dc227c441280f70c46143c504c51309bd1b8602c80570fbe208c0468a09011608e41aa80250046009c00f80050002288c3708824944720ac3d1882f0dd20eac3018207003a286e071834a9433023402c828d07162824045805704720d541ab822d015a02ac02d80250046009c02a8a190fde1f8451187e913e21f8c1068a1b0ffa1734184827a9447015c3f0808d00b2282411680250046009c02a80050002287437087e2943b0c14106837f04ed28660468059051a0e2c504808b00ae08e41aa8357045a050408180ad0156016c0128023004e015400f8a1913e228741c188670f5221a44218a1b10ee1734510c30904f6080400e8a1f81ca034250dc5ab143525b64b68752943b284450e8a1504f928762cc8a1b8ad61d4c34c871107ed28660468059141208b40128023004e015400f80050002284c370c33b0dfa1a743ab86e0942f285c1828309117d285e424831310b5284e14c8a1114260c1413b8a15841a080443387a913f5284e4e388629423271c42146e18ad615b42eb828b0dc21a24369859d0475283e34486b5021d28363a98a0b8d321e0432b4a09800a00042ac855b0476280e14589c50da526fe4a280e301a10e2e045808d00ae016411c83550156016c0128023004226fc5018831107610d419d86fb0d361b241c5815f0a26136a503c67d0cd50e2e1c588289407008c01280ab015a022c046805700b208e41ab8355137e27c4146822d00b6015450187ef0fc21fe43f48305140b08442e5827a9407008c01280ab015a022c046805700b208e41ab8355137e27c4146822d1403040c02d8055003e190a4f8c3a513e20cd44f9c9470e21190e4f9864313ff27fc10882051092) (ReplayFast.packedGroup 6 0x15642b587510d421d6c2c284ef021e111435c876b0e4d25b602a81030ef5122e3238a2488f3195c34e878684cb040c02a82650ef61ea2132c10300b601544de82530282040c05680ab004a009c02a801f08f20a4c3bd886709160df442f864b14da099450f801d140a09ec121887514ce25b452c4a0584d62812132c37d10be0a4c1328a05940a29be1e7887894db219c4ed887294cf0fe4532c39b10c128be22484f8943b25841fc448b891621cc5288201145e09f2245c867091511e61298103015a02ac0538025004e008402a84790706210c43683a7143a21cc14f887114c621dc2648a6708da29940524a6794c621dc1808a6714d71a6438883f894cf1bac3a982a514b2176c43a86130c6529960db81370c0713643014a638b56178c1fc896d0add0a7e1d380ad0156015c0458025004600840018001053d287623c838310ce007c4edc43513ea081400e874381ca138223cc10300aa04f4129801f00aa00840138025014e02b40818a1d138e210c1d3855f0be221b45178479036e0294163830106ce21dc42f85ab0bc6192c32b82a50e861e0223cc3a7015a02ac02b808b004a008c0108003000221c414fc3f90e221a6437589db053e11e4507c4fd141d28be52882410486217c43a864b1443288452c4a1d8206015400f89c710ce122c43949e38e320fe23aac20d0ad10d5e2f6857284a70a3402d8057004a009c1ab87ef14c6015c1ab87e914ce008c0128a6504a60de43f2864b14b61be434c87810eaa08444f1475580ae0d5c3f4825306f21f943258023004a299452d86f90d321e04533875513c71fe41d98a2f0cf61fcc3f689e28eab015c1ab805b13ea1fba129c05706ae1fa4533830500aa009c0118025051a299413f828103be08443fc8a4d0eaa1f941248a6904a51d56325831f14b61bdc37c86a10d321c043c0835d0782287433d8a2e84a7015c3ce80ab0116009401180270042000c00087fb04a629641a987550eae043434d869d0d6a1b2437e868902be0cf4360850b06420532526c9fb048e1f9452687fa94d30e7c3f34a6780ae0d5c53283550fc129963f489dd0fc5298e2cc85cd0b8a172c3fe87fb0ff2191c2ac8a590ea21a843ad89ed8b06181c3ff49dd86fe1e743f689dc8c8725141a280d0871719f420c4357851a040c02d80250046009c02a801f06ae0e2c45889ed06fa0a6443e8a5b0dfa1a743ab86430b8a172c515c8bd14b222ea321c01f00aa009c0118025020605041ab838b00b622c414689ed06fa21f4325829914b61bf434e87570df21a643c087b5115e0a4c50f801d0402190c12188bd14b227d445d46439456190a530c20105f208fc13d49ed93da16642e685c50b9622fc45e88bb0ab2191c52c87510d421d6c2c18607118127b63da88af0526122c52888bb040209f414082410486285c43e88bd0c9627b452c4a53847e09da49dc46b08d210c4269438b86ae054c081805b014e0094011802700aa007c1c2830514a6231447387bd127621a41c5859914be220c52080a5036a04d4072801d0402090413b4a5f8c96297618f833b1417282c37c4a1d876610421c5c7bd11ce23141828385050209fc108820111da007450e80e50715296e18f833a94b315642ce856a943b27ec1238883149a23ba49dc305070a287410683ab14920d1c0f1893a94a70d5c14681530206029c012802700aa007c52985990b9a17142e5897b0f9e1f5c3e985590c8e15ac3a886a10eb6160c30387da92f717342e28a5b070a273c1828a5904d225ec1208a5692f725ec1d98a4894b30e1452c4a5b870a273c04e8a5b047e295a52dc385013a29664e7830504ee080452bc9f91446007252ac64713d5294e1c28305050209fc100805114a327e4527c38d0039293618f85590b3a0cec525c95b0ad5291e18f835c94270e141498a4b10ce21b43d48a1313f204f400e81b5148d292e10683ab070a0d22524c2ab055a127c0414a47847e0292522c9ef021d290e09e81b5014a290612289fe947f09041b34a3b858e28de0c280a494471094213847f1196134c2324a1184820db24ffc3e306cd0d661ac887693fb04f40da89f1014927ee17f824504fd27c625684af08d51b3634f86cc8baf1de4377435780b60d5c46287bd116221341aa85d710d11b5e12380a48baf0ebc28b43578206029c012802700aa007c1ab88490bae1b5c2cc85cd0b8a172c42d885910ae1564323856b13db27ac4a5c94b0ea51b5e36b855f13fe27d236bc7a510a221241c286d68d8b0bfc05245d7870a0cbc5084357820602bc05680a7004a009c02a801f0ef60d5414c88630bae21cc36285f10b32173443b85e306ad26fe3b9893f8f221d4a362c7a910da27b22ebc8670b961ea42eb820513f5175e3d4886d04fa0a0416289e8891710d409d857501ca081400e4355851a02b40558057011e022c01280230042001c001800107520cfc37b86fb0d421a6c38086c90dda057c152829f0a16122c2eb847b08f21ccc34486910d6a1b14086810f029a19541aa46d7827a06d405282ff0be30a0413f81df0451145e1c1893f07df080c1a4438d884a109c23443598bc616ac1abc56f0ea61a643b9862686ab0c9c1c6835c85470ebc1a4428d815a02ac02c805b00ae023404580250046009c010823906ae0d641aa828d054620c428b89f1104a26fc41185f11076))) (q (q (ReplayFast.packedGroup 6 0x2094003880101de02b405580a7011a022c4e3850d06ee06fc41388390c9602141ca816507f220a4272870f07860c9c21a86a110761c04002835c810b20bc00f87a30206050440087df01de034400e834f040e149c0b784e508620212277c05900ae00043ef8007100213bc41581bd02060154286c0f1026d13be000805900ae13bc3ef410d905628141cb88288003015c08681030282000400387dd0f3a1fb407e80d1128a10161dd834e86b3039c1a5416b86960d24073894480071f2c4698002821b0154081877b0001000e1dd85168003015c1ac87e313b61fa400183790fca043437c86990e92001c3ee805b0fde050405780ab014e022c012802300aa007c0008a5f0fee071428e850d02d605a41d88405010a1b0626185568a1b07142cc879d0fda03a451c801d0ffa16ac3fc8435040a15d2001c35900ae1f8c08686f90d321d2400380af0156022c0008a090fed000600180010a1a052c50786c08a1b1434285854694130d6402b87e313b61fa400387dd0282029c00f851d038a0ed433e866b083205b424f83050109276e02b80ad015600940118783940a1ade1cb87e686b3001c081805506b21adc43188050532272235bc0070206016c05380250046009c02a801f021a1bf434e8757029222c4408868d870a27220a4c14906fa0e1445787b5101621f452f80f10b3204dc4ed81bf117622e452c84fd117a122e51788b68293122c40787a1102a202c52189f9027a201c00e81b514be02942cc82ff139d043600380570116009401180030002296c19d810d06421adc0a4868d0d851c9e2e589da86b3007c05580ad06b20df4277885f00b621a400388050f52040c02a80f1026e2824389869b0f0606fc438864b10ce015c0458025004e1c9c34c87530cae13f42cc886f13b621cc5178a5910e9282653783f68e4f000c000871107ee0f0c27e872693e314840df89d48e4f29140a44689940a0e5c44d44ef8e4e1be434c8711000e040c05680ab00ae022c012802300aa000c0008a0507ee0e5c0a486c10d121ad4086810f079e13f441080f1026e06fc48e435986b2001c02d881102060154245c0f102750d660818025004e015409d83590b3217142e584ef10ea122c43944ef800e009401387270dfa1a743ab80f1103a296440d43598206015409e813b000e02bc05680a7004a009c00f838d13e228243d4880509de03840d7801d014a298411f884304fa0d64102872e941301541c681030276001c05680ab004a008c00f87270df21a643888a0901e227e43d0801d139e0c2440183a307f128261c6813b01e227e43d0881f003a276c40d83f70b560f0452f8a3f100d27fe1d18397108d27f61cb8808939f09fc0ef8280939306f409e496d848a029249dc3cf0ffd1c9e003805701160094011800300020cfc19d8397063e25b40a444ef8f52201409d813d01c206bc00e80a5047e0c0413f42c586120844140429f81e20a3629384de8107081413e40078206016402b805501061f7c003829f1391001e162859900b2015c041805b10620a34047808b004a008c013800700060004412893b0b8e170441d883d0c8e156452c87510eae1a8434e875b0dfa161452d810d0d721a4439384ef088924ee041805900aa008c012810300b620c402b87df058a209450f882b0b321e8c41a80a7003e24ec52f882692770dec4e7813d14ae06d449d80a486ab15ac3ab869d0dfa0cfa162c05900ae020c3ef810300aa0a7c4e4805901060a7c4158835105e20941628355104626f633d85f5076617ea162c08300b20b14412493b849627fa162c08300b220fc00f805500460094053810300b620c402b87df053e20ac0a9835510460ecc162837b104e192c52d86f90d321e0432b85ab107610d42fc8570858b20fc3d18835139e29444fe82fb051e292410481df107624ec4ff85ab058a2974413429f853e0164041882f003e1e8c081814100ae1f7c07b80d1003a02b405580230042266441183a707f21c4434c86c71412057a14fc08300b2008c01280ab015a0a7a4ccc3b90637081c1a742c58c8e192441e8449106d0a7e512882484cb081c2b442538f221b1a041c28d00b6015c047808b004a009c0038003000209943f780830b3217142e587fb137a1fe2041c05704ca016c3f78253015a02ac05380250046009c0108055003e299c3f182c506ea1f94325831b0ffa020c3f0829f074e0fac2648a6b02a61b1c0af851314f1020e3ce87ed0fca192c18d87fd02a60834184827b01060e541a78a4901d6078c00e46eb8772190e2fa866a8107054c32187110d321b1c0af851309b60ee42fa843101060aca2bcc5db0c650c6e32187110e261a6434d86eb0f060c6c3f083a714c60a943fc85db042a15e218dc20d0636195a321ca7507f10c6e2d589f50ff10b1602b826514ce1f8c3ce87ed00b61fbc12983eb02a6050408180a700aa2664321827d05020d34162831b14e21f8453d829f853e1fda53dc4c908da136453cc67914e50c6e1f583b9063529de1848a2c94eb0e6c3f34a738a9a155c0c381ce94e30834184828094db092413e4a67943e094a512c3a5140909961298265143f0e9405680ab004a008c502c33f14d61be24b6c9ef021913a627483f884cb0a3402d8057011e022c0128027000e000c00082650b3225b443485c50b9621d443989bd8c8e) (ReplayFast.packedGroup 6 0x20642a488110b7216cc2d785a51002207c40d881d0bde13fc28488170fba1a6c2a5801d040a090c2b986290b1d152e072811309be152c27b469b842e10fc2ba45ef901e205428686231032152440885b3103e17bc26284808bdf14342a488110b5e206c2d9881f0b72200431188190b32205440787a109fe142440b87dd0bde0c5418080a50a72045c27b45ef8bde18e22a4c50d0c4620642cc8815101e1a6c37788170892152440f84c91466118a2a4c4490b3216ac40d84f3086a136c2a484628ddf166440787a10a021f74377881f0b5616d440d8801086a1c9c10b85748ddf166440a880f0dde206c2d88801101e205440c84c90a021f7403a8a348e5b045405246fb832a0fca377c4350ae217be2f784808d37207440c859d10362054407869a8d9708142b946c9902a203c24046c78602029234dc43512de136a346c0f509c101b60368685886e11a2311c815101e120428188110a2f254c238450d8cae191441044718862136a181c317060602921c5c6450cad0ab6342872d08f508e608c8a2e82d70c841cb8336829f15642b3410d897a189a055c44f0b8a112a046c66b0be61202042c18d0a75016631e867280af256c19b402185a20b2413f401f8ca20f641af400583960e2a000c059000a007c02b87df0002001e077828c8003007c02c8057000a1f7c081805500020e044e340018042008c02c80ab00020014056882b1002188c003401f800a016441280570fbe000408180ad01560094011802100aa007c4008085037a1432042c10d1049007e0428828800b015c002816b0fd2277400f405b8c0e187a00fc057000a007c02a802700460094053805b00b2040c0b587e30fd21fbc046808b055a053c2cc85cd0b8a172c3fe87fb0ff2191c2ac8a590ea21d5c350869d0eb61bf452d823913d9053e53487dd0fce0e743f08321029e0de419d87e50df2192c34c87810a2d0ab6002805700460094000816b0fd21f8c3f38321067a1bdc3508709055a0de423887e48a2f1fcc3f689bd14321ff451487f888e31ffc1ec8390855b015c00282ad0fc5053e3f9879d0fda0c1414089cf04fe084400e87f901d22934068814f01490ab602b80050fce015c0028023004a040c0008321067a1bdc350870907220f043ff83d908e1078e22484fa82d7015c002802500b61fbc013816b0b3217142e587fb0ff2191c5068a0082d7015c002801f00aa008c01280ab015a1e0c3f18517072a1a340b587e107321f9a0b5c7ed0f3a05ac1ba87e5041a0d3c073801d1276078c4e187f883c708341ba87e50c9628f44bc826b03c61ff42fa82ac8d1b29d43ee4517800a015c0118021000202ac28b815b0fba009405687830fc61a2607e828c82d70eec0b545178d8e1a6438880ab09df02b41fc447186d61f921c6c21506990cd607783bb02930e0c1a5400580aa040c3bd8001020602b4055805b004a008c0108055003e001446287bd10d21a244588385029220440de813501c2007444d8335073a21341828201139e09dc2cc824114be220a19ac38506420cf437b86a10e120e441e08a3f11060f644794149810a226a002c10300aa0cd40028149053227244314149820601540a4868d0f6905260a98103014e0094011802700aa007c238838d06fa0e1443e814914b513a645d85ed117d0e361c6813d037a22d42778849073a22521c6c8af13a60e32238c1530206029c0128023004e015400f8149067d05861ec88c0800b0cd400f80550046009405380ab015a040c0b0886109d20cd400f80550046009405380ab015a040c0b087a910da219c02c8057011a022c1cc88430a2e21c4277837d10be192c19383c307ee1c3c350870106ba08b4002887308e228c2277c13d027606bc07084ee8a2f01540818335037e1432274c335003e01540118025014e02ac056810302c2218419a801f00aa008c01280a7015602b408181610f5221b4000851710be0df42744517864e0f0c1fc870f0d421c241c84161940a0e5c0b0837d10f6296c37c86990e220fdc155c3cf1155058650283970f6204f409d81af01c20584155438d871a173451142ab872e0e5444c889f13fe00740528201051e0be41554335800202b405580250046008419a8517100a040c05380250046009c02a801f10160e1440a87a1027a05240da8a5b014a290440341498dfa1a743ab81488a2f00840118025015602b400083350a2e0e1414c80851129145e00f80550042008c01280a700b602ac056810300020cd402c851710c6284c42188630f5221b443083a102b61b2c34e86ef054a04ec09e81b5014a218c17f87a910ce27e400e823f139e273413b85cb0bc61cba28bc0210046009405580010a2e1ec4042c321073e021228bc01f00aa00840118025014e02ac056810300020cd428b839f0752227c44a884713d222544bd8a6114a1145e02a80210046009405380ab015a040c000833502b61b2434d86fb14b60cf419085168e9314bc3394517913e21ec5218894866b0cd440289fd14090cd619a8a65000d13be052801d05f208045294335874a0cd2274c13d035e0294122836c89cb1a843c98672866b056c364869b0df60cfa042c15b066a253c364400789d2056a000c10300b2015c02a8007000220043ef84ef104a0214077882b0dd206f409a408580aa0164081800100b620c402b87df09de)) (q (ReplayFast.packedGroup 6 0x1b52392c77d0e491a1e3c786868e3f1e3c38f46a78f1a1a9a38dc78d0ec91b7e38d86de8de31c6c37845118f221442367c74f0e551abe3bc87768d571de43af45118e82144226bc73f09ad123639b848c83031b3c0c040958d5e0252353c6a701291a4e355809480131a4c004468f8d1e002234ac69500111b1602786c492db0df44b64107808e041a359c6510d650236212808c92f719144bd49cb8c8e272a11bc653046d260e1c2898293f71734535414f8b3a053a055c4270155007e193801e858b1724162461186f227ea11ec049047908ee024823a89af108426b460f8956183a217c4ab0c21019e20e842e808b01140334065808a0192031c04500c5111e0258446888b012c22244bf894a12fa260c4a50981043e023810e80f7013403d4077809a01da03cc04d00f1134625684d089a712b42694121809e048208fc04f023d094602882508a7712c429d4441884a110230ac4b30c29185e25986168a7b12c429e444f884e113a225c427089518662598618889b109c2264a61809a2982042c4b101092aee30389b58ab2160a3a2c4fb11ed1b76224858c8d5b112436e45378d5a025223dc53708f626d43a246878d0e002255cc5b10b6a248255bc6010b051c2e38d870a8f2b1bdc384c7950e1128ee05c8a3a956b19042b344e58a561392559c5671563190419d49858f2a2612187c30f05fa0292345c0090d161b0a53ec99b0efd02260378a7d027e127401b8088955f04741b54aad893612741574aab823213d253ac89f14e92aa62da838a954f01d409f4aa58922126c31a47538f221d4c2b746d18da20252551c0d3026d2a8630085968da31a9c3c686d0953f026404b83e8953b12c425685548d5b1dac35644f189e21612504c64514112a6e0f3827a953307dc42b4a97863e1cba54ac8a3115614bc4504a93870a1062548c44909e52a3e08984f6951b12cc257859492db0dac1b4811512d92a2e2d085b311dd2a263008670939b19144e646c5882610640c786c4950f0f941f180a4950b07ec0f7883a95071e8c2dc87bc95030c443624a7f823204f250ac075142929f603780be94f712cc256863694f316d432b4a758f620292538c10314df14ac27b4a6b862a29a6039827e8d071e3434180088e431df43904a678492299603a827e8d4b1df43524a4186f22902531c9270ca6224a530c0b5006204bc03c4a5b85260efa526c3af14930dfc1a34a45873622aa39ac73508f5290e3508654946f07dc2d6826094670c841cb8338943f0c7c1b049b3873e0ce2137c36b04de0dc24d5c36d06d60b3c51b4953848a0da2380c3f30df30f0c45546dd80ea11a2083c109020e257a35fc1f714b51a6612089b28cab042c32a835e86170c2c17d80a4847f08fc07b86dc887b247433e88c0847f238c485848110f2292421888f30d7e238c4858481149210c44798a45093210f42148549124622ac19080d30262197432c89530fb603c40728821003a0e7c19c85030df2247434c867d0f02230432b823f0c76192c42089ab11260df40f381fb143e0acc42e45499216238c4a985488d7f14243ff469f8d3e1afa098c1310dbb1ffc28bc5090a2e23ca354c6a901291a8638086a10c131c3c1f942098a0e1ffa098c90b11c6254c240851711e604c44608209149917ee2ac85808413072c519413187d6082409889228413298448588e312a612043ed85f7087617ec271857701e2039410483be8263298443c851711e6291409888411216238c4a988ab047f07dc0b586f90d321e0432b863b09b610a44d541319156238c485848114c221e4304851711e6290c4a9832112161f6c47184df01a603d40728339003a140c37c891d0d3228cc38881310ef60fcc11f86dc94c3242c471895314bf03dc26f4a5d81ee0d2a52bc95b0679294e1dd8a5181fa0d2a522c8e3121612042d78a450876248a526c5031239292648588e312a6136a522c8e3121612042cc85b30b5e24a449185f30ae1290e0ca890b11c6254c2408a33123a136c2188a3d8a0623ca51cc8e31216254c51ac0f109bd28ce2ab848f09b528c624b84da831b06340a84a258f161c1c3974a238c96195a36ec3c10786288a34ec69d0db9288e1b48892927717f449d4a1f84820db41b48115058e0f9a3c2c24906d1124e24984910cd511e612d84790db91b6e3c286da942708541bf8348941f046c1b64a0587362812504c64b11251cc6398847a940b067c1f94a01823213e20c4c22d04b5033e067818893db0f0c1f849e985de0fe24edc11906d5274e1e08368939b191c49349c98232270e1be836a937b16fc2b949ab949605aa096c12d04ed263e2e686388c13242c4718395073e0e74410885d0c12261e2fe866a8a2f238c4858517090125ee323864b124e08e4449496f84820da20f8c1f104c11cce1cc83f08d2311ec3488732928b040c517493b81020aca1eac23107aa0d720c4c18902a11af63a786bc91330e743c9c32112fd1e0e2df86ca8ef706dc4c3475b82320db23abc4490b7a164a397c653046a0d72393c04700920d82377c59f046a096a359c31f074626aa2d4c2350b520972046c08d092a1202311c50d0457252419b42238446003c115421d838e0c441c2841681bf002406f86830f1a1aca104c21d041200722f7c43b09b5152e2de89f48a93263c26d450d901e1e8428685990c46) (ReplayFast.packedGroup 6 0x2dee07a84e1006b00d409d4b79886e1a32164c6390c5e0b2430c4add83ee2b725b2cb650e1d2cfe2c981df167d2dde2f1862092ef0c7c4bb47458e8a211a5b4c89f15b62da25bac75d0f2e2d025b9c1c1062210625b8c89f0a5208c25b7c1870a792db607a80e513bd2dae5aa874496d32d543354b6784160d22509c3af14251a661ba869896ab227c5aa4b6593361d225b1c5ed011a15c25b0c2ab10f52d7e218823096bb13cc27c81910a752d6e44f823096b30aac1af4b578bda275a5aac52304610d5e2e48356879b0f345a9c19d07e52d460ff833a8d8f0c543634b4f863e0f3c1af46b1888a1c9439842338b06160411986b108892d360c1811e969713242364b4994160ce25a3c4db09be00fc2204ac58a322b1224ac4e1092a137a396c0d91365093e1bd8a8706d20dac127872c968b0ddc1b6432986520cac343445788ae009c283806500ce1c7c3514b438cde26a430f4b418c9e14bc3374b3f8b2616341688250967b20141d88842938b0edc073834e82eb0f1c0ba83f28ecf27143b3860e82eb05d41c843d78ab615921eac32707a90426193810907ad2cee116836896731e7c40689b687a30b6c1e883f08afb09342c7421b843615f259bc3d90ce12cd617681a707f12cce1d683ab10052cc647e88d50f9a26da597c96107e107c602e81f0820f0d74083835e965b069c349425f84c2076412f423d847a097a1ebc3d706bd235e3f9801111ad2a565928a9496570b8c1304b29931617cc45f4b278bea17f45894b258bda17dc589c907003600445894a95924223fc2f9801b00222a52582c5f516092c8e42d85ed10ad1e463c888489643210c2fe89ee963f0b941778848963b0f841ef86a8963714c43394b1986e60d2246bc7f311ad2c5e2fc8576962b0c841cb8390933b0e6c4ce402584b6009412f4b1380320072588c3c90e651086210832710fd2c3e1d783bb10152c361b9834a961724a433c891c961312942558624960f0ee41dd8802960b17e44904b038cfa19ec48d47578b7a1d5a580c8f90cf224121e2c2db078a0fc257fc4ab095219ba210c42108462612575c53115d52bf61ed860b8c1619c2579c83515e52a86338822d15412bee10c834695c70e5c5714af98bc21cc257bc3c90ce52bd62f6857095e7004400d80190e812bc61e48ac886170ecc1854aef8c0e19343374aed8bba156c2b34aeb87ba19ca219c4330b7a15c218ec09f012e0c72574c607159226a43104ae785a6185a572c3c914090c2e20c841307ca0c2a4c5c8b513152b8e51983c915c52a660f78a9895c727cc1f9411d823a13e2570c99b15911aae35586fc95bf0f441e9869295bb15642cf856695b717cc1184ad98cd617cc3be4ad78bee27ba56ac3c90e9127be43689ee95a707cc2b3412186d20db40c780cb02412b460d4819f10311df6443801b002200643be4acf937e188208ec11d0a7613ca3abc4490eae16341688616959b0f241f88acb931a2b223a4c64f0e912b2632686070ce12b1e32982350b3e15642c24ac5898a155a118c01104612b0e1d9874495830ecc3214abf8a5a14c44db4abd80c216dc130407d85c601f41524aa390a2216c2f988db8022236a54ac0190e9d29ae436866b0be627be00d801900221dda4c5c01b003200443bc47918cd617f445a890d00361e423a2c89f0e89234e10383488e8b2434469454592c61c14387879707ee151433946e782061d12004c0090dce0a2a486c66b0bfa0042471ca9500b1237e54a867291b7006400d873e829703240a589ef021d1cce170873291af006c00c878c91a719ac2fe8231803600644ef41078462041a467c28512bd041e117810691970b9431348c99192200c1cc880891930e6c1d38846850f0a1c1c748c58ca20d72457c9170b6220e2099c27b026609e2440c8d111f21f244af4867863e1dfc3c589630dfe1e8419c81031545212e18382f914e920be1828385081d203e47d85070fe51ede3db88fa8fdb239c28188fa8fb71e34280876a8f871e3c283878c8f8324dc48685010fed1c0e18f87a10672251c38147b9923a13f448a47b789fa23da3d4c7a913161fba3d4c4ff0a121fd2261c4c30fee142447544c38a0e140c3f740bf80e2133405f44a18862130c28c84a08e6b0c8c192895c8d2b1a4455682af0932138a348c49b092e138a034c069017d135e296852f0e6a1a4426b86950aba26123d2c80103ee206a3d0c31f06bd1e4600c8778803b1f5c00e478f8f961e3a3c6c79d0f191df63d6877c8ef31ed43bc47778f521dda3b5c7c70ed51d963e987648ebf1e843af474f8f9e1d3a3a3c7db0e8d1d063d187408e7f1e9439f47378f7a1cda055c4af015512063e184808e1b1f04386442780a6109a20dc7b70835113e257844e889712bc225444d895e1132395c7c30e55111e2538446888b129c2224447883e111a222c41f088912063dc84808037006c24040118022120200cc0190901007646f801c8f1f234c00e478d8fda00723bec88100391de6457801c8eef219c00e476b919e00723b2c8db00391d7e407801c8e9f235c00e474791c600723a0c82f00391cfe425801c8e6f231400e472b91960072386c8c90039109e213801c8837106c00e447f88fe0072212c42500391a5638686948deb1c3437a46d98e1a1b6204ac747012900263a380088d1f1dac34746d58efa)))) (q (q (ReplayFast.packedGroup 6 0x11445380a90b8a2eb40318713132a022a031c0d906aa07dc4148045114e02a42e283a500c60ce44a387810117195c2858ba880c70d540fb882903f6011445383a5033e0fcc1fc82bb05ae0f0406c80a90b8a07fc0f387af112e0c7c192873510f61b0c379824906e209ec0818055024a1aec35e82530f12022c32b85ab05ed01161aa81fb108e07dc41481ff03da079c054845100c60e943d78897113a191c2ce83cd1146195c3bf878b12d2255437f869f0d9a0af42b187e701b2067c19c83f9064a1cd415a86870d861a8c0458045173605fc09242bd8c8e195c3c58955074a0af41f8456380ea227c3d882ab10f60df42b1827705f2212c3bd855a8ac70df444f87b1048a09043bd8b6d027d0f36323835503ee20a40ff81ed03ce02a41d287af112e22740d289cb0efe1e2c4b189550dfe0fcc1fc83c105760b5c28387e700ea13f445084ef10f60c7c1e6833901ae257434786930d720bcc08788a906c21734116827a89df01d41be8119027627e451f80f513bd0d561aa84ef175a282a277c3550152018c0a985990b3a16ac45388a909de1f9c28585618a0e228a285c50b0a022282285c4c9113e11245af846289df16ac454859d114e16c441485990dfa256444f87b100ea142c27786c70ac2228c2648b4b085215b42ed86790c71158627e88a1098211242668a75048e164a277c0750dee258c2ad887b063e13bc2b088a309fa228408b8a2e8ac313243018b4a8ab70df408a813c8a6b192432588a1047221ea285c59d114e142c2d8882900ea16ac454859d114e166444f87b10d8e14d42648b4b0ef610a430985790ad914d61f588a303a61334260450b836e061c45184fd15222282277c7b1113e01d4223887b0c9604dc0818b5888b304fc0c1813a888f0df4124827f027e04ec0c186c686ab02a42288063074a227c3d887af112e0cdc19f831f06460c9406c80dd10f61a0c3f3871d06aa16642d8859d0b5620a445388a906fa092403a836d04fe045436343558c7a195c3c0893f0ad6159c24480668153018c1d2889b0b5e02a428188a3054f146c0adc4df09b6034c21483548153226c2d783a50f620a9c2bd8647089a02a432b84ff0a121e2c45087e712aa28045b083f0815307fc0f685af00c61ebc44b889d09fe142445087e7140221ec45583cf0579022e04581a10152056c0af850b02990af632383a50cae1dfc3c5896912aa1bfc1f9819903420ad4349895d0e6a2eca15ac2bd0572160a153c1f7105207fc0f681e7113616bc1d287af112e227445382a705ae0c3c3bf878b12c6255415a80d701b21a1c3f3844707e606640d086a9175a0b7c15c88a9148e170c43d824906fa09e2223c8a710520f043f3844716c10ad6187878b0dfe25541d287af112e0ce439a82b50a121f9a15ac31f10f609241d287af113a11641be83c106da09dc1f9811500de06640d08a75056a1a4a187cbad0cad0a9e1d285af0a06228c0ff82a703422eb432b878b12aa0c3c1f84459863e21ec223c24906fa0da2187c5af0cae1e2c37f83a50f5e225c44e851b09be034c4558b9506710a9e1fc87110e26251c4ca86570a3618f45c84063874a1ebc44b86410c7615642ae830f054e226c2d784a10cae1e2c3c489550dfe1b3c19c833701ae036406e85630d0e1c8c351844700c60684277444788b213fc22342a78ab2229c1d282a70b8a128441442a78ab2229c1d282a71146128441484fd0a0e22843f384490b2613e403682430226277a250c63b0c8216c40fb822b0cad0a9e25088a909920a9a250c30f0ab2229c2ad863b0c820e943d78897113a16ac32b877f0f161e1c4b1899b0dfe1abc5d88339066e1da406c81e703ee15843f388290c3e189c03a8601057a0b5c17986dd0d2610bc13d88a10a6a2be2153c89f046219e41f58153065e17cc28f86390cd60efc15384a0861f12d42ac88a707d6054c197830f0b3216bc2d885ab113620a445484c1114619e453b83bf16d1130627e8507114228543f3430f896a1564453863b0c820e9432b878b0dfe0ce419b80d301b207dc3f38829061e226c2e2807508d6112445084df0a3613f4451430f874a190431d86570f161bfc19c88970f5e2ec439d830f01a612e44d088a2861f15644538bb507d6054c19788a91136170425a830f09fa141c45087e7089228bc2358b550252137a187c4b51152227c3d888a3098219e428d80a70aae2da453981b7077e0c3c5164bb58c7619041d285af0a06228c28d84df01a62d2253bc67914ed2ece06b8338976319042ae833901ae03744ae4baf866e19042b54ba78b7615c20e0c1c1174d2eb632288aa9757099c2334357842a0d5a5d4c5ab11512e9e0d880a4815f02b40578626952706f45494ba58c8e169c32b4ba3863e0cda5d0c42909b526b607e89ac84af0c7c4aa86ff0e0e095c1f84b9f81e213725cec1fb108d095e1ae8257066d2e6e35486930d0e1cd406a833897332ad419b4b978852138a5cac73515bd2e4e27b836d059e064c1f345fb8b36193430385fa9577166c55d4b9186722e3e06984de971b09341b84b8b86ea0d225c4c0d309c12e1e27c84f30322032c08f4b8588922d7255fcabf0cdd2e0e124836c9683181c5a04af9845a092443d8651079e01641ae45dd8bba2be23b8cae10ee12e0608184f496ff13cc08b853a96fb138426f85230881) (q (ReplayFast.packedGroup 6 0x9041b580cb01fe1caa1aac32712cd0a5618f83cf1189015e4288907160a240c54a805706aa221c2ed829486ab198444f8057116a0e6458289030bb60d541e6886d0642159e19b8a910df90f361ba834b07de0d241b6803d16350d560f381fb171621b214ac59d113e22d41cc83270786288c3bf878b0f021c244aa893f071e0fc414a814e80af2c1448185db095a12cc33d83cd06261664330889f0ab20d54436832103f60e7402b856686ab2b641bf896b06920d2c1aa821306da2c6e065872a960b170c5464af98b920c4c53d4adb8cfa0714290855295b30dfc1f746bd8b42191c50686bc95472ae441f463d8716249a1b1caa30ac50d6e1b1863d06b52b3e1268b8d02560da2565c6410c760d72561ca710ce508ae511831f04552b0643b82ef10492afe2fe801a9577081c02245258862149426d4ab187b223123bec5230ef92abe06e87349547181c5674a9192b2053a536c67b14da2b6253ac67b083129b6294877c94af0f3c165c3c910f507d6345836903ca0b2c1f341e983ea07a44ae46d186f60daa0d6c6d1035928fe02c872e945b19445a746b1883e1ac234cc0150d31111e2e184469283194c4a046b189521ac235dc3790d7502a620e80a88d33005c34c4a1590262ce24d5c63f135512862df84a08e5b0c8439649c1964e2a8a4dfc5ed174d26c65998b3c93072c1459148db8cf62b02433c85111b502ae02980aa889f014c227444d80a61132425c3af16c51ec6079877b84260d3203dc0b500f501de05b80768ed310d427046a18d42291a398c13909c204ec05a843500f51c8e24784d08df70924370431186220fb2155c24905551ac6297852d0d611bce29189ee8d771aec5b98a868dc316fc2c946d78a462bca367c04f00a613e2366c5e30d7a26fc02d444b80a6112a361ca87155e0292360c3b50a5219aa35ec1fb0bc6158a35dc41108260bfc0e046a38486163a34fc18b07cd1a3e08d84fa8d170db40c783688d07186431b464f8bc607ec52b85628c7f013c028836c806709e4019827e8c3b083c1404603842e0a022f0c3ef0ed50fd656583f48b2b0eb458645358c9e14d22c1c4df09b603ac21245798ca22c7458d86a88ac715642cd85668ac3193455d45358c0e2dd4288c5590b36160a1f6c073050106ae0d583ed071e076c15b895e8a1709341b644ef80f604f226bc139006204f2260c00d002e089a250c217040a109c2c943cd8cf627021dbc51b168d0dbe2e284490b290d5605080a307d10ad61c08a1a854f0e841c84159803200440804045876e2602002c005114601141874063845a09da022c063008a225400288a3070a0ad40ac423182220db20acc87b16aa192c1538045112a056433d88a90b56195c3c587810dfe24fc022889502b219ec45485ab00c60ea44238305072a07fc0f3889f0cb208c415983318932136a153cbad000a228c153830f8a0e1f9a17bc38506220bfc54380a505bb04541b742a7808a2254031800511460e1415382b510f50af608889f8854f018c0228895070a0a9c32b878b0dfe1dfc4b480051146157c18f833703ce07ec42383b3060a2dac33d88ab11520af42bd85590c0e160c116827904ee01d42e742bd914e0b7403a82bc85bb0a042e282bd8a06226a153c0051146018c022889502a6227c3d885990b5e16742d5889b114e22a433d8313057a21ec28387e7070a01d4153827f0dee08b41238963148e0f0410e898301490af618983790492250c4fd8075150e105c1b7818303a10536345814c856b227c3d8850309fa226c4508075023213bc09e81c7150d0a9e189838500ea0a044a181e7174621ea002c045112a001415380628557171451342a7975a227c32b85990b5e16ac44d88a906262b6c3704005808a225433e878b0dfe00143f380d90a3605645618b9d067d001602288950f161bfc0318005108e0ea40fd833f03db034c4d04005870a0ecc182800480c7018c3f3856100c61f9c06c882903ee16c40228895061e1e2c37f833f0cfa0562031c82900c6226c022889503da056433e82a683db018c44d81ed054f140c45141ed894207dc2d882a680c707dc2d881ed0f161e0403186ff127e144c0ffc4db09be10a40698ab10ad507b632b8ba50a6a229a031c5b103ee11443d788970f161e0437f893f00c60564250833f066e159c2b580d701ba0c8c24480a882b30e541d4812596d6211a031c5b103ee1e0449f878b0dfe018c2b3856f0c8210a45c4833a80c716c40fb80631146011444a867b1152178444b87af08a204943c0893f15da22ac322878b0dbe1bfc3bf899b113a056419d864106460c942b580a9004e098417882dd0c3a2afa0acc7810efe034c06b815901ba0cc40f6863f0aba135c4ae85110e6107b649f89b10ad504963c0893f0f161bfc0fb85b109420cfc19b85670ad6035c06e83230bc202a6341871d00cd018e02288950cfa146c022889503961b045ad404581520e9444f87b106aa079c0fb81fb1052211c02288a70b8a018c3f380750a6a049445181a503da195c27e85ab0982228445484cd08920c2427984f904f6064436b41ed811621ec3c5895505560fca092c355074a079c0fb8829008a229c05485c500c61f9c03a808b10f607ec4238535024a195c3c589550ac61bec43341258b8a16ac45484c914ed022e1be8a6c80c715841aa81f71052) (ReplayFast.packedGroup 6 0x5622b6c0450d85144602286ba888f011422341c1808a070227dc04516c5093e022824e89670114363430b808a0c2a008c04500210066022801889630114486401b808a006a257c045150d12b60228a3a89470114362440b808a25b2200c04513550c0e0228302811b011404640a5808a02920e1c04503850476226811c810b021427b42f3972e15b205ec4db007e137a05bc0b7017a09fa151c2cd0c2d09d6205840106d509ae31d85e30b5a2b4a0c4c5270a461b22050c3c9014101160c4804481430e5c1f94045808a242c05088e709460e2a050c2a30a3612b4258850909fe153c3f988f709f6049c4d0404585e621b4022878b12aa09d445a80a1110e227c49688510efe258c1e1832706be040c13584fb11ee19543f980a387061d52050c26b06ea1dfc4cd890b113e22d402280a301422bc41f387bf12050bce13a88b50d1e0bca251c0450b4216ac48187b711fd0bce13a88b505e60e5c44f42f3808a1dfc4cd826b05e6221c257890a85e7011413a88b50f1625541f882df05e61bfc3bf89631746128c4ab41ab874624aa0cec19d035509d6485827507821dfc4cd826b008a028c05083e9095f2b24481824912d50f36020844084eb227c1e688870efe258c25784b1064e198413a87f30caa1b9c1af4275879a221c33085110f161bfc3bf896304d60e14317886d0f42040c13a839512ae034c3f6813884eb040c317886d04d60e14330878b0dfe1dfc4cd8045095e12cc395895701a61b443f6840f04ea242c2c88ac912051fb60e582a28e5718bc436826b073e0e7440a8851037a20ba368c26b070a04ea317c26b070a18ba288c3cd0efe258c288462f875e2b6415a872b0a5f084c3174511845a221c44f83270cc20d721e6c78b0dfe1dfc4cd896904d6011425784b106f2242c3df89030c0e0da4577822d0a2223fc1e684f30fe609ac25684b111ee14bc44f88fb15b620543968a1310d90f3648586d111ee14bc47d867d07991b4608c86d08f7f1e1413547b784d616fc54684af095a10d45d5854a84d709ac41a46a58b56288a251c02b118e1efc25183f30f42291c06181770c6707644af44fb895e12c427d426b84d618cc45a466187b2242a319c4ad096218cc47d867d0cc118ce29f82a288fb0e0452e426b88fa1a941354545955e0cfa135c545110e259c02282ef095e12b4258847d113e09ac3f9863311ee192427f88e70a36153c0ca81bf12f21b2448588ff07362b3421a89030b7a118a347c47d0d49151602282ef0c96242c1e7868f11f615141e7864b134a227c193835c8d1f0f3c02282ef095a12c4347878b12aa0fdc0ca851b0a9d1a3e3258a79008918ce25784b1155518be07983468c5703bc1dd847886ab0ddc1a642a3895e12c427987b680af07bc19f4045808a015c48384ad096618cc317867b0cf20d5447d890b116a0b5c051847d113e0f24151839907360e5c42886c910da0c2441a85070fe603bc4cc8479110e09441938a8d120628945d2447986ee0d2a1aac90b116a0b5c23e839516b60a8e47d84af09620f241f8870f12c6266c56a88f7101e13d41aa8103003e221a022c479008a12b402b84b3120e19e431a82d70312166423e890b0cae1e2c4aa8b5b095a12c423e83c907ee0fc40ca839b0aa61484364404588f21664506877f12c6266c3f68045110e0a8c47d84af0962242c3a4889f11ee2e0400f456987862672022c599031228343c586ff12aa1dfc4cd870911f611f4485804510da2d6c46387bf09460c84575816b14660e5c1e4839100560fc41f980c50355011648588fb095e12c4022889f15aa0f2447b868f0c5615a41bb89750fe5011647d84af096211f444f8ad5073623dc364868f0c5601123f6c599141a1fb43c54a0d944628323f6c90708f2214423e89550fda23fc2e4883512162c445ad47ed8dbe241c23c88510fda20d40f98a7a8fdb241c2e687ec8d4b242c1e48b5a80cb0194352869294f71fb440785c10b9a0d544818835110e0b843774a0d910e259e1aa880e8acf08d41ad447980ae241c25684b3116a11e441a83130acd11e623c88871216259c4d2c22d046a240c4b5c4af0966165a4b3c64b0b32195c3bf8963113e23161938ab088f322d423c826b0fe5165607e85948c57081c10c872a8acf19ec31a426b895e12c4280826a88f3241c1aa867f07990d5625784b10acd015e592805683131914485405791fe241c0c4862b00ae176c25684b113820d5448185c10cc21fb21aac90b0c8a07cc1aa418980ae241c59281890cf623fc2ed84ad096618dc16b830d10a207cc23c88c5120511e647f885103e616c4546890b045a191423c48c591fe1ace32383548cc3146c2a6418980ae2c9459388b511fe16c42ed885103e60b84485864506aa195c481878b151a1b7c0c4456795561eda1e6c1cb15390a8e1e7890a84e307dc12e4057964e015a135c4f311ed015e41a865900ad098e07b834c80af015c42885db120e12b4259826b04c622d41898af90c6e23fc2e182691206227c151886d03f60c841ce856684c7241c02b8a9504d621442ed890b04c60f34436426b84e209ac53d43cd83f608b432283551206170c1248a7b110e0b5c35943558b3a28340a74263879a29ec1aa826313490f36134866106910d5653d82d704c6242c32283eb045a028c050834d113e0f9c1e48355110e))) (q (q (ReplayFast.packedGroup 6 0x1d408c813d121a2722557c44d140224e2546c19d11411aee04d809d07ce1aea070c11101c204ea537c4fd121d110e08c8a01088617ec3ae879714de2bba22ec3f30e1e1c444cd894700b20cda1e8c4cd08d5015e02b83d1123222e4557845d01ee20e45468713132a20e432b8939115e16d421a89bf12352abe1e88871141b20e450686570b3216e445785b511d62d5c48d4a0d917220e43e488d111f2048c566466181ee151633084de88bb0ddc08c89d709f2142c07180f3084d0f461e8805708ba22f2141c28303c9117627e8503116e08e445843d392aa1bfc2a243d187a203dc1e9882507a2034c22e43d387a203dc02b83d3141a1edc4c94a0d87a60f44069877f0f16266c4aa86ff15aa28cc44e87af112e03c42a28a628f6f140c27e865711d216c42da87b7121d264e27e891087a70f4402b811901e203d407284f9084e13dc29583d3109614344c98b1a90971e2c58b895516350f4e1e083c9159e229a1e8c3d116d60f4402b883d0a0608e4418419d8f161bfc0ce43d187a20f4c1bb89d70c550f4e1e883d30c57140c27e865711d216642d8884a87a70f4402b84e7155e0464281828d0472143427b889b034a2c1429583c913260fca1e8c77f0f16266c4aa83d106ee275c1bb862b0696298c1ca83b9034a2a4450643d18f161bfc4aa8b2302a606945828b1b07f20f4c1e883c905da22743d7889710c207a43494b23851a2c5a56ac86115aa21ba58bc78b0dfe2014404880d0f3e204c0ceca33033a05aa425c84b121d2abe22f891080af048c02b88f911a21f2441c88b9155e228c58b887106ee038c079878f174a1e2c4aa8b1104ca2152557c8390f92234447c812311462c5c4388aaf17492c5e5d2877f0f161c244aa86ff0a8a2c8a566c77f0f161c244aa86ff164e15161d2854503d307a41928bb28a8b0f440d083f30a8a0fe202bcacd0b8e2d84566882b00ae046458b8b4506d60b3c5ad4b1781a6218c5d2878b0dfe2c5a5b0cacd00ae2cce4eb85c6959b015c56680d301ee03c45998a63034a13f44508ae310dd2c161cd8b04966704645c9836a959b015c2bd845f16c218ac1a58b3307722dac53184fd1142214c1e4899d05c21c4c2818acd132a23a448989cb121e2db62f6857296c32d845b1c4fd10dd2d6e5ad83e693af046409d8139016a100202bc37700ae218c4158ba50f161bfc4eb80d3162f03c44b9c895118e25ca4ebc0570af6117c2e3c4fd116d15ce2e389d689cb0c8c244c4890151015e1bb8b630256015c43080f1079213f4402886f16361c3c27284f680af034c02b845d90522b8c07881a51001015e0698ba50f161bfc0788a33118e20240028057067e13f445281e71142140c58b85f90ae613e422e889a96c70ddc2bd8b6309fa21bc22fc11908bd2d8e5b1811916c32dac5d2878b12aa0a345b04b638af62d8c22f8b6b89fa20da5b1c57b174a1e2c4aa828d08be2d8653181a5014213f4450445f89f2113427b84e108be14ec0c3813696bf0e9c5484057908e27f402b4b5b832613da5acc9f301412d4e100827705f20c1c0524b4f86d624360c2890d07cd2cf610182130f1d0b661f983f101620b640d640ed81da2cf2542c0d315092cf6070878e9673065454041bb8406084c3bc41af80d603b40dd8135035e02920cec02b072e0c841e4877f0f161c244aa8391014206741f841bb80de06ec09a4a6394c61432599c39514b92c9e4518b2386420e5c05083c502ea06b41e480b107e1298e3bf899b14c5242e026890a963b17b42e38572963706944ce83f3160b231c4304af9874a200a56dc2e107e12afe16980aa9563038c0798778955f1e2c4aa8a8c953b08643c74a8d88f20ee4546885495230b841fc4a8d9622228a543c0051149274e1be824900ea171413f82d713a60fc22a2c2ed15bd06860cc81a10d2507a60f48544950b28cc4514a818142228a1e9c3d316a529ee1e488608a8b151419b4a63902e2b544044a3b96aa0624512c3c9133928364298ad5108d27f64ff88610732210a4f9c9f302d526364ce898d15a926ae1a6821316f9021608d808501a126961ba8249040607d24bcc1fb10a925b608c8a0116f6109a0cec0c5033925ae29188d68d1b0df41248366887f10fc346423f847e1914098423f8c8a08fa17bc24905ed259e12482f704fd0f2e0e381b50149045e09c813f022e01bc05242df87960b7c1f8495f8022006400d874e929712cc4a1492b8a4e2e7a126c24d0b25020e1208082921b02640e9490b80e20292483ca630c9a1944447490386fa2e0a256c06b09ae04ec256803d04ed23fe28d88fb901e136a47bc80f0ae102ae2cb80ab0b1d231e46388e7874a27f2455c8c1072e22aa463c895073e202a288c3b50a2122d6114827a913f148c41a488790da24842d788f090db16cc2d588ec9097275c2fb884a90a308fc098415982b21382425c0110032006c3b548358032004400d878e905f1e9431148158b7216c4476422180220882407c43f08761fce24087ed8032006c21247bf8032006c00887648f6f16f459289d68e57252c2b546e78a3624d2368c0cb02011b1e21b84dc8d8b006c39b46c382e614ea35dc04f00a20d9a347c1a907f11986291898a8c772a1454c8822847f08fc32d84de8a3b147449a4045808a2a02317c045109516460228abe85ef011417b4159808a) (ReplayFast.packedGroup 6 0x1c3c389896313362654281886906b621d44e58873086a2b5c2f34149872a053407b8148829b0a7c5828804826f054c58240df879e2d941f9402982ba05340148025024613f449c87c5119a01d409b829f01bd057614f814d00520f3c091850301be06944cf86a10e1e1c44389804912c6266c4a389951746255c51181e703b2035c06e859902ba230c1ad89f511b2272c46a415d879e267c3878963145a040c27381230d0e1ad427b86c3021d037e18f879f101a1434311877f0f16258c37f8295145a037c4ab414d853e231a06fc0c301bd00a602b893300ae05cc012829f100e140c441807514ae140c441899f0e1e1c44389899b128e265432b8599087e034c19c80290a820162014c99f0e22251c19c832506460694571833f0e2e1d34389899504a621fc3d5845d0a5a14c40af815d0052053222ec45d0a8e079c25a846b13ea112444689cb111d05ce1cb887a826f0f3c0918153034a0e944cf86a10e1e1c44389822d12c6251c4ca8a2d1746255c51181030186079c01581d901a6166409b868704f61ad405c810f02e6074a3dac3ef143614bc3bc473184260d1a33ac4ab095219d2381c3cf0efe1e2c4b189550dfe0a541f88ba3045a0b5c54d46d7834a0e9c1f9468d877226641a389a715390096012868d10e203dc44f84de8d1b0094506462b81ca283a176c96313362b0c3d04025804a171c01282ed0bff198443142ed853e015c012882b10fa0cac02b887d0a8a034c46389570e061bdc281810312c622c45178a971179095e24b85fe804b009412b83cf05da20dc14f8801131a20a2176c257079e0094315877f0f16266c4aa829f14c6267446f425785da009612b8025104a03dc36b84de887f1df426f402580ae095c091843f079e009434687310cae20542d8891f145e11245bf4731853e1e2c4aa884b01ee28ec26f468d887e048c01285030e6221d434688688e6303dc40784e0887f0a7c42f8807087e22342d886570f16255452b87b4887f03dc270843504b3140c441425784b22dac12c82ed079e048c012829f14c60e9412b84fd0f161edc48842ed80ae10fa012c3cf004a2e94176877e887f13f444443878b62195a12cc057053e09644138801079e06941d283f30a061c3c38887131062258c4a38995145a2e8c32b810303ce166451789f5107a272c41d425980ae0a7c48683cf070e06941d286a104ae0fcc3c58711128e2e8c12c8656870f015c14f890d063e0e1c473882e870f10fc02b829f121a0c7c1e7832f070e25040d283a507e61c3c3888963128e28b419c810301a61cc24a0c3cf10961432486c7ab10fe221440383d30f162e942818657111e220c2d8868d1119190e1de864291c303cc57d47058e0a23123ecc23513691ed64ce887a8e671ccc45047058e0a1e5c33947579586007a20fc41f0f151ae6105821f0ec900960128ba486b711244a28aa106b51a3622485bd0eae2cfc58e460d85c20e9c1f84567808e01241ad4537872a2b6c58344f1901e138a01dc03b0881107e4aa873285db25a44b182350b4e0bb42b38acb09e10cae1ec8894865308641a742ed92c6266c51f40258b4e0f3c3c586df0efe266c4b48963046a1cbc2b38941159616141958059008e12ac306841f0a62043c35a86b9065214dc176802485b701ac5be405780ae0b6c48e8a3d0f72117e03a837d023228044eb8a110f69037e01581d901bd0b6e02b82db06ee03dc4eb87b885b7015c43c805705b624743dc823914790b6e02b88c10f72210448e87d91212249c5d2878b0dfe2554470811909ee117c41081a5074a0fe40f482ed05b61b0c349445f81e2117a076c1fb067d03861be87cb01d9015e070805706fa1a343e5c07500d603dc1a6821516f91ec6570877e8d1b038402b837d01db03b421cc0f702760d343d8804f0406109427041f5848207d2076c0e3022204ea070c05706fa10e43e5887113ce09243468abf01da195c070890d02220454250894b12f103863e5837d01e2038422384a112f3246c2d5891681db1f2c3468abf049222e41be878b12aa1bfc07688c713a6112c3708917121a044408a8a81032a04fc06980f5067e25e43c7490d921a04f2076c2490f960df45578a85022a03b44a5896f16a6246c1e081ab10a92afe12487cb06fa01ac037836d022204543c780a5157e25ba542c37d162d279e21c891910e222e43e5805706fa2c6c227893900ea279c48b859d0cae1dfc3c5899b0dfe2a14088811515aa246c57888a2950b01d41be8a8502752c6e1be811913ae2844072896c92f32d4c4bc4b17967204fa557c37d027604f4069819515c6228a546c99513951ed64fc80f5084d10e602b84390f6a2a3434685c6951b015c55785c6941f03d43bc4439853e283c21c44a1849216fc250808a941f015c1be86bb0d1a13f440b886f034a283c32b89390b3201d404581e716b22282507c8cd15191a36124837d02322804507868d142212b42134ad580ea1734259806d15a92b3603a89e688732b3421c8b629327173443b443988720a7c566899287a317341e849939326272c27e88f50f8a233440b819d00092b564e78a4e951b23d43e28a8c959b015c557c37d053e04645578075169e04f2486c90d06cd10e602b837d0d760a7c5578acd089e29bc041c07506fa172c041846b08d210e45278111027a02ec2004acd86fa)) (q (ReplayFast.packedGroup 6 0x1ecc45988ad0d66142413587750dda189c03e82a1054a0a1403f81050c4217643c080a90ea504161c58516815312140548067028a1c7438d82ad0d4e10bc29983dd032e04140c0426b8b5a27844ca826b0cad27d607b8a2d13e928ee28387e8945b22fc33c851b165219aa0ddc0eb0375286652c8429141d0d8e2f1836286530b941944a0f8a36136a506c00313eb1fa44f9c50711711a8612086a0810b02143e0477b86ea1dea4f8c7650b3a1d3a4f3c5070ff50c3e18788a293a7152c105821f084d26d60e483cb000526be19383c30ca926ae10282788e972a343a549a993522be442149a9874e0e8c402498f899a263a4c6c31f064221ea083c5ad04d6041c569446780e6119a4c3c8a30786222a455c34f11560d2a194c5ad03e6096a07cc0f90651023633c8357059a172450c83bf011925e61e4880892cf1dfc4cd8afe928b19142d582e9165e195a4a0c399114924ce588887a921b0eec37cc6f90cd523ae40188e796222022318cab70c6100ce1ba803291c719e44f848df8fce22841bb89da85070e3c1168282915708341c4489f886a172c10a85748cb7196c238801a912f146c3f9c0bd09b610c43f948818c0e0caa196c4c907a229ca143c32d050d0fd617483f483570f240fd89f30355212e07e84de908319443ab482f83ee05aa202c0fd08091f6607f834c8f9700ec27147b981fe03ac3c747b7833e03645714609832a18223dac0e901f61e3a3abc99b12c61d5a3d8c0bd0b051e8607f80eb00391dbe2e684b3139d1b1e07a86c68eab010421247358bf21c5e407857682d300ec0b4470592d624d2381c9350fdd1c0607480fb0f191be62f988d68db319ac51888d685b701d416d458581fe03ac3c6404b809601242c246cb80aa04fa307c32712c61c244cd88c5071e19c416085d9093a183c36c876e8843108444b46ad86ea2e0a305c8c71009028e1cd83a7026e1f9c41480a3108d1276193849d11890cce4cd860a82f316fc50c40b187e60fc40588178800f0ccc003429585ca0a52329c6510d95167e329859e8c5f1714356459b8cf618ba09bc3eb026d0bb611f82ec86c7166c1b146cd86f2259a15cc67905711b2e1ec8704895b002c25646c38b361b3235dc3830f6906be00581ae8b3f167c3ec46a1802a2d4a1e8c07307a11a361d68a508cc308fc3d04633847e291a311c51b113d17b61d78ad88077126401d45e786fa16644988a67110d171e1928338890f18843128487097d10e63bf878b12c6255437f8a2d07e6255c21c8ba2834f16843d886568337066c0d345a38bee219a2a2c66b0be6150600c80110d8914c628f898685730ee42fa82b90cd513a61de866a835b0a4c4fe417982f206b212fc19b165908f612f823c820f1904083449d871e11760ee823a887f2bfc4d48b08887305dc00342958b460a521fac3c907360fd21f6c5cd09660fb4122827887db173425983ed01490d6e037813e86570ba45bb42cd8b922bd203cc5cd137500ce124868b06d21aec33c85c3129612cc01983e7013201e426486bb06d21a2c25980a505a618da15cc51f11ad0a560f985e306c509ee40082130ebd00c6018803f1695069e0d386a88237046c27b4259955a127455282cd12e107661098203003906661ba834a82e70dd43aa415d8be619aa0a4c3c90fcd04ae3c586ff0676030e190889480af24fc55940298e6a0cda003c02b0f42030c0144003800604ac43c891d000e13f40ae8914800f000c460891d025621e402b8893108205240038821034a05cc3c589550e0105ce07b850311e61da4491814d8b62288a0a4c8c1000e2914410412b80ae000c44988c111560a7c41086f9123a267c38787110e261ee42818963128e265447987a11746288c08181e70b3228bc4fa89271396248a014c3f107e6291c05882b90c6500962a489228007015c014888b004a04ac43888a3064e000c45c838301ee1a3446483cf0f9604fc09d8195020626ba095c0570052222c45c8025029201d4451839702561c0c511814d122e1a942ce891b12320a7c40c8b7902e60c240cc878f113e26220ccc201048609ea0b9c917065e0f3c3e488f904aa21540fd8ba30dee253c4b18713052a0fc41f9822d05ae0ae4173819904f61a4c11486d503ae08ea0a6c89f126905260148057111622e401288eb11460e5c14f8819029216642d285af0b66246448b891b0d3617b44df8783087600643c74149863e0f3c511822b0efe1e2c4b189550dfe1e8414a83f107e60ce406181d90572066405880dd110104ae2cc85c50b9a288c48c891b0efe266c57840e381c60d32014c12b00521982095c02910c600a42e3829f00ae00a443e80250256052406980e501ea1de446389570a061bdc4a388b112c6266c3c080750cae0cac2cc8a4706b608b445e827d0b3a081445d412b80ae00a443e829f004a052406980e501ea04ac3bc88c712ae140c4a388b10f0228bc32b88bd0b3216842ce88bb09d21b2a0a4c0290a89037e07b815e8053037c07b80250706057402b8029029205341e7817300ea271c09f8103032a0fcc387896313360d7c00f88e282e7037c012893902bb05740b98a8f04a70e0c3e5843882e7061c29d415f869a08544d5415d870603dc3e5813e829b24cc1c1825900ea271c089843881bf015c01280290292217c1e7829f100a069406f83f310de) (ReplayFast.packedGroup 6 0x269c35c82070eca21640eb820303c2077c41e891f120223643e987d10cf6241c492861505ca0b541e581c10ff602a440e443b8832104c1f28044823b0474488843b06e614044d187fa89df0ebc58c44eb81fe1d9208ec7bf0a4611c4277811c8877120448c843b01d6268221dc8bd124e27343e9858b01fe03f407b8765103a1fec21d837504060904275889f123e158c32b892f0d160fb2275c4eb0ff510ee45e858b01ee1fec07e881d107a10ec49389cd123e16c42b186568b1712044d089188b0710a42b745638f16255457288a6890314fc24042078432081c3b245338ece0a2a277c9a101ee135c3fd44eb8a1223ba26bc7d30a1223bc245c18109b512064e689190006279a22dc61b151616d441e86e5126110ee283850912321b9c4774439840626021edc0fd0331035606a85c687a701d42e2827c87a308fc19089848713044c27c42f387220e3c0a18145119d0ae626b84ee821f0c8411f8397169103161b0835d02fe043a018c0310ff50026095802b071e0e4433885d903b603140044283824e032c5a641c3931a0cda0c0c43708621fb2076c3a301d90526240801b0022006421284da823719ac271869100221102061c3d90ead02d64c58529101501fe061833680b3292c19e40338e421cea018c4e90c8a1fc43f5879b0a3600cc32b878b12aa00c43ef80590fba0f4c3f189a10b0a136c46b87e709320f24588839b0fc20fc416b810480b313a401989a10c8a195c3c586ff01a603f405a403189d2191401986570f161bfc4d080d3006226b405a403189d2146c03f87a9017a00c44d082490c8a00cc32b878b0dfe1dfc4cd83eb0fba016400b89a502010166069879d0b061e343f180cb02360e941b8852b06720f0402c407f89d2191401986570f161bfc28d807f09be034c2c280b5816a1f8a03fc4e90a36171401886450066195c3c586ff049a112434c87e300fe034c05a407f83021372019c4e90a3600c41f5859900661f8c0a481c300fe15f414141c38fde16bc47d87f880ff146c3ce89350ff216ac3fe86790c26070c4ea40338a3610ec12485990066137c1ba87fd132201fc090844910d905263ee84e90a3605243fc848b11ad079619f833701a6190417941498292137a018c0310fca0f3c32287f10fd61e6c0f287e30d6e10e2141c70109bd079627480310f16146c0f2858509bd079627489550fca0f3c32281e5057226b43ee87e701460a0a15cc3eb04aa0e24344826507b61f720f2c20704061f843ef860d0d121f7203fc2150b7e079403f858480631f94322865700621f8c274851b08760ae43fc8357126a1ff42d987ee857313a428d843b04aa0f3c2bd86450b5e1a943f787fd057219e43f087e713aa0e6430786088063191432b87e509d20fac19784eb0f52146c018843b126a1fe435287fd07a2132433c8a730db227540b184de8063166428d843b0a360fac49a84df09b61fe422d86a50ffa19e453b86d913aa058c01844eb89d213ac22487ef0b5e23fc3fc44eb970e2682274c4e916ba1f02274c4c30fee112427e87f4865b2e143e0414981a605243fb81a515c61f9a0a4c0d302a60cbc322851b016a1bdc4a3899b0f02195c2cc843b0d36040406589350f5213dc29581490ce502d651987e68063132401886790a3604044ea8a73065a005c05c80b5129a162c45a448b8b5e1fbc28d847088771f7c2d885b90e061fe2141c3270e161c1c141835c82fb0f741c8817d0ce50f6e30687e085470c840fd839d066d082e0d283a707f107961a7866309c610ec46b4085810a146c3d841bb8fde060621888d682cf149c27441058772081c2c882b280ff1a8c12182a303c9015e0f3807f00ae04140b388bb1056218c0698395067e251c3c0823f070d059e0698057072a01fc43181e7020a20ac19f89470f0208fc4608aa9117e195c2d385b9117a22c421a89be820b015c1ca807f10c600f406981e70302005c1028201117621240dd82a5041604040b38105067d0afe3a8899b12d217ec2758aee820b166437e8959057e22fc2f18104857f28642e188bc854b08fc506422781e228ea0ddc07f10c60604102820103be015c1ca803d01a6079c15280170376082e07883be83771fa408081670a1222c428088b709b610a45138a2a8303015c03f803d0ef203a41df807f10c6034c02b839503ce0cfc37e895901ca1fa406582110a1222c44f9851b09b610a45158a2f0a0222da095c3db071e0afc338405782561fa402b8a2d13e504ae02b823f145a000a02bc1bb00fe00f402b81810451015e0f3807f10c622ec09582011092178c06985ab05421e2c3c086ff00ad0606095807f10c600f40f3820b091504ae45d807f007a034c4158223044e060409588b10cb614ca095c07f10c608fc06981e70b6604ac32b45338a4e145e2c8866a891708043bc80cb01ca1fa4069823f067e251c3c086570b4216cc28088bd091622c2152c7590dfe030c19e42a1847e28a2105c07f10c600f4100877901d2231a0ddc98b032f148c47d418190c616b411f8a0b12e502a62d680a90cad01fe44a81e701ee06ec07e880b007a03ac3bc81d70416081c1a2884913ea20ac58f807f117504165d0856e81530e842f185ad0f161e043c389950de21b7c49f86af00fa0a840f88abd0ac62bb42b786210c4e0a14054407f8742178c41585ad0fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x14420efc00b03bd183e00589b48303002c0c0408580160212306c00b0ea9182600587b087db002c1f640838016020a17bc00b05ed0f2e00583ca822f002c08b45938016164a2c7c00b0b1d011600580448adb002c2b644478016111a127c00b049d12ce00584b28617002c185442580161092301c00b149d11fe005847e895f002c257440b8016102a181c00b0605029600580a485e70e8417945f190fa201c53688908b9f002c2e8878d07d611fc32285cf00051746091857a8b9f14fc2e3c6230291119e2e684cd08cd15ee0058425141e1f0a240c57b090102fe4de80be865b0cb405f44e989d202fa1e9c3d3017d17164e980be8b8715ec34145c18d4602fa2dfc6ad017d16f637d80be82f305e405f44a1894202fa285c50b017d16ee4d280be85ef0bdc05f45978f0a02fa2c9c94b017d093612680be8b2318bc05f458f8d9a02fa2c6c903017d02ae05580be8b172b3c05f41e383c602fa155c2ab017d08e611c80be86df0dbc05f42c98af60b222c4c6dd017d111e22380be8b0f26fc05f408b811602fa127c24f017d10ce21980be8afb15f405f45638f0602fa2a5c54b017d14c651780be848f091c05f4243848602fa224c449017d14a630980be89db162405f4249849202fa275c587017d13662e180be89af16fc05f449b8b8a02fa245c57b0ba111ee2de80be88b7170405f444f8b2e02fa226c58f017d0dc62c980be8667163405f41f18af624c20bbc57b089d036e2bd8618813b15ec2e7409b8af6113203cc943017d014e2dd80be80a3125c24d84da809f05dc1f9404d81b62d4200ac64b0005004e18f80e680170134428877f1336258c04d864b002a002c00986cf0f8e277c4dc84ed003d013604d864b00a6013400a800b009e004c32b859900a21e3c27e85030f8e1ef45178469086a27c2028c09b0c96195c0298051013a01e43de85a50b5e1f4c37087ce80f31664029804d08d210d403c87cf0b561f5a04ec1f110a1026e04d87ad00a60054005804f002618fc1bd84f90fb5026e3d6809d0136014402783e706e107c63d1864500a6013432b8aa90b322a0c4dd87d681cf08fc5a440bf83e202fc48c80e7117a072c28d873d08f602fc507891883571e2c3c086ff127e0702073c0e7114e116c05f89190cf20ccc24540e7914e116c14980e707d607c405f89190356135c26c88ef0916238c1df851b0cd513660738875114e116c26b891f0546251c3c0823f0b5e195a26bc0bf12320cce3df851f11f506ae19981ab1249122e0738875047e247c49881e194160a8a0d5c0e710ea229c22d89270356078448f445b924e039c43a80bf1232146c22d89250cf21efc26f8ac501a60654571445b81ce21d41cb83c910b20c8411f88d90fa2116c32b810f0efe1e2c384899b0dfe00240b5448185a6186223dc48f0f7d07c63fd850911de02fc48c87d30a36122a0efc075023229fc52083ca838325f40fd85e31569047626c813e817f047426f80e710ea229c19080d30a0e1fec078881d073e02fc0738875047e0ce44a385030f0223bc32b8935126102fe0e088bd0cf6039c43a81f1017e20f40fb823f114e0c840ef881d073e0cdc1efc9470f020e1a0efc1c1117a077c3df43338be61efa0efc5f30d8102fe45381df017e039c43a839f073a207442c86430a521efa05fc0bf111e039c43a81df038222f418981f10abe186c11f85070ff60e1419983b3114e216415189470f02195c281859911de01d45bc85f086670e140738875063e095411f87d30822106445383cb059e249c15486f70efe0cdc32b81e70b3209e2188c3b515250aa61ec860e817f279c0e088bd06f20c4c0f8855f01ce08fc3e98333095e0f8c1f289b500de140c47785cd062202fc3b782a914e90cce19987d3038222f41bc831300ea173430883cb0cf6105a154c2a9007208a2199c50311dd0b560358602840f09044d541f1923e140c5b688ee83bf070433d88bc83830fac240411d8a461efa073c0e71232268407b87fb0a36135a073c0e7090104261ef833281cf039c48c81090702279a073c3af0cfa047440e81c50a4213ac33587bf093e05c40b680e703190476084837f107a0ebc33e81c110b207c448f811d111e0e043fd890111b2077c49288a70262041e2f183a10b6a07cc55483d90efe1e2c3c089630de21b7c49f807d020d07c633e83af0ac619ac0f0c5f70f7d077e33e83af0a3605743df4109875e042448f8b67134e1ae40f0410785ca07c408341098212081c42c41c18a621efa084c1df0a0e246416a881d0cfa047444781df0c9607041e0890111b2229c19383a1124e158c33583490f7e079c24185f3124a24bc31e877f0f02258c384899b127e042432a83910ce62bb40a3847a8ac7147c3df44eb8cfa154c24987be85ab19f40e0811d038a148420c866b058e0fa43df818b093e05b2103c9a7040e234c0f0c4eb068d077e52e87fa83a303fc1a341c186920d2c01e81c10826103c16b81d1107a0fbc4d3876483a307444538349069600f40f3811d134e03dc35c82070eca1fec48f885903ae240446c87d10cf6241c054892483a3294440e41c18382294c40e41c18382268c3fd87d303a201140dc8507123107460a981c113461efc206834903a2147c518866a83a302e40e8809f134e081c18c852302b907061a5811d114e0d2401e81e70822) (q (ReplayFast.packedGroup 6 0x195c2d280c111c90b8e2e480c085730f3c33a42a98552141c00042ad876a22743968812855314244728123065e05660ac84350a32136a0acc4350a3a0562152c23f0b4e08ac4b4877f1749096e11f824b89561dfc254899b045f19bc484422b894e12ac2c0415182a2029405c816c80070a940008507047e000c3ff84c30e0a000427487f10f361fac3fc89cb033a0c3a080c647144216a42298ac6801f005c007810084470dcc1d5834a83df0e04470417b860e0be4052412d879609140968a4080f3186403c4007863e08fc32b822b01ce1dfc3c5896312aa001c1af410786ea0d32019c48500ce00cc25f4105838e0d6a07cc0750b1d0326124837913f612bc2cb40c1886a01d44fb8205042e1d0c30140a9870a2992043c115057102162e280eb0ed1014e31781b506050056029859a80030004438865511720ebc41a8623010e021405486590e2e0004438865511720ebc41a8623010e005441c8085069202a4204843b0fee228c48e8b191116260440c834f0f72234447c8917020e2154198810481530004438865511720ebc41a8623010e005441c8085130220641a787b91632222c21d87f71146247446888f90cd6145c2fb8855020e245a043c91b16060572042c835092a079c00a88390caa22e4000887108761fdc48e864511460ebc3e488d111f203f43dc83431032075c4698b6710aa245c17280a880fb0604271404d88920e22021c9610d490056026804300fa0054445407d800221c403e8043167a013408885bf0c8e000a03ec00110e2010c1c1826280870004438807d10aa0ee410680431576271407c878e8087013445c804300aa245c000887100fa21540b9888b0d4a1e2c4aa87f71032228c4c38a0480fb010c02a89170b56013445c861b0fee0ba403e881915a20e9c26187c107f21c4c38a89950d5e1054352832b0c8e222c300824906dd01f602a89170086013445c800110e20eec1ed888b0d4a1e2c4aa892d1145015631188fa80870004438804306ea222c48d87f7009a22e412a807d103201541ca88a306ae021a02ac7f7008601f440c804d11722b44000887100aa1ee41ba888b069e22ac10a8855122e0e9c0428b0b0261021632583cf07e61c4c4ca865709861674196407d800221c402a87b90519015600088710406101400088710fee010c1ba888b11462064000887112360d5c48b804d117209541cd80848087246c02688b90fee0954000887100860fbc10183950776228c40c891d00aa222c03e8357122d0156120868b07da130a021c00110e2010c3dc805511160d340008871009a22e43fb83bb1032228c1ca8255042a021e48b8085923a01f63258ae50e1e1c4c15489950b3a288a02ac00110e21ee43bd878f00020214438404d800221c41d7837f0bda010e4d3878f167a1f62000c65b009a215432a88b9065e1f2446888f9018220e40f7800100fa246c58184990dee1bf4384869d00860f041f184af11460f2c0538321073a184c1c8838f076a0a1414488190286051c4db84831069010e581891b06f620e44ed8939019205ec111804302220daa021c18106f624ac125822d045e096c12e878f05ae015407a86c7082e010c29181c7010d092e1bd8368845f0dec116824b04b60f2c16b841682f72c942b940c99072169c45784350b0d01f6060883910aa130424c4001809a215432a80c11072222c24c8655009a030441c88b9128e1e04000843d15522c0a000c655009a030441c84c112360ffc11f86f712c6195445c88a307aa013442a839d0dfa175c34e8709063e07bc3e488d111f22474462801f07b208bc1c78391051203240bd883509061b0440c814712a20ab44db876100fa000417185e90b620982260c839128e1e04554891c8933226445140c190aa22e40608429106a203c24b848f122e07ec24c891b16060c4c31c86c109b220644518a5912b6103224cc1fb0b56178c2b7893f0f020e2c21e8130847701bc09e41b1895e102a060c62309b5013632a88b9076613040d888390c46013441a85fd09b60c1424c82b304022624306404d8fee08fc32a88b90982246c0268735122e16ac32b878b0dfe228c060872d1031030632a88b9098201340d88839060a0ecc49d8834809b195431188b9098206c441c830512360ecc11f87c911a2079c108820f0402245c3c785ab0182195c3bf878b0f0218f44b1899b0dfe24fc40c87b5123a138c2148a210ad619042ae88a3009a2bf434386d3106a08ec34a8081118a0a440b7888b019e290231ec78b0dfe1cb445144f188be026c50044c18c46236a0d8c91b0c7a2474554878b0dfe06c2206c321073e0cda0d8c25507660cbc311866b11460c8441a8699066e0cec1cf80d3103213c4040817102de10340d8893b0982054234cc1e703ee1c5c48b4683847e167450580ec8ce30024519465b8c7e130a32ac3eb047e18fc00184c28c7f188c3f9463d8bfa20d20f2c78b0f021bfc49f81e4882b28a448d411f823e063c0c184148c5f184c20883e3079518662cb806f095d185625784168c270dec18bc41308320c5c25743ff8be620d21b0c38507fe0b7402242bb8c0e08fc59b8a7d13d509c61be859682ff0df412483d2809f04540524007809e001a056c6ff0545019611a831f047e0d8454b817f0dde09c415d80ad00c910ee1c089a28017002c21d45118016) (ReplayFast.packedGroup 6 0x9842b784b9096e12f401380670e3e0b0a0a3c4af039a002a0a2c145028e0be2019c5ab0066195a057c5ab071600ce135878b0f021dd436f893f0bc607cc17282610ade189c057802708aa00ca1ccc3990792251221fc52907cd10f60dc81cd014902fe2e680be812f0b341fa4087812e021a038c11906f6072c09e8071095e276a219c30708130aac0e681b908650d661d6835881b703dc18d40158132036c31a4007802a001a032c01500c90c7600a85dc85e7005417942f9802a25420cdc0150335097e00a825e8163005405842d9802a0b620cec0150339068600a81a0858700542bc4233802a08ca15cc01515bd0ac600a89b68523005434b4275802a1aa204ac0150129087e00a86a6832f0054349416f85c60d0a0a8c24b0879033e0b78171019e09d200bc395118e19ac15982b100060c741618291002e054202ac21f101e15dc07c82b900a903e601e80110a46138a02ac1970a92015400c85cf0ef203e44f78159887615ea02ac80f0a92157c02a82f90b96056449e88690aee284c2fb83f59316006400d80110b9d056602a815905f3203c10f85708443140c31140f9901e0cbc07c40558a0601520acc80f09c208840ac82b9832e006a110c19700310566407832f043e15dc01e87370b96056210fc65f11f5086e16682e30829060e46b896b08e1056640780f981f215c42ba85f70bf2006c11040f9901e166447d8b5503120c841cf84e10177034c073405380a6184a049c1b90149024610a80e2810b0b8c166835680ef11ec04284350a961da42348463042a087c07b8076811f1124279408d86b602ec1ab40158122086c07c808d05f200540ac886b09061fc431f850911c9023610d808f1602241404680f9002a0564435835b06ae02ec183809b09ea060c34484df01ee073a048c21b0811023e48480150b420234459864704360564435847708ea11bc0498091011e188c34484df0c12285407b87f107ea10fc177883307de0dd444282b9079e1e644aa8a0511390fd604688b308ee023c049809108de11d400a815910d6086c3448a150c46137c07b87f1033e0ee442783f5113905e6335851711f6095a046c015121219340bc808c887b0b34335422f842603cc524421b802a0564435847708ea11bc0498091011e12a4252821b0a06141c47287f1053e03dc50a84df09c2069428984350a8e1d2c47e421b916600540ac845310d505e600a85a102f2241207cc8f509fa03e20bcc01502b221ac23b847508de024c048808f02f103e607c88f482f316642ce859b166103e631f84ff11c902fe1838638802b242407c88e5002a16bc322808d887a195a00ac477011e024c237847501222cc407c88e5011a21ac00a883309ae08542ba80bf092e08ba00ac0f908ee023c049846f08ea024459888e5011a21ac0bc88b3002a0e0428487f082f303e423b808f012611bc23a8091166223942dc8179092a24120bcc64502f1005607c88e5011a21ac00a89050b6e191421f82e50436213a0bcc43f05de0ba44198179109d1256407858681f3125407c886a892b12540c084e08933188c26f449581ee1fc4242c5070c7d120e07b84df076e188a229c50708761fc221ec64512cd10ce05283030a5218da20ac1cb06851026166822e880b0f6424e41098ca20422096c385025901e61c2807880a70dec0294105870a04121ffc651166d0fe632889b883bf0dec0ef400b86f2002a1f6c0990c1d000e33d800283a714fc0e941d58a7e07521edc53f0d010f5629f84d2876f14fc29d40018aaa00021c4c54f00010dae2a9800086b7154400043578a9a00021a1c557000107260e48000839b073400041b3836600020dbc1b7000106e60dc80008397072c0004331898e0002196c4cf00010c3e2658000860f132400042f98a720002171c4c500010b3628f8000837f06fc00042ad8a420002155c67f00010a9633c8000838b0714000424b8cfa0002001c679000503e607c8833047e0a9447e85b10496195a152c08d11ca056415240f982b2023447280f9054b08bc2fb843284b7148c00c422f80360064008870c81f308bc00080f9110a096c459889d07860a942b488130a0e0a7c3f842a5811a23940ac870f12c6198427e82a484b7227407c8885045e000447e8159011a239424d84a9047e096c5148905062624243298507045a02a43f840f9845e00040ac808d11ca126c15680f9055624da156c22f00050a96081853111e908be046889711c907b62248370811b07b42ed808d0b6608fc15641ed83da22cc04685b30a060004117883302b208fc15282ad895212ac2528b4312110a9615288fd09ae23da152c5e3109e0ecc28d8a0683db02342d98503000222740f6810e811b08bc41989050a06000422885090fe2023433f81cb158a0a941db408d916608bc419850300020a7c4d0881301a60e9444e808d064223f4154c5af01cd0a9640782cc845f08fc28487f10b72140c00086570f161bfc14f89a11026034c44e8321136508ae4bb86ab0b3d0566484823f02b22bfc3cb89950ab223f44f58ba5120a0aa44194159895212ac11f815911fa1674115875d0f2e08ba0acc23f02b224142d0822b0eba1e5c2548aef1211056615288330b9208fc154877f0f1625a437f822b0b4a2394171832f0fe20ab40ac8002855b19ec15684fa8553172411f82a90fe2))) (q (q (ReplayFast.packedGroup 6 0xe8c1e080e501a2050444d832107221e540b5404f80d6010439b811101ca0344137806f06fa013c0c58279048a0292027c37d096609b4345404186fa0904103868b0965002e234800a80730cb404e400b808218441e5800b00f20df4278804f0426085c01e8039041e020c08a8045014a09fc0348365096a08741f4886f122a243c42986c30cf6244a027c04f014e01e4278861107960df42ad8045139e1cdc27f876a809f01e42788177014e18441e5837d00da156c3018045139d010603c800b06fa1664134805903be17342e5817700820af40278465096a050c03984fd0ed501ce00581e700f2080409683c1038e042453780730bc613f44294109829e248c0848920838f1d444cd84fd05ed050e03c81df02ee11941be830f095e0da2027c37d057a172c2e681df0016183423082010286013c07081df00f20df455380d300e613f4437890f10a622840d8c321049d050e1be81cb0ab60474082c53d071101060bb8041007a1b1c0a1810508ca12441ea40598362029c03c809b1402016400584ff0ed6081404e867b0a22140c0e5800b04e601e41be8201040a027423b82ab095e0cb404483428287072c09f40598016029c0a187370426085c02c414380160814101805980b221a2053c11101ca020a02cc079013a23b42ac809b140223a446187bb001609a42cc81e706fa226c190823103621cdc0eb820112de21341e084af073a029c33d8511102204140698059067a1bdc38483d1071e0a9c17984d505120a140a182b08363002c07cc04101f104d601e8736825b0df44b7408386fa29041e58134809f071c0d840378496105a005c37d009e020c09e800b009e00dc1be806f04da1852076c0750279020e0058245006e020a005c037009e002c1be80ed008a0fec16e4083822a0d9410e80a4809f0bfc096403786c209141e58083006e013c48a408386fa046411d833e809f0d84122804f079600dc27f80830222090407a874681070df4216813c806f00dc27f8361048a103c08a80a5009e04a40888037048208b403c80f509ce05dc212847f0e6e119c2328b1301060c3c29a874e881f0d8412283cb06fa103a01bc03706c2091402783cb04820df4250813d0222046407a876a89430df403a806f067e23a201bc361048a0f2c1be8037081f11a409e403780f211441b08245009e0f2c120837d0222045408c836502520114052876b081e0a0401f803700d218b404e86650aed013e1e5837d020a013c09c436186fa0d8413b846980de06c21f4c4fd04950bde4898ac91229093e1ce864e80f309241be875b049e026417b80790c2e02aa076c37d04ee04b4037861480e7140c27e88f103be244a003c07307d21ff4003889111520c8404583a30c46137c06980e700aa03b2138c63f11e103b604583a312422a8c0f880ed0bce09c44a782d70782117e38983f08117022c3fe83e980e60d1e31f82df8a1223c2045c055000e224442d82df1546022c44342df847e195c454878b0dfe01cc3118b8f146501ce02a823f05be01cc32b42df91ba1f54454819d125101ce27e807312250b660e481b701490b0e03a845f159a05dc161408b8b32030403a837d01160af4107820100390b060b181ce848707241878000800f015446e87d503da22a41cb800683db221c039891309fa18fa039c59903e22a8c4438219089214c4279819103da162416880a500e611a42358437061e007428381130ff9086612181ec8183166406081f082eb0c1c1a140e381c61f74085850d0efe258c00f880881c713f409182df100a0fa4405850d0efe1e2c4b187091336255410c8801070605d407184a704f5038e1e781230f3e038c40485cf118a0fe41ff80f305820d1c1ca80b082eb0f3c3cf83ef072a2c1c40482d9064e05d210cc3e9101614343c58955079e0b7c40284fd01ee14dc250821911d50c6e31184dc84330c6c10c85cf094f188c4c444a1879e14dc1a743e985be201427e8353075e0e040e5824b0826106416380f707d2063c09c431187020ebc50d88010bda1d7c13d80f314990b7e25088010a1a1e2c37f877f12c60c7c09184fd05be207c00184a707d6072c1c28313062210644628395076608b419b880303ce0a8c13c85c91035129e286878b12aa1dfc4cd8709063e0cbc3cf84fd0c96202c1e7860b101204ac25442df8a1a1e2c4aa877f13360cbc09184fd0c46129c40583cf0f3e182c40482df095302c41fc44a78396092c1ad852b07f22022252c2a31011128627e80550a1a1e2c37f881b0d7e1276069849885ff0bfc1e544958dd21fa41bf87de862320a43f3889511522024189867b0621120e07b80ff0f1a1fa42f687de88f70eec43b44778556072c20b4475943a1432238c60b0a12140c3ee846f8c46297a231c26508c506e659d8560828f0de4125800b028e06e4022841088c7269c3af821903a1115611f8a1e838316ac0e0445380060f6a216c07511e510ae03a8446867f12bc4a9856c85f30f0c1938a42856f29fc08c83ed080100be017802d067d02461c1809083b707ec1d18bae81ab0e5c190877f0f161c244aa86ff071e0fc41f9816b1466035415b81db04be00ac4ae42c38b1a044425040078786001a158c42d056107f60fe842b0ad504263b8805a804f0b940f985ab0bc602bc1c5826b0efe1e2c3c087750f2e042436f893f0c4e) (ReplayFast.packedGroup 6 0x33c5544089904608fc42d80cf0cae16c44c18166810f217403c84af07ca0f8c1e0823f008a021c0d3885b099a173404940878492126c044403780f20cbc1f5815510b6000c043800b142e0de428887e10a0e188c01b809d1481021e0aa885b0006015442b8079047e208c31d80870b621f8402983b5108e200c505840c810f05542428079109a021c1bd8134819f1e2c37f80550c76033a043c84d0316216c03c8191060604d403c81b5010d06460018079082e14243f085030395062e03c800b026905de15580be82cf16e42d8884d0ae6215a0aac85d00f2015442b85ab07161dfc3c589690dfe033c31d83790372165a067c8670a46211c190805500f2103419b833b10060e54069812f0d22138c360803b019d01e603c80c682870ab426f407980f2050c424823f0b62195c3c586ff105e211a017c337175e2e641918325005e12220a1c823027a1f8402c84fd00f20cbc4238321109227f431180550c7e137c42b884d01a60aa209ec5070a1203ce31f884c80f303cc4268843109201e428480e10fc101e603c81358a121f82097c181025d04ce311860881e721240798108825f138c2918866825b126c10c4109890a1f82082c59d005903ce42180e100f3208c03c8846815702ac41140d1889214c42798191076d031e02a8856816f136c5a3848f068502ae00587e080f30ddc07b8a5d13ae0d3442981e710ba0f2403c84ff109901e607b80790b621da442b40798c920e5432b802d0efe06544cd80790ce61d24177852b10b60c1c00086670711029e08c8a01013613dc4ed875b056e0b3c0c9890a814b06fc156835a812719ec2e14037849600dc0498416806f073401b409d817a1b4426f408986f20f94257804514d101e61f887130db61b2c1304039894e0342016c71907e5008606380b100b2139c1be80f301ea03940788777021200b408a81270d4200840528079007221cc2ce855902ee210c044831510ee02742f18465085215944f08775110221e2044c089020900e6187803880f3016427380a502ee008407980e500f202da052c02102120df407980f501ca1ddc01681150d42210c12080b1018e21cc02c84e70b2602ac43b86010b56178c1958773127e13fc434830f09360f4c23681e70b050086016811501e603d407287770482016427380a50042162c16980aa804302c402c80c710e604241be80f301ea03943bb802d022a21e405280210c46090420582c704ee079c5d0887314b20afc27f80a68213016403a80b681e702c424c40d18c1a0c6a063c059058602de27f8868816313f402c40a7932621a2010c24500b2139c1be802104fa09fc0f382d7096605ec43b884306c602aa03cc06f06fa01b42358777048202da016c9c300f2091400580a700f20924122802c814f039434f80d0805b016443c800b06fa0f9c0c284ff01da00b203cc07906fa029c5088776814f0df4118407986fa12b202cc05906fa1d6c124807913ae04bc32382b680f301e402c811906fa04f403a806f0eb6091412480a70149020e03c805902320df43ad82450492020c20080a501da029e0c9809b1555020e03781c9027901e64e48059801622dc46687c5024624543228079010621bc058890f018e0b0c22585bd00b2029a063c0c7116d02c6041886f001622dc05880c7872e2282058c079102e002c45b80f1010621bc05885af0b3a16ac474842b000d02c603c800b116e2454091808310de191446687c5014f195c450809186420f24322877f0f161c244cd8955033a19cc09580b0810701e419a881680f301e4070886e80f3002c45b8079121e0b0c22585bd00b2020a03cc00b116e24543228091000e16ac03c4091801622dc48a83a506fa029c04880d311420c8457180e7032a16742ad8592814f002c45b8091088e16740414091801622dc03a88e90b5e020e48a823f00f3195c45080738f161bfc4aa877f0e12028402781551465013e1e48b1480830fb40e9402d801622c401688f100b20e2c3bf899b15e2226a016c7bb001622c402c864704aa186c02089d1009e21a4479865700e61dfc3c5802d0e12266c37f8078805b07ec3238683144200b432386570f0224fc3c586ff03f61a0c4be81db029e031c2724079800601cc46187bb109a17d40b3889b10220c841e48671081901ce1d283a31022213429380030c85013e4f280f706fa0d32020c37d008221a4027806b0e6e080c131404f86fa013c39b80f30ef5013e120820304f9010602c837d010601cc020804f00f212cc08a81b7027901e614089cf0269013e1be8059010601cc035804f0e6e23b41208079109a0c2410081328107191c03783150502273c13f81e70e6e08b410b88ed0ab2272c359877f0bb625a4001863080e70df40208073022a06dc09c40738082191c1be84b3014a091413c827f03ce013c4768a2108520c6a020c0590c8e195c3c58955008223b437f837d00e601e442680830e6e09041008278810701ac30e40798c8e195c034c78b0dfe01a2039c309109a01a6151889a8083002c458837d0082013c39b82c505aa213416b84b30602082c08a81af102101661be85990b4216942ce88f111da010402780590e6e0b54259811501ea04ea02cc5a50b3a23b408885990b4223c4027837d13f1013e020800b11620df4035873701220444434804f03ce0844133884d06ce)) (q (ReplayFast.packedGroup 6 0x4be0c187ef0a060232064c5e3119502b617485ab13c502363ff800f819202b401887e9075e01543fc8645001e1ff4311863f11ae19ac04685fd01d6004c01984828193092c064412b80621fa2056c7e30372032400787fd015a19ac02a81310fce0e541da83b30ff21f7400985ab0bc60e2c190823f0f361fac3bf878b0f0e1c244cd86ff0d5e04ac0be82a3081a0ce43c987f903ce07e40f580d70fbe27dc34387ef04ea16cc175812e815b003c3fe80550ff204c446b87e70b560e2c2fe878b015a004a064c7e900621ffa007c63f054a1ffc01887e90372071c3f1800f03921f9c46d80130fbe226437e895900aa1fe40fd84db02ea2d1c2148497087a101c1718a590a5218d2007c2a50ffe00c43f481b9038e1f8c46d801300aa1fe40fd81c90fce0ed41ca823f06260a8c37b86fd1336256406487ef0b5e137c05e815b02ea003c5308559087a100c1148166819300c43f48313060e17340bb86370bb618040a7840901920dac0c987e483930a940dc86f8838f0ebc37c41c5883e29e20ddc9cb0f0224fc3c586ff0b3a140c0fd83a3005d06e616688d6834f01cc1cb80908063191401881a70ffa06e43f180030376188c02a87f902ea16740ca86570f16255405087e68377140c0c187ee837325ac0dc81a70ffa00c432282a50dd6243402a88c90fce1fe41e4859d02ea06540164175868605d41718b468373140c0dd84da836f099400941af8dd6004a0d3c0310fce0f2432281a6833b17cc1fa41938a560f6433b41918036004400c8426831b0b3415686c8831721cc2d7886882bf054431f8623168d052e28385090c7e21a20a3c30b002501e61d78381039601e208dc25507de046a0a2c3b30025000640d83eb0a1a1e2c37f800102772c3c1d988050546004a000c81b0a1a1dfc4cd80011041046e4d3827b03a21d7a000c13b0236201c071881707b20c9c325861b07f22b241ff852b0c0200043ee850d0efe258c1ae822d06de04f628488108003092c1c281cb06b6104c00082cd153e134425181e28277046c40383d901c60c9c32582550a0e1f741888805057614343bf878b12c61c244cd86ff003e18cc1fc8aeb15fa0ffc151852d0c0a052c1c981dd1406117208dc3eb04aa0de408d88050bda13bc58789a704f5046e00587dd0a1a1e2c37f82a300260ecc283814681071cb4543402989fe00a2025c3f5026100a628185590c8e16bc228813d0efe1e2c3c0896912aa1bfc49f804b1522046c4f1802d05ce142404d802901060b2c4494083879e2142014c3c106a604ec0a2808302be1ffc3f182b903f600a20afc37512de16140af4145906e28043ef413d8c8e195a09dc82d10fe020c3f5411b8b5e07f207dc52d0cdd033e14e829b029d02ae1d082a7050e051203dc13900f604ea049c5ab0bc607ec11f81e50cad01a60678069076a22c431f83b50a4e089c03e4069819e004c0c588b10126015403440938496071408d80fb01d202ac362406991da23cc3dd8527031a19ec478806910d204f40498027106101a6479818d0cf623c432280691451063608d80f10a0e1fba0c5c63f0a4a149c0c5807c821b0bac08641098b5604220c5c0f10a0e235a0b4c20513ed055627e8912827b1654346850707021f92059c2a31129016e30384450e5204f402d862101660a441f08ac8827b177c2f286b10cdd02960788527014a06fc253818d02d224aa067c0cf076a0552049c0930279059e12382768237149c02a811a819f140c0674155851a03c428487e8821307ec2b740cf819e042209ec0fd09c504be25d86268213149c02a8895117616bc084884b10c5042645d8013047e0782067c527049607140a480ab8a4e19ac2498691093e0dac0748037831a05b2009c013006e14944334037900600dc0558849108e0e7c421843b021102a612380a8806f004c0848037108602ac21d8848818f10dc07f84e0806f00dc067884d0b5e031a067c59901562124067812f10ae16ac42d813509fa034442941358cf6188c2198174825f10d42d18570819f16740634037802600dc3c586ff019d00de01b8a231089033e01b884512ae034c09740ab908e033c46489ff0155033e01b8845019e0f0c193864b0e1e258c1ae8713132a266c3848135027a21741ff812b071e18140ee828b0dc61b5453c8404827b04d401b8845019e0f0c193864b0e1e258c1ae899b0e12217419383ff02560e3c2ec81dd0a6504d601b884507860c9c067870f12c6192c1ae8713132a266c32b857f07fe2172079c0f707062a9a067c037108a0f0c06785691006149c055839707e606a451a87e08027004c42640cf802603ca055c013109a210c07e812e812703f421c837f14920d64306408d89c61a441e6834e811315941eb8559085d021e335825709b5004e22885090a061f840098221053e137c26d80f700aa2d1c24b848f0cd60d0c0e583be8027140c31185090fc2140c01b8845010e0a7c12584df1092034c07b89a90026210a043c5090fc216642dc85b30b5e1694411885b10ae1a6c4c4873f0b8218a42b14023804600ac12e40798496104a038c1cb00e2104c1f284af0a7a090a01bc037108601e421d813d0fc100de11f8037010e213404480790cae16e428480aa8113021c426885d00f20f043bf899b095e08fc339852b0a06188c125808c810f217404388230112) (ReplayFast.packedGroup 6 0x33c4bc802c808301dc02a881b0086202c02e879f0a0620440dd8805104214343c589550c8e01044738800808303dc1c180f300ea1164020405d901614343bf899b0086208402e8107103e2bc4404405d80c2017458388210c46202c286877f1336010c3358809054a2bc440f406180ba018407b80778a0e1f72030c05d160e010c02a881b0c8e0d3c0f38a2108520624271405d900a202c286880d0f3e202402e8820808720844058043100a1434406879f101201760d383c901a9010e40580430a1a1dfc4cd805d00ee0184400837509b2201c5048821079e2a242e04061821601dc02e850d0efe266c405808f0fba202409882a5104214141e480611021023e58380da811304b4404407781d6062426f405d9016010c286877f12c60174400838306ea1f74403864b10120f0c19389af06be205c081813c80bb207c404880b025a0172033c64515f9017640580430a1a202402e877f1336208403084711021018632286730a56023c40b87490c7d017617785b50a1a1e1c3578781127e1e2c36f89550f3e27a44f683f1078a201c1e483c706ee1f743478b350336097c04a821f0e3e1b543b68739047a018402e8811090e01dc217881b08e6175403380888087010c58382028087010c400810b901620240ed810b025b0f24410410b85c204b2075c0f701d603fc2e885848087202c021881f09b2202408588070b2e09242df818f087e1132085c18914be192c1e183270a1a1dfc4b1835f02061f74085813d8a6204f2021c0551036202c08d8395160e0ba44048043100e165c1e0812d88be26542864043808627b2026c49b00ea04b40268602828f0dec0a2814707960f8c0e684108003000440441af9682205a0acc167036e2ac41a54131826206bc29183f50036004400c8158841717c41da8806810b136c05e844105c602145b783428413007441f420780360064008857a840b03dc2c24155826600620a5c419153e0b1c0aa40138296004a0bac1750025021e149808680d30a4c034420388c6004a06dc0db0025005e00b80128403088c00941fd91c2004a0f7c1ef002505ee0bd801283f3234c00941f58d42004a0f8c51700250796321801282e705cc00941e39576004a0f0c2931531077e258801283bb236c00941db852623220ecc9990025075e147801283a30bf400941cd85f6004a0e4c3bd0025071e1828012836b0a4c112415585260c620a0c971002504fe15780128103020400941338bfa004a08ec2b30025041e2fa801281db083400940c38762004a060c3ab002501ae2e9857c80bf017c595401d803a01ac0608891001604e2060c06b0a0e03b43fe80c1115208fc035892909fa195c48980c30efd0306060810681db01ac09c806b03a201ac036815480d701ac44880ed003a23c400585090ff903b6228827080d70074035887706fe071a035c49d115201ac40f839f064e007419c86f712c60d1c3fe8385039624a400f810301da23c432580c309fe244a083c5a511e1007645f806b103e00740d288a90736041c09988910c960f0c016811d0a0e13f444387fd00da244a099c1330273141c3fe4133800e038443b4107917e001c43b8215003a22a4494813311220dd408381f50f4104ce1e48645000e21dc035881f07360c9c2b4870f12c61c241af839102060504287850704a61ff200ec8bf000e21dc035881f11520e6c09989290c8a0f2400e87fd033e281438781c906ea224417c8138803b0e0c297801c826704fc09987fc827f22fc003846f10ed04ce45f88a90266224449483c30c9601ac40f819f0736281417c870f0273030c48941338c4624a432288bf00d6207c0cf800710ee22a41cd83c909be1e841a285bb023a27dc16f411d83e200b2035c11d07d601ac3fe8069052604cc283824a826727040da411d80d61ff445f8507000e21dc08e843902650476003847a80d701ac1c1838500df21dc00388be80d703c4035892100de0e3443b406f800e22fc0de813f00ea23c4281814280d704740df8139027e01bc0358007117e073412584a2839b001c1da88be80d704740df813f00d6073208ec55f03ae21dc27084df05b604740b281c983920d220ebc007117e06f409f807503a3140c47841cd90ee11ec00ec3ef143600720e4c9a703b1071e2f683af134e1e840ec8a4c836b1b045894117870a027c0da811680470c7c11f877f12c61c9c3c586df0dfe08d401186be837306e428188830a0e1f9414f88070efa08fc49a84df111a034c2ce86570f161bfc43d898d136506e627e88890a060344441406d809a112403a849b025a01b4301405980b220dc41880a70471058643e8059105500d601a807a829703dc1dc899900720d3a012c5a70c96009432b406582961f8a012c1b9046a1dfc4b188c50f161bfc0e3882100ca10340fb802480cb08d44b188c5064e1cbc0328160838f08d43bf8963118a28e40dcc1b9046a1dfc4b188c5041106e611a83270efe258c39788c503720582085c7dd0216205a0b0c3c302c106e6125813083270b640b7418380aa243a032c43b10f1008e0fb802300c905f614f881a82f318fc47640fb875e05e4304405b8ab2181c328877f0f0e25a44cd86af0bf608dc07d844500b61ca439286f5063a187c31084bd05e905de4ee87de82eb17f41d9867b061a096446d41678772004a0a7c2e516ed)))) (q (q (ReplayFast.packedGroup 6 0x41207ec23f00aa03f440a86570f161bfc44c88a5021719ec00280cf16d103f6021800f0cf6042c0fd80fd1062043c06781890a89043e28387ef0016070c00288830dee13f41ec82ed11d1042e02a800f0213140c47641058a06150207ec503001d03ee283863f0095015e1be862b0482015c07d836c80af18ac120837d00ae03f4458807504fa173445f80f710c618ac02b80d302d205fc45d81b1112903f61a9825509fe058207dc115025207d2017c78b0f021bfc49f802e81e301840c684de80ff015445d85b103ee08fc32b878b0dfe01fa077c06109bd03a6030818d09b902ce05980da81c7054c0e9400182da000206dc1c9000103660b2800081ab06f400040cf876a0002065c3ad00010246077800081030204000405986f60162043c055010d00de0398090801b003401b40c98b5a0322038c37b00e102ee2f181088117191c5104083862a263a03dc0c103dd012e284804a806f039403d400780aa00dc04580bd000e141c0074037806e000400b850701960c84041863f110e02ec14640cb8a0e18fc052c5091135022e28380498c7e14244764037806e21443db88a4806f141c01b800f000d00de06c85ab021e001200bc3eb074a0004024852707460e5c1ca874508a602940458055114a16ac150878b0f021bfc49f8659040e02042938395051a07fc26d80e903ce123c08e801702f606cc01b838880930e94000839707460e541f58b710e8a03c42298142808f011c02484550f5502fe3228af6817b16ac11f83a30356195a012c64b128200940078921114a0f0c0e2402585c222943258327004a27b41e1870f12c60d7c281810311da13f4298890e8173084c52440a5872a010c0018397024902760b88000812f0e0406081f88127003c45f408589fa034448740518b62060a025c04b0a0e188c02a8b468097048c3d48507059a012c47680511162021427b800f11e2221c26f80bd01a6032c2bd885107161e2c4aa889b021e2b941cc806503c60002028c1230a0e012c47682cd001e092c478805109b6057c07d8395028a024c03240858a0e2144322852b0096003c44386570efe266c4cb405f802a1dfa025c2cd0bdd00561ec8840801f2144152800f033a188c025866b05c6005402f80b9010a0d5c26f81870581021602f801510a2003c0ce82a50c4619ac31f8055014a0b6426f81d101ee296a00ac2a510a2003c0ce86230cd6012c171863f002a18e431a84eb0a52064c042809d0f51021600a82a510a2003c0ce804b05c618e431186350a52064c27584ed0cd618fc02f8085012e02fc27c87a8817f0a0c26f409786d20d0426f4085830a10fa00ac0550c7e214400782a501360fd404b85f30cd60054042809d89be13e40b78163024e027200ac00f10a20fd42f982a505c60b2424580970cd60eec52f82e30be6214404b82a502de0d5c0c384b3002a073a041c2a5055a0792007c083001e166402a8095026a205441885af107502562ce85a71075020e00782a50c36015404a85a50b3a2a5404188ec812b0a943118313001e166409a80950c720b8c0a440958c3617cc54a85af0a81020e18980be801f003c04681cb00bf188c152816f0b8d003e00780cf054a1424311866b080605bc1a183070a81003e04a80cf10a2191415285c7059a0b8c0a886c100aa07741ca800101aa003c06d81e101061bdc37e896913361a7402f85010a1205bc1ab8179087a0ff4203852b000a18d4300852905a208ac33b855906d21eac1ee823281b70ebc03240d5854a086a04ac0cf054a02541d786230cd5025606782a50b8e0b8c04a8825062618e431a84d90902019401a8476812b171c16680cf02a20e5417180d5054a0b34428816f0396003c284809481ab0774152805510a20c4c05f86390c6a136424080d5070a11da06ac00f0a1223b42ac81fb02b5033e2f985c6815f03f400040a7815e029c414407b822201ea053c0c3072a029c0d285070a0613f43ef8831106e03dc3b4883b10a225ec06883c90209029e311823f01860e5452f87df0a12067c418893510a220ec1e480a70059030e1dd8000815f0ebc41540a78b5e025631f8830811f01d42e684490d0a0132044c13315e501de0df800080d3071c0a2841880c303c4000405d81860002021c3a3075201a40004041800a07dc206403587d60e1437488248003208400088050082010c4d8820307021f742838034808700044028041075e015440d805d103e000440285ab0a1a1e1c357878b0dbe01043cf804310020ca401380af052a053c064822d100e180425c8373161a113c4088a5d08920482000c055103614343c586ff094a000401ac041028a092c31186c9026619aa000c07700820184403823f00ba207c286877f13360dec0a388210496000405381ae8003015400087a50a1a1e2c37f804100c2201c40483210676034c0a3824b09c20004020837b09fa205c11c81190069018640488210a1a1dfc07183d905da205a000c05d103e0154000804080bb202402a881b0a1a1e2c37f804107d604ec020867b0d9206240ae404380820dfc08d40419042143402180890efe266c3238673008620840208061032a202c02a881b00ba14342ce87870d5e220440f82a50c4614ac1ad40898112202a030c80b00c211d440581db00b9018640580551036208402e850d0f0224fc021859d0c8e) (q (ReplayFast.packedGroup 6 0x244288645070e1e2c37f88990215008e00488510c8a0e1c3c586ff113200040918023004a082c03188a8804b00244288645070e1e0449f8add0bb61e2c37f8001117e000c059802480ff0824007808300fe082442880110101020e104800f001201fc10481fb01021acc2ed80cf0cf60624335408190a201d6283812a80df2144000806f105501ce27e816080df13f445b808f00cf140c458406381aa0dec067867b062d017e07280f50eed008e0fb878b0dbe1dfc4b485b10202008a028c381019602441a54045847e28a43c587810dfe24fc0e0401380ea126c5538459008a004a027c5070fd21af443180750532271c27e88b70226094a00ec2550dd201d400e80f701e61164594804e805f00bc32b404f8106038a024c0ed06a10106461806d119900ee1bb8158806f00242d581ec805b0014430402b90de059c1c181fd14361782010c18d00c20082004c009005222ea004c02d10e608fc46a87cd006e19ec428824b1242010400483a90a0e1fe4024888d063e13f4487804f10760e1401d877f0f16258c37f802b066d013e554894912fd002601b824b0a0e00dc33d8921049621443fc80091076002c44684fd121e229402f803a801300dc020802d0cf62484125885110e608fc46a87cd15722aa43bf878b0f121e1c384899b0dfe1d3435788a506420e7c5758067081a0ce40f480090ec6065c25e81a305e2189431385d50cda17ac28a8546809300b44908873001620ec554878b0dfe22644524041806e092c283817d0ff100ae4ab81e7005607ac06980d70d0e0b6c08b86b5008a018c062403b94aa140c03688ec806f257c29184db0862123c476804b0a0610543fc4031829601e2016c029117600b402480291176141c016c43b0ff100a60008850802f08fc1ef8040802702a41e5400793361c241ec80088003004c1f58029000e062c00b819d001e191432b878b12aa00045128860800306240778031000206b453d8974800321844f783c90102062406d83eb006206a41fb82d7028204fc08e8099013e075c07c81d508fe0004066809c802f001c43983eb00de005c430839901b600b401283db01e203ec018402d800e21841f5806f10e60e645904021807603a200bc00703160fac03786450cae1e2c4aa877f13361c244b187a710c204dc1e48afd15e22b9401683f1034204ac56082ef0daa0084202885e800f00dc08483eb006e013c037801703f6001c0d28b590009001e1f5800700fe04aa00bc003002e19141f58107004a036c0d2800501422b8c5ac850307920c8438788c30f761c244cd8008804b0094335404f8c8a0fac30d8a29017a0f6c027818901b607c40ef866b02aa173a01bc3eb000e04ac322800f110e195c01b804f01e100de322800f110e195c00380170f9a235401b88a4805300a431f404f80e60012014c0510026191401487cd11aa21cc452801706420f240be81a5133e2b8c5ac870f12aa034c06e87091336137c270804f071e002405f85130852055c14482970a86123405540298c8a00a404289cb070e13f40688836810b19142288029010a0f243c58955133a01fa042c8610f5e20a400b81f7070e16c40174029816200a203fc18901dd00a601481b910bd00a601480ef09fa295c12a81230c8a028c0d283f3005a1c3c388859d12c61c244cd8421128e01b42b388a110de05ac519832105460022014c3eb004b148c1fa4013815a00a40128013102a19141f5804b025603dc26f8623034a140c042889a80270fac00986230096297c0954013802601fc38783eb0096140c27e812b113620c447480e1002a220a009c1670026003c1f5804b0a0604ac41883830129004e0b3864507d6221c00981a507b60494042c39b0059004e009808480ff0e9c36b83f1001e0ba41044029804a00a452b807f0792191444d8829114a0e1c3c58955015e02940b38b5f034a003c06340af81ee142401840a588f20216025803080ff0f2406180af14ae11e40528030805300a406180af0332295a014c02514ae0f241e0817306ea165c1d3889b114a00a40cf84ff11bd0096012863f00fe0094042863f01b203ac1ca809507060142075c59d13961e2c4aa8a570c8a0fac0168975032a03cc09540d98c7e191444683cf015a01440d2838300ea02544e38395114a040c1f9832712c902b60c480a7815e137a042c63f010a19141f5850702560e0c07b80f300ea025426f819501b211641ca81670cce19a407180ad0106007203ec18900f902561f789a701d61cc42e7407f81c20142012c63f004a01462838030804b19141f580f700fe025402880c3014e06945af870f0e26266c4ca8387004a22941bb89d707921d24487405180a201fc07b864508f2209c44685b10cae1e2c4aa8932818f229401988a880a3014404ac62303022762028c3cf00fe191427e805114be03440c48095034a0e9c0164051879e191441b80510cae1e2c4aa873280ff03dc0ec80c709be096c2e7403b80760272029c07f1055009644680251175006e428801180221fcc07e40198a46006a008c6630cf603f43f9852308b6003c0c880190022006c1b8833305a2014c12884fd06261dac298806d023d014e33d800f00a60416283812e81fb003c07e85f3020903f633d80fd001e19ac2918104821f1bcc53540fd801e03f41d7850310d103f600780fd02ea) (ReplayFast.packedGroup 5 0xd541bb801913ae00e4225824c805f00bc00e8019008500be0178019039600941c0800f10a2186c01b80090bc60ebc125807908320f0416b803315d20042019c025075e0ad42f6822f08fe171a017c01d004a2144000882b0032010c228838301bd0066281801c8023003c30d83af049601e40088b19161a01c400c803d00d606d200ec01d005e214400786450066002200ec03f005e009431f883106fe007201fc851000222c431f802f804a00bc21d8104805f00bc27e8009001e214414a80011162034445b402f820a009421d885109fa00040078009116220ac45b8075009e01b2012c025005e214400088630a0600fc021c509011900fe28181cb08a2092c31180b6804b00bc43480250c7d00c602b84de804b003c4288009004a0a54018886909fa034443740318012003c42882e50c3600dc32285e304d60e1c3ba878b0f02043406486df127e12dc51b8457017500960128031005e209442f800b00c900960078009007e0094434403f90a213f4000800f0c3600dc004802f0f4e219443780d100b60e2a009c2990b22013401f8012806321440008863005f002400780258086011200ec3af0bda269c39b80ff01710066007861b15cd004612583af03960e04018400f8032004442880010126003c31183af0496021a007c00f0033141c00c812f0876004200cc01900222144000812b105603dc00e80090b62214427e8a23116e1dfc00a8894803b21f41bb8b3280330044428800104aa125400c8255075e17b40bb822f134e081421284e0803321440008011003204ac35d865d003a019a010c50911610066283812f0022014442880110256062452f401180320044012401f801e082200cc01110a20004049800f0022092c0e580190c46136c5a3834306621c8a00cc63f00230044032800900222144000886310ee006c00f885f001620940f9808b0852138426d801900bd007e008885109fa21bc004800110c621dc00d859d0c8a195c3bf899b12c6218400f8a7107f100464288021001207ec322802f002201d400d859d0cae1e2c37f840d0215004601780210022018a017c021075200240fd88510c8a00dc3ea802e8023214400481fb0c8a004432b878b0dfe1034016401190a200242ce801080c721440008021075200240fd8645117e1ecc031802f8a0600ba031c0090b3a16c40374021804221dc428800110c6033c011c67b021d008603f802300420096046800f068d0086428800100fe008c0498077019e18fc010402390a2191400483870f161bfc44c88a9004a008c00d402590a2191400483870f161bfc00088bf000602cc05a819d0cd5008e01180810272))) (q (q (ReplayFast.packedGroup 4 0x1e42886450cae1e2c37f877f063e0004007839f000e1032009c0030bfe000c009800f004a2144322801100120e1c3bf800110be13f400a886e8027003c001801110a2191401a801d10be209400984fd0cae00ac3bf800110a2002400ac0150059007604b807b018201244d38740802700242d7859d002213f40094003803e04ba000c01d0022003c42880db031200043c883db0006029c4314021802213f4283850300821faa00ec01d003f141c008401d825e0624007805d01aa018404e87cb00c201f200cc4210efd004e412886f002621a2008c01d001216c400888510002024c00c886315521e2c3c086ff127e002400e81f70c4607fa00cc01110a2188c26f80f7025618fc008885100020082008c01901e20064007801f0021009e07b820080230044012c0c108f9006631f8018803f002400b801d90a2007400f80011055007e00e800f028a092c31180890cd5007631f801f00320074428861b110e000444a802510a200043118030804b21441c5877f116221f400a84ff116d007600c800f03960e1412580688033012c0464007800e039a008c1450496188c590866a801f003c4288009004a007401782550a120a5400c85030022023200cc025003a00240078851005e186c22882550ba60a5428480010f6604ac01380f710fa) (ReplayFast.packedGroup 3 0x195a003c5b1029a07dc395400580520084001c00700060014006886306a600440048001002e01ca006c00f0075001e002800300220024000800b001a001c009801716d5004e4288645000200242738a010136005c2288058800f000c002800d001600440048001002e001c5b5400d801e009c0088145004621dc0068b6310a2110c004400d801e009c0088b63000f002c1bd823902320034285896c800b000c00080110012004c00287b310fa13f445b8895073e001c2ce85af116201b40294005802600440dc801310a219140048001002a1674002401590a2004c32280090002006c01b80058cae1dfc4b18047000a)) (q (ReplayFast.packedGroup 1 0x1fac00580171059001e06083730402269c07f81f9083500160148003115a108c20e88510c8a0024007887f003e1fac0128865000e20b4002859d0032) (ReplayFast.packedGroup 0 0x2a8001001e00240148003115a00140038865003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h106 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3960,(R u1 Z3 1),(R u1 Z3 1)⟩,Z891,Z1642,Z2806⟩,⟨⟨Z293,Z4037,Z293,Z293⟩,Z1022,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z487,Z4122,Z487,Z487⟩,Z1215,(R u60 (R u44 Z2233 44) 60),Z3572⟩,⟨Z728,Z1432,Z2615,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3979 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z911,(R u37 (R u1 Z1677 1) 37),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4057 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1098,Z1957,Z3341⟩,⟨⟨Z541,Z4154,Z541,Z541⟩,(R u57 Z1242 57),(R u126 Z2371 126),Z3635⟩,⟨Z772,Z1508,(R u60 Z2652 60),Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,Z1761,(R u57 Z2927 57)⟩,⟨⟨Z387,(R Z4078 u127 127),Z387,Z387⟩,(R u7 Z1148 7),Z2036,Z3443⟩,⟨Z599,Z1326,(R u44 Z2436 44),Z3735⟩,⟨Z798,Z1553,Z2679,Z3919⟩⟩,⟨⟨⟨Z161,(R Z4018 u93 93),Z161,Z161⟩,(R Z996 u28 28),Z1856,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z467,(R Z4101 u127 127),Z467,Z467⟩,Z1193,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3519⟩,⟨Z689,(R Z1365 u28 28),Z2548,Z3810⟩,⟨(R u65 Z843 65),Z1572,Z2765,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3964 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1650,Z2813⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1032,(R u37 Z1911 37),Z3320⟩,⟨⟨Z499,(R Z4130 u127 127),Z499,Z499⟩,Z1221,(R u60 (R u44 Z2243 44) 60),Z3589⟩,⟨(R u71 Z742 71),(R Z1445 u124 124),Z2627,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3983 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,Z915,Z1712,Z2887⟩,⟨⟨(R u7 Z337 7),(R Z4061 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1119,(R u37 (R u7 Z1973 7) 37),Z3384⟩,⟨⟨Z574,(R Z4164 u127 127),Z574,Z574⟩,(R u57 Z1250 57),(R u126 Z2375 126),Z3651⟩,⟨Z777,Z1517,Z2657,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4002,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1799,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z398 1),Z4083,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1165 71),Z2054,Z3454⟩,⟨(R Z620 u5 5),(R (R Z1336 u89 89) u122 122),Z2463,Z3759⟩,⟨Z802,Z1557,Z2686,Z3925⟩⟩,⟨⟨⟨Z179,Z4022,Z179,Z179⟩,Z1000,(R Z1868 u108 108),(R u126 Z3204 126)⟩,⟨⟨(R u106 Z473 106),Z4106,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1197,(R u44 Z2174 44),Z3527⟩,⟨Z700,(R (R Z1389 u89 89) u123 123),Z2564,Z3821⟩,⟨Z866,(R (R Z1605 u93 93) u127 127),(R Z2774 u62 62),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,Z1654,Z2832⟩,⟨⟨(R u7 Z315 7),Z4046,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R u101 Z1933 101),Z3324⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1225,(R Z2299 u61 61),Z3615⟩,⟨(R u71 Z749 71),(R Z1470 u61 61),(R Z2643 u113 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u106 Z1749 106),Z2907⟩,⟨⟨(R u7 Z342 7),Z4067,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),Z3390⟩,⟨Z584,Z1294,Z2392,Z3665⟩,⟨Z787,Z1540,(R u60 Z2662 60),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z1818,(R u57 Z3012 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4089,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1174 71),Z2060,Z3469⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z1340 u122 122),(R Z2484 u108 108),Z3775⟩,⟨Z806,Z1562,(R Z2697 u124 124),Z3929⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,Z1005,(R u37 Z1875 37),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u106 Z479 106),Z4110,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1201,Z2188,Z3534⟩,⟨Z704,(R (R Z1393 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3826⟩,⟨Z876,(R (R Z1628 u28 28) u64 64),Z2792,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,Z1658,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z4052 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1085,(R u101 Z1938 101),Z3331⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,Z1231,(R u106 Z2366 106),Z3619⟩,⟨Z761,Z1502,Z2647,Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z938,Z1754,Z2911⟩,⟨⟨(R u71 Z368 71),Z4072,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1135 7),Z2028,Z3427⟩,⟨(R Z595 u108 108),(R (R Z1311 u28 28) u58 58),Z2415,Z3689⟩,⟨Z794,(R u126 Z1544 126),(R u60 Z2667 60),Z3914⟩⟩,⟨⟨⟨Z153,Z4012,Z153,Z153⟩,Z974,Z1841,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,Z1184,(R u106 Z2161 106),Z3506⟩,⟨Z658,Z1361,(R u57 Z2490 57),Z3783⟩,⟨(R u1 Z814 1),Z1566,(R u37 Z2716 37),(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z189,(R Z4033 u127 127),Z189,Z189⟩,Z1018,(R u37 Z1885 37),(R u126 Z3304 126)⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,Z1209,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3564⟩,⟨(R u7 Z714 7),Z1425,(R Z2593 u122 122),Z3830⟩,⟨Z881,(R (R Z1632 u28 28) u64 64),(R u126 Z2797 126),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3961,(R u1 Z5 1),(R u1 Z5 1)⟩,Z892,Z1644,Z2807⟩,⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,Z1905,Z3317⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,Z1217,(R u60 (R u44 Z2240 44) 60),Z3574⟩,⟨(R u71 Z736 71),Z1434,Z2616,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,Z912,(R u37 (R u1 Z1678 1) 37),Z2882⟩,⟨⟨(R u71 Z332 71),(R Z4058 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1099,Z1958,Z3352⟩,⟨⟨Z546,(R Z4157 u127 127),Z546,Z546⟩,(R u57 Z1244 57),(R u126 (R u106 Z2372 106) 126),Z3644⟩,⟨Z773,Z1511,Z2654,Z3900⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z947,Z1765,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z389 1),Z4079,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1158 71),Z2048,Z3445⟩,⟨Z602,Z1328,(R u44 Z2440 44),Z3742⟩,⟨Z799,Z1554,Z2680,Z3920⟩⟩,⟨⟨⟨Z162,Z4019,Z162,Z162⟩,Z997,(R Z1865 u108 108),(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z469,(R Z4102 u127 127),Z469,Z469⟩,Z1194,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3521⟩,⟨Z690,(R Z1366 u28 28),Z2551,Z3813⟩,⟨(R u65 Z849 65),Z1584,Z2766,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1651,Z2815⟩,⟨⟨(R u7 Z304 7),Z4043,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z3321⟩,⟨⟨Z503,(R Z4131 u127 127),Z503,Z503⟩,Z1222,(R u37 Z2285 37),Z3596⟩,⟨(R u71 Z745 71),Z1455,Z2639,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z916,Z1728,Z2896⟩,⟨⟨(R u7 Z339 7),(R (R Z4064 u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1123,(R u37 (R u7 Z1974 7) 37),Z3385⟩,⟨Z575,(R u57 Z1251 57),Z2382,Z3658⟩,⟨Z778,Z1537,(R u60 Z2658 60),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1813,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u65 Z415 65),Z4084,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1169 71),Z2055,Z3455⟩,⟨(R Z621 u5 5),(R (R Z1337 u89 89) u122 122),Z2464,Z3760⟩,⟨Z803,Z1558,Z2689,Z3926⟩⟩,⟨⟨⟨Z181,Z4023,Z181,Z181⟩,Z1001,(R Z1869 u108 108),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u106 Z476 106),Z4107,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1198,(R u44 Z2175 44),Z3528⟩,⟨Z701,(R (R Z1390 u89 89) u123 123),(R Z2565 u58 58),Z3823⟩,⟨Z869,Z1606,(R Z2778 u62 62),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,Z1655,Z2839⟩,⟨⟨(R u7 Z316 7),(R Z4049 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,(R u101 Z1934 101),Z3325⟩,⟨⟨Z523,Z4143,Z523,Z523⟩,Z1226,Z2329,Z3616⟩,⟨(R u71 Z751 71),(R Z1473 u61 61),(R (R Z2644 u113 113) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1750,Z2908⟩,⟨⟨(R u7 Z344 7),Z4068,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,(R u101 (R u71 Z2000 71) 101),Z3412⟩,⟨Z586,Z1305,Z2398,Z3666⟩,⟨Z788,(R u126 Z1541 126),(R u60 Z2664 60),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,Z1822,(R u57 Z3014 57)⟩,⟨⟨Z440,Z4090,Z440,Z440⟩,(R u71 Z1175 71),Z2061,Z3500⟩,⟨Z652,Z1341,Z2485,Z3776⟩,⟨Z808,Z1563,(R Z2699 u124 124),Z3930⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z1009,(R u37 Z1876 37),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z480,(R Z4113 u127 127),Z480,Z480⟩,Z1202,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3547⟩,⟨Z705,Z1421,(R (R Z2589 u113 113) u122 122),Z3827⟩,⟨Z877,(R (R Z1629 u28 28) u64 64),(R u126 Z2793 126),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z908,Z1659,Z2859⟩,⟨⟨(R u71 Z327 71),(R Z4053 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1087,(R u101 Z1939 101),Z3333⟩,⟨⟨Z535,Z4149,Z535,Z535⟩,Z1232,(R u126 (R u106 Z2367 106) 126),Z3620⟩,⟨Z764,Z1503,Z2648,Z3895⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,(R u106 Z1755 106),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z369 71),Z4073,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1137 7),Z2030,Z3433⟩,⟨(R Z596 u108 108),(R (R Z1312 u28 28) u58 58),(R (R Z2432 u109 109) u127 127),Z3691⟩,⟨Z795,(R u126 Z1545 126),Z2674,Z3915⟩⟩,⟨⟨⟨Z154,Z4013,Z154,Z154⟩,(R Z992 u28 28),Z1845,(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z454,Z4094,Z454,Z454⟩,Z1187,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3510⟩,⟨Z673,(R Z1362 u28 28),(R u57 Z2493 57),Z3784⟩,⟨(R u1 Z817 1),Z1568,Z2753,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z190,(R Z4034 u93 93),Z190,Z190⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u126 Z3305 126)⟩,⟨⟨(R u106 Z484 106),Z4119,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1210,(R (R Z2222 u105 105) u123 123),Z3566⟩,⟨(R u7 Z716 7),Z1426,Z2594,Z3833⟩,⟨Z882,Z1634,Z2798,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3962,(R u1 Z6 1),(R u1 Z6 1)⟩,Z894,Z1645,Z2808⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R u37 Z1906 37),Z3318⟩,⟨⟨Z494,Z4124,Z494,Z494⟩,Z1219,(R u44 Z2241 44),Z3575⟩,⟨(R u71 Z739 71),Z1437,Z2618,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z913,(R u101 (R u65 Z1692 65) 101),(R Z2884 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4059 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),Z3353⟩,⟨⟨(R Z567 u28 28),Z4158,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1245 57),(R u106 Z2373 106),Z3645⟩,⟨Z774,Z1512,(R u60 Z2655 60),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4000,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,Z1787,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u1 Z392 1),Z4080,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1161 71),Z2051,Z3446⟩,⟨Z605,Z1331,(R u44 Z2442 44),Z3752⟩,⟨Z800,Z1555,Z2683,Z3923⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,Z998,(R Z1866 u108 108),(R u126 Z3199 126)⟩,⟨⟨(R u106 Z470 106),Z4103,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1195,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3522⟩,⟨Z694,Z1384,(R Z2562 u58 58),Z3818⟩,⟨(R (R Z859 u89 89) u113 113),Z1585,Z2769,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1652,Z2824⟩,⟨⟨(R u7 Z305 7),Z4044,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1049 u5 5),Z1931,Z3322⟩,⟨⟨Z514,Z4140,Z514,Z514⟩,Z1223,(R u37 Z2291 37),Z3613⟩,⟨(R u71 Z746 71),Z1461,(R (R Z2641 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,Z1731,Z2902⟩,⟨⟨(R u7 Z340 7),Z4065,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1124,(R u101 (R u71 Z1988 71) 101),Z3386⟩,⟨Z577,(R u57 Z1253 57),Z2385,Z3661⟩,⟨Z780,Z1538,Z2660,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,Z1814,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z418 65),Z4087,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2056,Z3458⟩,⟨(R Z625 u5 5),(R (R Z1338 u89 89) u122 122),(R Z2482 u108 108),Z3762⟩,⟨Z804,Z1559,Z2692,Z3927⟩⟩,⟨⟨⟨Z182,Z4024,Z182,Z182⟩,Z1002,(R Z1870 u108 108),Z3231⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,Z1199,(R u44 Z2177 44),Z3530⟩,⟨Z702,(R (R Z1391 u89 89) u123 123),(R Z2566 u58 58),Z3824⟩,⟨Z873,Z1614,(R u126 Z2790 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,Z1656,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4050 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1077,(R u101 Z1936 101),Z3327⟩,⟨⟨Z525,(R Z4146 u127 127),Z525,Z525⟩,Z1227,Z2344,Z3617⟩,⟨Z758,Z1500,(R Z2645 u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u106 Z1752 106),Z2909⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1129,Z2011,Z3424⟩,⟨Z593,(R Z1309 u28 28),Z2401,Z3670⟩,⟨Z790,(R u126 Z1542 126),(R u60 Z2665 60),Z3910⟩⟩,⟨⟨⟨Z141,Z4010,Z141,Z141⟩,Z970,Z1831,(R u57 Z3015 57)⟩,⟨⟨Z443,Z4091,Z443,Z443⟩,Z1177,(R u57 Z2076 57),Z3501⟩,⟨Z653,Z1355,(R Z2486 u108 108),Z3778⟩,⟨Z809,Z1564,(R u37 Z2703 37),Z3931⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,Z1015,(R u37 Z1879 37),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u106 Z481 106),Z4116,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1203,(R (R Z2218 u105 105) u108 108),Z3551⟩,⟨(R u7 Z707 7),Z1422,(R (R Z2591 u113 113) u122 122),Z3828⟩,⟨Z878,(R Z1630 u64 64),(R u126 Z2794 126),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z909,(R u37 (R u1 Z1666 1) 37),Z2863⟩,⟨⟨(R u71 Z328 71),(R Z4054 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1091,(R u101 Z1940 101),Z3335⟩,⟨⟨Z538,(R Z4152 u127 127),Z538,Z538⟩,Z1233,(R u106 Z2368 106),Z3632⟩,⟨Z768,Z1505,(R u60 Z2649 60),Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R u106 Z1756 106),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1139 7),Z2031,Z3437⟩,⟨(R Z597 u108 108),(R Z1313 u58 58),(R (R Z2434 u109 109) u127 127),Z3699⟩,⟨Z796,(R u126 Z1546 126),Z2676,Z3916⟩⟩,⟨⟨⟨Z155,(R Z4016 u127 127),Z155,Z155⟩,(R Z994 u28 28),Z1847,(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z457,Z4095,Z457,Z457⟩,Z1189,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z3512⟩,⟨Z675,(R Z1363 u28 28),(R u57 Z2497 57),Z3787⟩,⟨(R u1 Z823 1),Z1569,Z2754,Z3939⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,Z1020,(R u101 Z1889 101),(R u126 Z3306 126)⟩,⟨⟨(R u106 Z485 106),Z4120,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1212,(R u60 (R u44 Z2229 44) 60),Z3568⟩,⟨(R u7 Z720 7),Z1428,Z2598,Z3854⟩,⟨Z883,Z1635,(R u126 Z2799 126),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3963,(R u1 Z7 1),(R u1 Z7 1)⟩,Z895,Z1646,Z2811⟩,⟨⟨(R Z297 u69 69),Z4040,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1028,(R u37 Z1908 37),Z3319⟩,⟨⟨Z496,Z4125,Z496,Z496⟩,Z1220,(R u60 (R u44 Z2242 44) 60),Z3579⟩,⟨(R u71 Z740 71),(R Z1442 u124 124),Z2626,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z914,(R u101 (R u65 Z1698 65) 101),(R Z2885 u64 64)⟩,⟨⟨Z334,(R Z4060 u93 93),Z334,Z334⟩,Z1116,(R u37 (R u7 Z1971 7) 37),Z3382⟩,⟨⟨Z573,(R Z4161 u127 127),Z573,Z573⟩,(R u57 Z1248 57),(R u126 (R u106 Z2374 106) 126),Z3647⟩,⟨Z775,Z1514,(R u60 Z2656 60),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4001 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z1791,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u1 Z395 1),Z4082,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1163 71),Z2052,Z3452⟩,⟨Z609,(R Z1335 u89 89),(R Z2459 u64 64),Z3756⟩,⟨Z801,Z1556,Z2685,Z3924⟩⟩,⟨⟨⟨Z164,Z4021,Z164,Z164⟩,Z999,Z1867,(R u126 Z3200 126)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1196,Z2170,Z3524⟩,⟨Z697,(R Z1388 u89 89),(R Z2563 u58 58),Z3820⟩,⟨Z864,(R (R Z1603 u93 93) u127 127),Z2772,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,Z1653,Z2829⟩,⟨⟨(R u7 Z306 7),Z4045,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u101 Z1932 101),Z3323⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1224,(R u37 Z2294 37),Z3614⟩,⟨(R u71 Z748 71),(R Z1469 u61 61),(R (R Z2642 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R Z1734 u42 42),Z2906⟩,⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),Z3388⟩,⟨Z583,Z1288,Z2388,Z3663⟩,⟨Z785,(R u126 Z1539 126),(R u60 Z2661 60),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,Z1817,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),Z2057,Z3463⟩,⟨Z626,(R (R Z1339 u89 89) u122 122),(R Z2483 u108 108),Z3763⟩,⟨Z805,Z1560,(R Z2694 u124 124),Z3928⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,Z1004,(R u37 Z1873 37),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,Z1200,(R u44 Z2179 44),Z3531⟩,⟨Z703,(R Z1392 u123 123),(R Z2567 u58 58),Z3825⟩,⟨Z875,(R Z1627 u28 28),Z2791,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z906,Z1657,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z4051 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1083,(R u101 Z1937 101),Z3328⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,Z1228,(R (R Z2350 u42 42) u62 62),Z3618⟩,⟨Z759,Z1501,(R (R Z2646 u113 113) u123 123),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,(R u106 Z1753 106),Z2910⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1132 7),Z2025,Z3425⟩,⟨(R Z594 u108 108),(R (R Z1310 u28 28) u58 58),Z2404,Z3679⟩,⟨Z791,Z1543,Z2666,Z3913⟩⟩,⟨⟨⟨Z152,Z4011,Z152,Z152⟩,Z971,(R u44 Z1833 44),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z446,Z4092,Z446,Z446⟩,Z1182,(R Z2086 u42 42),Z3503⟩,⟨Z657,Z1358,(R Z2487 u108 108),Z3780⟩,⟨Z811,Z1565,(R u37 Z2710 37),Z3932⟩⟩,⟨⟨⟨Z188,Z4030,Z188,Z188⟩,Z1017,(R u37 Z1880 37),(R Z3237 u61 61)⟩,⟨⟨(R u106 Z482 106),Z4117,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1205,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3563⟩,⟨(R u7 Z710 7),Z1423,(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨Z879,(R (R Z1631 u28 28) u64 64),(R u126 Z2796 126),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,Z910,(R u37 (R u1 Z1672 1) 37),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4055 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1097,(R u101 Z1941 101),Z3339⟩,⟨⟨Z540,Z4153,Z540,Z540⟩,(R u57 Z1239 57),(R u126 Z2369 126),Z3633⟩,⟨Z770,Z1506,Z2651,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,(R u106 Z1758 106),(R u57 Z2926 57)⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,(R u7 Z1145 7),Z2033,Z3439⟩,⟨(R Z598 u108 108),(R (R Z1314 u28 28) u58 58),Z2435,Z3703⟩,⟨Z797,(R Z1547 u93 93),Z2677,Z3918⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R Z995 u28 28),Z1848,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R Z462 u42 42),Z4096,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1191,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3515⟩,⟨Z678,(R Z1364 u28 28),Z2541,Z3789⟩,⟨(R u65 Z840 65),Z1571,Z2757,Z3940⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,Z1021,(R u101 Z1890 101),Z3310⟩,⟨⟨(R u106 Z486 106),Z4121,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1213,(R u60 (R u44 Z2231 44) 60),Z3570⟩,⟨(R u7 Z722 7),Z1431,Z2601,Z3858⟩,⟨Z884,Z1641,(R Z2802 u117 117),(R Z3959 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
