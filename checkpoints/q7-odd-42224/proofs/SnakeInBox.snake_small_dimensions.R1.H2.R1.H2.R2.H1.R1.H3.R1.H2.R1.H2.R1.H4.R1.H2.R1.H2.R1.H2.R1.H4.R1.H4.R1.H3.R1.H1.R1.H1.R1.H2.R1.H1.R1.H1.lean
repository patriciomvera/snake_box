import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915941000) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 1761367) (lf 2040040)) (node (node (lf 121506572230805) (lf 12080513076) (lf 121506572230805) (lf 121506572230805)) (lf 31339638497305) (lf 9298154428528259072156) (lf 3227927))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 15034081376) (lf 95119098552453) (lf 95119098552453)) (lf 117111478853765) (lf 62129453998121)) (node (node (lf 3288473609) (lf 12214255623) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 1695823) (lf 1007733)) (node (node (lf 47832447049751) (lf 94569274638376) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 48934106603593) (lf 114852565098911132447113276)) (node (node (lf 10805829787) (lf 16644489270) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 16644735060) (lf 30239724216359) (lf 30239724216359)) (lf 44535120453701) (lf 7315742763)) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (lf 1062944631225090188) (lf 123709085524113) (lf 2023635)) (node (node (lf 84628054252200188107210772) (lf 16644374568) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148162724) (lf 14832853147) (lf 925761)) (node (node (lf 35736342700049) (lf 12885450816) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148527) (lf 15772475619) (lf 3375413))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 1044949476249747592) (lf 62129722466349)) (node (node (lf 29139004465157) (lf 102264782405656) (lf 29139004465157) (lf 29139004465157)) (lf 12819226795) (lf 48933972369429) (lf 974951)) (node (node (lf 50029859659795) (lf 11543642156) (lf 50029859659795) (lf 50029859659795)) (lf 105015642742935) (lf 121510733455517) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 1695939) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1581121) (lf 130307766132933) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 29140078338053) (lf 117661166649416) (lf 29140078338053) (lf 29140078338053)) (lf 46734412161093) (lf 9076870068535266164902)) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 7315496973) (lf 7584211047)) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 103367511432038939215151126) (lf 1007707)) (node (node (lf 990879889489084564) (lf 105565330604086) (lf 990879889489084564) (lf 990879889489084564)) (lf 94905178124558541550665754) (lf 6510338135) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 125905424130181) (lf 15436734566) (lf 125905424130181) (lf 125905424130181)) (lf 7822338331541218279556) (lf 136904835915977)) (node (node (lf 11879456909) (lf 12886007872) (lf 11879456909) (lf 11879456909)) (lf 90673421238057828838834188) (lf 909391) (lf 974947)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 48934106505241) (lf 139105000063196)) (node (node (lf 10671579287) (lf 13087752250) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1013431976714698912) (lf 3457321))) (node (node (node (lf 40133852209157) (lf 3359083) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453641) (lf 16846266603)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 5839167571) (lf 2056371)) (node (node (lf 84122774184073) (lf 102266124582956) (lf 84122774184073) (lf 84122774184073)) (lf 12148048020) (lf 1810525) (lf 7584096321)) (node (node (lf 88521357631641) (lf 13893107776) (lf 88521357631641) (lf 88521357631641)) (lf 4228309039) (lf 1876069) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 2031728) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1679555) (lf 110016824881924623630434348)) (node (node (lf 86321931657363) (lf 10201194520) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 48933972254741) (lf 7986798647)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 1107989974220161174) (lf 123709890928797) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 14362894422) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96716463925156082222497824) (lf 1062977070778040516) (lf 3260743)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 13422690376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 15906513101) (lf 131407344877774)) (node (node (lf 17044108140563) (lf 116558702215196) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 122609976533143) (lf 16980599019)) (node (node (lf 2214846487) (lf 12214460470) (lf 2214846487) (lf 2214846487)) (lf 138001528610971) (lf 123710025195735) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 2031823) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687899719) (lf 136904835899561)) (node (node (lf 14026940553) (lf 1695751) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 1958095) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 11274936360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 53332287234073) (lf 909375)) (node (node (lf 14966579351) (lf 116560715481146) (lf 14966579351) (lf 14966579351)) (lf 35738221912093) (lf 6913040483) (lf 3244331))) (node (node (node (lf 40134926016521) (lf 3539307) (lf 40134926016521) (lf 40134926016521)) (node (lf 100616656707747) (lf 125359358771296) (lf 100616656707747) (lf 100616656707747)) (lf 99135754527527676485877768) (lf 62129722712165)) (node (node (lf 46730922074131) (lf 2031751) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 5839151123) (lf 1126035161941164210)) (node (node (lf 87971199107220) (lf 109962706092076) (lf 87971199107220) (lf 87971199107220)) (lf 34638307680279) (lf 51132995575837) (lf 3252619)) (node (node (lf 88521223381137) (lf 125357211287616) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 107598678076773038304280612) (lf 3473719))) (node (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289447) (lf 1925327) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 123155503644696) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 102762974708232082422267924) (lf 16712130743)) (node (node (lf 981886983952621714) (lf 109963242962996) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953558581) (lf 139103053717709) (lf 3244303)) (node (node (lf 11476983971) (lf 15302418532) (lf 11476983971) (lf 11476983971)) (lf 106115624206496) (lf 1062977070777794724) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 14228774996) (lf 99517413499043) (lf 99517413499043)) (lf 117111747322053) (lf 57731273269289)) (node (node (lf 1187857) (lf 11275395112) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 13758931085) (lf 7584210993)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 1108003719927611542) (lf 16846119099)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (lf 1126004372998013082) (lf 1843297) (lf 3359011))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 123159530176596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7896134315035445444742) (lf 1049465172316979368)) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 62127843385361) (lf 679987)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 93091568007182266614972436) (lf 104576584825608357357961242) (lf 1024113)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 6913024035) (lf 3440941))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035209) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 14698602707) (lf 7852564565)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (lf 93696104730989123407855638) (lf 123709890978005) (lf 3350935)) (node (node (lf 106113677861009) (lf 138551351017536) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309471) (lf 107598678076773038304034852) (lf 3391803))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 792726454291169416) (lf 1053962173398220994) (lf 1135037413930598604)) (node (node (lf 117108525703317) (lf 16644243480) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 120960574963860) (lf 16712122600)) (node (node (lf 85837127663781805736280084) (lf 117659824472116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 9298167940976811344076) (lf 3440913)) (node (node (lf 29139809902627) (lf 1597552) (lf 29139809902627) (lf 29139809902627)) (lf 581699) (lf 108203214755541699262988326) (lf 3195211))))) (node (node (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 29139809902597) (lf 13422420040) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 9076870068535266394278)) (node (node (lf 9961593105864873607174) (lf 3359103) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 7315497029) (lf 1957999)) (node (node (lf 117108525670533) (lf 100066027552796) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783081) (lf 48934106587159) (lf 1024123)) (node (node (lf 121506572230797) (lf 16644472884) (lf 121506572230797) (lf 121506572230797)) (lf 35737953443865) (lf 9298167940976408625308) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 15301640271) (lf 125905692598437) (lf 125905692598437)) (lf 125907571875973) (lf 136904835916005)) (node (node (lf 5435957257) (lf 12214919222) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 663631) (lf 958563)) (node (node (lf 84023517438318590189256710) (lf 98967321215016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170915) (lf 48934106603545) (lf 139105000063196)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 123709890896033) (lf 3326247))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 48933166964805) (lf 109412288176133265261609002)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (lf 1062946280693858444) (lf 941365585509941392) (lf 2023603)) (node (node (lf 84628054252196339615170568) (lf 138549740404776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12148162708) (lf 16846151899) (lf 794689)) (node (node (lf 53328528744465) (lf 13087801408) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148511) (lf 15504007331) (lf 3391797))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 15435956326) (lf 22542605918217) (lf 22542605918217)) (lf 1044949476249731208) (lf 68726792429645)) (node (node (lf 46731190509573) (lf 105563317338136) (lf 46731190509573) (lf 46731190509573)) (lf 12819226791) (lf 51132995624981) (lf 974935)) (node (node (lf 10404368998033204142098) (lf 16644407340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322647) (lf 139103053766813) (lf 3522821)) (node (node (lf 1335331) (lf 14227767363) (lf 1335331) (lf 1335331)) (lf 4362592305) (lf 130307766132901) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 9076870067985174806694)) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 7822122132367603810436) (lf 109961632350236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 103367511405016791359471638) (lf 1007675)) (node (node (lf 990879889489084556) (lf 12214362166) (lf 990879889489084556) (lf 990879889489084556)) (lf 94905178115550791936065562) (lf 6376087639) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 917583) (lf 99517413499013) (lf 99517413499013)) (lf 8412634141899923931268) (lf 136904835915945)) (node (node (lf 14026940557) (lf 1597575) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307602444) (lf 1712335) (lf 974931)) (node (node (lf 118209782161559) (lf 11274838056) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 53332287332425) (lf 16980476124)) (node (node (lf 12819095707) (lf 109963645616186) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 123709957996704) (lf 3506473))) (node (node (node (lf 40134925950981) (lf 3391851) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 14362214486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120437257) (lf 15906726059)) (node (node (lf 7748434236364146507923) (lf 917511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 6107603027) (lf 1859795)) (node (node (lf 88520954929289) (lf 105564659515436) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 51133398294557) (lf 3162371)) (node (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 4228309023) (lf 59930162520101) (lf 3522869))) (node (node (node (lf 7379454313395251101828) (lf 3424627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 16912449648) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1794253) (lf 139104127639781)) (node (node (lf 99516071190675) (lf 13892780056) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 102762974726248130400632900) (lf 7986667575)) (node (node (lf 120409073901723) (lf 105565196386356) (lf 120409073901723) (lf 120409073901723)) (lf 1107986125593821334) (lf 139103322218701) (lf 3227913)) (node (node (lf 11208532131) (lf 15033172035) (lf 11208532131) (lf 11208532131)) (lf 106115624206496) (lf 1062977070778040484) (lf 3293511)))) (node (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 16644636744) (lf 95119098552483) (lf 95119098552483)) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (lf 129204361732267) (lf 14027432077) (lf 131407344681134)) (node (node (lf 30238247673875) (lf 117658213859356) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 1108007568553951430) (lf 16980599003)) (node (node (lf 4228128799) (lf 13893025846) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 123710025162911) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 16912449615) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 98530627489893313900199942) (lf 128108474212521)) (node (node (lf 11879587985) (lf 1105999) (lf 11879587985) (lf 11879587985)) (lf 130303739125925) (lf 1712209) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 13892911144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93089501971846011145191444) (lf 12691792317210438467608) (lf 8255299647)) (node (node (lf 14966841503) (lf 117660227125306) (lf 14966841503) (lf 14966841503)) (lf 33538661785629) (lf 7181475939) (lf 3309867))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 99135754527527676485861384) (lf 62129722712109)) (node (node (lf 29139004465171) (lf 16912449543) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 14430150867) (lf 8389566565)) (node (node (lf 84122707067016) (lf 11543371820) (lf 84122707067016) (lf 84122707067016)) (lf 34638307581975) (lf 68725718556701) (lf 3285391)) (node (node (lf 106113677893785) (lf 126456722931776) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 107598382910851810972958756) (lf 3506487))) (node (node (node (lf 42333143932933) (lf 3449251) (lf 42333143932933) (lf 42333143932933)) (lf 128104447402121) (lf 1794243) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 102762974726246480931749908) (lf 16577781975)) (node (node (lf 1286173) (lf 12080242740) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 121510330736797) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 15435874371) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115624206496) (lf 1892455) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 14362001487) (lf 125905692565667) (lf 125905692565667)) (lf 125907840344261) (lf 62129454227529)) (node (node (lf 3288473613) (lf 11543085063) (lf 3288473613) (lf 3288473613)) (lf 129205167022243) (lf 15906611405) (lf 62129722499121)) (node (node (lf 47832447000599) (lf 10469900316) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 1108007568553853078) (lf 2072701)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (lf 1126002723126591642) (lf 53332690051105) (lf 3178789))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 1117020815994978472)) (node (node (lf 82814444134824463330082835) (lf 14362001415) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 792728653582860428) (lf 101553310987325458780586000) (lf 111830139851395718072385586)) (node (node (lf 31337759301653) (lf 125355600674856) (lf 31337759301653) (lf 31337759301653)) (lf 93091568025196665124454420) (lf 14967087323) (lf 1024097)) (node (node (lf 18143888220177) (lf 12483166266) (lf 18143888220177) (lf 18143888220177)) (lf 1564735) (lf 15504023779) (lf 3457325))) (node (node (node (lf 92919001325701) (lf 3375473) (lf 92919001325701) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 126459138850916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1044949476249747652) (lf 62129722662989)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 14430134419) (lf 7852564533)) (node (node (lf 32437673631771) (lf 123156845821996) (lf 32437673631771) (lf 32437673631771)) (lf 93696104703966975552176150) (lf 139103322218715) (lf 3449251)) (node (node (lf 123705863905425) (lf 13422362691) (lf 123705863905425) (lf 123705863905425)) (lf 864796144299262110) (lf 130307766132963) (lf 3440955))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915957412) (lf 5436448837) (lf 1135037413930598572)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446953) (lf 117112082825364) (lf 16712122600)) (node (node (lf 85837127663781805736230924) (lf 123157382692916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339772715033) (lf 8265136760400524181660) (lf 3358995)) (node (node (lf 55528088969251) (lf 2031683) (lf 55528088969251) (lf 55528088969251)) (lf 680003) (lf 108203214782563847118569510) (lf 3244363))))) (node (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 13893173320) (lf 55528894308389) (lf 55528894308389)) (lf 1859779) (lf 8781695141208057757862)) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 5167947789) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 102265050841116) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 52232641470487) (lf 8389615675)) (node (node (lf 121506840682645) (lf 138550545711156) (lf 121506840682645) (lf 121506840682645)) (lf 1531963) (lf 1826911) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 15302516836) (lf 99517145063557) (lf 99517145063557)) (lf 125908377247941) (lf 128108608659657)) (node (node (lf 82209907429036952849055752) (lf 12483354682) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 59927477755949) (lf 647239) (lf 958547)) (node (node (lf 84023517546408279781031942) (lf 100066832859176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 53332287348809) (lf 16980590828)) (node (node (lf 12819112095) (lf 105565599039546) (lf 12819112095) (lf 12819112095)) (lf 33539064438813) (lf 123709958095056) (lf 3375401))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 123159664394326) (lf 56628540153895) (lf 56628540153895)) (lf 40136939708425) (lf 16040960235)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1008921229322190992) (lf 2056419)) (node (node (lf 84628054252200188107210760) (lf 98967589650476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 99517749035156) (lf 14967070875) (lf 8389533793)) (node (node (lf 87046200935750735069642768) (lf 109964048269376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341815) (lf 15772442787) (lf 3424565))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 16644882534) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 46734814781461) (lf 974903)) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 123709890928845) (lf 3547567)) (node (node (lf 2617548835) (lf 14228676692) (lf 2617548835) (lf 2617548835)) (lf 4362592289) (lf 128108474179749) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 125357748158536) (lf 55528357404677) (lf 55528357404677)) (lf 55531042054213) (lf 1908841)) (node (node (lf 1302663) (lf 3539327) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 14027432133) (lf 7449960551)) (node (node (lf 7822230220957683957892) (lf 10469629980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 103367511432038939215052822) (lf 8255266875)) (node (node (lf 990878240020267148) (lf 13087719478) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015911276715) (lf 6376054815) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1695856) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172895966150788) (lf 128108608430249)) (node (node (lf 10805715081) (lf 13422362631) (lf 10805715081) (lf 10805715081)) (lf 97318390292645) (lf 1695943) (lf 974899)) (node (node (lf 118209782145171) (lf 13087604776) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 53332287332377) (lf 974911)) (node (node (lf 14966579355) (lf 12482895930) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 123709823778976) (lf 3522857))) (node (node (node (lf 22541666230281) (lf 3441003) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 16644751446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 99135754527527676485877828) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 1106032) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 5704933395) (lf 1859763)) (node (node (lf 88520954912905) (lf 11543273516) (lf 88520954912905) (lf 88520954912905)) (lf 34638441930775) (lf 68725718605853) (lf 3195139)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 89464347826477860678565896) (lf 16913465468) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1925325) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (lf 26941189365801) (lf 102762089264516544363790356) (lf 16712130791)) (node (node (lf 120409073868947) (lf 12080144436) (lf 120409073868947) (lf 120409073868947)) (lf 1107989974220062870) (lf 123709890863261) (lf 3162383)) (node (node (lf 11476967587) (lf 15033983072) (lf 11476967587) (lf 11476967587)) (lf 12953567408) (lf 1044961022799544484) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3539285) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 138551887888456) (lf 99517145063587) (lf 99517145063587)) (lf 55530505150469) (lf 62129454243913)) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (lf 102815948431523) (lf 14832738501) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 123155772080156) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 999917328870719638) (lf 16980598971)) (node (node (lf 2080595991) (lf 116560447045686) (lf 2080595991) (lf 2080595991)) (lf 1126004372998078634) (lf 1008928926708908190) (lf 3440927))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 16913129596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98531217785703672605851654) (lf 136904835670185)) (node (node (lf 14027202705) (lf 1695879) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 62127843418185) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 116559507521576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93091568025198314593337380) (lf 1794139) (lf 7449862207)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 6778806307) (lf 3326251))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 15033303136) (lf 127005875314855) (lf 127005875314855)) (lf 128107132035269) (lf 68726792478821)) (node (node (lf 46732801122323) (lf 16912539772) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 14698586323) (lf 8389566549)) (node (node (lf 87971199107208) (lf 13892943916) (lf 87971199107208) (lf 87971199107208)) (lf 93694038668630720082395158) (lf 68725718491165) (lf 3293443)) (node (node (lf 106113677893777) (lf 12885819456) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372703) (lf 107598678058756990325784612) (lf 3522871))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (lf 128104984289445) (lf 1925315) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (lf 62125695672361) (lf 102762974726248130400518164) (lf 16577781943)) (node (node (lf 15944730714125) (lf 13893009460) (lf 15944730714125) (lf 15944730714125)) (lf 31339772813337) (lf 139103053717661) (lf 3293455)) (node (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 12953452704) (lf 108203214782563847118798918) (lf 3490121)))) (node (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 14362992726) (lf 125906229436579) (lf 125906229436579)) (lf 112713432342661) (lf 62129454227497)) (node (node (lf 5435957261) (lf 11543830572) (lf 5435957261) (lf 5435957261)) (lf 1053937981860438178) (lf 14832738445) (lf 111225344864161882050265136)) (node (node (lf 30238650327059) (lf 16644276252) (lf 30238650327059) (lf 30238650327059)) (lf 3959840803) (lf 9076798001593970114710) (lf 68727732019261)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 106389051217826615441096736) (lf 3211559))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 126458065109076) (lf 30239321546787) (lf 30239321546787)) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907620) (lf 101553901350691461298487312) (lf 2056439)) (node (node (lf 31337759301641) (lf 126455112319016) (lf 31337759301641) (lf 31337759301641)) (lf 93091568025198314593222676) (lf 14832853203) (lf 1024065)) (node (node (lf 35736342732825) (lf 16644522042) (lf 35736342732825) (lf 35736342732825)) (lf 4362592315) (lf 15772459235) (lf 3522861))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 15301738596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 46730922074117) (lf 98966247473176) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 14698569875) (lf 7852433461)) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (lf 93696104730989123407757334) (lf 123709890977949) (lf 3457285)) (node (node (lf 123708011454617) (lf 13423370312) (lf 123708011454617) (lf 123708011454617)) (lf 864796144030826654) (lf 128108474425541) (lf 3522875))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 1044928033423917192) (lf 7315529805) (lf 1067481769849749676)) (node (node (lf 117108257235077) (lf 92369446043676) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 990909030104334484) (lf 2040054)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (lf 35737953542185) (lf 9298167940976811344028) (lf 3490067)) (node (node (lf 55528894275619) (lf 2031811) (lf 55528894275619) (lf 55528894275619)) (lf 811075) (lf 128108608643239) (lf 3260747))))) (node (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 55528088969221) (lf 116561655005256) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 7315628109) (lf 7584211051)) (node (node (lf 117110136283269) (lf 105563585773596) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 103367511432038939215151174) (lf 1007723)) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (lf 94905178124558541550665770) (lf 6510338139) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 15435874383) (lf 125906229469349) (lf 125906229469349)) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 10805715085) (lf 12885426183) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 778319) (lf 958515)) (node (node (lf 100615582834835) (lf 102265856147496) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 53332287348761) (lf 16980590812)) (node (node (lf 14966595743) (lf 12482797626) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 123709958095008) (lf 3408169))) (node (node (node (lf 22541666164741) (lf 3539303) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 48933703852103) (lf 15906726115)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 3288719403) (lf 1728595) (lf 2056403)) (node (node (lf 84628054252200188107194376) (lf 100067101294636) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 99517749035156) (lf 9224371956933029675162) (lf 8389533761)) (node (node (lf 87046201075363972919820304) (lf 12885549120) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4228341791) (lf 8634112179769926238370) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 138553901154406) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695949) (lf 59930162339885)) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 51133264076869) (lf 7986798679)) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (lf 1107989974220161190) (lf 139103322218709) (lf 3178761)) (node (node (lf 2886000675) (lf 14362001475) (lf 2886000675) (lf 2886000675)) (lf 4362477601) (lf 130307497435301) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 126457259802696) (lf 55528894275589) (lf 55528894275589)) (lf 46734143692805) (lf 62129454243941)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 96218878664867) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 1237015) (lf 13892812828) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 103367511432038389123694614) (lf 8255135803)) (node (node (lf 990879889489035404) (lf 109963377180726) (lf 990879889489035404) (lf 990879889489035404)) (lf 105015911211163) (lf 105784551419033653416149022) (lf 3244315))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 2031695) (lf 125906229436549) (lf 125906229436549)) (lf 1630279) (lf 136904835899593)) (node (node (lf 11879456905) (lf 13422878792) (lf 11879456905) (lf 11879456905)) (lf 97318390292621) (lf 1827023) (lf 1007715)) (node (node (lf 118209782210711) (lf 109962437656616) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 48933972287513) (lf 909407)) (node (node (lf 12819095703) (lf 13893058618) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 1859683) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 3457387) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218610196643) (lf 138552827412566) (lf 96218610196643) (lf 96218610196643)) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 15944596496403) (lf 2031623) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 6107619411) (lf 1728691)) (node (node (lf 720660063086346376) (lf 13087637548) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772698647) (lf 53332555767837) (lf 3227907)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 107598678076773038304280644) (lf 3408183))) (node (node (node (lf 24740957921293) (lf 3539315) (lf 24740957921293) (lf 24740957921293)) (lf 92919941079177) (lf 1794255) (lf 139104127639725)) (node (node (lf 99516339626131) (lf 117657945423896) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 102762974726248130400632852) (lf 16712130775)) (node (node (lf 981871590655615122) (lf 13087703092) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 139103322218653) (lf 3211535)) (node (node (lf 15235063971) (lf 15301640259) (lf 15235063971) (lf 15235063971)) (lf 12953567392) (lf 1062975421309026468) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 125905424130211) (lf 14227767375) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021381) (lf 62129454243881)) (node (node (lf 927837191354318982) (lf 11274616839) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 15906480325) (lf 62129856946225)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 1108007568553951382) (lf 16846250171)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (lf 1126004372998078618) (lf 1004422578034032798) (lf 3178785))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 117661971955796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023060679) (lf 1117020816129425608)) (node (node (lf 1204243) (lf 14227767303) (lf 1204243) (lf 1204243)) (lf 97318390243469) (lf 62128917192777) (lf 811059)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (lf 93091568025198314593337364) (lf 6376104027) (lf 14093861976347205419070)) (node (node (lf 18144022470681) (lf 125356808634426) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810909) (lf 7181492323) (lf 3391789))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 16644833376) (lf 127005875298467) (lf 127005875298467)) (lf 128106595131529) (lf 59930565189677)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 11879702699) (lf 14295916691) (lf 8389566517)) (node (node (lf 87971199090824) (lf 116559775957036) (lf 87971199090824) (lf 87971199090824)) (lf 93696104730989123407855654) (lf 105181121531399715726917660) (lf 3326211)) (node (node (lf 123708011454621) (lf 16644571200) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 107598678076771388835266596) (lf 3359035))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 128104447385737) (lf 1925339) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 10201464856) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672337) (lf 120960574963908) (lf 16577650871)) (node (node (lf 51131384602653) (lf 116560312827956) (lf 51131384602653) (lf 51131384602653)) (lf 35737953558569) (lf 139103053652125) (lf 3326223)) (node (node (lf 24741763391523) (lf 917571) (lf 24741763391523) (lf 24741763391523)) (lf 565315) (lf 108203214782563847118798886) (lf 3539273)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413531813) (lf 15033172047) (lf 99517413531813) (lf 99517413531813)) (lf 125908377215173) (lf 57731139051561)) (node (node (lf 2214731785) (lf 12080701492) (lf 2214731785) (lf 2214731785)) (lf 1053944579064430763) (lf 15906480269) (lf 974965)) (node (node (lf 47832446984211) (lf 138548935098396) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 53332287348821) (lf 8389501021)) (node (node (lf 86441664369572614550798358) (lf 12214730806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504365) (lf 123710025212113) (lf 3227943))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 14227996756) (lf 56627600613411) (lf 56627600613411)) (lf 1646665) (lf 7449976939)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907596) (lf 123709085556937) (lf 2023651)) (node (node (lf 84626873552489231146975240) (lf 11275206696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 99517816152213) (lf 16846135515) (lf 925793)) (node (node (lf 53328528777241) (lf 138550948364346) (lf 53328528777241) (lf 53328528777241)) (lf 4362592311) (lf 15369789603) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 16644866148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1044945627757707400) (lf 68727060930605)) (node (node (lf 46732801155093) (lf 100065759117336) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 1744981) (lf 2023543)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (lf 93696104730988573316399126) (lf 139103053766869) (lf 3482023)) (node (node (lf 123708011454609) (lf 1597519) (lf 123708011454609) (lf 123708011454609)) (lf 860289795624386718) (lf 128108474425509) (lf 3350935))) (node (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915957384) (lf 5436448781) (lf 1135037413930401964)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (lf 91882494649641645491191824) (lf 120960574849172) (lf 16712122600)) (node (node (lf 86322065875085) (lf 126455917625396) (lf 86322065875085) (lf 86322065875085)) (lf 35737953542169) (lf 9298167940976811278492) (lf 3211543)) (node (node (lf 29140078370853) (lf 16912449603) (lf 29140078370853) (lf 29140078370853)) (lf 1614019) (lf 135805324288167) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce2406c3a315251fc6406844f10f61fc2608c37f06792c1e2068b06981f0ce435c84ee965b2e9c3d4cb2d0f5109461288ae2981b046c375835898170f440b28392981318c42f64bcd886217e243fc3070602025a41bc87f106d1e362988bcc8ecb1d943c6476f8ede020a603c7c3028d30162188c038b6217d2600c0ff06852ffe540833a97fb04141a14bfb835a05c25fcc6290df12fde03e82c08ebf1d7c3d4429f85ae0a7a545c6c90d7a003c05e8a8b06d60b8c1b44bf58922123c3954bf3844e0d025f8c0db17992fbe35e86fa97db15242764beb825a0daa3fdc7fb08c92fa617d838300a609b40a38be78f52218c3c44aaf955e20325f2c5d917c720cc3d34b078b62173a433c5b109921b9c2788b07101622144334be1825614622cdc59b02812f7e206861b0bb11f1606287c497bb03945edc54f17a52f662d8865d0ba12f5e2ea86b509e12f4e2958bd297ab103458e4bd3881a13b25e8c12b06d12f360df8bcc979f14bc5e6c053028d2f2e06f84f09793074c395849f031d2f1e0a58278978b09441b347fd884a17ba3a9c4650ea61ff25e1c24107820d5a5e0c2df03e20a823e2c1a902e11e2e417878a8eb71f143e3875b0ebe21f441b87210d5e17425dfc39f06222a825c9cb93045209f42f585ed092e009c2144bbd82560daa5ddc5bb0de610dc312860697731bb43148b82976f1ba41228356976b18342e785d90b62082c102895f0c5624825d9c089060e0f7c1f94bb1806e00e41ad4baf8c2609141324bad872a0e4c38c81a902dd2eae122861904d12ea62b384fe974f1b7406f833c902f221440b4239864e0f341cb42338466001c11c4ba58dae0ed419a4ba38936192c23c4ba1817e15040b74b9f83b20c241f94b9d8c622e6e114827c9733069c5cbc0b3012d2e5621284f6972708a421385ec9723164426c8512971f04a404b4b8d81fa13ea16ec0b305ba025a5c5c311073a0cd25c4c5b10ba12e1e1ac8357023e09241238a84970b21dc3a64b83886e2d3c36586068147113c051844c97031c2c1c34b7f8d5e1acc2ea8b7d95020cd25bdc983040a297a407c873101d2de637283c506b11e4e0ee83f487b31e4c04b816507b20e5a3c9c2910f252dde20f85e896eb1b1439447f98ff211923c9c3d707291d863b0879296e71f2c19d4b71852a0e6a5b7c0f90aea2db626984f88eb31d644004b3b879e2cea5b0c1a1072e0e6c0d28b60958323444fe8ac106852dae1e6836896d3094c04b4b67955a13c25b2c6f10dfd2d8e4c186dd14812d4e5a989770db225f25b0c2e1012d2d360218b4c96bf1d0449f4b5d8d1217da5adc5bb0bd12d6610c834696af08641a04b55892e12543914b538db61b7451d4b518e02258a3f4c8590fd12d3e21b86f30a312d3637f8b4b8dda1bbc21e4b498d7e17aa5a3c6bd072d2d1635f85ec90ff218c43f4b439612239a5a0c83b0f960ce259fc339167b2a042ea4b3b87a2025a59cc83710c62042597c253165e0f4c59bc6c306d92cd6128832906c92cce16d8b31834a025a597c3d306c92cb63af87c6965712ac25684608f77218c3dd4b2987fe100422f4b278606025a419c87b10652c9610a834096470c8c1a04b2189aa13e258fc46108be12342164b1d899213c258dc74114d12c661db85530e411ede43d87b6962f0c940758342962b258418289d496270c1410f8278962319cc3924b0f8dde2c3631786fe8f5f21dc3d74b0b86420d02584c6350e0127964f28014960f132436c86ba906b21cc41a49a99352229400a4b058c5e1c02581c1dd02a92c0637786fe95ff18c43804afd8e82284227ac4f5140e1b6450686d5142a2bec39286fd0d861c042f1834095f71af437e4af9892a1caa57bc32506852bd654687a495e706b40b74af18dfa2bbe07f86c306852af637786fc89eb2b2c45789dd15d6041c00a8323068213d455e8aed8dfa1c04376863895d72b7c1a14ae982821f363e688850f092b9e04184650ede21dc3fc4ae58de21bf2571c36706d606bc0994ae18d860d1256fc6c30df92b7636086fc95b715a427c4ad98e2a2b5e2ba8726959f2b3c3804ad58ace13e2569c6ed15a3188c37d4acf8bca13ea566c4d30a312b2e19280f30685210643988409593109c27e47d58eca1f52563c6310bd5220e4428882958b041c1a444f586820d0c07984f495870c7c1b44ac1864a0c8c00a4abf835203140984abd843a08bc00a4abb8aea1ca255cc4d50da12ad6351869f15692ade32784b30d392ad612285f68f971d943e54ab389a6144a558c1430f871f0c557c87b0f0d2ab640987c8955703b4554c4d709f11d9e43386ba80b3020c02c876d10ea1d9a553c6e90bee1adc1ad4aa58fda1dde04187590eed2a8e03c8096954307fc19a4a9f84160cd254ec1f104bd2a6e0e781df012d2a6620384f0952f081419a4a9586221c8419b8a7510f9204e3b0881295270c4419b4a918dd216c410082450ba217dc547c831107b221441e4a8d910a1f32545c01504ba2a2605e836a950f00140078234950b0004041874d10ee1dba3a8c0010e9f1d443a74a838ba22a063e38a7f90c620da53ec30f066d29ee43d880c94f30004232874f10e21fea53bc5670e4529d63ad87c494e721ec3e144f5842a089400a447588ea0052276c4ed0d4a13d2345c2490d1617da538c41f09ed29be1b8837911b9) (q (ReplayFast.packedGroup 6 0x27a657d872693cb080413649e1821e2de24efc6e506ad27760d480c50269270e36384f8931b0c141f5496f852a1d3c009494f865e31ac008492d861e225419b890994e61f3a472c7190a8d145e28a85170de610ea18ac32f065a11ca189c313062a1d42460c49909f922f624d849709f922e638c879b072d22ce1808307116522d63618b4691672cec04b8165072518262a087190c1222ae196839a913b1b1c27d48998d9e13f244ac30f06b1224618783568c131c64239879b065e0e6a302c6050d7e18223cdc16d08e51d2e008887284231d2c3a8879b0ff6198c10848858022214a43dc00b151521de0468b288f071bac3c14875895a2d3200ac8cd002921b6460886c90d723544354869912221a2431c8d110c52186451886090a722a44294851913e2142439c8b913c9213e45e884e909b2324426484b912a212a424c8c51091210e44c8842905f2274417482b915e20aa23cc8b508f11f7e45987de8803010c2004871895a2d2a437c041153910f6256843c887312b421c443b895a10ea412c8b5104910d6252843488671294219443587f210d2219c3f9086511e645584788027004c23c4009801211e2008c01108f100564fc801490db27b400a486b94020052434c8e50029218e4fe801490c3263400a485393860052428c96f0029213e4f48014909b27d400a484b92120052424c9f10029210e4968014905f253c00a482b93ba0052412c9e100291f7e4ef801488e711cc00a440188020052201c403002911a6234801487ff0ffc00a4405880a00523abc7df0ead1e8e3ef87a288cb20ac23240839056020a000c82b00011fae41587ea8f3f21c43cf478190e21e023f3c8710fcd1fe643b87f88e9b21dc3a647e390ee214a3b1c8750ec5007e3f1801e8f5b1f8c3d647bd8fc61ef23ffc8730ffd1e6643d87988ef321ec3bc47d990f61f623b6c82f0ed92076417881c8feb20bc3fa477b90c61dea3aac8630ea9208e4318860900b218c42147f390c61fca3cac8850f2914e6442853883d322140f440bb910a02ea35dc86d0d75200e43786ba8fff21ac35d479990d21aea321c84d0c851e5642486428efb2144321477b909e190a3bcc84b0c8514e641185388eeb209429c448b9006122a3b8c805091511963ff846483d31e640f4419f8f2a067a05dc77b01751db63be80ba814b1de405240838eea020a3b1c76d01051d763b88082803f1d8c00f47558eba007a000c75500011d5e3ab8000970f1b9c5c34c41807e313a545c0111515305601b8c1490cf1b644334be98c422fa25c9c00917252ece0438bb297af1b645eb43d9864e0f6260cc30718b9305e34f8c4097e30ff460b4bb58a562fc25bfc6d918311d6e369875a96c31b6c5da46a18d422dfa594c09316c12c7e5948b1e9523184c5484059806a01623c1c5230f05139635284e497bf1b645ef4b838de62e0a5e4c57717912d362008b4c8d171ba4345480d8dae20325bcc31716f1093601c824c849700e4125468f89521a3a2c7c4a70b1d015e01a805680ab00d402a4435807610d2219c03b086512ee25184ba897b128c25e4125806e0492091c03702450e66255839895871bc456142dd89620b725ccc4af17312d5e1918b56969710045a5442987fe10a2035c03d00d5019e01e806680d300f403444c38956130a262c4ab098904ce01f8132826b00fc09a4131807e04c254ec2df15390976020825c84b7010412d425f8082097a2cac4af0b2910ae1ff842a8d2312c4348469389621a4a2e3c4050b8d165e2578596887b100421e4439880210e221dc401087530e601e8c38829b00f40a64ba183022e8255fc03f157d31ee3448c798b6217da5c2c6f3086e18023c1c4c9023614223b9c7830ee6020a3bfc001170a1dfa3a6c74d000131de122826898eb043c28c47dd8fc61f723ebc8850fad2cce0598b3298e721f439047b58d6e0ce23b3c8850ecd1e3e14a83948e9f1c5c1ca416382c600043a7878e8eb311943ac87b498e3126c24e82be987f26bc61f4c6f80ca055a636c32718d71c5c14b839498d3236410288f298cf081452e4c6582de0e5a631c58d0b162b9a3cbc0830eda21d43cb4c618112021c1ef4859895e12ac2d5451b848a1a242fd45158a2a1b0428d477390b21dca1ccc48f09890e4e1cc86c90725317e1878bb68a7f14fc2a0839698bb077c1fa442d87fe10b262dc33918b31ea413244e58d6a13942ea4c57899213ba5b4c36906ce04a45b44c5583a607742be4c53805e0432628c1af012d313e1f783f5035e2c9a626c3d507a6025a625c20b03fe24ea624c30f1541311e1848b26988b04ac0aa4c438992142a32fc6650cbe29722c1c5bb0c0115f62c1846b0af92e6e02e8b9a98831ab43558c34987f229404b4c3d84260a5415d474b90ea1d2c000476b90e21daa5d1c6c708061c9c392853d174505360568023029a019a61dc30507d930e60568023029a01a261bc7cd028930d619b8c33955a13ba400c80108c930c6102861d04d930be2d88613175e2f8c2e84c2d828e1f0c19b4c2b86220e7419b4bcb8dba2f2a614c30f06b5309e36084f6984b15d427c4b3186d60da41718b3098471b3c1a34c218d96182a60fc345183b1b3c27d4c1b8da61acc35b8721106e174260cc4c90a4210342788b390b9d305e2db85b914f1305608b81131509304e1028a93861e) (ReplayFast.packedGroup 6 0x352c3c4459d848a1ba44058815107a1d9434585f90282346c08d8117154a10ca25bcd730a5a235431a862b14d6285421d84b717a620544078765105a05042ce810f0236161428a8a4e9ae714b4306837b128618d4315863114d628545338a61096e2f4c20688110fe611342188789957a293a34cc6e9048a014c3c687850f0e1e2441e8a7b0ebe09ac34c8ab50bee1ad4662496d863e25b4561836b03d60f4c12e4d718e7e29aa6b7c56901f213e26b6c245176e17ec6b5c8050fa135a627b8d6789f23596018842a818f031c09a489d913a12544e14147808e035c0a34b8f989a0d9c1b48259171d215e32b88569ac7133c2688a789ac30ca419583fe9abf080417a865d185d0c6618c831b0e99357637486191aba1adc35a8bb710f6141a6aec6e9048a0ddc2fc8847108a1f5440e8bb70d72141a6adc41f0bda1b2c27d4d59954207fc3e3875f1755355e3328cce85cb1bb4303860105ca096a6aac5cf0d6a13aa6a9c38301b606f45e7487b903a1f4a2efc31f0de2188c65f8d09045e177c085887b0da134f648c81011a793546481810110c104b609684db169d2c762918b1c92db0c7c1a247f18a5e0fe41fd83f712da1fc45e54d4f86f60e0c4c44d4d864a0c8c4314d4b8a46315a6a4c15b036e05e26a3c4370c02181c09782e508ee1a4a6a2cc4d07dd350e4b8862912fd350640788350bb2173c0fa86b5069203342784d3f90fa203c2764d3d923203bc42648578b66333a347c8570d1d34ee08080ef10e52f0e18b8bc287870c5c08b83c29a731ad42fc47fb8ff616d43a84d378ff61f9c573858d086534d63d7876e8c071bd42e182570c0508b6116834097af20cc53d8417040e2f5a3dfc76f03f21d3217fc7bf05fd34ce46589f715cd34c648a80ef020221b2697c32510c134b65d888a09a1b16d46864d0399b2340c5734d2b99ca1c4c3388cf69a53013c0a34d278d0a17d262ec35718ba0d620e0c1c10eb9349621985f887870f0c1ac4cfd99d633f432d87f88b9b196c32885cd10021d5c26680d109e1348e51a8013001200444354d218e261d2e50c874a9a3f1c443898c9e9a3b1c443898d1714b90bce179826c9a3701340dd81469a3319dc68a4d178ce2345651680130012004400a4885910a252a689c3111935344617a82fb1295343e1e583c90edd34360fd85d09a1703bc0808868931733fc18b898a9a130c7c1a14d078ce62972413c403080a1b423a9c4ef090213c22abc753104e155a682c74d0f3914e6265815f0a9614dc29c4d0387f60fdc2784d018f16051a3bfc6730e5114de265853709dd04963bf8124838f1e5c0e34cff87f60ff43b34cfd99d6176420987f896eb2dd42f74cfb835a165a67bc93319ed33e6115834899ef00240098011108533d6385876699e72f8c1334cf185d60fd2677c1f5197d33b63708a6499d71944674c5b30ba1106e20d86250bd1339e3718a4c99cb1c4433587288e9700243a54ce38baa20ec41c87cb10260ce435c8bca822307fc1c08ba70f8e1eec3e48ca505560a9c03a8071022133761fa83ef07aa21fa3b6ca5319ba2922088c0df06220a1c14282890ff620043a88777099a0574088876c993f272464f4ce18c1628a2658c52f1961337e5d387c3179d33762648cc4990300246404cdb8ebe09b266cc037006a050a66bc7a904d904be097851899ab20143e34bb58b62184c2e847f781b6153c3fb8bb499a720ec2ea47f78f0e29ec5e941158d1210c437384c90fee207c4238451089e141c28585f5096a103c2c5811517e13346338866b194325d46504ccf84021742666c31f04da09ac0fa823b068a0dac066810f0285332e1b3836b035e332605e8132998f264c0098009002221825fcc6ef17f1165640b8784825f04bc2ca8512998b14b406d854f09dd330e12e8cc1801e001c0854cbf863e0d0265ec2e50d2532ee20385d49973161425985a8996f046c375831706f61f043e48a8d102e1e2c606835b0a16050c1e183c1048a014c026875d0fce10d2659c6e9048a184c659459b8236132429687c10f92205c3c588130b3532d61228cb38b6217e22cdc7830b3613ba658c61f081a2f5a641c009190532be389872698fb002463e4cad92120ce2644ca31191132ae327872a991332446444ca980a618841364c21984214720f4c2870b7207a2653c04704d102ee266811301753296179806f05551d56207875498ff28646488c7e991700246454ca3899a13ba650c013002200244284c9f802600440048852910b1c9c389872b0cee19bc4e48c910026221264ec10101de218a642c9af1909326e36e80df066d326632e8bde990b32446424c9790da325619280ef068500060008c938f660a2a648c7270e561c4438986770011323e1448a78991b1bb45fc4c8b8022004c4174c898e4e1cac38887130cee31f2643cbb715ea0992642c7270e561c4438986771907004c00889a89903004c008884a98ff1c9c39587110e2619dc3a5c0130e9531761208c5c98fb004c008886298d70a145424c5d847a3052627c68917b31b645a6c65d15212d2e20784ec968f27a44df4b298fa620742854a9d82861e145468b7885db305412082ed04d52a2e11e81f704d1280610086d917b127f637686ef149117ae31185bb085317b42f58497085127e61438b8093eb0fbc4f8c3f505b60f7c4f6c0870615))) (q (ReplayFast.packedGroup 6 0x144c0d880bd0261363610f83408e1305540ab80bd02691c1e38387089b17132428347ef889a17d441e87ee9b13043c0aa4d8789a613da384c70915cd361607b83429b071ad42fa4d4581fa13ec013815299bf1ad42eb4cb981be337a5dac20517693216376862b0df52a5e1878a9699071c4c2af872697d332144a449b582360dec5f3826d036a1e943d383ef151a20cc1dd85d10d6e3032060c9bb018226d2593cb4d1a8a31340e58b2707d92d360ea8b4786120fd24d9c7110e4926be26484ef0a0e26ae53d88188be3037c2cd8c1281831c0457d89ab129232e44db80c115ca1bf44c386ed137217c431a892713761a245a649ab935e32142b5855b17d21c922f8c6ed137232e44db8b4713622af44d989ab1906193c2f84d81903a1f226bfc623160135f617a8ca8968f1c6c2b38b469af3204c3e94c838c22320a6a9c0df1259320e2d884c901821484641840d0a92173c677cb3909d5338e3d48ca89907148421886e7099203042d8840d0b9e20c441c88170fea141c2268585096616925f4c66f19052dae41d87ad19512b3e2b3882c8fef037c3fb487b8ece1f02416cafb0e4517c64d787250e561c4c388856b190503060608d7913621b5436c89bf136e32e45b540c192d21b5c36e86db137e26c44db80c10be21b142ed85bd10f61c8a2f8c9690db626dc06086dd13621b5c67789be818325a436d89b70dba26c436b89bf137a35f447089bb17d2354c41685f1159e13543898ce30da203044d48427005e17b2671cce3137917c64b489bd19c620b46a986dd13621b6c4db85f11352030406186d7137e26f46be88e113762fa44d785e90da210943898711190535f66a9882d1afa25a436e89b101fa03b44d44d7d9aa620b46bdc0fb01d626a22f8c427005e17c26bccd53105a03cc08389a89aa726f46a98d77937e1ce44dd4d539aa626c436e86d912d226dc6bac323043a0d026a9cd531aee25a436d89b70b7e33ba4dac73f136933be6ba85e30cd633bc43d87269aef26ec41680ff11c22fa437e4d758e4a1cac388887a9ae714242ca814097d32fa449386a70d461a7c37886ed0dde261c4dc89b306f6046c6aec617048a1a241ad8d6b0bed354e38089bc97d32fa44de4cef935e1c4c3888acf0ffa320a5f4c82d0e0218c44db86db0db225a44d880f3020e2fa459189a899c71afc37c487b935e157c43d4ccd837e0502661c4311ab9229640e8844905b22944d886dd12d21b644db8343064a0c8c4168348997326bc65c87130e222b3c641856b0e5532e639387250ab62b3a658c5670e4d307e30f805317cf09b45f3814497d3089410a89a8914b26f445289b70db62bac4b44bd387060bec6544ba98d920d0a452c8a512d21b5c4df8ba909aa157c27c4ba9935e2ea42128c83114a25a436b89bf0e222b3c3924ba9914a25a436b89bf17522dae4da873f13752b3e4d7866b0ce2320a452c8a5159e1efe1a28c1f064a0c8c3df4acf937a08bc10e89a909ae2b3a552c711151319ac39249ff8d9e13e24b6c7110da121ee2b88c82905b08bc4d447bf884e0ffa37fc6350dfd1eae35584c9099a17e43a687e5086512de36c840d0c3e2f4c59c85d885bf0b7c25b478f8db6083c19c401b8032006c671469b865a1e3a34acc0d10f61e0a25bc1f10539045630680db14d604544a186350c5618c450a8a6714c2099c3c444538e822762228c30f077e0d62133c40d0db216c429786e708622dfc58e880b102220f43f985f50d2a11320bbc21f161504561308a6b096e137c3068173026e23541338a610c4618bc5338a15087614bc08a878b0fea204c40e8d5313b205dc4c28abd149e1b9c2188c43021e046c4d186f1063e25b4561836b07a6330a0bbc0530a5e036c51988d307021b745e78143036a043c2288a4f0dde2b9428c89a3098e1ba4122830f02262f2c27787530d12103c2a5817717e20cdc66a85f688a314bc37384c90862352c22885070a9232e208ac26714c218bc50a862314ce29ac30687d30f56114c08a45cd864e2daa229c38100a628cc4ff88d308a60bf41778ae513461ba4122830f06b62eac08b811304061efa229c38100a609ac1228698822b1eac1338a610c5e2854029852f0c46299c53580db0c1a261408a89d9070606f417d8be904d607d41228cbf134504564c2826714c218bc50a80530a5e188c5338a6b0c1a28cc4698abd149e114c3b2811488a7293c3d5826714c218bc50a80530a5e036c306882d1962050c378811b1345099e53580db0c1a04dc46a8a3313fe234c36c8aa514ce18a43768a150a5e014c20687f7130a35cc3d588390b9a205440887650fe6354c22989d9157a293c658837b13460c7c6778bdf0d36099c11d8d0915122b8a658c0530a5e2f3c0a181b519e2046c66689a28b9b103429786d901b613b42788cb10a961ad410385cc9ae7036c4098b1d0f111fde36c8381040a1fdc35b86b519c72d9c19c4aa594d612dc06d860d0b622b944d186e9048a2d7441686d9108e20fc422876514f6207455e8a4f0a46046c6a58783028215242c281b50b4d20b61bd86988b9b173c0fd85cc8fef1b641028ce2896f12dc34ccae5134512de52c854f01b618346b984b714c2188c317863114ce29ac50a8699128512de06d8a59037e153c6b9852d0c1a28cc46986d9096e250c3fb8a150c5229ac53385b10b3a) (q (ReplayFast.packedGroup 6 0x20042198d2685f7185c17d8264808f01340238daa995b0c3c36e80df195a0d6a73dcc0d0faa200a73cc1d307dd39de29d85968f531ea419a4b07881a1af439287270c9e15246778b069ceb16c436c84c90862148420685f91b3f367c2784e738a4210c426486d90b62184420685d5106220e440b87f51026142c22784f1021e0114066815288531afc2144e71908e1eb41324c3398660cea5cec05b173a39be14082d904bd39b63b388309cd72c7c734c0fb044a0d12733c0050dde1bc436080fd00b635146e8cdd1026936b63378724999b046c2938ccc9a730d6c6d687d10a16201469c4837906e1c82732c235068d36c61228db0950b01440258a849cc704d40aa4e618db6104410785d49b6318646d846a5886214a40a087850f0e205c539850b0d4a0cda6b7c6c11add35e66bc8c0c9cbf29042698a4c9c4716c430885d08a23144422e48b9879e0e6c0f6829c867b162434a433386661a9c19e416d82da0cbc007800508ee22e4711839a9cb722d41cd83cf0539360e30a8431102e20f46c1850a9ca30cac4314e4b881a13c25cdc3cd064e0d9a319c633173534ae1c0898295331cac69587268bdb16bc35a8a990bd931fe63f89569bcf0f3438a8e4a95c738e45714439808610e213ecde700d209f21ebc32704a60f5c1b3440589ee13e401880bd0809392e1938239018a0da2724c5770e55391e36d820b0cba385a71bc98306ea268271ac3ed07de0c0c6e546858a1a259c1bd89228a1b0dd41c08924827b24ec4be8373133504ee5848e351cb632143428aff1ca204ec39f8e488277185434486e1157a392c6028431107e211441987f5103a04ec723850d0dfa04f46dac6c11b6914362b387391c6d04f621885290b6218543f7844f096604f4286850b0b0a1a942d285cf0ace196471b413b8a521b64206813a9cbb001c0118d9700620a042f682d90b76097a5edc0db17b5396e4cf837913a9094600782508f2b0a243ca4e59902e141a5e6c6110b622f3272bc40b082229e272ac5b10c22103436c8da91b5e1752729c40d0db217526ffc36b035e0d9a09dc83f108a29ec40e8b1d0276310a537cdff14de238a728c9d106f2266a727c8fb06ea268a726ca8f0be91a164e983791339190e34282890c85392e4e68379132d39264cc8379139d391e4ca8379139538c62368e309c8b009c13c4daf903a20e21afc6e91b5e0d7a721c65d04162ffc70b4e4181b6099a6aac72110fa203c41a8d549c7f1b645834c2389ae308c71ec215044a100a71dc4fb09f212542154e119c22261271cc03f00820daa71bc9a306f2276271ac9c506f2263a6fdc27b004a09fa128c32904a12f161948bc4818b03146fd44c589221312592c323164938be0808e2e9c6719f4718c4770af5320638a8c809c5f08941a44e2d920632541a08343042a3542715c743133138a639d8a549c4f1b5c369897c9c4b13e427b80f307fd388e170829c9c4325ec1ba89989c3f0f341f64e1d9016205c2c487829c371cfc4cf4e198da6196470bc5b10c1e1742537ca6f11bd38563708c7a9c2729ec6a54e1186fe2762707c9cd06fe25e2700c99706ea25e26ffcdff1c0226226ffc37f1bfd38364cf83751301382e39f89ce9c131cfc4cc4e07862e0f141af4e058b62183c2fb4e039c06381451c8527146d381629685231489380e47688f10a3e23ba700c96b06ea238a6ffca6f12cd37f637b8589149937ee0d481329bf30ca412b836a9bef01ac0aa4df582a2008c0aa4df39be624a41bf88d89be70df41c088e29be337bc4948371124937be1be8373131137b62a98d4a88030ca420047f78a5e187c3fb4deb94b21ce452a4de98e7e27526f3c27b015e09f26f2c0e501b223b25f5c32b17d5378e2dd8229042e10043034c8186420e5a59bc90f19010d9659b83649bc3134c2b38d689bbf28c4335867118f92e5e0d08b969a471c5438c8d229bbb0b8417181f29bb7024c04a83de9bb30e941c44dd7976e303447a44dd89ba02fc2a34dd5802200240844c358dba30d26ddcdbb06b51fee2d987fa86db0c241818c4d012e04a41b64793860a1e4a5c7c6f5171d1ed627b84f9080e03343da85d49ba704a40aa4dd182ae068c0a94dcf89f213dc0668407167a0cf23cfc79f0eb90b3616682c90bed373610285d89b9707546e549bd818226f26e5c1cb012d37260c48187093a02026e3c1d307e9371669c85069b872edc12286b70bed370635887209b7f075c1fa4ab18a46046c18780df1562326a6dec241047a2a126ddc263028536e60d881309b6f15a456d81d709ee16b4081848d085536d620384f69b672a3441e835b0bf2043c21785189abb1ba46ae4db18dd2046c29484311b5a142c35c86b506b636be6b585f89b5b1ba440f881b0faa20141ad86b70bf126a61918325135136ae18c876e9b531ba408d84311885369e0828ada9b4b03e427f4da38dde1bfa6d0c1d301f205426bbc6c109f52fc63748245175611142fc440f881e10245f840c1818235da6cfc805102130461bf80d9037a301c6084b898cb208145c44d9183aa072c6268d909b3b1bc46cdc6310df51fde20687f69b33187410282649b2f008c017827c9b2b009c019827c965b2cb45e94c038c1e1b843448c0298f7183c63d4c058dc61a246024d9394e630422f8c37b0be1364643f83ec95d32ba444a4d8f8a32) (ReplayFast.packedGroup 6 0x1fdc4c74aa3852a00344598dbf02fa25be38d8be4913b1c6c0eb8be4862b1f0c0a042b98dc625e20f7c73902f905fe6f7896b06ee259a0bec17d001a001c18a8295057205fc196800f15b6193c1c88a4314c229b45518c3d0576250c0f581ef043226144b78c0b1d06268c1b986e517721af4376839514ce0eec44e4bb98c9e371c5dc489d913a2a5a5dcc9a311f604c406f87f701a228543e087c7102e29fc54b8a670c522ee43038a4f085e148c7084e838de22e6a4b7c00d000e0c5456d839112dd2a8e003800d062a0a5456d839115453846264811b0a1538262788aad01a12b6e45582b9052a003415f8aa3916625be73e89d891571c5439247fd81be23e23dacbaf15ea317a3a3c73914d10ae60068007062a01f415c896e8cdb0afc15d864f03ea1742326c93f18ce26020bec17d15b2171653485738e7229b20bec17d0df90b06231845d0c5210f20bfc21b02fe0b021eec21b0cea1ff21ecccd70c3624ea0bfc66d02fd0ebe1878c0c85730a540068007062a0cb403e807900262cec2e288ab0e2e06ac1ec83dd1bba0b9c15c864c872319dc337801282fb1b040be417f8cea004a0bec295001a001c18a832d07223a0c009896f0b8a22ac38b83bb03561b4437886ef0b2e0ebc3a3817f0f6a0afc0fa82190cde30f40bf8573080e1bb43788aa30ad22b6c0be85a68307250c39c893e82ff060c0bf84f88e8f0b6c3a34aa3857e193c5518bf797ee37ac52d861714b937ae309861d14c52fde49d893f0c1e24f2551caa31c1224e2551caa317cb1cec6f54aa3930a29844d18a6706e61b6c2ec889d861e395c5db47b5852a0cb40068ddd05761d1e45983dc8ae713dc0c084fa875f107c2b94391852a00340038315065a0ebc1c8821b0b7e37742b98425002619b445582c103562a8a2b9c5bf043613dc2f785730cda004a1c8c3af052a003400383151c760e4427b8573030222ac0094391852a0cb400680070856125c24a849917ee0afc0f78b3305b622cc0c5839103561b4437883dc875f0a540068007062a1a6c4b783930e2a22742b9807d02ca033407c810509ee101c24b842517ee0afc0fa821305d621fc5f283af128623ec50a898514c229ac66b8e1117a61b6c3d38a7310661ed21d7ce270e8e248c497893b127e37cc1d7861b1d0e2a0419947478e8e335e66b861d0c42283266bca5d0c3e28423a3c7470706335a3a3c74711ed335e3a3898114220ebc0298cd706653a1e32c85d897cb275447189c512d627644e889291be61b5c30f865917ca32a2741c4190ae613da716c72509361c9a704c73f127d35460c4818d014e02025ebc3c513bd2dc6190834293eb1f0c199456d8ce61c4c394431582d21c6418a8b708abb037c277433f81ba2f5a03dc1731146264c64a8e87067e0d0c6a881ed0aba27d470d89991c121c5c38c856d198e38b41c9818b00f62cea716c39107dd3826605899f07362e843938d2f8e72268a4facdcb02fa0f3e1e783928abb267c2ae81d71c1115760b98c951d0e0cfc1a18e2d02023a0c4fa433f82e632547438321067e34bc115802b044a386c4cc81d7031e061c2ae81710122021c0d5830b07d53a1e1a483410646354214dc29b11553a166578cc69a5f0c8c69741c3838601340a24d558cca10346aa456d8aba15b466348ab8e2e22aa741c0ef04322182740c71902d20e5a3a7c64b0e9d39fe0ea8077031d31462b187268f2f0c8c1a14203807a0fd41f782db015e31420fcc20303f21d420e2c797038939f63a08a6a9ce70864115886a9cb71a8c2fc49e58c3e27925f8c373040a1b6c2d8830f0dd209141ad87cf0fa220cc3af880517e2175272ac6131ca9395e3ea883a88a31b942284e558b621ba412280d119aa17e2720c1690319370e0b488e49ab3017c0a747ab8d8636122cec6170b390fee1fd87aa9a6f0fe469b4d5386e63562661c3771985304e35e8dc2976b0dd46a9401b8dba006a5c4c6d717112a5e36d8bb48d030dcc54b40d18db6304a05dc0d1017505b6005816c8cf7134c56a4605895a12c4302446d8cf611b4340459d86f61672088c3b3022136ee1bd8dba8d4b1b9c3524d478dee351a3d5c6b50f55177e31885de9a6f129c69b4c5d86f6317269cc6eb1a71355636a8d5497e318645f84d418db235026acc30f1ab133f636c8cfc808f00d40234e3f8dce39ca6e1c6c31cb517b635185ec87ef0fdc72b4c0f8dba303a596c37f16592ba61ba8ae89b7b00e46de4d6d8dd2370a6a9c6dd1aa5318e3748d6c8037039c00d470f894e318a29cc70f0a7132b61ba8cac9c7314a472a44058d961012703c60f1c812e2630b8b888be31b642f84cb9870232e2608c3ad1821358e1fd8d629a6727f437e42678c2a099a5c9ca2b1a6504be37b812e92df0cb44b74b319c722cc2319c6331725378e3138de284a300341284c058c1e3012558c375156136a62908da8952f1b6c54b4d578da6355a609c373182507a618e81e881770c6c05d4db186f636c20b6c71902d937f63088e3e9b571b947034be18dee2f8220dc5bb083534ee68b896090ef021c43b4d2b8de237f25f5c6f717d5348e69589409a33041469d4d0b81ee342a68bc66f1a31341e3358d169917341c4b0495592aa322a63eca3118f926a638b8d2290e30c844d44043808621c221ec043087910ee021843a9a4f132c26687570fda)))) (q (q (ReplayFast.packedGroup 6 0x12ae37184a18e82292a238c4070dc61aa436f869f157a292c56986f9148e183431482050baa28245f18bd288df2f8c2ea44679bc2125c39543df8cf600c409684370832218c5c88c7d0652170c4b6436b8dc6097c1b5878914d90dae2a483810dc21b7c2b3856f0e8229a420286f906d6188c1ef44058df2298c3148a1087bf29741c7c7f7147d0dae51e891901be14bc1d68c1684e31ab434f87a904d9097e3a1812f8e82295204aca65149a268472f8a4114262d3c21b8095007e2acc09785430a761b4427b84f90062358212dc6ad0d3e0cd419b8205019a2f945b68a46844329945268a131776297a0bbca65149a268472f8a41142602546a3414b948224742ba8a6c826315d42af8571166d032e193836a812b170c3658437169e2acc097803f0a761012049c40d179500860108a3080d30c7c5f94021945a12840108e8d145a096c4588a35026232145148a2d095612bc4758069144a024c31a8a050e7e2884705890f1c0e2b3c50c4093916228d45f78724811720cc723406995fe04c2010c13108e2119c0108c3b13250086010809501262b941ef4021804204c42e3883115fe022c0988a2d116228d4642846713521c940bb86fd1d120884002807f0d820084138825f12ea193c5148471144a19f430785b10db6385c1828c3b03ea09ec1fa82790cda18d461c8069071e052c0654221826228b44588a35190a119c4d487250dfa3a243608021139209c412f864f145211bc0498471104a05bc1cd8c1305660ac4588827b07ea09e451286351872009c50284fb1bfa2862010c8b1146a04c4642827104be119c4d4872508e21b0c196832f1b36209433e83051876088413c838d00420aea2e3c83d116228d451685c71d122ed22e3c9c9107a04c4458846713523214595839b01921c045148131145a11c43188635144a171c50286d1180a1bbc50e4b2b916228d40988c8504e2097c23389a90e4a28a4516809508e22caa5dac9c9116228d40988c8504e2097c23389a90e4a28a4516846f012a024c238816f07362cae14e82b305622c4413d8a250c6a28146028e8c939322c451a813108ce26a43928a2d08de024c238800f08a605bc1cd829513272bfc33e425f9162119c4d48131145a11bc04a809304be21bc0078453065a05bc1cd42718de204c474183cd0df609c41f64177864204c4238846702ee0d04113867c8ef72e841cd46878d0e1dea499c3b314f922e611284ac91631ce45164859980a2a3c6fe47c382362ed2098c13112651e7e2188506826304c4518460591720e5a2cec24518f5160e3cf824c8963135c20144ad81f60d22250c741139107c61598346826304c475489c8826304c44ba826108de0254045847108ce2b940f884a1166e075c6df8c9507de0c2c74d8b0b1bb5128625888eb157a28743028a190a462b944c9811b095a036c25080531b62050c51487870b0629ec51286d9081a2c72250c4b111d6181450c80db03e22af450e852315ca264c51688b1094212ac2578a05191a2c142d585a5145228940da85490db216c42ce8d4a8c0b07c451684ab095e16942b38739146912c642c81f183e22882256c1f1144228b437e86f113261d041bd8ea7139104c65168ea9139204c41c084ac82633aa44e48a2d026212b6475825b90b23a1a0f8c73f145904c6572813704c228b4256808b0956264c18781310dda1bbc5148a1d1b62046c5028d5d0b622894317845b1656108c0334131979e264c1e289bd0dca0c3c09883bb1d52272413084ad095e144c50e811b184228a42c18605144a18343148205140a14a402987f71432096c2588ce103e2001471d80cd02861f0c06844b186b62bd4134425b895a025425886cd065a096c30541f1945a11bc049839702de36dc7434131826e2f3c1dd8261095a025425886cb0d9e1b043638ae513260c3c1e289bd026228746108a290c1607c41ca4c21823628b46d88d5d140a16c45868a2483e307c412d4131895a024c2578130979f2f3c1878e8e979f3a3c233846f08e23aa44e48a2d0e7228d425784ab0e7e28847058b3710b223ac06c86e518421f3c3e98a7314f61e2c0688a2508ce11bc2388ea9139228b439c8a35095e12ac39f8a211c162cdc42c88eb01b216ac2d281b50a92159c50c86dd1a962f3c50e8b0f140930866108c0d14393aa63a08a2c8b07188c2c141318a2a136c0984ea790b223aa752c6fd0d7a1c92751c1ff06652f4637b8bd09d4315bc3954e9f80ae1dac3ae4e9d848a07ba670c6bd0d8a12b4258823b048a33825ebc31717ad308625684af09622edc1ab8359145208ec0878c209d37086411588249d330f341f7485983ba216274bc8331bf93a5636d8373185d1816256809509621bb430086050b86096a749c20506e609a2748c37318bd3a3e57289928b0712b425886ed0b05277e1b8830f077e277a746cabd143931261b98c4898431bcc6104e8b840a2df454b4e0b83ae15bc2d4445388a61d0438a8e11001a3a246f78e0a9d131c547088e878e7e2882563c5bf158d38462b7872688a7114c70889d888a70f842294e11946a00346f7cb4d167638d2563c217158d30f618783710669302e0cc814097cb28ec06f88f29547091462d47b59b6228421aeca63133e29743da898086ab2bd45d741ef86ba1ab41aa417d82fa1cf455181ef13a92ee61b989a095b7) (q (ReplayFast.packedGroup 6 0x16c42068cef0ba930ae36c8a5e90f721ec5c54c218862242a1efc3df0356061a60bc0fb10a5304e115886c97d7153c0728c5697c734d414547eb8fd61e825e9c0370076310c45d4bcf8dea37e25e5c0eb01f6218a5c6c215044a218a5bdc345044a38ea12ccb25068609641a04257801e095a15cc0950571015622780a300a92cee004801316f5160e01c858284fb11e413e46e389661132330c4271719025612d809519d90db612a836c84b300bc43140758cc201d41554095812a096c47c8b3b0dbe1b9437189a1149a04ac5e588d103b21a7c12c4bcb8dbe2cec12d809511f21b8c37289a1149a04ac468825902aa1a7c5ddc0af07e92ed612a836d04fd0966468836906ca2acc12c8df5174707640e68096972f1cfc47b4b958dc6292a5c8c12b0b992e3e114821710c52dee008886896eb00240088013109128d647e8a3512412da607a80e910c52d6e2ba8da496ab1d044cf4b4f8dca1b8c4cb4b3f8c5618d421d4b3b84b62cce58d89d696631b843718a48965b19bc63e4b2b949a1b9c53246cd8d9a09543038dfb065510062b88b2686570cac200411185ea0442593c0110012004c4364425884e1094571c4790022004c1ff4ad18022004c004884c84af095c5714acf802620aa559c3291ca12ab601f804106c922ce459877e953729446fe8a52950728e42b78910946b158c3378cf6946307fc5964a25932a1ba451e40938a5e024a510ca21144928b62b3836a94531b9c5254a218dd22882512c99d0dd62922510c6e7132d287627f8a198bc21c8a502cdb90a2500860108dee82fb00840be42038042080a4e4c021188d0e460108390935300845cb436d80420db24c9c0211c6925d60108b26929f00846ea48b38042364243fc0211b951e360108b8e8eff008466e400980420022008c02100211b2e0108c908d5b008443f46a9804222ca009c02100251a7e0108c4c8cdb0084599463380423102313c02116d118960108b3089b300845d1446780422a6a211c0211675025e0108096880b2a0c19a43df830e063c2a0817087bb1c9c71687251c22156c59b866f11fd09f60108c6d129e0024413414b8aea04c414b88fe825b0e7c19d409584b61714372825b13421b84532814b128209543718a4d026e1aac35686df0d3e025406f83dd025a284c2978beb04fa297c04988150f960f7c4eb8b9b137a101419d820b0cd910161cf866c87bf1aac04a825b0dbe052c4a086e114ca1b8c52686e513420f740968a130a5e04dc12a8beb04fa297c04988150f96037c356869f06fe326c61583df137909f6313827c87bf1c541d583ad12c624742b787290cde19dc63e859109b104b612a862d025a10dc5c886070b82170c63e840510c5025638d86e504b626843708a650296250412a86e3149a1b7c5208e5f012a10fc1ee856709ee0f645f588630652170c36887110e2631f4212846687bb096c36543d989ee00c427c436b89ee13e45aa8d6484fb16ec6f1863304f9096e36f86fc82ef14b42978a0a829705dc53487390dc6108c0bb8a6d0296297c30e833116f6137c72f838104b6159c39f8a5684b71aa4356869f09ee096c27c409594da137c72f89a1149a299450980950ace0f7c27b417782ee1b8c110425b819a101c59f41778e721b8c0bb8221957a292a0bbc6e506d6108c0a58381026e1cfc0bb8ae51346159c4cc41778dca1b8c370896d04c205dc21f825b07b208845b684d309ee00c4215849715ca1cac4d1425b939a27644e784d30ace119c27b42218dc61b9435486df0d3e265c5278a47040a379c4de822104b61f1c53f8cab0ba1088601083a1073e1cac393891312b219bc33b871308f2364466e4177991a2af4504414b92ea29a439c8993137a1b8c4ba842309be0e0437286e10d5a1b7c34f8a6d02ee159c0a58a5701b20e8419b87c90f161e3404a4177932626f4372897513421b8c52686e114ca108c2e483810dbe29a40bb8a570442014c3108d87084a0f742f082710e450f764d48a6884e31c443898c7c82ef16644c989bd0dc225d453285bb0dc6108c26f8e5f070205dc30686251426014c1ee896303fe0e7c13843dd87021ab434f86730efe33943898c7d084a0f7427e8b75019a00bc0fa8863067203c43e4891d0f161e320bbc993137a1b844ba8a650846137c1c086e30dca1b7c0bb80530c4226a64e489a912c607fc138c2f504e126a6339877f19ca2d6c38989a893930e7c67289630ce615b45ad89a9884a31f24c9c6e112ea29942dd86e30846137c72f86e513421b7c19386d10e2e1c6463e8b950aca1b2a4bac6df0dc21b8c568896d957a2922211c6e30dc234cc211490f95ca2652475cae51335136626c8dc291632ab464d4825941228dc3fb8a468f532b944ce438f94ba0e3c50844239482108c365c41d14ad19ee30e85d088471d1c53684230cdb19b44b1442381be0e04356869f03fe0ce421182f514d1108e0ff874714da1b944d086e30dc20e0436f87c70ebe29fc33d8221195229a2110ca5f149a29945098221086e189412b8b91025a218c6ef842316b519ee354869f14d2197430e8cce8cdb32242b5855b18fa1c446d6441d8e7e29a21b5c73d06d5101620e84bf08b50dae1b586e116361014238c74114c5101623884ab1b0e2b4c20285c78e822972202c6e10dbe171c3a084048b8f1fdc257c741147d) (ReplayFast.packedGroup 6 0x6445828ae104be0644646837103f203041de82430dba0c442e382050e822e2c53187c115ca2a345db899e8487030466d85c704860b920fccea903f207142e387f1040a039419987c714fe1d0453183559156193c54b42e5960e1d0447b86fd0d860d045ab8b1704560052121c2f1077a08043a08ae50dfa267c376831706aa298a0fcc7151d521c9c3928e2d0ab607044a28321037219bc0088dd505662c2a0dcc67d0c9606e20e0c2a30cfa192c66d81b986420e6c6ea8005001e02fc732419195fa097c57082e503220dc4029852f038a037c36e8331159e2b4c0e08a3101820c443858d13077a30b43e087c90f8e1f5c3c5875f071233640a18741017228ac531861918c60f9c13581f9048606e2518cea91aae2cdc48d8a3111fd2cde029852f0dba30440ff8b078e822582567c4df0e820e3a4efc7151afd255633889548fe31d0448d47e18022002456745bb92a20e442dd47818e221c4c59b46a18ad619dc39544518cee331a1f4c3bb19da1c541908c81072a1c9c3928e2d0a82192c66343dd8c9e1c921d6c4c90a422c1a0c8c25f15c20dc417281c5032217245698ae50e821b744cf8a63077e0c3c62f87cf14e629f455080e519163a8448d4191838a064457e41c5873a39441d6419195ca335c36e83310b321d0446589f7133e297432683bf061e10343408c3d0d421f043e386b50b6a16cc54687d714fe11444ef8dcd0482193c0c888ab01820e1c1c4828b032a02e43d887810ea2048c2908dc2832309043408a750fc21f1c3af87c9102610344fb8a2b11961b74178866713ca0fa40258051032236f40e28b9301aa152c27943ad875a0eac1ee42e595c2137c5728aed05ca2bf41b88b55077e1d044c08a630dfa18643808abd0d7a35fc52580c10a4210c418b87f09aff17ac58542e59afe0b924a2c945070a1c544558be91c5a19bc7474ea98ade381a747c55b1941336e3a0898099871d0447b4c6380a62e9c65c87c707ce336a3f8ccc30e5e318a0e0c05313e618643f841b98372070273ec91f01de3a3a737c38703ce092a735c05304d5334e1908341068632546ba802f0029007e038820d0092007c6694ae18e7a39f21b8cb1b0e822b941b887010c1a1d0439e86fd157a1bb47378b0915c2298c5258a6b142229742648e6a9cdf1d047584e6b8a421b645834e5d9cde36521b8c98106e2267a37fc6350dfe019436180431cd52b866cd86c317e5089e11386311b363aa472e8ae09d53089c3188ea882ff37c40bf89229d63267c1bb893e9d5f017c0ab4ead94fe3262755c21d045e00521fcc3f907fa17d23cfc4c90a421e7a73ac6111ce93aa62148d9a98cb11dc38b8c64914b14842188c43114a17ea5c6cb8d12813a9e47e8225109534d61138d34905f16c43098cce842b3a9c10f8215044a20ba753c921045608644214e9b997e1bc45618d0906ce00bc05e81eb10d9340668087d29d1f3a3c48f4c9d993a2472747c10110d53a1e060831f0e2a32047438394992f2c947178c969c1715dc7054c1396ae304a746c225042a0052744c13b12493a1e68480bf0de232fc020802f03da209a734c0ef0202005272fcb2506920d0c112821f064a20ba5f4c7270e2a2fa2728c715018138f638a800b0e4a1c9c71682b30cde182400845f785a217da71ac677193d382e33887289c1337a44e74e078e2a1c9a636c4cd0ecd09f64cf896102d31c54703817d0de20c9c636839702d209f213dc62b04aa09ea703c577090f19dc39444818902121c2e946238d8e1c6438b86229bf703ec6fcc22f069130f659e8c3c85f7091417d4def80a236f21aac355176d2e760038b9c97ab2c5c4364b9d8c622e72258c0ff09622f5426b8b7a9bc708ec6d54b7b868a089c5bd4d679ace361a5b3cde1130507960f2824a8f1f039c20b8b6701ce1e3a6f0cb2517960d241a18325171937166ed812f825e273a550c3ab1541304e48a8d31192a304c1a445d98a4a18642188dc48ba7174c35185d8852f1b6c6e6414b8e2a1b3c26a84d71baa052c14b87290cee2cda6eac3951baa0e6a5bbc62f16ed376e3a18de899471b7406a8ca29bab06ac0b74dcb81f633e26e1c6dd01ce105c7044db986423612172c43905c936de1228c789b4b09145eb4b1f963e00cc22f4d47840e351a6cfc21d045e2132200c55f080136461228bcc9acb039453e4d61806e00e40f74623884a13f2172c6ed0c460b92677c6dd0e4a1c9c327854919de37322f5c5e30e4916ee3378011001220aa172c5bb05ca181c00381eb0bd5355e33988aa9a8f105c2ea4d35845e08744214ced877e0ef44c34c2b98562902672c22f043a218a612c20b066512c6032805b007a03fc1a28215044e12c471d4bd581fe054c1a28e69007e085471e83ff09f52ab628f8a40943b1b645ea487b8e7e28421edc0f91849032e07e8862808300fc020808d011e2ab406583da8d67270c50e46af862221ea202c6db0d661abc2024ce183ea38fa66ec73f12352f3e39f89608c4b0c7c0958625179e2f2a655c5b10c26355a312c6f70256054c0a880ad0c492f863ff87da86571b3c1958be0995313242068d9f180932463188a51180a295263dcc050d77201435d4c578e7e28fa626c73f1301311e10a822510d9310610a822510a5074610a822510e5072602d80f503a2053c0e4809683a3017c0e8814e9873))) (q (ReplayFast.packedGroup 6 0x12e335874a80830314570804b008226f457e825f16be06f41bf870b00a6335c0b48567094214a43a0898114ba232c515864d073a0c4435786db171616cc2da87c10f921f1c3eb878b0ebe0e1c13682c705f20f9c08c8144837b2bf40de825e838b0c5c60641bd82d22b943f881c50e8224fc525899f1236014c294811b037a30dc5bc427d9226240c6d88918838b38443638da682d31d040b441b98e2234820b4c4ab032228fa0a5c0d90b3d01060208c9b04bd010602082b9032224d44bb83b1140d010609b83e100822d3c257404186421c543788cbf1a120104665802f03d6209c71e8234818b2b8402583bd077e26f40a580c51b3a2d52062cabd00962b841de89bd077e0314715804b15c20ef44de8169018a0efc0a582b9095e06e440381c515a60ddc4ce40c58776052c0b482b9095e1c5409b86f1064e031412f856714ee1be4338866b0bb61acc55c894e83731c544b386f1064e06e4626897a8373159c53b86f919a213542ee414b957a052c0b482b903221d0451f81950e8629520a5cabd0e8228441c181690e5a06441f287410e86201c1df83bd077626041f181b904fa014c1d8836f029614a406c8c670b3d0ec651d820507610f8e1c187410e5a05a44c0819107c60f944038c4b07622b6449f805307d214a42cf80d91235167e603833287d3014c52389130db6279406c8d930f4d0ec61f0893516a628dc6e280530a523aa4608891087070efc1dd8169057206441f08383038a37121c1c137076226043a4838287630eac1d8896712ee03144804169877e2ef41f440c58de205a406241b9927206e4490414b8e2a23fc48a814b14590dbe522856717d1031619387150aea167c3948395018a1d3c16f836e900f2b943f84763820e03cc43144bd8ec6201c25e4c8b985a24f43108a0e985b185430b892e8fe30f841bc87f097d703641be4be39ce62592538cacb020e21aa4e1c3d91c491cf608380f3002918961a4834106463462065c0ed019511c634486150be905fe01983fe80972c6c0258aff009605fc569847082ff30b4312804b19b60f846e28ae1038a2b940bf873d157a0dde5af85c90e8202544cf8a1114960efc1228e910c3210c43e787d114e6201472d83768e7b159c58686c114e1177627b85dd0da1109621284f68097012c2e34377861e159c1bb8a7d191603344e1404b8c4a0f846e2804b15c206562b38c80809730b43128cdb0e7a2fac5728b5f07c205fc6e2874100960714535404b87c2371465689bd19da1c2c18886db040a2e2c3e087d7070e0e2404a8a8d1a5a1f1c3af8cff14d628ac4cf8a630ace10042888bc3191a08f405c81951422335c35785b3009609b417cc2f105f22f8a025c04b1bdd32b61f08dc514d6326e2b38e0697d71cf4616862519b60f846e28ae50e82326c4a1856713d11abe36d86af098e2faa64dc3e11b8a326c535899f038a32a634089091d21326e1df899e99032c2437e8c638d821af41b546258c4a0254257c191095d317e39c88f69387270c53b4c3d892e13da616cb1b198630b41f08dc501fe2b8461cc6fd0d822b52616c3310c4b18942574bf1820e03cc43443718de20dc24d3c03b007217e2312c9a70dc21b945f8898311f2339c532862513412fc612d89a783222c6a4a2c6630b9d0e0e4a2897a86ff0e0c1bf89229317269c385898a977b0f841dd83bd1d0d2ed60048013104d2d9e18b870b1cde2f5a355c94116ce23e206bc4c90d55007e06b801e973b1b645de4b938c222e4a37ac6f51769194e1148b9c8c87194c3214acf8dd22b3a51ac51f1469095e37a825697231bdc5c846ab8d56349a5f5c6db1b9d2e1e6b08b86979b1bac73d401f8822007a2ecc6e70bb11abe04a86ae977b14846544b938db230e2452c03b1a6d1fee37388a48f1f1b643c743fd87fa1fea574c6db1d152a863738d828c871c34321492d812a2ba21bec09512590dde1be8aa085f70ddc17d4b37863e3a6a583c6d91a8d072600181c8959f184c6db4a358dba2faa1b6c6eb1b210ca637a836c84af0ca412b4a31893628d2366c6c30d991f0e37587c2943b081474a459d8dc2167244ac61917e122463738e7490ab0254656455d8dba15723f8cd4f1d111e7e373879e8eaf1b9c5e6459f8e2a0e5a2b6c5630ad9144e0ec8d588a23025444a4401812a22421fdc56708010eb635a84f286e31bd453242e58dee2ef20c8c19115fe171c1728191190a11c21aacb0914210b9655e819115c22c2436c87411422292c37e86110759090e1878c9a83f3148450e419183222d7a0dcc71511561a8433787270ab633da0c8c191160a097c0c88ae103f2323438d837117ee06e436e81c50486030438583bd0622344c2e387c10f8e08143eb8cff14fe1d045c088cb1456298c74585b10c821abc6a385d509961334209880108ca1d5c42a82870cd1090e12f8ae1037207140fc8331032232341b8874114ba298c3268ba70f8e29fc1aa41f18c9e22aa0dccae104be064464681f9026e2fdc26f81b901820ef4385825f191a10fc1b885c70db22b943a088cb14c6267c2d88317048a2edc3e787d110661e643af88051a8e131c26483fb196a292c0fd8d0d085e1bbc28c85d504d2193c2898407008a1cac2cf851083832b944cf41b98e2a3aa439387251c5a156c0e08945064206e433780110012375408581f083f3) (q (ReplayFast.packedGroup 6 0xdcc59e411f947e047c6468abd127e047c0f1859914c610f4578825b019a03f4076801504e6107c31785bf0bd2117c22d8061098909ce4c0893f14ba193436d8ae5133e0dcc74889091525096e5788981127e298c12d8e910381096e5788981023e298c3e788330e021bf4306862f0d82297432684fb0b621b6c65d42118e7629aa0f1ca550dfa2b9458281dd0e021b040f1898101fe24b422b84fa83c729744cf8331040a0dcc678835c823f24fc508811f0e022af437e8ae514961b0c35e86ed133e298c31c824518022604748812114aa29dc2f08ac2824316243e887d3100a20742ec411f94d62af437e8ae50e02292c36086ed0c72298c08f891b1ade38a208fc661133e284449f88cb145627dc466811f09f617943df89810dae0edc1b98a8503fe258439d8a5503ba30640358156823f033407f89810dae0edc1b98e91121229f202ac40b147e32141308b090dfa2af4572870104b61afc36186c11cce18343188a63096238ec466899f14d628444fb8a2b1196292c52e84310b62260471380cd01f203b4381830f123600541db81e304e6015408f8211108e20fc3e588330f320cec73081f5024207cc346865505061de2108c3b7061e1c0c2d884310e02183413085f50d1a0d3c26884cf07ee1bfc105820f042204846b188350aaa31ca1a7c5b108621c0430685f50e061e6440c872f0a1d048626884cf1ac60fdc4a2411f861e16c42188121023e0d3c53e87c10f921f1c546883d0ece1fd453f85f50a06133c730868d170e0fdc0514055861e16c4218875706be20fc4228841023e20cc3cc87f5110e398428184cf0a0a1d3439b87690d1a0fdc02a42738c1a08ec127827306be2e8c6c4440b947e321458486fd157a2b943808b310d861b0435e8e67149618343188a63133e284451588cb09620f6c5168e3b14ba0dac2d884311302246c52a80cd01da15c42af830f0a4a162400a8d1503c618f42058d3b0e49102e36d820b07661bfc19d840b08221f046b18e5882470d6c1ab819902452fae19280f316f51abe3578334969738dc08d8bea88f32d2c4a543ff88f2004c004801107fe100c27b44858cce0aac24285d284c71b1c389871109fa22f4004842a83cb098c0f242fd85fa09aa5c5ce090ace03145c54bab83fe0992237c5b1081a1b6430f846f175530de06c8ccc953f1b6c54f4b4b8cde38d206ec0dd1695305e264811b17a61e143c38a8d14f60d6c3538cc4976f18647354a8588621864122830f012a0cd43e087c7151a20f43af8bb706b617e45d583cb0792047c2dc8a848e671ccc3b34b59812a16c43098e4d152d2cf606887c714fe1d7c30f82050db616c472a8bab088a1752596cd811b511bfe36d8b3d06750f7e2c28d8a844f0c8c5ac4153834a0f7a09dc13b1a9e24a2075c9d515e603ac4e580ff18723712075cdc502a603ac37e415382a632344e984df0dfe24a44e889d50dfa2cb441f8833058e252c5ab8227162e305a0a9c9d1138a054c37e8abd0d861bb44e6834519c2274a113cb57162e0d24115885282a703344e886fd157a1bb44e689d3173a2752075c4df0de2262437789cd0dda274c36189d50d122c144e28227191624a412287fb021e054c07580fb1aea214a0a9c34502a2054c11781db00d52e960ff830f06e6091462c8ba498230c44105839f0669302e211874e879f21fc14883ce980f15d4395425d863e1bc412e8cca97a7036c6664bbd95ca275a5dacacf0d2e2eba5c5c7270e4a38b42af866b193d0e4639587270e260e425afce4716ab2a3c6024b3993a632144eb4b378dda1bc437789d31312273408d8aa68d6f0cec41a86b70cf52cb637686f113a616744c44b1b88d611dc33e4afd987a19f2579c73913b12b8e38b8dd495c32ce40fc4ac38d82159c27b41f785ea07da553c83d151a1a2430b8245154d280608180f110a505c638a871302e127e60138e5c930f37440a9421d845e0874201494f831e06840b84133834604ca496c0ff02ad23fe0cd8510904f0c7c1b34825840a09b22b0c5611c81201e33b8b2c8fe3126c33f47498ac234523a1c6650e83082c7114315862a29f2396c11b1259150e2a185968bb7176c524472981b61b546f645bb92a219dc2dd448982f6122439046f994a2282c3fb89388d67082c5ef46af861e0c444c345dd9a0e29722edc97f0f862672163c61714010976163825c8b3f2edc6b58cb28b2b082c0ff8a511b3a24e2257c1ff197112ae26085ac894311e40088bb483ef1874100826483d307dc11f81e8884b148c2808bd30b2a33620c9c193181510660fc89ab0f3d0fa606f82430a460c5608d831487cf209449b43e58f82205c3c143e3894a362c50d43bf8a8a2bca1bcc3790fe226821deca57166e26621d8cc9712710e7666f84f2870716143c1431d863a27e21bfc7130021051638b814486ef0044085425f8016000c434424986ae0d641248247182905a60f58cca80832c6c12f8ae1008205a42b38cb10d8e1c44389836f87b213dc20c8ae285f3026c0bd42e3802a08644b040678c5e019c0218b0c80cf107c22f845b0162019c01280231ab50b1e378831f199602441718cc9158501060208b1a857335ac602404195c201040b4825f037b2bfc0ca4169957a05a20a2c64b073504666ba8e6880832af4570804104be05a42b38cb1018b1b1c38887130849) (ReplayFast.packedGroup 6 0x2994380860d03c225fc1128a5b04161b6c1518a630cba34cc2808537141e2c2449e82f515ca26741b98a930f821f1c546875f14fe208c1368b61008a101c58182c1021e12cc2988510844b0e641128a3d14ca08a421e8a530082274c0ee87010dfa2c143608a630e72198453385671586117c2d64225844a283c5828a64844b115c531860d14ca148426481e112fe1b7421e8a53045201044e981dd012a2bfc572893d133a0dcc0ff82f5061e1ce45498a670f821f243e38225102e204c3af8c3509e209b42a4844507be169a22fc48d0a1e2864215445b83ba0fbc1fa8701060a1ab418381b3035e16ac581845904e50a661a783ef0612108a114ca6514c6117c22d843d14a612dc47a81e112fe08a451e8ae50ace2674703829913721bf436086bd158627f456a8a7702360f14066837d0db6296c2f08700845334cc1148ae5133a2c2449e88f503c225fc06f86dd096e289c4638523099200646a585491c0e0a644dc8cb714f914c6398869c84531ea450781e112fe23d4298893d0fee296c11280530a5e10ec06f86dd096e153c52489fd14fa1f243c58143021e1464263881303c225fc3fb8a5b0a5e15742a48228844b10f452982250531153e47a81e112fe037c36e84b7144e231c00c8ab11a96152414c453191ea14bc0f0897f01be1b7425b8a27118e2af46998531133a00646a585491c0e0a644dc83c50bb514c66998abd11ea07844bf80df096e23241b889751b3a379c48c8a5b137207e418883a1116112de47a81e112fe0dd425b451f80ca04ac6228b2f174513461e6832707290ba61fa83ef060e108a14cc1e112fe1c9c703872b0a1e26e433b839f12bd08a61148726849f0cb41f58ba3039a093c14c8c650d220ba2267c38517d1131618883a3066912de268899c89570c441c544578e0229920a5c53100a6052a0f0c1e108b508a639586710a1d08962b5855b0a1e2a2456840bb82ba02ea0a0c117036e050210cc0330bca115c71d41e18432296c53181e10d7a1ce439f8a6714a61c9c3928e2d0cd6156c56841e18432296c0f08d751596367c26741e18432131452d8225026e07841dd84d1133a28f406d8229127a0dec5328b051a6612dc37d8a0f0236014c0a187850f0e2a3453d8dd70e520c5c53389df137108a610c8a5b1aea2fcc192884d0452299210cca650dfa298c532843d1a66294c10c895f044a078426886c30d7a0d041a181f5019a147c51e84b709562c24507853795c23262255ca3d0db200bc0fa895f14c619742e48137133a24f45fb8a87046a0bd408581ed136a36fc0eb805305b6283c185808709561dec630451f8d7a298c21e8a531962117e39c8a668433086451e8a6508be147c533855303c21c0c36c82a3044a0eec268899d144e27cc4648537157a34cc5108c190236132439484231016203c4dc8a8d0fae205c43e8317075236ac3c18767070e1c842c585b50b660b3c14586630eb114de36c853714c9147e5328225043228f436c845f0a3e14de55e8a5309a226745248e1d0ed9147e350850f0e4e1c942ad866f15a1143e389871115a10f461908b7116160f445d081450c09140e0dd817a84332b2c10c8b57099f140c1a4422589a2078447a8b17099e0894532850f087a294a287c1dd157a0fd416d830b08bb021c0578e62844b2c9445c884c83c3089452d81e111ea2c5c2ec41e194ca089426281e1147a036c52d83ef036a13444ce84b71a662c1408d83ed141e2bfc1758a63127a322c1bd805317ce07d45858a9d137108961f788c9044a0fb44e48a63039e1cfc5294225844a257c22e88f5099f2c5c5ab8219099d1176532822512be117422f44b78a4634ca22fc45f1231117649e84d1133a0dec112895f03c228f436c83ef119212dc2338a53157a117225bc30107d9089649e81e1147a1b642e483ef036a13444ce88c90402089447a837b087a294c23381d7058a246406d8a65157a34cc1f68a210236148c26482eb17ee307c5f381411ae601343c28787102e29ec4198c430ea614dc42b88a488bb1664524876d155e2f4a21ec73f14c508960f08a3d07de077452982250a3e0e664b68a64844b089455e8a64844b078451e8a49099210f41f7893d03a624640ee8a530a9e076410086d90b92143c5318bf70cba0894066814d096e13bc507881114fe174c3a2840714ce11741cc8726844b134415185c906922a1c4c380250f2e21320f0c8c9159607841a483430d9e0c8c0bf84fa83c3089456583ef0a1e041c08280ff109a2d5c1f681e114ce1ce453141e1816632c40f08091061508965658b25109a089456244c594b624642628c951b3d17666cf8d75099d143e57d8a64855b0ab416b829c8a0b0fd41f783d51391140e083884c89a32b9453244cf869203ec42644c586920d041918d3c843308ac10c884c88bf32545ab8d3d19f2213222dc04113a50f3e1e7818a883f1b246c2440b81f2063a114c229000e18c46ce8d9b13f22d12176ca8b05d90fde4ec835f8e722752168c61b13a9079638582890d0d064e2a28bfa8033046c06f830f012a202c40a8a8d102e1f2c3b283af06b6310c19c81430282064c1688dbb0032027c02c808308621e840f2435d812a0c4467a425b8da6096c655434f87ea0fb40ec8422823f1c2c1c48b8102b60574635405580aa047a139cdf51bed096e332883683c7))))) (q (q (q (ReplayFast.packedGroup 6 0xeec0a2864b0c9213444cf864708ee137c5358a6900aa03f44c08e0d02661b5c0b380c912361b4406c83b70dde0df408d8a4a8267192c32484d109be01dc3a783bb00aa11dc53481370dda00546ea817d08da2d3455e825f160a089207ecacb17fa375203bc32d065e0052016c0fd00ee1924016839b0d8600c637e8a68805b275407e807708ee00140168031026605bc0d081ab02d506a664d8a5482d70fbc4ea41338aea040c13e403188ee00b469d85dd0c9213444cf86450c8e001432784070062009c2108ad908ee246c571816f061a1b0c19081a10352260436d820b076604cc41d87cb066a0dd40a788f6826728442e98e230c1a12dc43a8a68805b1924268899f0c9e29ac31189810dae0c3c0998407084e00cc016842114ba11b415d85f3060a246c49f864d076e0dcc66b83351502174a099c64f0c9213444cf8a6b0c462604099800502d609f42b4896e85bf292c2698a690dde1b4213ec8991cfe1bb20b5c477183a2b8a099c6d708ee0014081803112362b8c1db86cf0a0a29d443e86f480ef03f44ea82b100ee0e4c13e8029005e04cc235816b05be19fa099c0fd13aa0ac403b839305da188c4c0827d020600141df8d1502de12440d4813309a21af42e6413394d6040c48d83b702661692176c49b05d909f61c9813304fa1b3c44c88bd05db150468a427d872a1b1c13e40778c4626041dd82a1079a0bb448d810300ee39fc2b0849b1a29188e003800506421cf41a38eab045611b2176c99f026629ac26f864f06621b5c1db80551c1a036453e837d14ea046c43e8a4b09a61bd202aca6900aa23da16fc627057503f632580fd0563381c14ec5710abe345207ec64b13aa03f414e82b109361d22158c1030c9604cc5358e7f11320a847408d15093e22740c740fd8c9604cc19383cd032a03f2099c427092e19e207ec4ff000a03f453483cd0c961bc474185cd05be361c09982b107d50a7648d8a6b0c96001c00289d505da109c33a89610fe219fc14e83b91b0e11ac248809105c205bc2cb86230b4b169408389808b4b03f447b8d871496267c19886d70a0a1f24706878b186e169452a46238c4622641cb4675884e267c325864f056619d45858d151302135436b83b70dea22043e5850509fa15644b746f58e061c842a484f685db29ac325846d0cf20a4424d849112de0bb42d64505819a03f453e837511ed000e00185048533000c14c451f8006147a174c00305d11bce00188b2849f000c12743cf80060f3a10ec00304391bb60018c0a82ff000c0bf434f80060d3a366c00313851ab60018c228653000c19446a980062e8a305c0030c15008600180208d43000c4e4469f800626a2348c00313251a1e00189748cdb000c43f45fd800617f2329c0030efd18f6001879a8c4f000c3564473800611ca23ac00308e9100e00184028c13000c30445f380061aa2234c00308d1145e001851688cf000c34f4457800619b2211c0030c4d0b7600182dc8657000c5cc42ed8006119a150c0030845025e001809684fb22f468a86790a7e2b22136c8bd1a29065624d853f1a29047e1d2811e824b0cac0958df482030ecc751408f80a60bb40a1408d8aea2b5c68e872a810b04040778e6905c62c8a01ec0370249003606c83b714f9002e5028518800700340058003002a00340058003007a115a01fc73b10d500f601e88cd11a20034001800b0e02023c318884f011a065439c886a807b0034001800b002a0034005800311a200fc01e826d160621a442182a1010a20ac13e825f1b62023c427427d91a22bb4042c8d104da000c006800b108609f442480850c0109f658288d0810b0a8412286e5001a002c00188d1007e00f4581886906f602142ce864f108e20fc3ea883317ae2a5c4de885106422af41a0884f03ea046c70b86a706b5093e2f9824e84bb17cc12e427b8be609f20f0c27b03c118e62f9865286530ca40f0425784ae078231bc5f3165518b62f98a9a8c5717cc51246298d9a0782305c6f503c1181e2f98dea8c0b17cc5fb4603970a0782300cc8d03c117fe64281e08bfb1e340f0441b883607822f4c60303c117965fc81e08bc32e0c0f04437886e07822e1c5c303c1095612a81e08bb717cc31c45d98bfe07822e0c6f303c116d637681e08abb18ac0f0454f8c5a0782298c62903c114462f9886e8a1f182c0f044f18c0e078225bc60103c1124e2fe81e088bf17040f0445b8be618da21dc5f30875097e56981e0811f2af4468408d801a002c001887311a20a8401e803f008222a45818b090e02097c457862b0c62078446282671c72033406f81f50692227a042c2a1048a385441f8833108e1f54047808d010a000c5eb8c3f1156235470c8b8903ea227c438834088af1cfc4364455953e2a0472344458742359221ec49309850f7e0298c76873310d43f5824a84db0034005800304d90a864518ae511a109b602088528453004c150422591ee24fc52587b5133d080e05f819283c329940f0895f087a294c114804113a6232422d41e183c2033421e8a53045201044e981dd02a2080c0ab41e1854610f452982290082274c0ee81e112fe089452d86db04162994380860d04da28f457286fd15f626746b7830f12320ecc19d87c714fe0e6453386650eb62d842a48db487331b042b38ac3145a11542d6426d845210f4529804113a6) (q (ReplayFast.packedGroup 6 0x68c55e8a451c06132411489991c42006410d8d4b1272152431a8bef0e4d08a655e86f116ca379c29880c114aa16c41ae88311c8d086e1c084c901be1b740688019196e352c4de85491c0d068e51c808f139e0444478812d14162944478895b043624e41c082051472037c36e88bf143e2af45228e030992068c4cc80d1003232dc6a5854917d1068e55e8a4509921b743788b650de6379c2988915018216c41d0835d0f82068a10dca3911e2037c31a8da3060a30ec5b28a451c060fd41dd8999036a1cb2096c0df14a2273c36e843f081a14bc37c85ff0b621844096854909da204453f862d0baa193c0fa820b1156256c1828c3b0e4a0b0c15e87130e2212741708228825b1b7470380c106221cac393864f0e2237f410d883b12b61f2c105812c822304444f441e58d7a1c9a088cabd148a132452886dd012a1524088895b01920304188870b03ca282c5848ae50c02295449c89990b621aec2ce41e594a21524088895b019203041888abd148a132436e843f081a1484275880b102a0d743e585b10bfe24e466b820519de1c4c3888b270aee2454072817787420cea088cabd148a132436e820b0222282c206852109d620447568a5482232c24572860114aa24e44cc83731abd023e4e78a3913d2152408889bd0e2a22ac6ab8e2d0cd629544ad8b270ac6150448a823901ca0ecc4cc830f011e23c455e8a4502ee2c1450541779472132436e843f0a4209b4619408f93320ecc07286dd066227ac50f8e211aca1f243e3878b10261d7c6a58a450dde2c3c6cd8a0b02ee24e406e8d1b0c42023a088ca3913d2273c14a827d11e20a545828177141627a42a48a55054a14d438985630e4a2c4448a864f12b607942ca8999078a04420f2c0df06221b7445f89eb143e0cec3e487c710261eec6a584ef194603742768a450d6a102437781e514f2366c143893905ea0a9a152cafb0e4a38b43358b26852b0e7c1d0895b122a19cc5888e490ada1c44593427d94720a5455e8a450992097c38583110a921b7404a88bf143e2c14505852104fa13bc19d880b03ea09b43b3895b0b5e19cc58885ef0e261c4424a8b26852b033407289151792158c5528b2684fb1484264870b06221b7404a87c10f92205c3b388130f3e13ac651858b081d09b612f81f503fe165449c8d9b0c6218e42144111917e27ac50f87c3148a1bbc6cd81111271022e52c808b07f609b4062c6fd0e02031450c8c2684db022c1fd8a5104da320449c426d81160fec70380c10436256c1cf8311033209b4574864f105909b657283731331086e1c886cb0e561c9c436867706fd06662da86fc8117022c3888dad12b61804572899904da294410d819884db19ac2de8b7684370dcc36d8d5f14a9022e3888dad12b62b5c48a83b3012a22fc4f58a1f14161bf437885b50dde266452284310e021834045893906e607fc1228a850d461b6c2fc8a51108e19ac3ea88ab17ae0302045caff1922294452a808b107d068e4788ba7070206665848938832b0d241a083231a6105ae21886e7188636bc6fe41238db61d0206ac4df147e043c06a8a4b0dfa1b04378899f023623dc02a8da11a8a0f141a88353069a246c4dd87010d821b0c2ff86310c6a297471d8a1109621d5c0668981108e1b6c3e58337076603244b040d58dde2c0459f8acc81430fbc16c81a30166025a028c3310b92193449f8a2b1196181c02887f702cd014649f86070b620dcc19885c90c9a1b7451588cb00a22a4c0f187c10f8e2a343af8a7f160e05f2028c93f0c0e0cc42e4864d1456232c06a805101421a043e0816b0f8d014612285b106e60c3c36e8095112a103423785d500a220c441d8a8d107a1eb4748836d175e0664165877302450286073893f048a181c2d88373061e0cc42e4864d0dba025451588cb032a1d7c53f8805175e3a4c0be8a970baa139456782a501421f3c31f84830f32015c38e87690fc619a20cac0e7127e181c2d8830f0662172432686dd012a28ac46587d11d2205f43d287a7107a20cc56784e50e6505f61228373061e02541ad8e9103322ebc74982cb01423a7a0b5c93f151a3a4441e8acf05aa09141b9830f012a0d6c0cc86070b620cc42e4864d0dba28ac46589f70ebe29fc5d78e93152e175427280a109061c1c3b34167848a16c41b9830f0dba025406f88551526395462d811b022e1f043e38433107a1d7c3f682cd1d2601343bb40c985d20d3c0e6862680ef03ec58b8014805b26ec099802c801f003c14a817d1ba900b64ea802d019201dc00a81671a2a19e433f871904360a5434d82a1060e0aec05382e882cf125c24d8a69184e1bf207ec66d031501de03b8167130205ac064800f09ae03f453484d714d6137c0ca83bb079a01544cf826d1a2a19fc38c839b056a09f42ac8e2884fb1b5c47283cf12360edc06c837d0236292c2c88e2884db135c127c49b1879065657d839682d729a45728077019229a40b3898109be267c706837311ee015449f85ff07760654555801502d619fc23684970b7e085c604416b82fa0c14127416786822b2c75582e3054611b2099c9bb13aa00b406482b081fb005431e80bf04d9032603b84df08ee1924323864b0e9e0eec06485dd1a760154268813301fa3832099c4d1133e03f44c0813307662b6448d4133861e2a7c3e08a8d075e0b7a064c0770e9e) (ReplayFast.packedGroup 6 0x112e20384b3008a112c503853108c516ae17483ed03be0a822a1c46d07c6150a092c0b10115018609581dd02aa0494030846717a1033e0ae80cf02f1129e06c84a68b371fa4414418d9aa223040c644518cde114219bcb6d1556261a0e3c0950dba0c4419b87c1151a0f0c2cd8c0d07d22ac41e0809f038d16a6264852109dd169e39f83bc8b4b1cfc68a42318e7e0f8a114cafb046105c60b8822882fb05c40be416782e2059a2c1c1710b0500660b88018823f05c408f455782e2155a2d1c17114f112f60b884bc849305c412443fd82e20ff206bc17101ad011e0b88046838f05c40e345a182e231722ccc1711a1d16560b88ae68b2705c467e459182e2340a232c17108c915fe0b887f88afb05c4400457b82e21dda2bcc1710edd020e0b880828adf05c465b456d82e21d722b5c171182901660b880588ad31ff4520423184e208c420e81ea8acf077c233455b862e0f14122837b190d08c638887130ab6178c3388011046233445f78ce48463156c35e87130e2219c400480130ce60cc41188d9b1bbd159636e80df0702338c19d455b95f609c436287131bbe156a2b0c17106221f2c3ee833b1bb20e1c18e820902be0574647455b95f217ba2acc09113d9150e0208c9e821305cc084408d8e7e0232253c38105ea07fc6718100894b2cdc4ea4391839e025a1bfc41b03be022a0b8c171072228ca13ac4d31acd07ae1f1872a82e328bc55e8a2b0e7e28bc50d8041138e15640b8897303d623a458b81dd15ca1bf438083f507de1b0c35e845d05b60d04392837f04ea19bc18541eb8ab205c44b986e7094e129437e87010d861af41a083430e4a1c9c2f180cd0a920ec45118a170db2148c4d741a7881e1c9c2a181a703d5103e236840f03d6165a2acc199145d0dfe3938e2d08da0dfa136c26d0a6b0ec43934229874a08a20b3c61302cd092637482488a4b0f145b3401986ea0062282c3311695052e1c0814a862b0dd418a43df8c320f7a278c6eb182d13a61ba8c368817074c20544e58cba1aca1f4c37507d111c63708470898b1b5c26244c18db630421d7c375075d090e1ba8242897f0ec454144b78b3215fa258c5990af512a62cc8578894716642be408b8b56022a24ec5a9011512562d3808a890716b404541db83b6022a0efc1df0115073e0e7808a88df1644045446d8ab6022a235c559011507760ee808a883f168c045441b8982022a207c5a1011510262c9808a87f7159404543e38ad6022a1e7c4bf01150efe2b4808a877b15bc04543b18ace022a0ebc1d701150e56338841a86ff004c00880090fbd09b636387110e2609b21b7c5c1086e13c21b6c12505c905c61b6836f06fe288c0b884a5072a26441b989311456300c41f88331c8e254c39f879301150e565728a2e86df05c451788e906ea0dba1bfc171145e0dfc498837306dd05c60b883918e7228aa0dec68119aa2b3a0b8ca2f0e020e540b88a03037a28bc51983b1142e14841c843b1945e159c37e86c10d7a2b0c50c836a872b05c450181bd145e022c2928391957a286a0b8c1bd145e28cc25484a5012a2c2449887010c1a18bc51186db0b622d6410281710c9e211c41f87cb106622ac2ea89ad0622068c19c890d09d2301c50b436d8082271a0deca2f037a285c1b68931161206f450b836d126228bc04a8a0307222bfc51143918952129425185b10c2210343f7437f95fe28ba1b7cae513210db604a84a706da0f8c40d8805145e12a425287010c1a2b942fd824513210db655e8a2e837b28cc0de808b0e7e28aa0deca2f094e12a404a85671c0e2b944d689910e160f1439b888d0faa3a440de893086a70ecc54f4171894a12a42fa40b382e2025c059818a8117022c52a434d8f822a345eb432f847e1f94692429598360a52129c6a904a62f1c597430d8b8210dc6c7430786e22e6a171c6830a1d0b7e0ec8eae859b1b5c3a142cb8b6239b471142af8be6189c1578165079d0a9636b8b18852b1d6c19d41958daa103430f85d3107220d4409887d1b8213ca097c37b1b49003e2da85c31572003a07ec5b50df5022e39c808b025d03ee1008c988117295c37e8295054a022c4bd8a59032a03f436186bd15de0d0c3928e2d1c6203ec5ab867c852b065407e808b12f6295c52c88f115ca1bf438086c30d7a16d437783410e4a38b40fa864f0bc629441658939164a363414a8e32859716c44cc8a4502360dec52a8aa71aba20c43538e168563193c0fa87250d920d020f5c1b307dd065652b89e914b103f6045897b14ae29640b983b1192a065460981f512b60ac4393872b0d921af4389871117de107c327834317fa2c9c2f188f11a6228e452a849f14a207ac1658999077a37fc1e9817101f90b2e36c82f506f6357c2988a0b056b2dac5ef42b1811625ec52c81731826256c1d885750aee158c51c8b270e222954392864f0cd6294436c82b113320ad43448a90856b066452b42b195ca295a152c08b12f62c5c6ba886d1bf203ee045897b01f62f5214acacb10da311c562408b8116295a13ec7151c3e0f3411c83ef06061a7a136c3fb06dd092e0bf8e4484530c7408f421b97ae2de412581131a09068e18883a1066906461d98c24825b0bd45d5411183ea17b2047c129012d022e0458a39012a06440458a591472023c4e7811111e204b450580df14a21b7419888bf143e))) (q (ReplayFast.packedGroup 6 0x84e087884504e6055440e80b104261e7a1e6c8db03ba17242ed81a707ea0fbc0ed848487230e444b0436b92c21ce44b289630dfa1af439f853486cb0d844b18b510c62257431a895112c201044a58bcf03ba0d941b5895687231ce44b2436b8db2000c4a386e10b620a6455e894912b20c5c38584c918f50d9637e86c10d7a1ce44b2836387620daa1b0c5ff12c501be038806f023f0c5c08f432792822b2c5928b8d0ec60d22163c68d05121df43ee8b8084ef09dc1c883f284f30e7c10586fe84ef077c1f9421788621a2439b888b1112207440285070d6a11c2109c585011507b6599894114d21cfc18340cb8db6032a008c6710cd600420f0c613058e080467941d98f4615f20bfc15f02b616520bbc0411399049e236801081970c440f0408f83ba055a001cae50005017e39c8a148007017c509808f03a6000c07c8c6e8007023c1308003024e2e344c18b8f14be1b6c0ec85b100be284c28f8a4d148213240bb8b690426258c5348e471062032c1e6835d1379032e0ec82610006049c5c68983171e297c0478a4102ee2da4109896300be284c5348e471062205c28f8a4d099218dc59a81ed178a043c5568d2b0a11023e1308003024e2e344c18b8f14be1b6c0ec85b100be284c28f8a4d03ea247404789bd0196290426480e502560d743e040cb84c2000c0938b8d13060c445c78a5f0db6076426f8177019a032c109896303c229a20bbc05f142612f4637408f824e000c0bb817f10c6085c017808f1aee0f5a10bc003024e0f3448e8261171a017c509806518a6085c59786a9029d085e02f8a130a3e293452084c904c2000c0938b8d1306076431b810f03da2ab42c48a35135614220f6c06503ba09e20bbc327079a000c09381ed175a2cd2093c05f1426049c59786a904a504ae188817680bf017c0958364829316c43088e5280bf2b9402f41298e7e297202fc05f097a04a202fc365024e10fc00181f503b2009402f82770292119c5b28ab3149a218c21182170d82297c71d8e3f148109fe23a847308d212dc1ff412982ae0d9409486a104f20d841b1827f000600bc1b28127087e076437e845a89b3297425fc73914c1116e431821708b50d9659786a902aa000c137805f08ce0d9208fc31d023d0ca65088a3f11222972129c06502a9000e00183ad04a509e61f98dd30d41023e35482df011e0542065c0cb148107861cf8e4283b3095419481d903c209e402d805f156617f20ecc32903b2017c13b86290bf9076625f81d90005135e0728536897f119c305855d06520fcc25ec41d03b9100e26b8402895b0f8c2368d1483b7076c20d808a892716c452e447f8e2a12fc393409f813e016223bcb1711fa2c944258ea709590abe48d8961055e26ea1d6c3030d510e3670388ab0a7e17721a8cb0b124e23845928d7b06910cae35c83510a1103ce079810708d10c1e00185d5039e1a841f642ad872e0fb41c98717055901ee4b3807b1205038e12a8306815b038c20b83ad160d029e1748715060a09f461d82a1014e02b415d8279050213641c685110926176436842918946073c0ef86270542025c1488c71072615042c04207840e329a17ec09518510b5e02682fc85a71b3c192800a8337066c16984bc83730ec439140c38476043c2f0409d8b5a027423f80c311da2c5c6fd8872818728fc04e8a4104be178c49a861708ee265412281b912ae0bd423f862b06f617cc4d8832116160d0c0fa822f04ca21cc3d280c3017a02fc546883d0d122a9c2fd8d6d023610bc1dd8a3707da0fbc1c988b50a3a0b5c19545f388ee26542f1893506f628fc04e8a4104be09140dc895705ea17cc5038bb70f4a2a346d245f394822c1404e45e394822bfc04e447f9aea027223bcae51481110623683e30e9507461f18722813b06e45208041139616fc521809d03a211dc23f834106862a1c01786fd0d7a1bc422089f0890b0b6c185447f95be290223bca4115be16fc5218a410082272c0dc809d07de0d041a18a87005e2bec220c7270e4a38b40c2867d021611dc25881dc83a301044e585bf148606e419088ab0e2a178c716874f0cf9027602089cb0b7e02744d885e30341027602089cb148228fc51d85f30e7e027417583ed077606e44ab82f703a224442ff860f0cba22dc4f18abd0baa28dc4ca8317088220c42e98b09140e104460281710fba211a220c83d180a11fa04ec70b0bfe1a240dc895703a224441d2860f0cba027434e885b10ca217444187bd10660a9c155848505120a140378606813b17fc30781b912ae197404e883b108e174c601844108ff2c24503409d8e1617fc34481b912ae074448883a50cba22dc4f187dd0f7a0a9c1558289050a11fc04e80710bf2220c303c73f0bfe1b8445b89e3157a173451b83bb0e1e1cda2fcc65d1062385c353873f02e20eec2e645f3948207d42f7cadf068117b602989b48bc706e4521871511560f4439341a186420fb41f786a110ee068438b839316162c9415645d588ce077c00141d18c4a32540e8415d82ba057c2d145cd87da0fbc0e786a08b8719f423b84b08373170c51f87390e7e290c0f581b90e49118e16182bd014e06960d284628b8716fc52186770cde1d2c389872718ae11b22dfc739147d16f60e781df012d16b602089ca86af091418b837b07be2bd41ab44b38e0a2a52231c2e1012d) (q (ReplayFast.packedGroup 6 0x94439c8337822a1c02195cd2f133d054e1f783f505d2054c251832a82a7189c5ab8c951a16054c15b834886570ba412a8bb307ea0c141f7862703660b8c62f88fa85c70554139808b08b21c0216cc5b70c850b56092898285a30c5c1e28b80853f16e41b241259302049412f829e824b049414f42638ca60cfa092caff04c6049446e8ae512ce248c6d882d0824b098c30a86890dc201044b5873f087e0a7c0ee8abd0e022b944bc863112ce10c4491824508461ce44228985103a03144bb87fb0f3e043c2c28155024a09ca062c3b101890b4655e8978839b2c2434241b1810e07340d88272853f098c4c08abd0dfa1b0435e85b5053e1ce44c2429f92f225f421f8981189a0f746028363107e3a5c4bb426384c601044b541c38c261624293811b048a0d6c74e832b103e1d943d681c3040e0c642cc426395ca259c4c089710e02350c55e8739130a0a7c38589bd0e7e098a14fc7010c6a248c317897d0e7226142ce8841110e211c3ea8689048a1ba439f826312d20f140978dab0e6e2374087858503ba055422c808a84c71bf435e86c31156381c71681a708da32841bf86ec84ab0fbc1fa8c61035e0b6c04b423183ba0fba098c1310462094639c891e832709845928192846324741308b2503260274128872b0e4a08c43c0425184c211dc46b85ff122e193c39f8b09157a0c1c4858913120614bc08d816a8263247448b89010e72247c12885ff06221c2c0988abd122504c62d886db012a301441f88330f32391c264833f12222bec09842519612242a0c9cacb1d4e2b1442541318e4e36b4098418d899a132c2d140b385aa17da046c39f0e161f742b080e101030e943858dd9063a0572025c4cb0a9613aa009c013000e012c509841d04d9012e00986fd0d7a2b5a019c73f04d9004e0038a070026290404e897716122b9449a83731329004e51f8007067e004c50386011481004e4e58033147602745a989771c8e20ec3e587ad098226c4025893503ee357c11d89951d062902003c007067e020449a8013013a25dc5208a3f006628ec046885d10661bf472385b4811b0cfc51f8a3b013a2d4c4bb808d0f8e2efc06085a71c0d023632e82f50c4207fc21f875f14fe04b4618867b1c8e063411d844b0b5e16d455e869d08720b8a040c013009729044e58687013a00842ff8a3f132a25dc4d8830f073e115451d80338452076c70587250ac6012a009c9cb18ae0ef40eb83f507de004c49a86a103661252009c09d12ee0dcc4878a40800f10fc0468007032600cc04080b301f2004c3438e1b06ea2e5a009cad717de0cc405980f102062b5c388857503b61cac33e85db002611a2040c43f0102092c07c80b284970cc469188f88103098404081ed04670cc40f9ce3711f102062ba8b6f0816074c07c800303122774289814f00b6020424c81f309fa1b1c55d4033887e08cc0c940078aea10fc003896b020a2ff464a8625113231040194007811a15d44ea800716b60cc46f98a6f13ae1bc46c38251140213fa003c5750496001c0788aa884972ef46f8400786620cfc0038853049629bc4eb86f1157a0942125c33f0496193c32e89d1158e275a125c33f13ae025438d8b8b08a617fc1ed89d1134a131c36d820b0e160c441654007880e109c4e882d104c620c441e80070476092c5b789cd0eae2ce2125c095066229bc22d868904a9001e21389d1004e040c1988575000e365412588e313ae2db42ae8c051c1d092e2ba83db066e27fc0ab86c108ae0d9a003c0070495098e168865d0319023621f847f011a08ce05981051899023621f808d016507ce2ba849709fd02ce2ba81db0e56098c56b408d866210ac23f8575067e03c42838e070182076c3958ad70c9e1c442848013011a1f1c2608128811b29fc091808c802715d456b872b0e221c4c009849f0d921b140ed8e070bfe08cc288829f0ab207cc16c80b28a230fd41f68ddd0cd91426078810308d219f2283c41d08fd13ee0f689a0885737a423f418d8416174a019c033031a2aec24b85e70855063601985750d8e1c5468f82290e26063424c8a87129d11fe56b8575045212120c9c57502e6075c29a847f0d8e1c4438983ff0aea1cac5fa88bd093e127407881930315117e36086cc875b1b1422f87251c5a19f214cc3ad05311086210810709f512f61de8726896f2afc28b421d843a0d1a242c5350e561b1c3888afc803b34ec3954017802e0074134431b863631b21eac1d707e9076e114872680c3077403083ef07ea0f5423380b503b639dc24140a181420fb222dc23b18f20952211c6170a350e461228b89151e38521b2c23f16b90ac612282fc82932f6c4088a7f02920ac46fe433f979e0cfa1b0c2290bd632fa19fc963067e18041b0825f15d90cfe4b18365129a226c572894708b61af4377895902361214327842312ba16c41c889570a4605ac4a887011612258430689210b3a0dec1228aa7108e20fc6ae87a50faa0cfc18c82d70b3207ba1c8c3910a6a2592211c39112ca116c35e84850846126e2368726890b0e44392896488b71bf44b144238cd625521ebc01901250f36246848287231ce44b04365979e0d921b5ce071156126c2e1436592c2236c4b1839106d6255c1b289210082252c37e81dd15ca2af438086df0b6a251c4ac860d0d1209141e6895d0c5e254421887fb0bf6) (ReplayFast.packedGroup 6 0x2b2c74641518382054448d8a3f01aa0f1402a8157075206ac4c08b090dfa1b0c3608beb1d1a0d020d5c0d906ea1b5c1be4157957a292c53581ab13020ebc3e6815683572c94565873d030b3a341a4415789d21bf41d88b0915fe318a0a8ca3f157a03541f083df000626041ba8b790f9e29cc0a88a6b00262b5c1ca87131a2d054640680cd0e76061207cc7050dae025457f870114ba197c306855d041610342d882cb04f213842718d54800723dc0e98003169a1a446e3863301f20c0c0e440f987be260436e81d3012a2d346e38b09060a1a8450881ab03663724066805b0a561cec53585ff157a292c2188589135e10642a481db14b9016e0458495091e130a001c8f70006074c51f805501f20eec16f815102ae2af44c689dd00b637221efcc95164a38bc00a42ed93aa0f7c4cf82a585da29a415281a914ba2f7450887010c6a014429842a581ca202c40a88170f961cec5358abd14961624152893f06e603440808a5d029b053419f42a5957a292c58485ff0f3e28420c6c18d0b960a921efcae514d10bb65348ae514d21c043068095133e0bb452e81a915fe097c3178abd101624fc5088a4b151a205c41e82450f3e10c474887350bf50bb64cf87010c1a0774072819900a22c24508840d157a292c0fc84190a4210c440885850fe61b8c04541a994d22bfc572893f03520dcc4cf41a9927e29a407282ed14d6053419f8abd0202097c52587c1146a2a34572899f1b4a06a2176c2ed160a2842176c55301ca1b742d4822083fb0c1439d85aa831b203c43e880b03fa083c36e80950e0a0c4415287670caa198c0c640a7902a1f2c02089d50dba036419883db14ba0f7c1d983a117d20cfc4de8715115636b41768239133e38340688a93127e07d405343df808227541ed8a5d14d2204453f88150f961b7406c8243133e2d941ef827d0bfe18d44de8a11025637f40fa820b0c9e0cfc58a8c3b08c6194a1efc331127e19341c0833287b70364534814d067e0ecc1ed88150f96090c4cf8d9d127e0e0408043db94d2053419f83b307b606fc51a8a4b0dde2c3c6cd8a11095e24fa1edca69029a0cfc1d980d90e36232c1ed8a110c022c3c5728aff1496267c49f8523099206a42b7824287b729a40a6833f07661b745728aff04be267c49f80531aa507ee51a8220811b29a436d89f71196193c32b86650cce29ac45589bd06220e5448d81fb011a0f140e043959c921c9438887131a2907ee3278a69045a199453588ab137a1c2c188839f04161b6c04a833100621af42da86ef0de216c4525899f100613241e28a3f00aa06e470681fa85330a641a7419d833a23fa15dc2bb067d0dae46b811b122506a653581a9137502f60aa80bd02ad005e1228acf040a211c3e587d50f5a005c06841a9835228fc0288a5d03b62a94256417d813a25da00bc01702f90bfe04182fe86cf036c68d84ef0ea6152c2c842b38e4e38b4258425d96160dac4558e07045619dc1598609096105a60b4825c86cb119c1f64357862e1d9a18cc31911f10cae2728a8109810c660cc89e9065623cc57288df11ee0ef41d8831915f6235c4768dad07ba1b6419f835711ba2af447786fd0d861a241a18a91019a23645ce8b4286af0c3c6f2820b1c8e0ecc5ff432b83b62a9418cc46d063109e6188827886330f8c59d42fb96ae0cfa177ca610c62250a16bc46d16e90b0658b8d751d5601dc1a442b796e226f20a1c11b0a46050a148c04113a108b602089d481fb091430680fd045a297c30e8a6884ff132408d8c0d0a462ca2128c46d07c631f2116c747045a10745368229093508b61228a690c42284c1168c7d0e722a94536422d872a15ca10aca3f0c42281a103cd75162e2f2c672834882ef1bbc0bb41fb89d203644fa41178c3a046c4f38117006e0dec12282150f4a0b5c103822d0af215b42b583190fce07ec5d782fb07be0bac4e684330b3e0eec1f6422d823608543d2837b048a16c4374861d05de1a2c6cc8265108e25e40fa87d517862c2c4de4215848a20f470a41ad8dd236ca0d2c699142a293c09b89430236019c3008a6114d6091455387a503ed065617a81ff08460914738418583ae0efc24a8b210b2e06b40c4415396be28520a6c229162103ae07588e281e715240a980f3013a31540c284a305222b9455e81cf03be16f420f80c1169e189c37e83ed0d8616d41dd82e1068208b41a1870b18e207d410f822b019a0534216807f05820afc327819511f623bc46f88f311ce1b542648317059506561988215034a268c03d899b131e0ea40ca4215926e24bc49d84c90a462e4a0d2c12f06ae1f3c27a8e13141106165ab81d7192a06141a4822b04a103ce0a984df159603cc0eb86250e7639ca079c153042a0fb45658b5715d6041c079827f08ea1bf40ef86c3034a01fc1168679057d085631381cf03960caa0a9cb570546194c1fa82e907de2ecc1758627018206cc0d5815315e22b2c15b832b07f61bf404587010d861b042da84c30c1a0d041a1842103ea08545f8855b10c10cae5658b5704fe0d241158e730e72005213fc10704fd0ade08282b684a311a423984a882a7194c0a9809d16ae0fd418283ef0c4e06ac1dd82e9157a0cac1288173192a0d6c15b87391cf90ade1a482b7030d0d6e7348cf900290946060831704a229ac48d893f14960dec6bc872884a3)))) (q (q (ReplayFast.packedGroup 6 0x244429180191aba215406f81108263048c47e824512361a2446b8cdd0262245c0338b0f029a24441b581ff10a904c621f812311fa09ec136891082470c242ff8aff122e246c098890519ba0c2c32e8b0912161bf43778913180a20fc41981231bfa04940c989108617061415e43098082241a0b6c73912350046455816d00210c1630d892e84870f941214303878a32a2180c30f133d0bce1d88e0684b7096c4a142e9965a090a0e3c0df06ea071a16fca9110622a343988e9c829707fc0df83b302950b061d183a7056700fc092429d9c0e09e44554005800a01ac05e40178c26005a13dc6130076223c00b41678a521b6c26483d68077037c72a803b040a059a113c5e5149507f6013860100ce124a083c027127d03ce3938e2d154a11b464f403f81e600fc04e873b0e7e00c201fc03f01e6028c17d8acb0e7e005414e81fc807f03cc01f8acb0e762f8a01fc0f316462b2c1a48107007d070e11381c3068d096e4d1825b11f50976485827b11ad096e5278db11429070e071840281e7070c12d834b0dfa1b0c1a080d501e609740ee80c907de09541fa81ef036707ec0d982e281e71bf435e86c103860bec29a80f30d99097637e86c306860d0401786bd0e020bec04e825d017e1ce447d81151cf9097605187271c5a12f42368376808f1ce4023425b83860bec12e871b01e6096c39c80be84bb1bf457286bd13461c9c71680a308da331a12dc45f0df9070e02081c2845b1ce44a141c393aa2bcc0abc8850a86028e388825a806329a45358027045a028c48d802115ca00c447b81d31b720fbc042c3f518c20b6c0a4403194d2028c48d8ae5133e1b940428a5d0db20e543278021004e24fc46589f706f600c437785b51496070c72b882e814729a40e084df14d205cc160825d13760c5c1e2815711ee028c37e86bd0e4a0b341594157804e24fc1bd8156858305cc26f8a69045a009c49f82c104be076c11488f70566036c29681bf0a7a0b7c4dd82e90c5e177c508899f00a60dec680812e85d3009c49f86fb16ca1bbc4cf8a4b06f6091427842df84521c940ed814d0b920c8413c838c8147028c19f40f381e60cfa151c2a309090b361518b1a85970a8c1d640078546001a009c2a300250b0e228833e857f121c19f42bd8b560cfa156c6f3067d0a4e231833e851f0a8c2ac40c981920cfa140cdcb067d003e007833e84f30a8c1e8425b9b5a0cfa11ac2e9067d08ae1518a86844f089c19f4223900e0cfa0b6c2a302d9088661d833e843f363419f4211854634420fec6cb067d07ee313833e83f3322419f41ef97660cfa0e4cb13067d01e603c833e83570a4c19f41a9851e0cfa0d0c301067d066e337833e831b0a8c33e4185860a0cfa0a8c2a304690526151830a82870afc19f407d80fa0cfa0a0c677067d046615e833e81f30b0c19f40e384560cfa06ac21f067d02fe535873b008d021608c8c951d560d22023ca69038229a41168abd172a292c51f86d5004e24fc4fb80d511ee148c08d837b01c626f41908b0b068603340178085123633040858729017e202c40a82ad151a1d941dd835903de050c0a08241008d021658581f506420d0c013893f06f62af45258cd307aa021452e865f05d630bc3008a1119ae17b2071c027127e0dec55e8a4b02360d2c1c28b790f9e29ec394891b03ae32541ea83ef05b631841858b5706b503565348703004e24fc05186fd067e1eac2da891b0aa60ee412d82c114b9028e58b8dcb16ae0052049c04d05e501de1a781a106120a8202ccd3f0e41006e26480db062e0d2c1d083150a0a2ac40dd81b70782006c02c4027800629a2010c1511a760e52001c22d07c2035401088f70006246c1768981164a2c5c03b81848043008457f8a5c804300844c080d507be246c2ff80db09be232c2e486d90b62009c535855301262af45848a4b1452284429184c91a960ca420c8431081a1844405881116fe205c41e87f30cc6142c2fa80a303361132049c211004f00844c080d507be246c2ff80271016205c049814906a9024e06a85ff157a2c241838a4b142236a44cf40278042260406a83df1236036c55e8b09149607e4508402181aa00840498a5d004e038c53580a703f5038e0498a5d0e76009a049c0d5004206a41ed8d9d102a29ac4cf87cb076e090a013c027137a03540108b09142214bc06f840d012629ac2a983b709da205440887cb14fe090c0fe899f067e0b34071409381be029c5f68e06804f03540108b09142214bc06f86dd0662137c1f089f711960e8407c833f162a009c52e840d031a29ac0538c3b0bfe07e40498307077610ec52584c7133e38341be86ef18e9063636e87050aa613b440a880f0f9621f40c6812a804f366c31882230d7e0a042148027181103e601083a1062203545848a11035603e453541ab81aa008406f83db0bfe072452e402181aa037c19883e11196246c0d58b09004226f413c899f1c1a0b2c1cf81c704410b2e1f08b1507a909e601089bd142203546ce85ff0de6297419f81c98b621034308827883570cc40d586871c1906ae01089bd0622035434883bb0d0e267c0abc33d044105463898c5081ab05444de80d5053223da06ac151137a008448d8a3f02ae260406c8ae51c1a17fc4cf830f157a292c06a83e1005a22ac53583b703562c241dd8a1107de06d435241579616) (q (ReplayFast.packedGroup 6 0x5c4ea8055000a04941768067004229ac0e980270e760224045808f01920ab4062408f80aa005c02089d5000a0494176806703a60224045802702920b6c1f7408b80820fd44ea408980aa005c02089d5000a04941768067004229ac39d81d3010e023c05a83f48043074c013802107de0fd416d8149015e2af457280bd08b90016020801713aa009c02a84df007e02fc38d8031157a2b9404b8004802f005c0cc40778f9604aa035c4650f65016e07d832b107626f43e5835300ce0ef47034017802e010409b873f00ee01ac092803f01d61bf455e823115ca07741fa81a704aa0b6c630805b04a60522035c077137a005c39f806b00aa022404583bd00ce03941d0812103ba2af409883f5081e07bc12a818505c5022e02a806b002e1cfc03b89bd01120104045888482431a240208abd0dfa27343788b9d131227140de80ff961224a2045c1dd157a069c24a40898196039403386fd077a079203bc0170e7e015403586d9008204dc1c281f10112022c418883b107220f43e5881318062af4703806b00ee049410580550db201042a483bd00ce03941d9833b0d720c3c37e84ef09e61bc42218989131e0a6404b40778e2a010409b80eb0dfa1c9c03b8097081e016a045c60f0b62385c0fa820b199e0d440924089899e22ac23680c908f1005e39f805500d60224092804101161ce44ec870101fe06644a181dd11a6172409b86890bb610fc00b8263134503fe020873913b2022c079c1dd02a503b63208000818b0fbc12a81b281171ce40cc806b00aa0224092820b0cba1a2437e86d90de21bbc4d18a4f152238fc10c894281131b6401f865d0dfa2af457285b50d121ce452789a31522250c5848859142901ae0358089160a0a42044c06b01161c04584862f0112298437e8abd0d7a02c404bc1dd07de0fd40d382db051e0dfc04b40b18146084c16b872681131ce4044408b80d61cfc044cb0514b901ae02a84df008201ac38d80890116041c01380bf13aa284452e812503ba1c0412f8ae5157a1bf43068301133e292c02d824506e6148421881b10b2e34e429d810f09060554058827281171ce4035405b83ba1bbc378805b0116021c058870881131cec035c05500d602245728abd0dfa16d470d873f020e00c45088a4b048a049409082a51d22019c1dd8e788113376c035c06b008202241488091845203ca044c06b00aa07745728abd0dfa2d3c2da8005004e0a6457f89bd141a266c523870b078a148410b858500b631845cf40058dfa16d40ee87010bb605340628091026a02f40028011011202bc6308276812302440d7828f04ed03160ee827317760552035c055008229ac4ec8a61142a097c37086150d1235c40ee8abd15ca1c0457f8a4f13460bbc2188245032501560ca805515e2049202ac0550b92031421f80ff04c22bb202ac0c5087e065407f826101da04dc10a806b02661c0437e8ae50c1a1af42da8e1b06520dcc02a814d0d120c52099c0c5087e065407f826101da08546b8806a818b065407f80ed0266031450a8b0514c1031638086fd15ca066430686bd06520314317887a86530cc41308a5d133604f4344831501461c9c716855f16e90c561228013025a1e943d3883d14e62ad46244215808227645c58290826704cc0cc40c793ba0e6c1c981af018d04ce0ca80ff01da04dc09981c101da04dc07f81950266085215fcae51311085607f819501da1a642e482610e0200cc2ed41338b620dcc18780550d12357401b801680ab01044ea805514d60f144de81331155065607f8137116e28fc0be8195087e1c04298862f15ca1a2451d8995002f0dcc00b419581da290c07f8199042a281c55e8a3702fa025451f826108621c0457285db132a05341b9819481ff010408380ff139624d455e85ff161228dc503873f03ba1c0457f8a3b180a20fc41982bf02a706141fa40ff820e03b402080ff13b224a45c58b0915f61cfc56e836281ff03b407f81070612250c0a9818507ea1cfc0ee43098dfa1af429a873f020d054e4a185ff020e2af43808b09149e054c17740ff820e010409b812501d61cfc07f421996122852076c73b0e720c22047c4831cee022a035c6fd0b6a1b0455e8ae50e0207742ed8661011e03b40358155026a021c0d8805a80d701ac04380b10906022c2358596811f077404784f900d611ac04380b10b2e022a07fc701024a05f437e80ff0d861b040478345043235da184c041026e041c51f89d500aa2b9437e870103ba0eec4cf85b50c1a0fcc1e282eb137a03245788ba502490afe51f817d15fe15747238a3a80270eac1d9801300cd0a561df80668407080c24e427b876e1b5c2a980e5052901d617a81ff00e909760eb806684270f8c15f41c5845238b20d1c8fb149e07144df416d937a08140d1406780ce2472098c2630d520f4c0d083ec80cf246c39f816d123e019c48881238dfa1af429a406782da247c0208907157a244c48d81990d121b8409188fd0c2e019c0ee86fd0e022b9435e8903048a04c448b862f121630840c9c7fb0426108a098c2450db238141ee883f152220cc01f8a970249019e55e8199024623f448d88d70dfa1bc4481825d06f60dac1228067154e1c0409287a50c5e00fc0fb8916822329fc27240679236048c47e8131123e0e4448b862f0dae091418788d711262c04033891306d6) (ReplayFast.packedGroup 6 0x7160e588de836300fc0d688f88303082c26b414988da33da09ec19b19ed04b60e08a6882530c6447d40f58082010a06ec0030c0a335c30e860114d1010e02189d68193000c66b8305020d000e52e84bf00060a42058c6470c8a180a001c0b114be032439f8002816303d405881c511e6032452f85ff01ba25f45848abd141a291c0ed8a3b05d20c1c4cd40f594be02c4064800301ba25f408083b31c0e1cfc158401981be1b7400c40c98252297c475893b0162297c52e82f5038a03744be8c4b0192076c06e897d061e297449d88f3070228ec5a98be50aca283430086051545032606e8a5f01922b9409e40c994be2af406440e9848a04b2058ca5d04ca028c0a08b750e261cfc05840c984ca03744be88c3148e03240808013059a0ecc703871509be1b742a482a516ea192c26880c7133602bc4798be5003300646a540af83a60d3c1f782db029202bc0a780f501d2060414d84748193099406e897d014605045ba871319061c9c05881b114762d4c2a080e5074228d44de881504721f2c3b2899b15262f4c0648c6884d70ac43954265936609945ba812903d50996094871308da1c8a10ec7150539075613185670341037606e8a5e8397098c0e581d503f60d9203fc49f00fd06861f683ef034216f20f8c1df168d037606e84d883c300fc0ed80050b9a06f656f80fe81bb27a42e389d102522af452381e1013a001447985230262297401f89ef118615241f182b116ea036c38887250dfa1c0457286c30b6a266c07f8689023618d42e68a0d077609e46d48aa1136e207c3c8880b074a1f7406e81bc83c3297401f873f03b70ec414941b18e4a1c9c716819b00522dd20a1c143023200ac03f418794d2297c30d8a1282ef00145364173964a29c20b4c089052a06c2062c3c5023e10540624157878a031209dc22b0689048e12e83f4820326f41cf82d481ff0d041a1822b005e042a06bc3c50e161f5c44182d1063a1cdc14482850e9a1a3a05fc2a50e5502461028b7d052d010e1fb89d50e7e010c09185ac8087010c04889d0808702fc07f8929008625ac10289d50c3a1b744e088a701be1fdc1c089c50276196432d89d903e204044d2831106721f0430085b1160e20f436e835d04e6035a09dc04312d603fc49487f7138a08141af89d902022a5c30041018702037c36e883b10721f2c4098339062226947038549181e14b40ab8101056103fe55e82bf1612271404889d1008625ac45389cd02ce02fa075c55d0df502466f4809107ed02fe00288e28087010c0cc40459a1232fc18f86f102d1010e0b980ff13aa185c01f80bf0d1205cc0758ae5131204ec1228bd913a218bc5868043094a1e9442d826504d607d40228b49156e11820b5c65d1bfa20e43fa840d0c2a14bc218826702d604e42274173938a03ac01f89d515ca26240b989d10cba37f441888171b5205dc37e417395fe24a457289c501d6014c01f80bf13aa1a2430a843b131204ec1228db103c22edc4e6817713a21e94546883d154e04bc6b6810f0e7e26941dd83210a32145436384db08120e5c10e8ba10e72076c4ec416b8cba05aa085c173021504360b9810c80ff05cc03f416f82e605ba033c18700cd062e0c580668313062403342b1877a019a0e5c1cb00cd01e603c80668303060403340f581ea019a081c10300cd07560ea806683a7074c03342ad8aea019a074c0e900cd03c6078806681df03bc03340f781ee019a03ec07d00cd0a962bb806682cb059403340c5874a031200dc5230035035e35a80d6823f0e9408f42a386e60c52037c3a500dd0a7e38682c6838f01040e3429383b60a8a10bc6e1042d02b636c80ac83231b740c8427f8dd609fa007c32d001d078617a81e085030e8c25940198a46006213bc6ad16f500361ba800c83271c340c94075876601d20b6c6db02d900ee3fb803a811b197404642738dc20a7a10ec6cf0439097e36182d284ab1b647254051804e01420b5c52102d508960138224845b1b746b24219871e041a0e1c381038506ce06a81b2842b0dcc15841cd839a38da109c4570525037629780dc82770de409d41ad807e06b2055c0ab087904ee09d89d68073185c4d08a4105aa2d8c07280388423155424440a1863e209c050836883df11ac59041e5971a0d2201cc30f177207fc17a8aa2806f00dc01c82fd1141075e23d847d0ba507160028a5e800f036406f800700cd070e06c8100837b0c5c037850302e106ce0c282ba836313e44ff81c2835f1b241a341ad85f62f2c1408ac0831f063c03341a78dd60c5c3ff41a5977225020cac39f02fd064e32b879483232f5c484844482ff0dcc1a6868081c7069447d40298ac6019a011c0e31cbe008c01481c9030a2f0415d4155876a312209ac46f096e151a099c0cd01b20a545b6406b870e0e24145815f00d504861d18121098904c62368cae824f0a1c14485a282431f043eb82d0820b0ec422040c5870e3764142817e817f0bc410889d4811f023c4d14097835a1e92047ca1d12850226082806680ab250402a8107045a0014047808906460d0c6608d75020e00fc39f8abd034e12f41de81d70e221cac24e84910319023e083808b128617bc39f808f1a6a2a6455281c5024d023e01f8151005e2baa045c739020d0226083830904590156020892880430014534401781ca0642002cabd0082))) (q (q (ReplayFast.packedGroup 6 0xc1008a6d119e27ec21f80410086197452080e501121ee41538283004200e402b89a1015e10fc01289fb119e039402b80030026197410083b305ea02243dc82ab00e20a9c65280750fb61b6c385831102560a14144828702e21f043e487c70f9605741e388130ebe160c2ca857b1b32132c2a585390eea20841c0858b0a65015e00180130cba08041d982f501121ee41558071054e329403a87db0db618741b98c49061e316c20280910f821f1c120823d151a1d7c53f8c3110ae023414687b10f661ebc3b58751010611942cc8057023a05840db819d033d00e600982f50006080432e82d50766290407280890f720a9c14188cf13f60104021803900ee02be4de871509a1022636d8a750d6d01960328a6d00f70084136406589f61b940f6894114da233c4fd8025087e01040218003148230ac03283311bc21aac06d80210b9a0eec10e89bd0e160c5c1d28089059601ec52684c90a46046c057880b1a962c743a985490a96105c39386c904b202dc1fe8be1005902be3728a8d0fae205c6d582d1063a142c1428398813f148c2648003181a1a5413f8bcd0f9e162c21a85b314f61f943a9857e80f7153c057807b0d8e1c92044c025074a13ec18b870b01b625046f081ed119e27ec00180130cba16c414f8089149a132429181a710ce1f6c040c41708260202044c0030b620c5c1d280130cba0a7c307843f0a0200c44188e170b9e07d410684130682020412f87db085e21046014031800616c434483170e161b943eb883d110600c41c48c030e6e132c0ad84330b36163a032cc2b148207b427d894114da009402080430026000c16a820b07660c3c072833b0f821f1c5468a7f1c8e153c010808903e60774032829918de094c05e89bd021a043c6f18d968113010402189410a9e00941d984fb087e027c47c8089149a023c4de82cb03e2180c15082a4813f010402181dd0532094c4f089bc811f06440618b7881130c3c00184c904861f0c55883e90a461e3c2c683c9013d00960098739004901ee2a78437061a0dbc1a4826f163d00960098003004200941368a6d000a2c243008ae5025204e44a1808f1346080417a82d50ab6022415b40258082010c0108013000602e458480c51486250c36c80c705aa0094572860102520b8c03d40c796121804047c0130006250c17a865d15ca023a062c25d056209ac2418727079e1c440c640b98082010c010825d14da0ac413587271c0e09c41e780b1893e059a057c603016232f41b7402780aa2c9405740218e7e004e00181070402004c01386650da629a40028abd0dfa23dc525812d0b6a046c1bd82df0405004e010804113aa004c5358a69004e001455e81db037a0084013813104ba0ac40918727051e1c442cb82b480631c2c1ab402d874a049c16840218e76008447b80b9037e000c08382010082004c5348027119627dc1988a6b00623a940be8abd0c9e00b45258527018a267c684804504ae1cf2062c3a5020e0d2c1bd8317078a0a743e787d30f6e1f643c58ca5028e047a05cc0130e760cc4535803102fa0aa40448ba8815f327457b81e4811b031400140138026000c16a86db14d2041c046800511ee070c3e38a7f105e066203bc00304161b6c54b80af00ee20ea057c0d301c20c4438583b30006082c54b883110761f5c0f487bd02ea1d44652828502e20f1c2b640938606000a009c00305aa082c36d809513ee01044ea810704c2004c33283b514d2001447b83810e762b944cf830102aa2ba43e087c70c022a343af8a7f14220324049829700a610444f285a105d60eec14d401394d20704535810704c2000c16a86db06960dcc1878013015e0ac406e8a6900ce023451f8e070c02040413c8a1080270c3c1b98a6b0006137c156801314d2023457482a90e561804363824e815f28fc1a5804113aa29ac083826105aa000c5348067011a02e438a88ab1c0e0afc32580af11ee17c41138218815f2af406380ae81730b5418783730696000c10586db012a232c4fb89bd02021abc38583c5032a1f043e380fd047a2a343eb8a7f01222de41c488570826105c05c85a30b0e035a0a8c1cd131d04e6001860f0c020322011c03f00aa035410f8b0b00463532015c00511f60e04001802b0d31025e18783810c3a081436d85b1048a00ac0a782150272045c74984d3012d053e2d887cf0fa220cc3af8805176a19ea015c2450b620c3c30e82050db6034462d87c10f8e20f453f8acf0d2e19ea00cc94311f6234c4d1803b003200aa07bc3a1040a02541b98401178603f411e80910ba2101420985b300d5019e51f82d3130100ae2f28a4e804b074c07b834316e20d241918151004a00ac0a7818f00ce15043e242e386f6357a16ec8e7131e03641ba893285b70b5427d81f30ad22a4a154c2ad0e4d05d61548175071504f60a0813c85af1c94518872685a701444cf42cd8e4a1c9c0148d3a8407000c2d886050ba1059e158818f0406062a00dc8cf149a0b544d08a4102ce006a163c7251c5a19140c642bf915638b40c642b5856209ac24e8bf50319093e1278d6880b31b4c06d85530a5e103402c42a587de0fb40e782dc853b267c6068a4a853709741f8429384f60bb447b427b840a187432c827a85230dec15a4279881a0242139c1cb1345099656d8924838f025406f8425038d08e62918529140d) (ReplayFast.packedGroup 6 0x94159800b004a0074572802f0252008400186db040a0e040008601029e085404b86ef022d00060058025003a2b940008012803b00745354001825203640108cd70702000c36d8095001600bc068830f0f821f1c3e58a8d0fae29fc01b802b137a262c000402f93460ec401740018006081436d8ceb07421c2c1c0809500160f145bc8bd705a22f0c089823d000201ac32d84150902075c0398770805f268c3958c83058500ae09480d900420bcc536802b033100b627b83cd1ad100761d88c830039009e00581688043008400580270305004e14a825d0906125405580130316151467d40278762320c09e872a80430084083800b16121ce4012c02d14d9008601080051666008400580f280430104083800b0116010c010802505aa00b47278026805b14d435e86fd076207e2013c00b061626f40018a6d142a268c2ff83c5157a293c15c81a2804b00fc193402195ca07b200fc0a305ae1c4c09e80bf19ed005e0138a128027361c24682748017005c009826100162bb2009c0130e7200bc02a80170016008400f86fd0d861b0435e827706c605ca00fc0030026005c01780550082010c01085ff0c1e16c40028129157a197402b809d007210346fe852f02d620c441c8a4f1176279c3eb8813004a012c0f080db003e0c1c10e825509da265c4de84cd0aa200b201cc017005e027402b800300aa010402180210bfe16c40028129157a002c0098a15115a276c5048025047213240f080db060e0eec10e898f137a1c2c18b81a710ce1f6c16c8080805f004c39c82d5005e00840ed80170006082c36d800b002619744a18a150bfe2af470b8b55149d00be009800b002e0b54001802f004200e45218943009e285201cc0410086005c00580130006009455e800500720c646f2805b0bfe24d40c083e680b7000c10586db0082010c009865d1c2e032c41889bd107a1c5445582bf180a192c2688996807324bc503898f0bfe039413e80cb137900be00182d50416005c00580130cba008401780391486250c027c4e5106220f4380855d002e000c0098c050f1100e600180130cba002c00b820b005e0c3c36d8025076600e422a83350b6a03ac3e38111126900e61ba800502510096020804304ba0ac41358e070e4e1c44012818c805f0c3c36d8a15125e281c00285ff0632385c1ba80df1681009e001860f0bfe032200bc0130e72005c536802103b500965fa80b0802f004c39c8a41001601040218a6d004a009c130863b002e0b5401c89a106e232fc68480a1045600bc04185e910c500e600982f50006002c509873f0402098402080430cba0d2c019829111f100ce03d821d0461005e0058a130026000c520802701f620ec3e5873f040229b4615804100861fdc094803301ca005c0c0812b177229345c889bc8067004c39f80410086077401989a11d320fbc1fa8467016a02a40b340338006002c50980130e7e0dcc187805a804f29b4001800b142629042068013030e233c4fd8041008619744a084fb004200cc19880270d5607c42e6852f05420eec6a089bd0fb61c2c18b83a500de0e1c144803902ae06ec17b804f0972029201cc551096a122a019c041008607b427d8941185629040058a130026000c16a820b09ca0c3c418883b0fae1f2c16d81dd053226f4080870b078a0cec1c480cd01ca05641588188804b29b4001800b142629042068013030e27ec02080430cba1a242d88dfd106220e441a883d1026217c2388e15180a1cfc11d8a4d004a098417a8bd90d3a268425a84470dee2e6c4de81930066342418f80cd05ca095427680ff0996155a019c00b1426000c52080130cba37f441d87ad05ea16c4418883d08e2061c41a885f0d121a7422489e517b226841308c05149a385411d873f0082010c16a8039049609741b640258082010c5368003002619740058a13148237f439f8831107a385441c88130fae16c4344840d1856061c46789fb128213ec12380250662009c355801f0b9a036c29783bb043a095427689bd0d721ac42a883a5032605741c440258026000c520865d0016284c6fe8831107a385427d824703da2504020804310761f2c44187d70dc216c43448c2b119e27ec16a820b061e0b6c14c89bd02021c2c06583c506ba0e2418d80e501ce1cdc265819702c5002e009873900160094002843f00660984010812915ca2af413689a306f6038a019c00b004a0084584826d1285009600586010016008402b8013000600cc30e82f50402009421f865d0d1216c4370882f152220c441d8835107a1f2c3de885f134e0fe434e806500c2243a032c00b0066098401282d5000a06f2030c2f50766039403a8ca505560cec25d80710626202202bc0030db202745a940338016009400980031612015449a860105aa2d4c572820b0766391c072892510760c3c5b9400b80261ce40098a6d006601040218a6d00ae01941308025004204c400589bd0e2a0c8470388ab057e1bb40a28087174204ec0b7400b94da0104021802100ae0194520802504c201844d08077059630ac4fd843f070a1c2c1e2831700f623e41bd80db013e293421b85c1010a08ec28782c70d8e363c005822b035d0216009800303ee2bd45eb4083858e0b9c388869280f70774042823080ef004c627800280c30c7c03080fe80af29b403d802505aa0ecc009806505ea)) (q (ReplayFast.packedGroup 6 0x340098a6a8007003426f80010016000c007803f024a004c5358017000a23dc10c80a7146a292c2f28ae500cd005e05182cd0e2634ec05f8d1480271cfc000400f883a0002006c73b0003002c000800d001e290c63f80a30209003e00680010b7d003602080430016000c006800f007e004c00b81290032075409281290702041c06f837502a22af42ff82671c01006601f81d50d09005e04580130016003c01f81250082010c006800306e60e0414981c480270014007c00d0082010c005800f0e8e005412583070465003e00680410086002c0ee81ad05aa098c0a981a4801b003c002800c801f002c00680410086003c0ee8234801f1714005800f001600340d689bd00260b54020804303ba000c0b687c10f8e2a343eb8a7f002e098c4d040178026002c00681ad05aa0c444fd80030db201041e280f7004a0bb2009c00b001a010402181dd002d0036020804300160034009825d0469004e00580010082010c0068019039600fc0928013000626f4160873911ee08644cf80510bca071c52540198e8e004a00bc1531281004e00580410086003400981cb04e60ac413587270e260b0a009c12900160104021801501be003412e80030696004c0a980170fee034401d87c1102e006c50a80190bca152424a8383149d006e158826b0c021c9c38985ba802f007c4a1401380160034536800f856207e2006c00b0082010c00682bd0342115c11a400d80061b644de8013001a154c00b82d5012a039413d816d050227dc46588f70f821f243e386550cc61fdc41e881314fe28443948a690e02183429880ad0b620d7426584cd001d005e0068001008d00364de801304c21c2c00186d9001604a400a8095040a05b41d083110f821f243e387d719fe1e2c3b0881314fe005c54b80dd0122174468684130d6a16cc006801b00420104021800b0006180413182648037000c20b841301b61c2c36c80410086002c0da85bd058a01ac1e383670a46139c0678179007a057401a813e802f002c0208043002a000c1d0833101b60984327801d0e5607ac06e854908da02b400b801b04c6028c66340218082010c00581d51341006e0208043001606d40e785bd03be05ec0fd814300da06a40d580f9001208da00bc09506221c2c00186d919fe1f5c54683a1001606445d880bb17860b4411e80ec802b0b5401f8a6d014609440fc401380061b6400a855300260b5407282810cb2041a009c3a90aa61c2c00186d90082010c005803f0362015406a84fb030a004c390805910f2284c54687d717ae0b4411d8283039206cc08c805d00c601fa009c0410086002c3278012802b1c2c00186d90082010c005812901b6005404a83a10622344c3e087c90f8e2a343eb8cff102629fc00b801d020e006c2a48d4b004606441688bb1059e079c01280210436083c20b839c804b000c32d86510019008e13181531249003618883a10e16002c1e2819105a20b3c006401b820e002c02080430742344c3e38a7f012a0c4438580030db21f0467f87d7151a1cac012864f078a064416887c31762008416781e70a4a086c3ce820f082e1ebc2eb85b30515005e0058041008600541d08d130f8e29fc3e4876101b6000c36c81b5039e16f40ef81fb003a041c00b854908da0f8c0bd806d0036050c15d864f027a088c0fa8e170bfd006e020804300160b840d040178006000402080430016005400e8107058a0e8468987c714fe1f0454683310db21cac327802506960f143e180230042183430d80170c02023c00d40258e56066c0a081d51d09008e1d08d130f8e29fc04a83110e16000c36c87c119fe1f5c54683c503220b443e18bb10712079c0af80210a4a086c3ce820f0b2500861e280030db237f4018401d866e29b200ac2d5007e29b40518022802703540c2822104260fd2007c5a30afe0cba000c0f5000200140058747004900360f3806a800300840058001001e003414a825d004e0b540098a690906098c300841b133e00544de82c1012500561c282a1055e0fc2006c00b03aa004c005800d05aa00fc534400d8016008400988f7133e0dec37288cb001e000c00086d307c208140068a690f821f1c30081fd151a20f43af86131d2209145d780b307963a4c02682fe801f0004005800f05aa00fc3a3400f801600740e58021002623dc50880530702232c00e825d00160a540018205012a335c000870307c2267c180800f137a0e8c26283c5024205fc3e087c7059e2a343eb875f07860e2441282ff02b202640c5807d0986120a007c013133e284400e825d00160a54010800314d200ac066810301e200b40f180150d8e003a015c25d052a063c0c4807902ca0a840fd83ea803b000c010820519ae000438186d307c2002c1db801313ee232c47b8a110702036402983330f821f243e387d70ec21d7c53f882504d208ec164801d069600ac4de802f0aaa153401b85b11c4608fc730865502ba119464984aa806f15342aa8003040a1b4c38f85d11a1a16cc0ec824c805f352417f81bb05f100ae7418a68803b00840018cd700020edc00988f71422014c1c080d9040a0ccc3e3875f104a09a416482eb14ea21f453f87c90ec21f043eb8a8d119627dc04a87030da60f84005899f061e08f400e89bd078a0f0c17f81bb013608440bd806b0e3e33a200ec00b0579004e39c80018016) (ReplayFast.packedGroup 5 0x3d40038011001200140948001000e002c006809d0006007400c4003801200040018a6d022a2d92006c00900021bdc55e8a6d000a001c000831f003e1c94098803480170024002800115ca00c4536400980022b943a34005800e000420e873b16ca008c6b84003800e006c01f886b1cfa0032000c013000205dc000800304c2001c0d6800f0e7e00ca001c137000e0cc400286aa8003003c00980011346007c0108e2d198e1cfc09840018082003c00980070662005c13082450e7e04a400a837b05ea00945db87a5151a04bc4de83210006007c01b800b0a6a04c400083430042002408540038082000c0258a6c804b000c50a800b026200843f040178026001c02a8017004a010a00bc73f001d004e39c800f800e003c008c005004d003e5348041000600b2003c007000a00f2003c013008e013401e8ae5007a049400380250a19001e020800f008e005c01e81250056004c344804f002200dc25383e1000e011449a8925112e24ac2978039061e1f043e487c7151a1f5c3c58029005e03041e2824900de08240248754805f002c70380210291003e0208047002e00f4092802b00261a240278011006e129c005801f00060ec40dc82f3004a003c060892507fe1c2c1e281ef09aa00bc1ec8937021214a401d82168023010430a803d024a000c0288381002207fc3d287a7107a29cc5728041070209844d1825b156a2a4c06f81331485014601e80251285013e39c8046809b1ce4094402b808200f40128ae50056011c001873900972af412d4047808200f40018ae5005b2af41124017807a2b94020803d024a000c00988e7002e00b450386dd1422263c1ba8739142a00dc16e87c70ebe011461680e9125d0116012803c805b010401e800314221a2409284df15ca263c0128c2d125e1ce41518a14802f000c508802b00bd004e39f8045000623dc009802d002d01160158012808700645364029837634a2001c0030085005e00f87270e4a00a400b4043883a00642e2800380061c0200ec041003a0112020c199007900fe19280ef068500f620e85c50033007c09880190e4900ee2c284dc8017007c00581d080730ecc1164037803e0ac4393400d801a0d2201ac01f0016003c2504031803e14d2017c4d5026900b6508810702962602008c1ff1af900060088000805705340004027840e0002012caff0001008e1b0800080432a94000401f8452000200ec0690001006e6ba80008033377c00040179a0e0002007c66b000100361178000801719c400040038c5e0006001800118ae002c000800d001e320c05185a480271cec6b8400f801605042b8872a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h120 h122
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z877,Z4100,Z877,Z877⟩,(R u101 (R u65 Z1698 65) 101),Z2641⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1022 u92 92),(R u37 Z1910 37),(R Z2805 u120 120)⟩,⟨⟨Z483,Z3962,Z483,Z483⟩,Z1210,Z2170,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z685,(R Z4030 u120 120),Z685,Z685⟩,Z1408,Z2380,Z3425⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z902,Z4119,Z902,Z902⟩,Z1753,Z2666⟩,⟨⟨(R u7 Z340 7),Z3905,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z1958,(R u57 Z2915 57)⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,(R u121 Z1268 121),Z2225,Z3183⟩,⟨⟨(R u71 Z733 71),(R Z4047 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1506,Z2465,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z922,(R Z4137 u60 60),Z922,Z922⟩,Z1819,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z421 65),Z3926,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1127 u94 94),Z2055,(R u121 Z2937 121)⟩,⟨⟨Z569,(R Z3996 u60 60),Z569,Z569⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2311 101),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z775,Z4065,Z775,Z775⟩,Z1564,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨Z185,Z3829,Z185,Z185⟩,⟨Z970,Z4156,Z970,Z970⟩,(R Z1869 u108 108),Z2769⟩,⟨⟨Z457,Z3944,Z457,Z457⟩,(R u71 Z1169 71),Z2121,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z612,(R Z4013 u120 120),Z612,Z612⟩,Z1384,Z2362,Z3337⟩,⟨⟨Z806,Z4084,Z806,Z806⟩,Z1606,Z2579,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z881,Z4106,Z881,Z881⟩,Z1723,Z2645⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 Z1915 37),(R u63 Z2811 63)⟩,⟨⟨Z487,Z3967,Z487,Z487⟩,Z1225,Z2193,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z701 u94 94),Z4035,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1470,(R u63 Z2388 63),Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4123,Z906,Z906⟩,Z1760,Z2681⟩,⟨⟨(R u71 Z363 71),Z3910,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1101,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R u121 Z1276 121),Z2232,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z742 71),Z4052,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1510,(R Z2485 u128 128),Z3512⟩⟩,⟨⟨⟨Z156,Z3801,Z156,Z156⟩,⟨Z935,Z4142,Z935,Z935⟩,Z1825,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z431 65),Z3930,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨Z574,Z4001,Z574,Z574⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2329,(R u64 Z3284 64)⟩,⟨⟨Z785,Z4069,Z785,Z785⟩,(R u63 Z1571 63),Z2541,Z3569⟩⟩,⟨⟨⟨Z189,Z3835,Z189,Z189⟩,⟨Z994,(R (R Z4162 u60 60) u120 120),Z994,Z994⟩,(R u101 Z1890 101),Z2777⟩,⟨⟨Z467,Z3949,Z467,Z467⟩,Z1177,Z2132,(R u57 Z3014 57)⟩,⟨⟨Z635,Z4018,Z635,Z635⟩,(R Z1390 u92 92),Z2368,Z3352⟩,⟨⟨Z833,Z4088,Z833,Z833⟩,Z1627,(R Z2588 u122 122),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z4110 u120 120),Z887,Z887⟩,Z1728,Z2650⟩,⟨⟨(R u71 Z330 71),Z3896,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u101 Z1934 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z494,Z3971,Z494,Z494⟩,(R u57 Z1242 57),Z2214,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z710 7),Z4039,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1489,Z2409,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z911,(R Z4127 u60 60),Z911,Z911⟩,Z1773,Z2688⟩,⟨⟨(R u71 Z367 71),Z3918,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z540,Z3988,Z540,Z540⟩,Z1288,Z2241,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u71 Z749 71),Z4056,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1514,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨Z160,Z3809,Z160,Z160⟩,⟨Z945,Z4147,Z945,Z945⟩,Z1843,Z2754⟩,⟨⟨Z444,(R Z3934 u60 60),Z444,Z444⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4005,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1353,Z2347,Z3322⟩,⟨⟨Z795,Z4073,Z795,Z795⟩,Z1582,Z2563,Z3577⟩⟩,⟨⟨⟨Z264,Z3854,Z264,Z264⟩,Z1003,(R u101 Z1896 101),Z2796⟩,⟨⟨Z473,Z3953,Z473,Z473⟩,Z1193,Z2141,(R u121 Z3029 121)⟩,⟨⟨(R Z651 u69 69),Z4022,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1395,Z2372,Z3385⟩,⟨⟨(R u65 Z849 65),Z4092,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1656 u94 94) u128 128),(R Z2593 u122 122),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z4115,Z895,Z895⟩,Z1749,Z2657⟩,⟨⟨Z334,Z3900,Z334,Z334⟩,Z1060,(R u101 Z1938 101),(R u64 Z2868 64)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,(R u57 Z1250 57),(R Z2220 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z722 7),Z4043,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1497 u94 94),Z2435,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z4133,Z916,Z916⟩,Z1813,(R Z2696 u120 120)⟩,⟨⟨(R u1 Z398 1),Z3922,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,Z2030,(R u57 Z2928 57)⟩,⟨⟨Z548,Z3992,Z548,Z548⟩,Z1312,Z2299,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,Z1520,(R u57 Z2503 57),Z3530⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,⟨Z961,Z4151,Z961,Z961⟩,Z1863,Z2764⟩,⟨⟨Z452,Z3940,Z452,Z452⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,Z1364,Z2356,Z3328⟩,⟨⟨Z801,Z4077,Z801,Z801⟩,Z1591,Z2567,Z3591⟩⟩,⟨⟨⟨Z287,Z3873,Z287,Z287⟩,(R Z1017 u92 92),(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120)⟩,⟨⟨Z479,(R Z3957 u60 60),Z479,Z479⟩,Z1199,(R (R Z2166 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z675,Z4026,Z675,Z675⟩,Z1400,Z2376,Z3394⟩,⟨⟨Z866,(R Z4096 u120 120),Z866,Z866⟩,(R u37 (R u1 Z1672 1) 37),Z2618,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z878,Z4103,Z878,Z878⟩,(R u101 (R u65 Z1703 65) 101),Z2642⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3880,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 Z1911 37),Z2806⟩,⟨⟨Z484,Z3963,Z484,Z484⟩,Z1213,Z2174,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z687,(R Z4031 u60 60),Z687,Z687⟩,Z1411,Z2381,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z903,Z4120,Z903,Z903⟩,Z1754,Z2675⟩,⟨⟨(R u7 Z341 7),Z3906,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R u57 Z2916 57)⟩,⟨⟨Z515,Z3981,Z515,Z515⟩,(R u121 Z1270 121),Z2227,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4048,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1507,Z2476,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z4138,Z924,Z924⟩,Z1820,Z2722⟩,⟨⟨(R u65 Z422 65),Z3927,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1128 u94 94),(R Z2060 u120 120),(R u121 Z2938 121)⟩,⟨⟨Z570,Z3997,Z570,Z570⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2316 101),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z776,Z4066,Z776,Z776⟩,Z1565,(R u121 Z2529 121),Z3564⟩⟩,⟨⟨⟨Z186,Z3830,Z186,Z186⟩,⟨Z973,(R Z4158 u120 120),Z973,Z973⟩,(R Z1870 u108 108),Z2770⟩,⟨⟨Z458,Z3945,Z458,Z458⟩,(R u71 Z1172 71),Z2124,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z621 u5 5),(R Z4014 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1386,Z2365,Z3338⟩,⟨⟨Z811,Z4085,Z811,Z811⟩,(R u64 Z1615 64),Z2580,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4107,Z882,Z882⟩,Z1724,Z2646⟩,⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),Z1931,Z2813⟩,⟨⟨Z488,Z3968,Z488,Z488⟩,(R Z1231 u120 120),Z2194,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z702 u94 94),Z4036,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1472,(R u63 Z2394 63),Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z4124 u120 120),Z907,Z907⟩,Z1761,Z2682⟩,⟨⟨(R u71 Z364 71),Z3914,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1102,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z529,Z3985,Z529,Z529⟩,(R u121 Z1277 121),Z2234,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4053,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1511,(R (R Z2486 u108 108) u128 128),Z3514⟩⟩,⟨⟨⟨Z157,Z3803,Z157,Z157⟩,⟨Z940,(R Z4143 u120 120),Z940,Z940⟩,Z1831,(R u101 Z2736 101)⟩,⟨⟨Z436,(R Z3931 u120 120),Z436,Z436⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,Z1341,Z2336,Z3317⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,(R u63 Z1572 63),Z2548,Z3570⟩⟩,⟨⟨⟨Z190,Z3837,Z190,Z190⟩,⟨Z995,(R Z4163 u120 120),Z995,Z995⟩,(R u101 Z1891 101),Z2784⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,Z1182,Z2138,(R u57 Z3015 57)⟩,⟨⟨Z641,Z4019,Z641,Z641⟩,(R Z1391 u92 92),Z2369,Z3353⟩,⟨⟨(R u65 Z840 65),Z4089,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1653 u92 92) u94 94),(R Z2589 u122 122),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,(R Z4111 u60 60),Z891,Z891⟩,Z1729,Z2651⟩,⟨⟨(R u71 Z331 71),Z3897,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1053,(R u101 Z1935 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,(R u57 Z1244 57),(R Z2217 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z713 7),Z4040,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1494 u94 94),Z2415,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z912,Z4128,Z912,Z912⟩,Z1787,Z2689⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1109,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z541,Z3989,Z541,Z541⟩,Z1309,(R Z2248 u60 60),(R u63 Z3226 63)⟩,⟨⟨(R u71 Z751 71),Z4057,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1517,(R u57 Z2493 57),Z3524⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,⟨Z948,Z4148,Z948,Z948⟩,Z1844,Z2757⟩,⟨⟨Z446,Z3935,Z446,Z446⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4006,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1358,Z2348,Z3324⟩,⟨⟨Z796,Z4074,Z796,Z796⟩,Z1584,Z2564,Z3578⟩⟩,⟨⟨⟨Z265,Z3861,Z265,Z265⟩,Z1006,(R u101 Z1898 101),Z2797⟩,⟨⟨Z476,Z3954,Z476,Z476⟩,Z1194,Z2142,(R u121 Z3039 121)⟩,⟨⟨Z652,Z4023,Z652,Z652⟩,Z1396,Z2373,Z3386⟩,⟨⟨Z859,Z4093,Z859,Z859⟩,(R (R Z1657 u92 92) u128 128),Z2594,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z4116,Z897,Z897⟩,Z1750,Z2659⟩,⟨⟨(R u7 Z337 7),Z3901,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1067,(R u101 Z1939 101),Z2875⟩,⟨⟨Z503,(R Z3976 u120 120),Z503,Z503⟩,(R u57 Z1251 57),(R Z2221 u108 108),Z3158⟩,⟨⟨(R u7 Z723 7),Z4044,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1498 u94 94),Z2439,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z4134,Z917,Z917⟩,Z1814,(R Z2699 u120 120)⟩,⟨⟨Z410,Z3923,Z410,Z410⟩,(R Z1123 u94 94),Z2033,(R u57 Z2929 57)⟩,⟨⟨Z549,Z3993,Z549,Z549⟩,Z1313,(R u101 Z2304 101),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z769,(R Z4061 u120 120),Z769,Z769⟩,Z1553,(R u121 Z2516 121),Z3531⟩⟩,⟨⟨⟨Z181,Z3826,Z181,Z181⟩,⟨Z964,Z4153,Z964,Z964⟩,(R Z1865 u108 108),Z2765⟩,⟨⟨Z453,Z3941,Z453,Z453⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨⟨Z602,Z4010,Z602,Z602⟩,Z1365,Z2358,Z3333⟩,⟨⟨Z802,Z4079,Z802,Z802⟩,(R Z1603 u127 127),Z2568,Z3593⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R Z2801 u120 120)⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,Z1200,(R (R Z2167 u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z678,Z4027,Z678,Z678⟩,Z1402,Z2377,Z3401⟩,⟨⟨Z868,(R Z4097 u60 60),Z868,Z868⟩,(R u37 (R u1 Z1677 1) 37),Z2619,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,Z4104,Z879,Z879⟩,(R u101 (R u65 Z1704 65) 101),Z2643⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u37 Z1912 37),Z2807⟩,⟨⟨Z485,Z3964,Z485,Z485⟩,Z1219,Z2183,(R u57 Z3112 57)⟩,⟨⟨Z691,Z4032,Z691,Z691⟩,Z1447,Z2382,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z904,Z4121,Z904,Z904⟩,Z1755,Z2676⟩,⟨⟨Z360,Z3908,Z360,Z360⟩,Z1091,(R u37 (R u7 Z1971 7) 37),(R u57 Z2917 57)⟩,⟨⟨Z519,Z3982,Z519,Z519⟩,(R u121 Z1271 121),Z2228,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4050,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1508,(R (R Z2482 u108 108) u128 128),Z3508⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,⟨Z926,Z4140,Z926,Z926⟩,Z1822,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z424 65),Z3928,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R Z2061 u120 120),(R u121 Z2939 121)⟩,⟨⟨Z571,Z3999,Z571,Z571⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),(R u64 Z3278 64)⟩,⟨⟨Z780,Z4067,Z780,Z780⟩,(R u63 Z1566 63),(R u121 Z2532 121),Z3566⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨Z992,(R Z4159 u60 60),Z992,Z992⟩,(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u71 Z1174 71),Z2126,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z628,Z4015,Z628,Z628⟩,(R Z1388 u92 92),Z2366,Z3339⟩,⟨⟨(R u1 Z814 1),Z4086,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u64 Z1616 64),Z2583,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4108,Z883,Z883⟩,Z1726,Z2647⟩,⟨⟨(R u71 Z327 71),Z3886,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u101 Z1932 101),(R u63 Z2817 63)⟩,⟨⟨Z491,Z3969,Z491,Z491⟩,Z1235,Z2195,(R u57 Z3123 57)⟩,⟨⟨(R Z703 u94 94),Z4037,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1484,(R u63 Z2401 63),Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z4125 u120 120),Z908,Z908⟩,Z1763,Z2683⟩,⟨⟨(R u71 Z365 71),Z3915,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1103,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z535,Z3986,Z535,Z535⟩,(R u121 Z1279 121),Z2236,(R u64 (R u63 Z3218 63) 64)⟩,⟨⟨(R u71 Z746 71),Z4054,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1512,(R (R Z2487 u108 108) u128 128),Z3515⟩⟩,⟨⟨⟨Z158,Z3805,Z158,Z158⟩,⟨Z943,(R Z4144 u60 60),Z943,Z943⟩,Z1839,Z2748⟩,⟨⟨Z440,(R Z3932 u120 120),Z440,Z440⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z583,Z4003,Z583,Z583⟩,Z1347,Z2339,Z3319⟩,⟨⟨Z790,Z4071,Z790,Z790⟩,Z1580,Z2560,Z3572⟩⟩,⟨⟨⟨Z247,Z3839,Z247,Z247⟩,⟨Z996,(R Z4165 u60 60),Z996,Z996⟩,(R u101 Z1892 101),Z2786⟩,⟨⟨Z470,Z3951,Z470,Z470⟩,Z1183,Z2139,(R u121 Z3027 121)⟩,⟨⟨Z644,Z4020,Z644,Z644⟩,(R Z1392 u92 92),Z2370,Z3382⟩,⟨⟨(R u65 Z843 65),Z4090,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2591 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3715,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z4112,Z892,Z892⟩,Z1731,Z2653⟩,⟨⟨(R u71 Z332 71),Z3898,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1054,(R u101 Z1936 101),Z2862⟩,⟨⟨Z497,Z3973,Z497,Z497⟩,(R u57 Z1245 57),(R Z2218 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z716 7),Z4041,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1495 u94 94),(R Z2432 u127 127),Z3463⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z4129,Z913,Z913⟩,Z1788,Z2693⟩,⟨⟨(R u71 Z370 71),Z3920,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,Z2023,(R u57 Z2926 57)⟩,⟨⟨Z545,Z3990,Z545,Z545⟩,Z1310,Z2276,(R u63 Z3231 63)⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,Z1518,(R u57 Z2497 57),Z3525⟩⟩,⟨⟨⟨Z162,Z3816,Z162,Z162⟩,⟨Z952,(R Z4149 u120 120),Z952,Z952⟩,Z1856,Z2758⟩,⟨⟨Z450,Z3936,Z450,Z450⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4007,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1362,Z2349,Z3325⟩,⟨⟨Z798,(R Z4075 u120 120),Z798,Z798⟩,Z1585,Z2565,Z3579⟩⟩,⟨⟨⟨Z267,Z3866,Z267,Z267⟩,Z1009,(R u101 Z1899 101),Z2798⟩,⟨⟨Z477,Z3955,Z477,Z477⟩,Z1195,Z2143,(R u121 Z3040 121)⟩,⟨⟨Z657,Z4024,Z657,Z657⟩,Z1397,Z2374,Z3388⟩,⟨⟨Z864,Z4094,Z864,Z864⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2615,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,Z4117,Z899,Z899⟩,Z1751,Z2660⟩,⟨⟨(R u7 Z338 7),Z3902,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1072 u69 69),(R u101 Z1940 101),Z2882⟩,⟨⟨Z505,(R Z3977 u60 60),Z505,Z505⟩,(R u57 Z1253 57),Z2222,Z3167⟩,⟨⟨(R u7 Z725 7),Z4045,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1501,Z2457,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z4135,Z919,Z919⟩,Z1817,Z2700⟩,⟨⟨(R u65 Z415 65),Z3924,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1124 u94 94),Z2035,(R u121 Z2935 121)⟩,⟨⟨Z554,Z3994,Z554,Z554⟩,Z1314,(R u101 Z2307 101),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z770,(R Z4062 u60 60),Z770,Z770⟩,(R u63 Z1557 63),(R u121 Z2519 121),Z3534⟩⟩,⟨⟨⟨Z183,Z3827,Z183,Z183⟩,⟨Z966,(R Z4154 u120 120),Z966,Z966⟩,(R Z1866 u108 108),Z2766⟩,⟨⟨Z455,Z3942,Z455,Z455⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨⟨Z605,Z4011,Z605,Z605⟩,Z1366,Z2359,Z3334⟩,⟨⟨Z803,Z4080,Z803,Z803⟩,(R Z1604 u127 127),Z2570,Z3596⟩⟩,⟨⟨⟨Z293,Z3876,Z293,Z293⟩,(R Z1020 u92 92),(R u37 Z1908 37),(R Z2802 u120 120)⟩,⟨⟨Z481,Z3960,Z481,Z481⟩,Z1201,(R Z2168 u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z679,Z4028,Z679,Z679⟩,Z1405,Z2378,Z3408⟩,⟨⟨Z873,(R Z4098 u60 60),Z873,Z873⟩,(R u37 (R u1 Z1678 1) 37),Z2624,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z4105,Z880,Z880⟩,Z1712,Z2644⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u37 Z1913 37),(R u63 Z2808 63)⟩,⟨⟨Z486,Z3965,Z486,Z486⟩,Z1222,Z2191,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z699 u94 94),Z4034,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1469,(R u63 Z2385 63),Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z905,Z4122,Z905,Z905⟩,Z1758,Z2677⟩,⟨⟨(R u71 Z362 71),Z3909,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,(R u37 (R u7 Z1973 7) 37),(R u57 Z2918 57)⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u121 Z1274 121),Z2230,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4051,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1509,(R (R Z2484 u108 108) u128 128),Z3509⟩⟩,⟨⟨⟨Z155,Z3792,Z155,Z155⟩,⟨Z932,Z4141,Z932,Z932⟩,Z1823,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z427 65),Z3929,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1132 7),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z572,Z4000,Z572,Z572⟩,(R (R Z1339 u94 94) u122 122),Z2325,(R u64 Z3279 64)⟩,⟨⟨Z782,Z4068,Z782,Z782⟩,(R u63 Z1569 63),Z2537,Z3568⟩⟩,⟨⟨⟨Z188,Z3833,Z188,Z188⟩,⟨Z993,Z4160,Z993,Z993⟩,(R u101 Z1889 101),Z2772⟩,⟨⟨Z460,Z3948,Z460,Z460⟩,(R u71 Z1175 71),Z2128,(R u57 Z3013 57)⟩,⟨⟨Z631,Z4017,Z631,Z631⟩,(R Z1389 u92 92),Z2367,Z3351⟩,⟨⟨(R u1 Z823 1),Z4087,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u64 Z1626 64),Z2586,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4109,Z884,Z884⟩,Z1727,Z2648⟩,⟨⟨(R u71 Z328 71),Z3895,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1050,(R u101 Z1933 101),Z2829⟩,⟨⟨Z493,Z3970,Z493,Z493⟩,(R u57 Z1239 57),Z2196,(R u57 Z3124 57)⟩,⟨⟨(R Z704 u94 94),Z4038,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1487,Z2404,Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z4126 u60 60),Z910,Z910⟩,Z1765,Z2687⟩,⟨⟨(R u71 Z366 71),Z3916,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1105,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z538,Z3987,Z538,Z538⟩,(R u121 Z1280 121),Z2238,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u71 Z748 71),Z4055,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1513,Z2488,Z3519⟩⟩,⟨⟨⟨Z159,Z3806,Z159,Z159⟩,⟨Z944,Z4145,Z944,Z944⟩,Z1842,Z2753⟩,⟨⟨Z441,(R Z3933 u60 60),Z441,Z441⟩,(R u7 Z1141 7),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z593 u92 92),Z4004,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1349,Z2342,Z3321⟩,⟨⟨Z794,Z4072,Z794,Z794⟩,Z1581,Z2562,Z3574⟩⟩,⟨⟨⟨Z261,Z3841,Z261,Z261⟩,Z999,(R u101 Z1895 101),Z2788⟩,⟨⟨Z472,Z3952,Z472,Z472⟩,Z1189,Z2140,(R u121 Z3028 121)⟩,⟨⟨(R Z647 u69 69),Z4021,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1393,Z2371,Z3384⟩,⟨⟨(R u65 Z847 65),Z4091,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2592 u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4114,Z894,Z894⟩,Z1732,Z2654⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3899,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,(R u101 Z1937 101),Z2863⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,(R u57 Z1248 57),(R Z2219 u108 108),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z720 7),Z4042,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1496 u94 94),(R Z2434 u127 127),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z914,Z4132,Z914,Z914⟩,Z1799,(R Z2694 u120 120)⟩,⟨⟨Z387,Z3921,Z387,Z387⟩,Z1114,Z2028,(R u57 Z2927 57)⟩,⟨⟨Z546,Z3991,Z546,Z546⟩,Z1311,(R u37 Z2278 37),(R u63 Z3237 63)⟩,⟨⟨Z759,Z4059,Z759,Z759⟩,Z1519,(R u57 Z2499 57),Z3528⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,⟨Z958,(R Z4150 u60 60),Z958,Z958⟩,Z1860,Z2760⟩,⟨⟨Z451,Z3939,Z451,Z451⟩,(R u71 Z1158 71),(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4008,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1363,Z2353,Z3327⟩,⟨⟨Z800,(R Z4076 u60 60),Z800,Z800⟩,Z1590,Z2566,Z3589⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,Z1012,(R u101 Z1901 101),Z2799⟩,⟨⟨Z478,(R Z3956 u120 120),Z478,Z478⟩,Z1198,(R (R Z2164 u108 108) u122 122),(R u121 Z3041 121)⟩,⟨⟨Z668,Z4025,Z668,Z668⟩,Z1399,Z2375,Z3390⟩,⟨⟨Z865,(R Z4095 u120 120),Z865,Z865⟩,(R u37 (R u1 Z1666 1) 37),Z2616,Z3660⟩⟩⟩,⟨⟨⟨⟨Z61,Z3724,Z61,Z61⟩,⟨Z901,Z4118,Z901,Z901⟩,Z1752,Z2663⟩,⟨⟨(R u7 Z339 7),Z3904,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1073 u69 69),(R u101 Z1941 101),(R u57 Z2914 57)⟩,⟨⟨Z509,Z3978,Z509,Z509⟩,(R u121 Z1265 121),Z2224,(R u64 Z3172 64)⟩,⟨⟨Z728,(R Z4046 u120 120),Z728,Z728⟩,Z1505,Z2463,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,(R Z4136 u120 120),Z921,Z921⟩,Z1818,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z418 65),Z3925,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1126 u94 94),Z2048,(R u121 Z2936 121)⟩,⟨⟨Z567,(R Z3995 u120 120),Z567,Z567⟩,Z1322,(R u101 Z2310 101),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z771,Z4063,Z771,Z771⟩,(R u63 Z1560 63),(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,⟨Z969,(R Z4155 u60 60),Z969,Z969⟩,(R Z1868 u108 108),Z2768⟩,⟨⟨Z456,Z3943,Z456,Z456⟩,(R u71 Z1167 71),Z2117,Z2999⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,Z1367,Z2361,Z3335⟩,⟨⟨Z804,Z4083,Z804,Z804⟩,(R Z1605 u127 127),Z2571,Z3613⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1021 u92 92),(R u37 Z1909 37),(R Z2803 u120 120)⟩,⟨⟨Z482,Z3961,Z482,Z482⟩,Z1206,(R (R Z2169 u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z683,Z4029,Z683,Z683⟩,Z1406,Z2379,Z3424⟩,⟨⟨Z875,Z4099,Z875,Z875⟩,(R u101 (R u65 Z1692 65) 101),Z2629,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
