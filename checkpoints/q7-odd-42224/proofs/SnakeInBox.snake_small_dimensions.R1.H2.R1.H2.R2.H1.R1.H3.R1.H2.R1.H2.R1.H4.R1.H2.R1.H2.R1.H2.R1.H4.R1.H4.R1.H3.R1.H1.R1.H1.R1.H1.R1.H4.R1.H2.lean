import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 1433735) (lf 15302311990) (lf 1433735) (lf 1433735)) (lf 35737416622125) (lf 9076770979996205891734) (lf 25636356158)) (node (node (lf 48929945346057) (lf 14362992726) (lf 48929945346057) (lf 48929945346057)) (lf 9224227824150620029098) (lf 6510338139) (lf 3506473)) (node (lf 53330676293661) (lf 9445602264933595480224) (lf 62129453998121) (lf 3539303))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 15637749925) (lf 1712209) (lf 2023635)) (node (node (lf 14027202705) (lf 131953878499386) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 123709622493385) (lf 3227907)) (node (node (lf 102815008792731) (lf 15436775526) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 123709890961617) (lf 3473719)) (node (lf 123708011454617) (lf 125908377182341) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 117659019165736) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 8855446076609906966672) (lf 17249018103)) (node (node (lf 1946361877) (lf 13422362691) (lf 1946361877) (lf 1946361877)) (lf 169328817504276) (lf 14832853203) (lf 3260687)) (node (node (lf 103914654638229) (lf 16107995248) (lf 103914654638229) (lf 103914654638229)) (lf 35738356244511) (lf 130307766132963) (lf 3342661)) (node (lf 8338730055520019054755) (lf 99135164195684672269221896) (lf 62129722466349) (lf 12886007872))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (lf 8707709974640019669132) (lf 121510330671253) (lf 141304224768189)) (node (node (lf 30238650343447) (lf 2031811) (lf 30238650343447) (lf 30238650343447)) (lf 16711606441) (lf 139103053766869) (lf 3244315)) (node (lf 10805829783) (lf 864796144030826654) (lf 1612349146718330918) (lf 3539287)) (node (lf 1026913085091496068) (lf 12175328519692063703106) (lf 139104127393965) (lf 2031623)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 14832738445) (lf 111225344864161882050265136)) (node (node (lf 927837191354318982) (lf 16912924726) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 53332287348809) (lf 141304224751841)) (node (node (lf 10330573015638421454856) (lf 1867983) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9224227823600260169882) (lf 1008928926708908190) (lf 3375405)) (node (lf 53330676293649) (lf 1630403) (lf 128108608659625) (lf 3408241))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 32438747504683) (lf 53331750363153) (lf 2056371)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 119311307448473) (lf 3318163)) (node (node (lf 120409073868947) (lf 123159664394326) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 8302034753247350751392) (lf 3391803)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 9150666052579047833768) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 90673421238059478307651620) (lf 14698602707) (lf 17249018089)) (node (node (lf 86321931657363) (lf 1736899) (lf 86321931657363) (lf 86321931657363)) (lf 170428463505430) (lf 16846151899) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 16644882534) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592287) (lf 130307766132901) (lf 3424585)) (node (lf 3020202019) (lf 99135754527527676485861384) (lf 139104127639781) (lf 1695751))) (node (node (node (lf 86321394720901) (lf 16644407340) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 990909030104334484) (lf 141304224653533)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 16711688345) (lf 139103322218709) (lf 3178785)) (node (lf 12819095707) (lf 1441187619047702560) (lf 131407277777095) (lf 3318163)) (node (lf 56627600613411) (lf 1925325) (lf 7584211051) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 663631) (lf 141303419347153)) (node (node (lf 9731940489) (lf 109963645616186) (lf 9731940489) (lf 9731940489)) (lf 62125695672337) (lf 123709622509781) (lf 141304224555201)) (node (node (lf 10268876937) (lf 16107823216) (lf 10268876937) (lf 10268876937)) (lf 35738222026781) (lf 53332690018385) (lf 3375413)) (node (lf 106113677910169) (lf 1459208065340948484) (lf 136904835915945) (lf 3506545))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 101553901283135817486237712) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 14228652096) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 136903761928345) (lf 3482023)) (node (node (lf 18143888236565) (lf 16644751446) (lf 18143888236565) (lf 18143888236565)) (lf 139100905906333) (lf 9445746396616225063072) (lf 3350935)) (node (lf 11208532131) (lf 98531217821735768159698950) (lf 15906726115) (lf 10470088732))) (node (node (node (lf 92919001391241) (lf 102266124582956) (lf 92919001391241) (lf 92919001391241)) (lf 103915728511141) (lf 121510599237843) (lf 16980599019)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 12819292327) (lf 9224371956933029675162) (lf 3293463)) (node (node (lf 8117414157133615890572) (lf 2064632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228341791) (lf 1062977070778040484) (lf 3195211)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 132507057823949) (lf 14362001415))) (node (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 1540282755513507862) (lf 1153060609606910172)) (node (node (lf 118209782161559) (lf 15302459464) (lf 118209782161559) (lf 118209782161559)) (lf 136351657033880) (lf 139103322218653) (lf 3227943)) (node (lf 1318945) (lf 12953575585) (lf 8781695141208057757862) (lf 3473761)) (node (lf 56628540137507) (lf 1925315) (lf 7449960551) (lf 102264782405656)))) (node (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (lf 10920940892388331913224) (lf 1712335) (lf 9445818464106941382832)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 136904298930391) (lf 1157563658807279808)) (node (node (lf 32437673631771) (lf 2064591) (lf 32437673631771) (lf 32437673631771)) (lf 4362575917) (lf 12986944728738600452128) (lf 3522869)) (node (lf 106113677893777) (lf 117111478853765) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 132505178546321) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 1794139) (lf 3178765)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 1135012671898615964) (lf 15772475619) (lf 3473729)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 15772442795) (lf 12214255623))) (node (node (node (lf 6198790635083801870468) (lf 109962706092076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6936768500368374268044) (lf 117112149942421) (lf 16846119099)) (node (node (lf 954846693886673028) (lf 15436636262) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953510057) (lf 1567303803656044572) (lf 3473689)) (node (lf 2080595991) (lf 106115691405487) (lf 1892455) (lf 3359063)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 132507057627309) (lf 1867911))) (node (node (node (lf 1302673) (lf 13893025846) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 119311441748167) (lf 1153060608667254972)) (node (node (lf 7895918115861830975622) (lf 16913072200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 139103053652125) (lf 3375401)) (node (lf 35736342732825) (lf 12953559201) (lf 1908841) (lf 3359079)) (node (lf 96218610196643) (lf 7315529805) (lf 132507192090855) (lf 109961363914776))))) (node (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 15906480325) (lf 1974385)) (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 62125695688749) (lf 9076798002144061472918) (lf 210014103650366)) (node (node (lf 10330320810210796666888) (lf 15033172047) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 6510338135) (lf 3522857)) (node (lf 35736342700049) (lf 565315) (lf 132506789404901) (lf 3285391))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (lf 11879653513) (lf 53331750395977) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 16644522042) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 136904298930389) (lf 3252619)) (node (node (lf 102814874558611) (lf 16107864176) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187741) (lf 141302345474257) (lf 3506487)) (node (lf 7084274890716363292816) (lf 7822338331541218279556) (lf 132506789159081) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 14430150867) (lf 16712130793)) (node (node (lf 1677893637) (lf 13423370312) (lf 1677893637) (lf 1677893637)) (lf 1499191) (lf 16846135515) (lf 3293455)) (node (node (lf 103914386137229) (lf 2031844) (lf 103914386137229) (lf 103914386137229)) (lf 4362592315) (lf 128108474425541) (lf 3342663)) (node (lf 1351717) (lf 99135754491495030974873608) (lf 132507057873125) (lf 1597575))) (node (node (node (lf 24740957921293) (lf 15302230060) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 990910679573217476) (lf 139105067180253)) (node (node (lf 47830836387863) (lf 2064451) (lf 47830836387863) (lf 47830836387863)) (lf 16711606425) (lf 121510733455517) (lf 3277083)) (node (lf 12819112095) (lf 1581121) (lf 1612345848116068390) (lf 3391835)) (node (lf 1026915284114751620) (lf 1695949) (lf 8855504637150434525356) (lf 2031751)))) (node (node (node (node (lf 1204359) (lf 16644243480) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 53332287348761) (lf 141304224751809)) (node (node (lf 10330573015638421438472) (lf 15435874383) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548349) (lf 1008928926440472734) (lf 3391789)) (node (lf 87046200935750735069642768) (lf 1728707) (lf 136905372803303) (lf 3441009))) (node (node (node (lf 13221798021) (lf 16644276252) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 62127843385361) (lf 1859795)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 136903762026649) (lf 3326211)) (node (node (lf 981871590655615122) (lf 15302574166) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 9445746397716005191840) (lf 3440955)) (node (lf 2885984291) (lf 1630279) (lf 1925227) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 16644374568) (lf 40134926082057) (lf 40134926082057)) (lf 90673421238059478307602444) (lf 14430134419) (lf 17249018073)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 170427993604118) (lf 14967070875) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 16913317990) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148511) (lf 128108474179749) (lf 3457353)) (node (lf 3020234789) (lf 128106595147973) (lf 130307900350637) (lf 1695879))) (node (node (node (lf 95118293082253) (lf 16912842796) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 990910679573102740) (lf 141304224653501)) (node (node (lf 84023517438318590189256710) (lf 14228717640) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16711491737) (lf 123709890928797) (lf 3391779)) (node (lf 14966579355) (lf 11806208975238779502624) (lf 127008828350631) (lf 3375457)) (node (lf 30239724216359) (lf 1794255) (lf 7584211047) (lf 92369177608216)))) (node (node (node (node (lf 1597603) (lf 100066027552796) (lf 1597603) (lf 1597603)) (lf 10920940892388331929636) (lf 647239) (lf 9445818464107210014928)) (node (node (lf 10805715085) (lf 12482895930) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 119311441764553) (lf 141303956250849)) (node (node (lf 14563877013) (lf 2031695) (lf 14563877013) (lf 14563877013)) (lf 4094124077) (lf 53332689952801) (lf 3391797)) (node (lf 88521223381137) (lf 117111747322053) (lf 136905372803301) (lf 3539313))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 132506252353741) (lf 16712130791)) (node (node (lf 12013723795) (lf 117660629778496) (lf 12013723795) (lf 12013723795)) (lf 12282388643) (lf 9150593986187843240136) (lf 3514795)) (node (node (lf 15944730714125) (lf 16913186902) (lf 15944730714125) (lf 15944730714125)) (lf 864795044787617948) (lf 15504023779) (lf 3375425)) (node (lf 11476967587) (lf 127008023060679) (lf 15906726059) (lf 11275395112))) (node (node (node (lf 110511187435657) (lf 105564659515436) (lf 110511187435657) (lf 110511187435657)) (lf 103915460010125) (lf 119311307530437) (lf 16980599003)) (node (node (lf 117108257235077) (lf 1867843) (lf 117108257235077) (lf 117108257235077)) (lf 12819292311) (lf 1810525) (lf 3375385)) (node (lf 2214846491) (lf 4228309039) (lf 1044961022799544484) (lf 3244363)) (node (lf 125905424130211) (lf 7969930299079227113608) (lf 132507057823917) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 1540279456911376406) (lf 1153060609606910140)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 136352328122520) (lf 139103053717709) (lf 3260711)) (node (lf 35736342749213) (lf 17248559295) (lf 9076843046387410583718) (lf 3490145)) (node (lf 56628540203047) (lf 1925339) (lf 7449960495) (lf 105563317338136)))) (node (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 11342766245) (lf 1695943) (lf 9445818463007429755056)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 123709622509721) (lf 1157561459784024256)) (node (node (lf 32437539397651) (lf 14363033686) (lf 32437539397651) (lf 32437539397651)) (lf 4362575901) (lf 12986944728738332016672) (lf 3359031)) (node (lf 123705863938193) (lf 125907571875973) (lf 136904835899561) (lf 3219847))) (node (node (node (lf 1630343) (lf 11274936360) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 8855446076609906966728) (lf 16577781943)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 837769598262853778) (lf 6376087579) (lf 3162383)) (node (node (lf 103914386186389) (lf 16644833376) (lf 103914386186389) (lf 103914386186389)) (lf 1564735) (lf 15504007331) (lf 3506497)) (node (lf 12013854883) (lf 1646665) (lf 9224444023324234498218) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 13892943916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 121510599237829) (lf 1135045110511911098)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 12953510041) (lf 123709890978005) (lf 3490073)) (node (lf 6375596055) (lf 106115691405471) (lf 61029942616103) (lf 3424599)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 139104127590605) (lf 15436144742))) (node (node (node (lf 1433745) (lf 14228570166) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 9076798002144061571270) (lf 7449862207)) (node (node (lf 7896026205551422750854) (lf 1736783) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 138001528610971) (lf 9298167940976811278492) (lf 3408169)) (node (lf 53328528777241) (lf 17248559281) (lf 62129454243913) (lf 3424615)) (node (lf 100616656707747) (lf 14027432133) (lf 131407411994799) (lf 10201194520))))) (node (node (node (node (node (lf 1204357) (lf 15302066200) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 1695903) (lf 131953610063926) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 9076798001593970114710) (lf 210014103650366)) (node (node (lf 10330573015638421454868) (lf 15034081376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9224227824150619963546) (lf 6510338079) (lf 3244331)) (node (lf 53328528744465) (lf 581699) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 13221601413) (lf 15302098972) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 62128917192781) (lf 2056419)) (node (node (lf 1543675923) (lf 16912957498) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 123709622493337) (lf 3285391)) (node (node (lf 120407060603027) (lf 2031828) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 141302345441489) (lf 3522871)) (node (lf 8265006124671624741008) (lf 8412634141899923931268) (lf 136904835670185) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 15302197288) (lf 22541666230281) (lf 22541666230281)) (lf 59926672416805) (lf 14698586323) (lf 16712130777)) (node (node (lf 1946329093) (lf 647235) (lf 1946329093) (lf 1946329093)) (lf 34638307581975) (lf 14832853147) (lf 3326223)) (node (node (lf 121508719730837) (lf 2064612) (lf 121508719730837) (lf 121508719730837)) (lf 4362592311) (lf 130307497681061) (lf 3375433)) (node (lf 24741763391523) (lf 99135754527523827993837576) (lf 139104396091627) (lf 13422878792))) (node (node (node (lf 42334217805837) (lf 126455380754476) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 990910679573217428) (lf 139105067180221)) (node (node (lf 47832447000599) (lf 2064579) (lf 47832447000599) (lf 47832447000599)) (lf 12953395353) (lf 139103053766813) (lf 3391773)) (node (lf 14966595743) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3490139)) (node (lf 1368103) (lf 1679555) (lf 9298240007368015970476) (lf 2064391)))) (node (node (node (node (lf 1335431) (lf 16912678936) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 8707854109071898083468) (lf 13577312604388730732592)) (node (node (lf 2214731785) (lf 12482797626) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 48934106505241) (lf 141304224686305)) (node (node (lf 10268893333) (lf 15436734566) (lf 10268893333) (lf 10268893333)) (lf 4362575931) (lf 1004422578034032798) (lf 3522861)) (node (lf 106113677910173) (lf 1859779) (lf 132506789404873) (lf 3457393))) (node (node (node (lf 73735) (lf 16912711708) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 62128917192721) (lf 1859763)) (node (node (lf 12013707411) (lf 12885549120) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 136904298930377) (lf 3350935)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472877) (lf 9445746397716005126304) (lf 3506491)) (node (lf 2886000675) (lf 56630687899719) (lf 7449960491) (lf 10200743943))) (node (node (node (lf 92919001325701) (lf 16912810024) (lf 92919001325701) (lf 92919001325701)) (lf 103915460059301) (lf 14698569875) (lf 16712016089)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036613654) (lf 14698569883) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 16644964464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228341815) (lf 130307497435301) (lf 3490121)) (node (lf 2751766533) (lf 110514274869385) (lf 139104127639725) (lf 1736711))) (node (node (node (lf 95118293049477) (lf 102266795671606) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1761367) (lf 141304224522429)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105565331456152) (lf 139103322218701) (lf 3522851)) (node (lf 14966579351) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3408225)) (node (lf 56628003282983) (lf 1925327) (lf 62129856897071) (lf 94568200896536)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940888539839889416) (lf 778319) (lf 9445818464107210014896)) (node (node (lf 11879456909) (lf 13893058618) (lf 11879456909) (lf 11879456909)) (lf 62126769446953) (lf 136903762043093) (lf 141303956250817)) (node (node (lf 7969714099905612644488) (lf 2031823) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124061) (lf 12986944728738600517712) (lf 3473717)) (node (lf 106113677893785) (lf 125907840344261) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 132505178579089) (lf 16712130775)) (node (node (lf 12013756563) (lf 123158187999296) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 8265118743802991411352) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 15302656096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135012671898730668) (lf 15772459235) (lf 3408193)) (node (lf 12013838499) (lf 7896134315035445444742) (lf 16846282987) (lf 11543085063))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (lf 130304812884133) (lf 121510330785989) (lf 16980598971)) (node (node (lf 117108525670533) (lf 1867971) (lf 117108525670533) (lf 117108525670533)) (lf 12282290327) (lf 53332555816989) (lf 3408153)) (node (lf 4228128799) (lf 4228309023) (lf 1062975421309026468) (lf 3260747)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 139104396091597) (lf 15033171975))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 12617996333166656798742) (lf 1153060609606779068)) (node (node (lf 118209782210711) (lf 131954818023496) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371881812010) (lf 121510330736797) (lf 3309863)) (node (lf 53330676293663) (lf 141300197744801) (lf 9076870068535266164902) (lf 3514795)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 7449927727) (lf 10201096216)))) (node (node (node (node (lf 10000343173) (lf 13892812828) (lf 10000343173) (lf 10000343173)) (lf 11879653541) (lf 1827023) (lf 2056439)) (node (node (lf 11879587985) (lf 15302344762) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 136903762043081) (lf 3162371)) (node (node (lf 50031738724379) (lf 15034122336) (lf 50031738724379) (lf 50031738724379)) (lf 35738221912093) (lf 12986944727638820388896) (lf 3408183)) (node (lf 123708011454621) (lf 125908377247941) (lf 128108474212521) (lf 3416479))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 8265082710607389065360) (lf 16577650871)) (node (node (lf 1677893651) (lf 16644571200) (lf 1677893651) (lf 1677893651)) (lf 4093943829) (lf 1558297154291458074) (lf 3211535)) (node (node (lf 121506572230805) (lf 16913268832) (lf 121506572230805) (lf 121506572230805)) (lf 35738356244535) (lf 15772442787) (lf 3522881)) (node (lf 15235080355) (lf 44535120453641) (lf 1941613) (lf 12482723847))) (node (node (node (lf 7379454313395251101828) (lf 14228488236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707655931444491223180) (lf 121510599237781) (lf 141304224768237)) (node (node (lf 30238247673875) (lf 16107724912) (lf 30238247673875) (lf 30238247673875)) (lf 16711688375) (lf 139103322218715) (lf 3522841)) (node (lf 6375858207) (lf 105015911309487) (lf 61029808136231) (lf 3473751)) (node (lf 125905692565637) (lf 647245) (lf 139104127590573) (lf 16107044871))) (node (node (node (lf 1695889) (lf 117659958689846) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 25636487262)) (node (node (lf 1253401) (lf 1736911) (lf 1253401) (lf 1253401)) (lf 138001260044443) (lf 1826911) (lf 3424553)) (node (lf 35736342732817) (lf 17248559265) (lf 62129454243881) (lf 3457383)) (node (lf 127004935774371) (lf 14832771277) (lf 1080995317913600174) (lf 13892780056))))) (node (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 1695919) (lf 16644489270) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 1777753) (lf 141304224751857)) (node (node (lf 10330573011789929414664) (lf 1867855) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9224218816401005428890) (lf 123710025195735) (lf 3309867)) (node (lf 53330676293657) (lf 1614019) (lf 128108608659657) (lf 3375473))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 62128917192777) (lf 2056403)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 136903762026697) (lf 3293443)) (node (node (lf 120409073885339) (lf 2064596) (lf 120409073885339) (lf 120409073885339)) (lf 103916399599773) (lf 9445746397716005191888) (lf 3359035)) (node (lf 1335331) (lf 8412670170696942895236) (lf 8855486620552901755048) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 90671650296583557193433100) (lf 14295916691) (lf 141303956185305)) (node (node (lf 10182728842672787832836) (lf 1736771) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 170428463505446) (lf 14967070931) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 131956831289446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592303) (lf 130307766132933) (lf 3408201)) (node (lf 2751766563) (lf 99135754527527676485877768) (lf 132507057873069) (lf 647175))) (node (node (node (lf 9887797112474236461060) (lf 131952938975276) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 972894631594852500) (lf 139105067049149)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 16711688361) (lf 123709890928845) (lf 3522845)) (node (lf 10671579287) (lf 1441187619047702576) (lf 128108608643271) (lf 3277149)) (node (lf 30239321546787) (lf 1794253) (lf 1957999) (lf 2064519)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 57727112241161) (lf 1695823) (lf 141303419363565)) (node (node (lf 82209907429036952849055752) (lf 13087752250) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 53332287234073) (lf 141304224686273)) (node (node (lf 10805780629) (lf 16107044943) (lf 10805780629) (lf 10805780629)) (lf 35738222026797) (lf 1843297) (lf 3178801)) (node (lf 123705863954589) (lf 1613893) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 188423) (lf 94569274638376) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 1728691)) (node (node (lf 14161191059) (lf 13893107776) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 136904298930329) (lf 3416479)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 9445746397715736690848) (lf 3522875)) (node (lf 1306066984232058915) (lf 98530627489893313900199942) (lf 16040960235) (lf 10201653272))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 8043744303020015894674) (lf 1153058410315186392)) (node (node (lf 86321931657349) (lf 15033172035) (lf 86321931657349) (lf 86321931657349)) (lf 12282388647) (lf 16846119067) (lf 3227927)) (node (node (lf 8117414155484147122316) (lf 16913399920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228341807) (lf 1062977070778040516) (lf 3539273)) (node (lf 3020201989) (lf 128107668971721) (lf 139104396091621) (lf 1736839))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 1540282755513507910) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 136352328237224) (lf 123709890863261) (lf 3211559)) (node (lf 14966841503) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3440993)) (node (lf 56628540153895) (lf 1794243) (lf 7584210991) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 909391) (lf 8892402629997261095088)) (node (node (lf 10805715081) (lf 14228602938) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 119311441764505) (lf 141303956119745)) (node (node (lf 1269787) (lf 2064463) (lf 1269787) (lf 1269787)) (lf 33539064438813) (lf 12986944728738600517664) (lf 3506485)) (node (lf 123705863938201) (lf 125908377215173) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 132506252353737) (lf 16712130743)) (node (node (lf 14161240211) (lf 15302393920) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 9150593986187843141784) (lf 3383707)) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (lf 1135012671898730652) (lf 15369789603) (lf 3440961)) (node (lf 15235063971) (lf 8486430125394151096454) (lf 16040943787) (lf 11543830572))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (lf 130303739076749) (lf 121510330785941) (lf 16846250171)) (node (node (lf 702645114753925252) (lf 15435874371) (lf 702645114753925252) (lf 702645114753925252)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3424537)) (node (lf 6375612447) (lf 106115691405495) (lf 1062977070777794724) (lf 3178833)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 139104396091565) (lf 15033491552))) (node (node (node (lf 1187975) (lf 12214460470) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 1540282755446259734) (lf 1139548160517701820)) (node (node (lf 6715326495144419672198) (lf 16644636744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414164371881811994) (lf 139103053717661) (lf 3326247)) (node (lf 18143888220177) (lf 12953559217) (lf 9076870067985174806694) (lf 3539297)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 110620845065368920025317422) (lf 13087473688)))) (node (node (node (node (lf 11074084997) (lf 14228357148) (lf 11074084997) (lf 11074084997)) (lf 11342749833) (lf 1958095) (lf 2023651)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 136903762043033) (lf 3195139)) (node (node (lf 10404368998033204142098) (lf 1867988) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094009373) (lf 141302345490653) (lf 3424567)) (node (lf 106113677861009) (lf 117111747289221) (lf 136905372803273) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 14228455464) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 8855378520966094717072) (lf 1117028512710705334)) (node (node (lf 1946329107) (lf 16913006656) (lf 1946329107) (lf 1946329107)) (lf 499733) (lf 14967087323) (lf 3244303)) (node (node (lf 121506572230797) (lf 15436906598) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3547567)) (node (lf 15235113123) (lf 99135754527527676485877828) (lf 62129722712109) (lf 12483354682))) (node (node (node (lf 7379454317793297612932) (lf 117659287601196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488486540) (lf 119311307415701) (lf 141304224768221)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 12282306713) (lf 123709890977949) (lf 3195163)) (node (lf 10805829787) (lf 105015911309471) (lf 1612349146718330950) (lf 3490135)) (node (lf 774711505958748292) (lf 876635) (lf 130307497500845) (lf 16107233392))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 9076798002144061571222) (lf 25636487230)) (node (node (lf 18143619768329) (lf 14362001487) (lf 18143619768329) (lf 18143619768329)) (lf 7010609527555859234970) (lf 53332690034775) (lf 3457321)) (node (lf 53328528777233) (lf 141300197630113) (lf 57731273269289) (lf 3506535)) (node (lf 127005338443943) (lf 15906513101) (lf 1080995317645164718) (lf 14228324376))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123c5404a77891e29da36ec7970dad1ad635a86dc8d7b1af403a4a9585821c3c3a34a938daa042a547c627151d2a463138463022611a2547c53107f6118a4adc16b02591ade35b80e512b52a362c7864e951701bc13046b18d621bfa544c3ff07fa19e237ec7970df92a1e2c1855092db08641b6896d0df92a16213818707920db4541c96d0e912a06213851c8ea70c4454043e18ea60f82540c17906d129fe0c382950096086408586ff0f1e1b6253bc17b14ed29f60ec855094f712b453cc5990c9d29de025810a94eb0cb4345867894e716242a84755873a1552187c30f06cd1a961f086a50ea91b6e3ba86da92c7189429a89630ce129c64b686d694df0ca411b8260949b14cc2c48a4c94db160421383c694d714cc31c83b30b0e15ca520c6330b1e2902534c1ef058d299e0178031059529962c2856e92e70c644b94a638c620c242228167025528660f7857f0429285e50b86730802286252ec4e114b9298627484a308d5297e2f585030c1611bc3c387598f421d62365c0ab0d3b131409540c78002031c34e87990d952976222846894b714cc1cb85870aa529660ed83a10aa5295e2e2861294ab17e429c856c94a7141c224847a94a30d141b34a4f888a118a526c1d30aa11e7e3cf87a10e21292e2e18a498a6a153a523c0d308cd29162f585030d05290e3cd869e84eb16bc2fe827b04ea0c0250bc6790cea17142ea8a1694830ecc501862b0ae528fe2f5857d12b128f60b584cb0a1128ee1a682c8947328bc0448a3782420d7c1814a2f845e28ba51ac4370a5d28ce1cb854e946317ac3024a2f86ba0c02516c9e306dd28ae4368313109d28a645b85cf1175289e1198306944b0344511c4f7088611921adc35906b5288628186809423057c181830702c6284250fc32b0ce9287625480d10229286e2cf864e9433194450bc65307e9285627b832f0ce9272618c830d10a11de64e4877894270c644354a1184e60222507c5eb0ac12836299854e941717742a846e58f3a1b92504c5cf0aa1068e293853102ca068a503c403080219c2502c9ef07ae0f641ca844094070ecc31c848094030cec18449fb8c6618d41dc49eb93f627aa4ffc61f0aa127f630e830285370e5c2a941f983a20a6c0fc822493f70f641eb8393088127e600a89f7870e0e241eb435b86b602224fac26d02c602224f9c6330add27c6358871493df106420d83d88dcf1ad437349ed8bae19ca368c44508c91aa635486d093d70f641eb83fb0751275e315853713ae119a36fc6cd0f361b7a385c79d0e1527a6174884a93cf19544f2c5dd0ce5278e160870f0e69278631585529193232400a49df886e0f624eec2eb05ca22f24edc7cf11fa02224ecc4b1095224924ebc0cb0029223e44787bf002927562cd88f68ab7156c33f46f38f061bca4cac99506cd274e31985850c9d27464cf876a8d671c8c359875f139f140c23849cd92de1be24c8c9910da5272e27e87258e4a11c435a876093931e843c349c7869a1a024e2c1050e371c6c3d086d28ea301d41f086bd0f361d424dfc9bf0e35270e31584530aa527064b882c8937f1adc3998368937b13ac23249bb8b26193a4dcc4a3136526de32a89b589ee19d24d9c4e908c926c60f78973868a25cc1b349af8e761dce3ba8772935b191c2a584668e271c4c47c49ab888612024d4c34506d1269e303867d134b267c3c349958cfe25fe4bf879e8e7b1cf44ca86808ef71e5c3bd49a38d6a1c924d0c59b0aa1267e3d0879e933b1dec3cb87a49337195431849998a6616242b7499782ce02c407b49918a06263e35b875908e12616281851692cf05e41b7471391d2230c47b88f111d61a1c344868b0c92192c32088f511de22ac4c2898f10ea0b8c17087f91072061c14a89670cd217242ee85db10b20fd418c81cb088a0dbc23287350d5f02ec35787130581259e3e288e91186264431585350a6e14cc4b388f30cee118c23285eb061600a41ce836f002a0fd439980ab0d6e13443cf84fd0cf926463e288e9118615442a7802b073a26443188443088e111422a88ed002a0fd433b850303660c2c2dd836f0bce1cf433e89958d6a1eaa4c8c1b5056a00524c2c6250ca2194c4c2498f868a23ac47888f713221fe41758839052a265435b873306da0d9c0c0830b0632263a4cac71b0f3e0b1c33f81e503de179c47989938a6615ba4c8c8eb068a061c4c887330d6e1c6c3cf82c90d02036c07284fd11da110c23f499186da0da4147830b0636263e42c881b0bba263627b867693170d140728681059226263d2871f8f2e1c7a4c2c65d130a0fd24c3c7a50eb71e5c3ad4985873a153a4c1c4450c6126060c3836c92ff1e8439947198d6a1c624bec44308f51b56389879d0da91b16065844708c9098e03582628d5b1d0c03a86ad0d8925ee035808892f3164c2e9855092ef113431849758f421de21b2c28903de0d944b9c2c712e31ccc4b7c7a10e3525b63cb873692d7000403a869f0f361af2351c0010d431a8c35049698d6a1cf24b3c4e109e60fd24b2c0db0591258e26e84ed07e9258600083e10d421e543a9495f89d219c24aec127060d256e38d82c88e1f1e7438942f98d761e64387419b864e0be412f418f8336063c04443f187e200524acc1ef0ac1109621284d70a39255e1cb846292ab228c434894d061e0cf44a9c28f06cd) (q (ReplayFast.packedGroup 6 0x2b1a581c91516122c0a58fc5010a0a1d4258ec04b0b020862577c8fd065a2c24577473f80121cfa58dc0110ec52c66009801100121df258bc7030e9d2c560f585ef16270b1c4c4867e9623126432749a9902a1c3c0bc873513512bf644a8afc961f163c586c49d0c9d2a1602582950b022a1257ecb0915f92c2e000870704592c2633a86790ca2194c2f08008960f18cc546473f8022004c39f4b0585860bb2187c289061d2c0e33a86790ca2194c2f08ac6960329a44e6821295ff004c008879495fb19d433c86510ca6178457dc0130022223a57cc01300221d9257bc36305d92bd6025848f14d92bbe33a86790ca2194c2f087cb80261f2a572c0e514dd2b1e00980110f1d2b16345868911692a86114896a94ff1c8c3a6847294df041c369896f147529063068a398dfa1e2a508c4fd0d0128163198635125927f62c285330aa61544201805c93ef08ac17a49eb94e2042a472c6330d0e23862c5864e91bb036c0f28a4081f7059c05880fa91b30c9c035825891ab189c23248d182220892131c32704c523361198aeb0025232615c8ae50021230e32c84d082531964094850709a122a623e847f0c720ec2439c5350c61215e15c82b707dd20de09386591541102640c840904be10142344819880e100c23447df82420d7c17f429d86420a7415287de8fef188c4fe47df86b6022409082fe8fb70adc18347d78c4e119a3e9c62f08d115c62b8861f0ae91f3e47e8233046e00243e5c0110f351f161c384688f87097c12c85c70ba6004c00481e08f6f22bc11b8009115e08cc11b80110ef91ece50289ea8f63123c53f47af864e28e23cec07f142100563ef80148f331f5c3cc47978fce1e5a3cac7af0f291e3e3f1878e8f1b1eec3c6477d8f821df23cdc7cf11911dd63e987748ed31f6c3b447658f621d923b1c7d90ec51d7e3d9875e8e7f1edc39f47318f8a1cc21fac65314dd0ee63e583f4871300ec1c443a388360e8a1dbc41b07710ed620d83b48763106c1db438588260e121d7c413075d0e161c283b0875f0e141d743f58f860fd2009c01307e9002600483f4802300441fa401591ba00523ccc8d100291e5e47280148f2b1fdc00a478f91c200523c6c87300291df645480148eeb233400a476991b200523b2c81900291d8e46a80148ebf20dc00a473f90ae0052398c8c300290fbe1f7801487130e2400a438b871600521f2c3e500290e1e1c38014871b0e3400a46ab8e621aaa37bc7310ded01d63b4807480031da400046f18f2a1bc2367c7950d9d1a7e3cd869e8d771e6435d41af8e7e06ba381c73f0e051c3639f870c8e931e5c3a446c78f3a1b1a361c79d0d851ca63ce8728897b1dd425e46bf8eea1afa3a6c7750ebd1d2e3ba874c811f1e3c04746ed8f1e1e32375c78f0ef91b263c7874a897b1d9425e46c78ec612f20d7c6ed035d1b0e37581ae811f1b1c04746bf8d92023a03ac6c300e91aee35d80748d4f1afc03a40018d4e0002355c6ab000127ae4fb89ea958714cc5774ab7958a2b1a53fc58114fd27c601789f094730ac451c4a17870e285a13ac41f04e928460428a1093af0e344eb4a8f89ce2a3a4b1c38d12c52a861ab8ac294df11145504a41893a2902517c5cd14dd17de1588a2e83ef00c40fb41f5806207d2218c41108610e4620b85f687070e0c1c843b180660ec21d7c033075d10be208842e81db00bc07640eb805e03aa4fdc41f156d0c1620c830487470e244fd405d870e0e8a01ac03500b9016601a805880b700d402d443f883210fa21ec4190879110620c84408877106421d40f9806e03e207dc03701f503de01b80f6841300e410442078072081a284c41d0a11113e1c5844e874b0e1c1d243a7870e0e9a2fec41f0bf917fe20f85fe8a7f0e3429f450d883a1432285c41d0a150ee61c483b8876b0e241da4601883e18021dbc389076d017e01a805e8d9704f43654a3d883a28f24cbc037132d2bce31c83b30ad9290e07284708c5318a403a46cd81d6000452186cc83ff07fc13e4af181ca226234fc69f00012bbe31d86308f4307bc10a472f8e7e1cba393c7a10e4d27d604e89f4853f0aa414f808895db08cc1804aeb8cae0c02370c23503811a8608f80010d421b82204c4070812097a574c2b1064e2b92573c2b115cb195c11b830095c7174c2ab4ae1837618c2374c6e900e92b7e2f385768dd31aec3cc86e895bb18e44cc4adb8ba62b660ec85568f07107420c852e890707bc2f5856488fb11f431084828d8318e41d984828c531e0c360430587fa110217fc3050c520bfa262c4c3098a0c0a56bc89b0a062262567c33b0d012b1e5638ace87530e1c1d44ad5871e155a569c0ef08fd2b46078847e959f186430d84070b5e0fd2566c5e70cfd2b2e26084bf08f52b260e58844958f0e1c1c483d0958b107c20c861895870ac41918302958300f410a4abf8a6615b255ec5950a9d2aee06d847e9573036c27e847e956f14cc29a8600956b076c2a84ab383a208cc12c4ab18466070227fc4ff08dd064e035819302a12abe25885a500ae0f6a556c57b075a0efc23787590e892aae30e8aa98baa19c2553c5bd0ced2a9627b84649547110c2498464954313842684a9f89d6128423549f181c203744b546ff93e21bfa54ec0e505912a6e2bf83ad0ac52a66152829d01110be617c80748daf1b5c3cb876f152f) (ReplayFast.packedGroup 6 0x22441ce83a1071e229445188950f7e309457d86510a6a2a543108443088e115444c83b5070e19c4344868715ae226c4508489084e2ab444f8585168e06c42b94a95912a26b41ce8afb0a6a22943288c25072e224445187bf13722a542a88b470af2164c2cd889f076222844198c1909a6116c27b88151822222c34582dd0ce621b419681ef10a2072c14582130df225d42f589589823226c213829503020c6c1b787330e76267c3b98c110a3a146424484fd08f6226260ccc2908c92a5645188a5137222544d6839d15f619446128a9509ee11943258670952b152c0e1889b112a0e7457d8535114a194461283971122205454a84ab08b61fc45bf867101821a2c343888b066622843d881d910652a560e1889b114a2a543458687111622840c0831b183220cc0ec8851051e28b406082eb0fe1306644d84270b020a541b787330e6e1ce44cf86fd0dda3044109860b03ca179c2f5856f113d2a5644d88a513a6193c339889f0c6e18d41858ad710da226424483ad08de1d8438c82c101821fc417482eb1116306441949ad914a228c44a8a6114ba226c6128c270aaa153c0e185790b0a164c2cd8599113e22844198891185613cc27b8afb102a19446178467135a121c25584950ce61fc444c830b009603041d68a9514d930be21387bf0886111c44c8489075a30b4428828b14bd30b60ea81dd07e130ae234846b0c4e30a63238670984f297444a862b0a6a30542344c25912a17242ed8afa984707bc610c3ad17b1307e2998572983b036c60dc4fd115130661a28be8982f18bc2324c1589e62bea521c89915ae290a504c5971411304e2548466982318dc31a886d15ae0d143404c0f86120c04191812a82eb05d41b44c0d86d61834605c6ed0e71302631a849512f927ae0618a2d06de005c4f54c0584e23012576c2b715d9301e15c8123060530160dc823e98071a4c327858b0b3e0ec2600c34505912ffe4bf8b8a877b1ccc39b873912ea1b74376855f02160ef43054bfd83de0d141b685610dd61ce251fc4fd02e214aa507c975141d0ebe4ba8a3e83db15842af81ed075d1ab636d8773020a2ae428b43af8d5a0eba5fdc4eb01a211925fcc1ef14d215945fbc6eb0e412fd62318bf388ca2fc601483a497df139c219853097db18f407889aa97d708f40e040e385660ad41c340df81c6037c4b54be98afe07bc2b18781134629a25f3c3970aa62f96315846697c71b743b74be18afe0eb41e384210c26179c2af4bdf8a0619f25b1c759133e11bc5b1867c97bb18cc2b9856d04f309e41034b118c6a2c425edc693086e12b42984bd994fe0b2a5ebc74d0e452e66208841317322ca41e34967852a259a5eac34d131328844c48a9c97a70d345e8ca6913122caa1a0c34106d2054c17b434b81c20d2a5e7c11702950a16142834706cd16362c68bcd8c7614ec101856e8a5313f42944bcb8bce080c2bb4bc9869a19fa5e3c29303060dba5e2ca670f712f0e147882e978307140f38212977f2dbc0844bbd8a6e15520d4c2190352085a5cecb9d0add2dbe5b7821686970d2c1644bbb9232004c00480110f2d2ee60c38368976f0d0c14a830d06cd1f2e47e87ca95ff194c32887fd00122bfa5dac5cf0ce12ece328865316312ec6328865316372eac58d4baf9632175445d4bad8bae17845d44bab8b9e176c5d4c9110026002400880149637250448485d50026002458d4b978bae2e5a5d3c8670b9e218a5d2c8290b9e20925d1c28b052a214a5d0c35506a61af25cfc0450306042a57fc7fd0ca2194c57f4b9d83ca070c109431186222e6e0c083689733104420b860a972f17744a04b9587160e3431846ef8d3e1bba59ec6390b0e2cf219fc285067e0d9a5c9c5dd0ced0d460ad835082af05540ab86809723105c20a867c971f14141a8434f869e17bc33f4b8d907a2e32379c5e70add0cf619e83690e6625bc393899f14760b1c17a82f717161a0433f80dd01c209ac0d684bb023e07d437986e2971b002400980110ebd2e2e1a18b2a97130b744444b878dda1c525c2c5eb0cf9144e30585130d050d461a88680957b0e5455e4b83872a161c2a749a78afa17ac4d34acd959a15ba5c0c11709fa13425bfc6510b9219da5bec32f103d2dee1a1830e8f9700243e54b7986861d4a5bbc42d0a352dd6597891e96e70b744404b7185ba220a5b7c1e501b60b5a5b6c2dd10e92c664578b1895f3002457c4b6b8396218a5b4c6ff04312d9e1988afc96cb072c58e4b49969212025b1c3ab0bce15b25b0c733133e1a0a5afc9c910a22d760e58a2c96b70d1c1a486a696b322542ee86770c4a1944329854f0aa22bec0e183950f6222425abc593123d2d563998b53933e2d461a18a20969f061c0bc8822969b21e4009800900221e32587c635161d2d2e3ac86d2969303d4284847a968f14cc2c28550968b1614299849d076629ac2b6803905aa08141018a030bfa112c1f885af0736153a5a1ca2110f92d062b68573167f09e42fe4b3d876614cc535856d04f217f410385af0362154259dc32f02a12ce633e8987930e11ba59bc5bd0bce181a59ac34316670d9c598c97f16552cbe299858514152cb62148423163d2cae2f5867e96531d243c54b2783ca0852592c49d14f1008e011815095f7002457d4b23922a19e42e285d5158e194c33a4b21865a175c33c4ac78012))) (q (q (ReplayFast.packedGroup 6 0x19ca447c63516192236165871b020d1efe1458b1c8dff1bfc58e450d8a4e059428647bd852a26c237dc5990a9d150e45188a5112e227444a86fb0c4a18ac2a085350a863054338864708c51bee44e8897114a228c5b387f11672228461e87bd135220cc4d686fb0386072c61a88510bba15540148459111e02b431846fb913a228c44a85850f7e16641d88891112e229459c88a1135220cc4d686fb10a217744468a3515ae0cb419884d308ae13a422e888b18222052446c8a3113a22542cc8891114a2ce44508b670fe226a441989ad01761a243458afb11351bee451889d112a16644488897114a26a44198b670fe22ce445089ad01760a2c58e86fb0e1e0b041858319111a2d7a44ac89d112e22944518b670fe22ce44508c3d0f7a26a441989ad112a30942ee84450ca621440e5828b113218c4056888f0742009c2a94899913a225c45289a910662d9c3f88b391142228c29989f3113e121c24a84a3094e226444d8891075a012c58e8b1714d9225644e8897114a2ce44508b670fe2228c3de89a9106626b405d8a4314be070c0ef88950a6a27cc60a84a3094e29d444d889115f71ec44454895935a1ef444b889d1486223c05680af114a228c5b387f11672228461e88950a9e18c41ce86530ca22bea59ccb670fe2228c59c88910b3e229444b889d094e0e5c2e789f30a9d2ce65b38b390fe12d9e3de89ad112e034c065888e9673225c4d488330096228c3de89ad0176229444e86870b26173c51a830b1486223c066881514be070c0ef82c1065a1c5c44586db02f229dc085889b091a2c4444c4a5f913a229445189ad0aa2155c22f89f294870e8401385568f7b228c45287bd0c92290a33dc48f0cf5290e44b8a4311421ef42bc800f135220cc4d687bf113a14dc2c28599113e22445af8b6715ae115c23084e90cce30542aa889b185a06d44288631051618d452f848911312b5e2cc88910b0a227c3388627186a17ac2a58463090e1254251889915ae0eb459c4b678f7a22742cc8891000e003c4d48833135a02ec3378547184a1774222885108c6072c25584a30fe2035c44d87b1065e222a5afca350a92172461a8c150ce9290e3de8593113928d633986790ca230523dec9ad112a1ef43f888a3146a225c06888a5113a14dc52188a10d0e30bc2e7833303aa1542521c7bd0fe226b444b889d146a222c0688815063626a441988a309560a54171886d1486274c44f8b598bd62cbe1a2899494871ef43f888a3146a222c44b89ad01a220544d48833114a0b8c4368295113a02ec344889b03022ff45af889f03aa2cba51ac7bd0fe20ba445147bd8f7a228a449c6b514ed1ef64528a35114230f407e89ad0f7a224c4458a430d12226c5b38187135220cc14a80fd000e003c4d680bb01ae2d7c27b889d06622d6233dc187052a012c213858102161b6436e86ed0e6e1dbc305836d0cf6146a5b3c0fd000e003c06c89ac948730f43278495112d224e003800f0d16193c24a80d8911b1a2c44547bd913228d44508c37034e26a441989ad01761ef44468893148621b45b386890d16226c56b888b030e0a545a58bcd0cfa1eac4b486b506da042c5cf8347007e037a5e6c5e70bd62f3444f4b4b88e22d2c0824b6781fa28d44508c3d000e003c4d48833135a02ec32782dd01ae036444584f709460a545b3889b030e2d7a521c89901ca28d44508c3d186e03f4003800f135220cc4d687bf1846227c29d8a430e460b24165834503ca222c2b9868b076a193c25380d89487226407289a9106626b405d86db0e9a041c521804b0d12224461fc4ad0c9d30f64d488330c6e18cc31a886d113e226461dc0e5184715f40f785eb05962fdc2b04a3581fa001c00789ad01b228d445289ad08be227429b85cf0a9d28d661b80fd135230ec4368c3d135220cc4d680bb0c6618d444f889903de03941658c230e46224436d874d020a11c4521817109fa1a4c51a4c3d8c9e1a541764c3b8c6e193c34388a4986f30dc448848701fa001c00789ad112e035c452889d09ee14dc1cb89570a9e11146124c398d122c4261bc48f091a228c44d889916221a2445249a99352228a61ac8950ca61944612875515f526a64d4859b113926a644e89ad01760bac17082e70fe221b444588a5112e26a4299889f13e6121c24a84a3094e226444d889101ca0eb40c38aad820a2d2c23949f38a6a30544d6861f0c4a27cc4508533113e14dc31587bf0c9e255c231868911220ec41c7802911360e3424780a909022ab260ac89509c230524f9c687176a117432749a9912e0b9c44582e110da0bac3f889ad017629644f981c303b2074c4e4888f058203344d449f3914a0b9c44582e110da154450485dd114221444e4828f068a25cc4ca81e50bce17ac4f9889e986705ec08249ad935a225a618c99f14412fa61d68be8985f173c3398a17185718942a7497194d225c41b64bfd8afa0a542f58bfc94bf109c31a8899075a297a614c4e90d1219d24d6c9ad11392a162478a84984f1b243b84c19852a2c7254acc0b06dd26b645187bf114a26b41c783970742224454a844509c2194c4dc8465090e12ac24a87f111320ed460c889f155a22843438bb4955b226444d842715ae2ab260cc8a50ca61efc31985330b0a15cc31881e50376038c15d886d016a03944e5c4d113960b2a54ac9ad072e) (ReplayFast.packedGroup 6 0xcc42ee86530ced289e19381270cb2215c5134d31894e255a697c65516fe19dc2ed8b4c830b061402281089a5b195c1acc35904760c023edc6570fb534ae230854e9a530ae43c64aeb8cb2049c18141998b662baa034c19900d20542693c67318fe13942e28b4c9a4b17143394ad388962b4a691c3451101348639e8bb8968b2d1448f4d1f839a071c35146e98ba2170c5dd418b8dd2062a558c2b70a76074455842cd82121c6c1664d1d888625f461e816d199a001407b4d1b9a32164c4a24d198c6a193a68bc097044934560f286f29a27049c0a74d1182de1422687c2370b8e17e42dd48c3824e230a686c62b0a9d2f965f2854e99c328cc1cb84a917c933562708670936318cc4d84b29852e2ca2546c5d11519300e1d18c029367110c4d94beb8a7a2faa622c41b083e15c21dec57b07792d1631d8b449653160459449c18a062702596c41516590e9e62283a68bdf105c2f741eb806207aa06fc02f01bd2c7e20a8b1e8f6727bc3d94cb58c56338253ec58314f92d2631e8b48919b0adc466481d8b122072633c59f18cd300e01d8c02950f14cc5434c3f8d2630fa2bac6330ae92fae15b8bea970714cc5c14abd8ba22af2094c44b02511e7603c879c97f712945fd4ca58c6e3292655c63d19a9320665a8caa975b173c6404bab8b9a2eb25d3c5c917552e5e5cb8ba6964b18d45924b218d1e2c8239fc85b0e7d2b1e48a8ac684ef195c13b4bcd80762f321d1c03b07450ede01d83b6876300ec1d849ed8d0e27b2685c7030425342630f85990535341e11b83069a0b0e5c2334d038b9a19ca680c0e5091630ca4dfc9bf058d30860f78c20970f2e1c3064cff89b6139c0094aad875a12345564bfb8c422fea67ec8f119b624aa67dc73706d933e64928443126133de0b784c70a1133d61ac8307036608fa239c3ad0eb211ca679c2b50f1d33c6100863b19cd33be06a878e99db16742a74ceb872e33a62ce8a4899cf162460f4ce58ca21724339425d83b60e842ab4241848209724d8c5330ada2d041f485af13610ed601d83b499c71dcc6204ce188c6119401480a90719337e1978cdd89f219e266dc57b0bd6225266cc53b03fa15ba66bc75908dd335622580f30909334e214851a99a30c9c091814e999f10a41e44ca9947a121230cc61b19521862606c187084e3032665ca590742332c29a84f509c60022666c46708ca10041d24ccb94b20354315846899930c4c43543d5884200f41ea40f9816203e2663c3470bea19fa662c3ff0881330e1a68a20998324f43438938997f249c3438922997b22cc147885e997722c4147885c997322dc1478862996f32dc34a868b129d32de45d8687117d32d63498697117532ce4a38695117132c64588caf8d16249a656c34d16552e86562893c8d7b2e8435e85050d0132ae45a8695127132a62d78600994f1ffc48e848b1235329631e85031261285e2e78a170ce618942aa4167830e324a07cc16701f1328e06884a908d532860618041021526ce24889b2875300841d44c9f85660e2264ec005001e078264dc0c10ffd2be618d88be903b14cc0ed81d3071215ca2dbc81d15f102de15886330a6616142b98b410ada080c32b85af0b6e18c45a3854f061202dc015838a99330a541b34895875a1224281889497eb110c24884e917e9325e48a85c90bb62b1a64ac9150baa17145634c938096123c08542778caa19645dd427384e609dc0e04c91862e0bda644c0131911323e22680ab09a13236008800901ad322e42781cb10613226008800907720aec5ca4c8789aa140428b4c85884e1452641c0f10c7a125c4d54c818b06283263fc4f90baa19da63dc19918f531f62fc85390add31ee0c6808894fb14cc2e98a7c97db0ecc5f64c79888612542324c77830e0dba63ac99f142131ce2fe807b00b525ae4bf8bb883d707ac0f3896a8e4b1c941654c7182da03da637c2a70ba6153c2a8861b03ba0fec02e4c2181ca12346104c6d8ec2268c1654c6b92d21d82634cc3d0a3e1192633c4ad0d2610dc1e883d90042016404b809917b614bc25f8ab698cb1ad43d54c638d02274428b4c618886125431a8c09135630f40b6846518bf12fc2844c5d8d262c42589c5730ada07942f38b1298b7034423548e18c662382628c5eb18a1286e2538a1a98b310841e84c57868e0d243a845ef8bde17a43a84c55933e1a02538c36914e20422629c4270af628c22bac5910ae92ca6024842b18962ca43054c519656313e4ce8564989b14cc5b14c4b8af60eb41e34c498a1e1a6261fc59f187d311e159863b04060b5a622c05d0bb61004621c6770c4a1542620c4270a3527164e282c8987b120423d816d186f02a407b4c358eee1dbc4b48c1106dd269634189a5114530964cf8b2a982b0794147897298231bf436e810b057a08625fec9af0a352f361db849d07612d9e29983e90b9226c65a386b99362153a033c6bb0d72019a5afc5dd03b22d1a59cc44308c52c3629c863095fb13842324afb8732291a56bc9d117bd2a362c9854f07f6186c309826f0c01297e2cf888e946b030453b49f38c36184c13789fa9383122c5dc898f0e6526c6015805c8ef31de430549ad93820db24d4c9af06d91d0635587409147109c2c0860a9143194c2708674913318cc2538a8c90a32bf442847798ef2157a44ac55f0efe1d3423748918ca2)) (q (ReplayFast.packedGroup 6 0x110c458427385ce036432a832b04f60adc3018007001e0edc45980a30b4a06f419183f30a7a08f43ed8631060204842278361094e01ec139821f0f6506f627c86770bb622da06cc2b70c3e188431b80d905ce06f445b81d3081209cc2ed85c906c2179458c40d986560f8c1f683eb115e1a2c4db87ca812f07ec32a832b04f604dc1b180970c6e18d406c8085010e2434482887912020d841a28a4515da1eac42d8969051e0c6452840d9812e18dc310861f06c60adc0de80d903a6102413985db0b920d8400985e582de139446141bd8656195415b87f70602049c11e80130c82101a06cc05f012e18dc06c40978caa0cac15b8603012e19dc27c840912120c8c29e823d0b7606f418044098a6e102204bc097121a17ac32a832b07d6021c04283ed07c60d8c1708b4d06c20d14576885b051e144e18c899487ff074c0e885e284f71a242788674837b09ec2ff4097812e0c8c02f85c905c203661b18863197224fc440831916b1025e02f832b0caa0adc1f3840709f21a2433b85bd0bb6102c20183ff012e18c40de81b7037e0c041838121147a0364325846281b30cec1b180d90762218c65c893f126a23c428983190af6303423d849f100903660068007001e169455780d902a206944fa8d16812f0d8c17082eb0c92192c04b8443076e0f44289c93f19fa24d204bc2b7000e003c06c844f02a2053c3ce81a5147a265c04b847d07b60ec2191c05f0656195415b8007001e004c09384e5060e34f40df898305d603620fdc91900be144c19188bf10d60a3c30189450a6e074c2cd85510aa6100c2f28beb03ca07ec4b988888a27144c29b89448a27246402f82b70c0625140e9859b0aa2154c20185e5047a06643ed8beb04e604840fd82e706c110260e989a0826f180c29d81370c6607f42c88c450ade0b9c170827510d622fc444828f0632179c59742758c6614ec15b86550c620cac32a82b704ea1022260c4ad09320ed2204c53b056e189c33b84c109f2004c11e87db0b7617ec180812106c10f4e2c78af287030a7c2ec825e86e3308447a4261895a163c1ed4139821a311a02fc05b064e00340038a27046604e402f891e84b325bc4cf8c0115721a0212bc26f0bf907e639b878b0a260db209cc00d000e289c193806f03f2233209bc1fd1561016e6a78951064e016c2538139056e08cc313830103f200340038a27026d04f61ed83d30b1e0eda02dc327001a001c5138233056e016c251813d0c4e0c040fc813780be353c4a2405f83aa1f7c130405b9686353c66682b7046600340038a27064e016c06884ab027a18ac3138301060e07e40b4805f026e09b412f82590fbe06c425582570b4e193c174869884db05a44fa826d0112026408a82d301f504de0fc8233064e003455982df12f5017e15b8233064e0c04183816903f200340038a27053e017c3e1405b846600340038a27064e016c46682ff00de048409b829f15661f0a09bc327001a001c513805b119a2bb4312843b168608cc17f80f90c4e048409c81371a9e22fc1c08371081110ee0ea85df0ea9102649e8d2308750dc662383708703353c02d832715da08cc17f8627027200340038a27119a048409b88bf00de09fc2048ab304b202ec0e187b1053b210c14a8938826f2a6420481370c960e0202dcd4f0466003402d829d1aa222fa520cb1d084e29026a8c05b04fe2d0c6a7833b127a10ee21d8733133e28844994b438886125409c443b88760db246cc6031a9a21123efc5cb168510ee0c3880c80b707e466682b7046600340038a27064e016c02f825f04b21f0c2a481b1036e169c12b86270c9a04e212bc63104ea15dc22183b483f308cc0068007144e0c9c15b806f00d6004c1ad853d0fb6195c0b487af06c209cc13d82570b75017e119800d000e289c19382b703a22acc46c806f002614f43ed82730875016e119800d000e289c193805f03a22acc46c806f00b6004c0fc87db087705a4044405f9a9e3334119800d000e289c193805f0fbe0d5c1ae808900d623643e181b1036e1a643278495076a15cc1b8c933127a23e44a78cdb1295028e45a88bb1156336c45c405f800e017c119800d144e0c9c176837106b601ac12f87c30876028a6a7c00d000e289c193865509ee19dc69fc5e10b9a004a21dc3ff08753336310864502711f0e12f85d90f852d0e2ef801285f7210c41c88411a7e211a09cc233001a001c5138327056e04f46a58013119a14f43ed865702d218c431b82fb12f604e412f85cd128904fe5a1887e827304fc09c846492f709b44bd4a8b908a24fc2be894092f70a741b042fb872e0bea09ec233001a001c5138327056e353c09e81d50a6e09cc17d839d0026172c3ed826102d225ea17dc53703aa118c2aa84f50b96004a09ecd4f046600340038a27064e333417d846309ea04f43ed801285f708cc19382b7001a001c1d2840308021014545825f036e27d4136829d029a0bec0b486310c6e0d826a7c00d000e289c1938aed119a195427a8463073a25126a6c9410b0223c23d8c84d101a23e43d8894e9a970e4c27a84629a930e6406a84669a8f077c00f83da9a8b03040bc8a2c9a87127c25883b49a83037c08244078ce6101c33a4d3f99b6212269ec14b029e024c0394d3b869a0b1a69cc4e109e62d3269bc50900f2059469ac03502291b5636a82c09a67) (ReplayFast.packedGroup 6 0x31c423d4c45872e34346984c3b866213dc33b802908c617841d2490589d609d62218904807f00fc13a4381807e0e0261ac03f1a7d1f7e01f87de84db00fc1364c31807e33fa02fc03f00bd016e01f805a942f00fc50b4c2f807e3232611c03f1911303e01f8cca981700fc63d4b09807e30ba004c03f0011004601f801092c700fc58448c9807e2322009c03f00250a7e01f829e8f5f00fc4b143ed807e1eba1adc03f06b5022601f8088831f00fc0c7438587da0e125f8ca3d08fd2e7e50988be873f03541cf846a95f32be4416427b8cea101c339827b09ba16dc2e6881097370c542a14b45807e2b9c464800917292d0e27b8419046e204255fc4fd0d052ae600e846a956714cc1ce86310cae196456344498892194c2684ab1865221a2557c32b136d2a66671871694d7041455c8c408053118c014846493df0ac432a86310a6614e429d897b08c61194014878f074a03cc1f3847f1a220b5a4bdc4e109e62b1a4a9c46308ca281c5f849198a662dfc5a04915815a0adc3c6490d86521072484c4c90c6123f629c86571a1d09ce13983b311f924162498956920319443298ac691fb26ac16a857291d300e42b948cd83962192457c2dd10fd21e622488c28dbf2c0c27684dd158e194468140ed814e047c36f80ec90b7164c62e483d86160c3418c854310d219545c947fd92a224f424c89328fef1a4c68d47c98d0e19c23d9cb9710d6174c4a747b1925a31e4490479d972e13dc339868710511e0e444887b09ee204a3aac921123623ac5a2887a8bf7252449888f714d6250a2bac85d1726247a20fc925105613dc4a843f78a2e0fdc28d441d8caa19da20dc927105a13d42718bba883313dc27084f30b6d0fae4a88869129a19542eb8676864724cc63c892681ef0d0c07b42738a7618ac1d98493140625f45a48037097e32d2124c30b06360c344a8882b136e150a07bc30d06d100fe48a89190832107401f89050d1223f4251897a807f00fc1398323121a092443c80f7091603941f58323121a092401f841b083e15d40f280f70d6617ea191c0f707d622bc01f83230836106466d88e90b4a1d543fe8187091623f425383d905c200f443c80e5068a04246328a448eab00fc2d284b10ea91d0e61287868d572afc1b645fb90f2113c457452f8d160c94339440f8632254a1f6c6ab0e850fae173803f807e20f21f1c3ad08dd092601f883d04021644622403f807e245203eccf5060500fe124890d041601f43d88649007d09261f5832300fa21e461188af00fa21e420d841d01b60ba43fe83e301ca09221f5c07d153221e203ec41b083a0fb403e8900810f061c14a8581009630d4620407d92120b8c1058323083601f420c85fb121a0fac297890519b6103c04388e88a5f14bc01f43eb807e0fac482852f8d1224621f5c32319b60faa207c3230bf616644868cdb11d107ee223838a83f30a5459a40858f4a07e201fc03f115e07ec042840f07c50fae47484a711f90f8e43c80f715661fdc47e40f7883610741f68900810b00fc45782dd064621e404286330c6a243461d8900810f0f444f7839b00b1021643c80850836107423d89010f062aca042c0fd07c60cec01f88af0416106c1f58087010a107c315862f0c42189c16e8879069a150c07b89010f0624342bb82070a5e003c607478381ca308c191452f8372081a07bc41b010a107407b43e3883610741f183ed981223f21f1c3e30ffa00fc17488ae87c70f8c482890106460fb44748cdb15650fb648083e3120a00fc457879d06462a7438f88fd0f4a2264522890c87c7240401f88af07d60fb420c841d07c623343fe840f10f22a7407287230db61e0c47484ad0a5e05c40ce85b70182040c484803d0b3227ba3c1c03f115e23343fe848d009604240b88783094623f2207c03f05ba22ba01fc323052a0f8c55985eb007e2464289885b0f660c3420747b386460a542f5851310b624641f18b35081f150c13b8b9a807f0c8c55985eb0afa2abc43c829507d60fb41f183430a86246413b82e30ffa00fc30385bd0ce60c2c194832b10b616dc0e58d44807f2abc43c863706760d0c2a1820b1566156448c87b305c61ff411383e304ee0d241a383230afa0a543e4840f0f261c343818b43156200fc5cd885b0632072c1238b591a8a019a5cdc3290ce617744844b59863217040de4ab1808a2ac25a1c323052a086448481cb10b60ca44f24abf9816182a559c90d121217ee2c285fa95630b8c3fe4aaf84160b0c54c890d0f6216144844a99868a0c8c14a83eb07da0f8c2be87bd17a617ac534830b0636150c48c82770e3e16dc13d87a503f2241207bc47d089603da191c3231211233625788cc922330c439943238646244420c841f122a164c30986871231289e010805893eb072c16049a186362e6a4bdc4e90a4d23360d087828fef12ac25387fd184223a23edcc6b08dd1f0e144831906cd1ece158865507d6021c042830106120cac09580b1001e082416b47b18836021c20f86330ada311429d82068f3b0b7443c475580ae27ba2fdc41b083e17963198abe889f0d14163432392320fac1f68b1a84e70bac3fe424988fa24020fdc2e90ff906f614481cb049104de06e82ca81b32e7c6a04097826e07ec04b80d905ce22ba06cc2e105ce195419580d904e6113c0de8322889f195415b853d0c62)))) (q (q (ReplayFast.packedGroup 6 0x150c0f089508a1708244a88a250a1536d618c81cb13c61f0a6d0c33b0aee33de2f38682994b2c346d08464850b33dc181416582ca24ea0bec28502e60da40be836e8d9722ec45b8a29179d0f361cb859507a105960b288bc832713dc19888d50ced0596104884b124a064c2a1834302ca0434068882b1b6e1ccc4cf8b510d0224c467c84fd194a11fa0b2c559041225442a18343124a07840978db70e66267c5a8893101e205920f0c9251056107c51288d508ca24c42228b510f5625a45bd8bb703c221a45d5867683272494425819301a2034c065882b0f1e060418d895101762d744348233056219541948aed060e0d7c365818b1285064e1e680f103250f364928209079a064e4a889310a06249442587e111be244c0c9850b105606045588733133e2e144a1894d0b9e2f3c47b89b7891226da5e7c59519c12ac64ec8ab1179d142e195850a879b15640b2c63d1356110c1d8847f08ca119c25f83cd0a12059408a4da18832207a0dcc2b10371276618c8db484130b7c104401599b600524dbc503075a261c28183ad08de060428187610eb225a43b5836902ea321c0bf83f7068e1d442f88bde8f8b0e2c3e2420984120b8c45e420984120b8c49d47db86621a1c4f685d70ca2194c33c84f91ab9082610482e312a1082610482e3109508264db84870412276425981811b7a127c2558263124223ac66d83ad124632fc3ed885d0bae36846c4c6551b1136f618d818113b2121c4a4892511ee125c4988503075a1f6c1f58da18a862d444bfc97f01ed1f6e281831b03020a243ed836e87d721a419483ea896720ac255881e841308246d082631b7a150c1a18b510f5625a439780f705ee05c408b82e313b204bc259841f03c203440a54dbd93b20b8c195850b0965098e49884ab12350826171819383261a6c1318942831719dc33a85cf0d350236046818a837306e410441bd863206f26d5cdab0ce936ee2e785950aa136e62ee8bbc83730b5c0dc83009b6f06040ac836899a7334c3e1831b102109c6272814a84130b5c1808271041136d6144836e99a70d9c1b4828903022042149c13105ed05fe0bf8cd282fb0a4c5ad417382e605f43534db386522e4a0bac34902e936c64cf8a21119536be2008da8871b13842798451161a18c41dc8009002600441c64dad9b5a19d2452c93316a222926d6c6771b57175c34d4da9975a173c02e802b150d369e32a8672806b01e401a49b785be0b8c4db49b18b0a26c24dbcda10c76121c49d88bd109624c44db8da910562494254895111ee2d8c43483291b4d36a64988da90a862d443d5896903c225426d4c32b12a126de49d8da11262140c45e884b0c76121c4db882b0636060449284a911ee2d8c1f58da78a8636961a18da396aa0c425b1c1810636140c144836f0e661cec4a187730a6631045b1858312990fae5e7873b0ee6145c62084d307d52f3e434895106d20dbc19d829515ce25ec1f549b7822622f449d8da11262254449284f70a16150c186834316a21eac4b4872f01ee0bdc0b88bce8a1713dc15889b70caa1a6c51b86770a16325422288c29b43127c24b892496bb0a245ae42058c7608141ae82d697e30ad422580f317e202e2586c6511619360629d8d809b3f048c05c4d9d89e636326cdc32d13c935c618589e50ce619d42e4884f1ae20c7c4094d8d8012004c6c64d998b7a17745d1860c9b2f176c0094b4587722d126cac421077d291e1d08a4680cb1704032824a833f0e840ee85548323067c0c880889b2717442e18ac69b23076c0e9878e941707645054d8f892e28926c6c0110f29362e004801100261d8a611c5cd1845362619486729a2b0a542c086b10dda084c68a8d7c983f161460f4d878bce35f262dc4f718b5361605086149b07139c5634d81840615ca6bfc8731ab135f614a88a29af70b7c40549e78b2216941d8483d8ca2194c6ac426386160c64186886913ce150a0f0c32b0662150c5bd886883271f8c185831b06320c3441588690a86017c2eb865507da0aa4035826304be08dc6b7883d0326033c0f04c3b888630ea6bccd59141935de26d8ab69863136c6184cef819a33ba40acd75117d05660ac831b061a20526bac30d114935ce458830d112d35c627284f9169905664458315102d03b60ac80ec9adf139427c8ac69adb17242aa4d6b987a119a100c5890a66296410086309ad313cc6ae42018402327c6734d678832106a6b2c5db1abd05860a5814f02c2024c0d24d6386560c0a6a5c4430926352a64fc2b5193d30c6273849118620024008838912f935862488d591671357e004801100261dd26aec0110012004c3cc4d5b8012077a6acc3a1073a355e1dc801100260e1a6aac011002600243b44d5388fa24c26a8c5370c61353e1ce85df0aad35062708c969a7f138c27a8ac6873f13d41cf4d1d8cea101c2708ac683ef1bd40fb4d1b873211aa679c2b319e520ce1868832975f22ec2e28bae9a2f0c6c20f883c9a23161c2998a33192e111427089569a1f00dc01d84809a1b2474278881e99ff13943e54cfd8a6607642a94c77851e31da67ac33113c9338e2ed8b18999b13cc58c4ccb951e2e3265cc4e912a522be45788b4991b23cc246892c991311145c64bfd830e2ff41b44c7b888634742404c7195922dac41744558c5611542aa4c6b88d631962a3867098bb) (q (ReplayFast.packedGroup 6 0x4ac183403194b60ed460340198caa0d1407e812f154a316c27b832b088a19dc2de840301921ee414481cb0f860c646da89730e661cd401881e712de267c3858c011442092c05288cb0032031a3dcc73f16fe218a064cc5b0caa0cac27b867708062a9422280c90b9a0ee2027c025004636dc24f80f1009e0cec6d589151026060418d87b91106239444282951102301c2c289d30a660ed414d8a33072e070c334887188d602ec51647b99b56060418d8c230e66267c43e850310ee21c43dc8559076e26dc43a8b85110222141cb85990b9e2f3c08883d6984719544ec836f109e0a5419489ed1109245632a87bb154a316c27b80c9065618bc22286771a4e34bc0cc85638806178a027c87d0f76158c427804f110618cc48a88130f06034455281930192235422285e1184524561fa89a081932a940c9805b019211141c585e10b9a0022027c04f0a860c346d181f916c6204a2b1c7c307eb1ccc4cf813e809f195428187bb065227b4442899d19b6060443a8813154a316c02d80c907320e2a012c023093e28946db8635088603c41fa8345009e096439987c31342209c01288e50a862edc4144259868a0962027c3450c6a110c2ac81ef009e29a4390896f0e3e1bac39987a50f861a045cb84fd181211fc1d583b10ac615e4447810d0d0e33844a04025944a18d42218811104e21b401280cb01a61d92012c4430c6a21b463c8467194a106415c8765004a00ac517486d8a7637021faca250c6a110c409831b1102291c48a85431b5621b43998727133e0bdc33f8681022e179c27e8c0908fe2b4c1fa878d0a6e3744441858513a604342b78c79036219a42a84dd18ab22cac1d88ba71a53166451949158caa18d42218a471a5234e463c80cb122a35443c64d298caa14d44398d291b830adc4cd4d8788ca19d433b84451bb9307660e8680998f331c28b8b2d0a3934562708d5890db36ac188886c9a17139418f8816980f1614299863309622d865a085c9168d2d5e2b2885317461e040e58d0a8f3717ac522857d0f35261e4c38682959b079456649938d660b22011c023116123762f3873d8b0a264a360cb31062117be2f7867e8047008c41f4169980223742274023924a127c0118de1124e05a427e850312360d146e887390dda1ccc4b78635180229a422780db1242079448f86c111ca161429988eb1246361c2b74169868a1cf46e8412b82d204aa532c5eb052a140c282836d0d561ccc213842d12ea07b24cec2950bd62d841b649778d0e26ea011c81f0046249a3cdc99d12b104f66ec8d3a810b0ae44bb40239bc20d14492849f0046150c04287ab0d022d4433f84fd123618d409e8cbf124611f65ab864e827b2f4c49085e7068a2edc399891f12de375409e4085868a25a44d18a69124223945db8922804724946f080f10656195401185031236021465f8923073719d4203867309ca17143e540859b3e0d14027839b1241008e492832b0046248c01fcdd3123d008e6f08925068a127c0788603052a3794490847d123e18cc1958345045e14cc2c28023007e15bc2b681e512e621740648084807f179c01f85130f36032442e447d868a37944908d9f0737247c31985330b0a36ec6e088eb010a21740e587c31a2a1ce209ec635147634ec06d81e508fa11fc1d8862b14c9033e4a089ed10c5021602f8de70711013e14a834514d217ac2be871f0109008e2c2853313a6033c1cd804f141a04f42a98669198a027c011422f876a299a0b1c3451bc9032632a832b01920ae40918c07060e08dc1178163028e052c03784e5002100be01787d09bd30ae40918d07002137966f28a689bcf19541958b9309ca13e403681dd145e00226f2c5eb1bc71c7c3d286829bc303c443d4d278d0e349c33a4dd38d0e374a6efc1ef1a75377664a869a9bb70624146836c9baf188c6eb4dd98e3e1e943404dd592de37526ebc62f15772aec1644dd592ca1b02142c6c1140628f431782849b770ecc31c85870a662cf42588dba9b3f03246cf4d6989c235a24d4c295135231026e9c593161137460c0831106da0da42a18289052a0c2c32a885d13da248a6e5c0f1110d127e24f80f11b95373e0c58b7f0c4e194c6ac84689b9b19546d64dcb89560bba6e4c0250749299e31985851b8100be01786b314cd367e15c80ef1b3d0d8615c8d9e82c7058c1b04dc79292370e2bf88f69a871f6c4304271824e09c2258c5730ada06c413c449f81e236dc24f84b11a86191432688b11b8620fa6e2c6251625370e43d891b11d60d145f48921123e37062998bdd0ae6001c0d889fc9b7f17746c44dbd83ca15c26dbc0f105dd36ae1a2834310d932a62258ca90171367e2258d9e81e30b7c0784d1180ae33361cb859d07ad2a960688aa493df168c4f74c6b81a61e3a5f6c8d518d5142e285886481e30b8c0784bab8a6a16ea5b1c0d109ee11942228bab032703440c94ad1904e20a466d881a93df10e41ec450b90be216466d886681e303c449d43eb81760b02078c0f1117908262708ccc83c3089c0e0416581a20cc427b819311aa36aa078c165129218ec4258209124a0784415818112a203c42a1834301ee1ccc4cf8b510d0224c467c84fd15a103c6158863b07d624c467c80f113562fb44cd856b13dd0fae18d81810c76140c4a18d1111ee12245b183ea83c3082409780d10a16) (ReplayFast.packedGroup 6 0x1460178dcb068a0dac03a8018809b06240178dcb068a0dac00c81751262264c06d80c91056107c0688c5b02ca23546c3832b0a862d443d589690e5e0da417b8171022e04540a4804d00a2058a0bac34500eb110c51287e310562684399896f133e300406d8681009e250c27e861f11520e5c4ab8d4119d900be6e5834506d600641058487092e12a401781891226098c47b8503132603a41d384b3083e034451089430f561ea40ba8dcf12d2268c397874d10d20cac1b38ddb089e11bc2a1826500ea0eb417a86f5045607d21d3c34501910626185831b06320c3420f818910d10e7e51e830886d700641758924867f0c2c458832b0662150c65d8b348577166c2ee81d91bce0e9c2ab42718a6a17242a8419b8bd61a0a0c4cdcd0a8505f61478a81135e0daa0bac1d90bba0cc40ba8d6f0ca214d467a8a090d3505d662186790b2e1a6a0afc32b04e103c60fe857281df15c431c83b48033006449e8db701de006445a884301e221fc1a2849f02be24dc4728633053a05d443089350bba16142998c07032628cc41183b50636110c052836682eb18cc1a289730a2607942f3873d1269057e1a287d5119e240c0f78bd114d224e4660871d12de1c3c39487330f8621843ed85d71046362418d889b137e05f417b811b0262347c160411f868a2f42077c0191239028e49c8cc1137500c64b7896480431d340cd40198032008445f40238c6a31e4233839707623024240816d18bd00860c480ef00420064078886f0046127c018834d1116028c32a863310da22dc52385330efa044615c863081470064078886f093e008c01080ef031200c41a6888b116620d445c83b703de044406580d30efa195445b85371b82028c45d8cb71452164c6958bb4814722e4301857d0146283c1cb85991a121be41eb81c31581044600c80f110de127c011802101de0624018834d11160cec45988b708ca13842798b1908ce20d445c81ef0caa2a945238535072e172445580a30912336c1d686870b26047c5ec8d890aa2188c06d81df0366003c184869d00f2057c69a4031954a22cc41a886f0222239431981750176032c069877d10da056451087ab0e320b0445b81c3006105d64378835022218cc0ba41119166140c45c83b70f3629a445d87230e9a066c455859f0d9604441eb826d872e22da0cdc48907c506260118445003203bc010883501e221bc24f819b08ae11641368189116d09b631088b311720edc0f788b7023e180c2be8a0f01461e1c2cc8c4518b236620cdc19b116d083628184891909066e31088b3023e180c09583b5180e028a095c6210c5629e41cb8599025628ca0c4c585141a17246714175916e20d4437811f0c062f4445c89d30b0a301c1da839719c204ae334846a823f22ec65b89ba81df008c010801901e221bc24f84430c6a04ac1a6888b01de032c06981890ef903be31a844318f2119c27084f31632047c45b8443148e0e5c077877c8257006441a80f1093e008c0108a250c6a110c437812b0176032c069877d033605640278711058222dc0e181cb0a6e214c2ee81748337110c0c4cdc10a6e22da095c019106a03c424f8023004218d4221886f18f2119c27084f31632194409588b7148e0e5c29a88730b9203bc15d81b502eb2d1c2a888b90b262f4445d40ef81de34dc569412b98f213842798b190ca218d4221811f116e291c43982b90ef9047e29e8dc0804322f400cc02100322132052c733009f25bc4cf868109fa2aea010c01901e222241a280f1003200844448db70046127c02787330256016e221863504b1013e4d0882c80430064078804f004100d602d83270c5e189c222844707160c041cf82370011008601a8023003236dc24f80f1111200840958732804304bc3e187e5122e24cc01085030a862054452813d067e03dc1b381750f56079c10681890e32268c39782c10c5201d460082f505ee02943718707023e0f7c11640218042016c19380d10fce066c232846709ea138c13b8de90ec9066e3f3805b064e03443178627088a111c1c5839f00da002411b8301060e09b40cd85cb128900d600c80f1006a013e1a28888806b008c0688db718f2138c24f844308ce18d4687812f003203c4444804f0f92150c40a82590e662edc1b48171083625144a786e90b262f3c1d085350aa230b40778ad3022a00d428447c981a2110c2338d0f1b3e016c3b2c387148e2512027c02500431f0c435401981e2006441880231b6e127c027884110620d14010880f019324444d0402190620d140688c5b09ee03242a1883316a21eac4b489a30e5e03dc60082f702e2036c08b81150296052401080910662058e202807281932a94222862709ee316c195867708062e345bf8844809f0d142218635144a203c4d0802584b21cca00cc0251b6e008c24f80f1009e0d1400c8543019204ac39989a1176e2084414850311ca04f40f788268193150c1a28aa509ee189c09587330f862edc5b18867172e1f2200cc345003204ac39987c319a62684064412b868a25bc4cf844f14d2288433f81e5125a24ac50288dc8193195419489ed068a20844148503052a058c4138633019221b409584650052032c3b2412b819221b432a8419168614e458685cd0b760ae42f38765134a2bec40d40c9865219543178445088e031c5a182370cee17842db40c78602))) (q (q (ReplayFast.packedGroup 6 0x216c3d783b50aa2153c015805d07d213b42198a8d1556186c11782511b02077a3e6c6730cea101c2e284dd1b151f2619886788e0f1c1c4e9427b861a0e6c344830b06360c6413d47c38ce619d420385c909ba16dc18e873e847713c411d47a98386072c4bc886a8f37143c3fe87f712651d9e1f48a8c8ecb12b46018c668eab3084440474d8ff22fa4400473d968e2cdc2b741ad85ea06b40fa4707898226c2091c1230e0e052a385c6330b0a14cc5ce8b468307012c10b410383062f1c02287370dba1bf45b781028e0f137c27786e59bd2195c00846cb852a2cca360cb2309da13745638c95112117de34685f68313187430f868d0b2e173c3528a0703111a9634685970b9e1ebc2a745a38b46277a314c57f109517de2e787af141117ce1d685758bd615ec2af444d92de267c5668d3a82c3048c0b08cd1017201bc313844d1bd1156e06e86a08897112c079847e89b30b5c31d863d12590a1627c8284889f1b7467d44498cea1954428441b8b36177456c43d389ca21e21cdc6550a850c46343844f15fe13e42ea8678857f18f45f8406780ce22c215dc5a5111d0ab62f08b18850b176c33b42718b3609c20acc30b050a1954329865102b22ebc66e8b18850b0c2c45d867513da19cc4298d0b175d08ee32a8a1e80cf249c492802f0ffe24740c38067197e248c11d8543068603dc399873b133e1dcc510867f1236179c31a891f0b26173c592864f0c26185424384210142147421e84d307f630ac5da423b923a061c32a8169103e030418d803f065221745ae883f0b420b8443d834513421ccc48f899f144219fc2e78bb51236179c30983fd111e1854156843c82d31954195839a80cf247401787ff030e2494033823b0a860d0c07b8733133e2e2c4908285066605a448f8b5f107d0a1648e83430ffe061c07b8733133e288448d8b8b0e6e1bf4185812f0662217465d862884770c2c194832b0476217465d881f068a351443d81cb0be5019e48e802f0ffe061c4928067103e030418d82850a860d0c18886c11b46247c39987350e76248448d85850e4e267c38787730a660bdc33f86810582045c2f384fd03860f4c5a388eb13fa2d9c2ed848f150200242698448850b207c48e87ff030e195411d833b068a21ec1588303022e0a1412185f3063603044b387350dca04d42698574850b0c6c060818710ba2d742f9423b903e0c6c060818713421ccc39a899f0e1e0b04142823b107e247c5958b5f124108ee47d87cd057e248411d899c850b207c4d08733133e25bc18d80c1030e217465d8b5d107e0b8443d89bf153a079448d86350d49019e4928067050a0cec1a2834310f60be42a1428580ce04bc48e802f0ffe061c49282850a8635cc0b4883f067a0f7a0b4c91d030e03dc399899f17162484510891b0e6e1bf44b782bf18320aec0b488ea857f070c5ba42bb923a061c07b8733133e2e2c39b86fd0c061b2a142c12f123a00bc3ff818711f6231c3e6828517721cec3b982bb194e246c2818b7703790aee15f802f0ffe249403386550836136415d83df85c221ea15fc02f0ffe24741428bb90e6e1bf4399899f124a019c32a841b107e0bb416182b10bee28dc4ed806b057e306430183de850b247401787ff050a21ec2ad8ca70dc7246c341c0e51325156e017892500ce195414282ed10f6106c3ff82bb09b309fc32a8243123e15d42ee81d909ca1f3c12d42bb8c6a24740c3836d135a1ccc06d896f133e0aec47585a502d2127449085eb0d0613f448f847f0c56282a15dc3bb0576247a142c9250be6019c16189250c06247401787ff052a2604399899f050a123c1efcb2b09b10afe32a8243038628bc67f8574850b0a5448e89810e6e1b7432a82b1146e17dc4ed808b025e061c47d88c70f9a06f4281891b057e041433d80db11d612741428921047715f453241bd8e761dcc399899f07ee0f7c28b4067805e1ffc492885d1976156c19d834506860d241a3887b0a860ac432a8a3706060c0409385f3044e0c6448e8c770e6a1c2c097818711f61f340e58b5d037a2d6412380c30b7a019c20e808b09f2276c11d87ca8c531b8c43d862904160cf2371c91d063231dc399899f0e6e1bf430182c305c220fc0e586cb983213622adc02f0ffe217418c891d18ee1cdc37e8733133e25bc65d8187124a156c43d8a9d137e246c0f286350c521a9648f89951656179c4cc89208c5321ec3ff883f039630644b888eb124236ec48f455b805e1ffc49282c30ab617ce170883e8ab7217418c891d18ee1cdc37e8733133e32ec30181cb1832144c2f584d9923a28843aa44b3976a36bc5d6449f9a86208a237c5cd046e096a17cc6550836017c31b82b115d2358c0938b4485330be414c444f8d0e31fc33a867309ca113a22cc5350aa1113e2e28d8c883713e42f0867687c7195402f8b931bce13e42728de90f290f7e1ef84d90ece1a94340867f0a0a17cc31443df8a021a021b5c0d313ad03c62c8853b01e1099602481ea84c70d144b7899f0ab6113a0e8c1d103fa0892017c01905d600ba0c4cab500b905d629a8d6c805f00bc49d4165888a2bf20b1c5890aa500be00c82eb117a0064175802f12a105265688820805f0064175802e80eb220c028c88510fa336c43a404d97e62ce2017c36b1b960d14017804d00a224c424488f7019220ac62d83971285) (ReplayFast.packedGroup 6 0x222431985850a660d14191846d076a1e6a191c6330fce1b14499832308862ce405d80d3021a0e1c6da847f10d6141c0ea87df168d1e6e5a0856d096212be2d78b4687d704ac029808d06c600bc0c08559095e09ec34484e905c61c2c1d883e302a60fac4188849068a30943998369081e05c441785dd12be19443298cca87d70fac3a641538d12054a3a6c88511ea24bc1a28be88e1713a43448a7b0c4234c21f5c5eb052a047c2be81f90a8636fc32a8c8b12be16f42ed85c90c0e2d343c981650e320faa257c12b00a602341b1802f030221341718889068a07bc534811f0e3a1c844a7870f0dd60e343cd861f0c422fec3d48af9058202ec2338397153623e2217c6270cae19641b2cd5908c5054e1c6861d17690236095808d05d62112046c12b00a60d8c01789450d120b8c691888109d209ec0c0808d127e18cc47288991282353414a8c990e661ce44b786ed058e079409886510ca623546c5810f151d04c6274895f12a616f431584430c0e0ed456f408d8256014c1b1802f128a1a2417188811a4613a413d850f030215643de8a690fee1c743878729095e150c17b82f5011a175c4af86510ca623542178d8a811b29a439086b10e3a1c3c0f7890710c62dac144836504520b04108815302620232257c6550f9a257c19485c516d62c6c16080bb02c909960218264885f043c5f743e38c6a26cc08689aa86231a4c470405386c604ac0c0802f05c621ec48f89270d12274c49082eb06c620fc029811f12450606257802e825704ac3f58181101a0b843f78345100a0c4440083e3100e18cc472863b13a620243f68689051e103c40189730e66140c0f2899f19ee26621f1c31110021ffc17087ef068a0f8c401842f10121a1c4bb861d176a13dc1d387e8885f1ffc66d8a450ff21eac1cb89690836103c3f643e38b361ffc17087ef068a1a24274864f10f218743f68bb510122cc420743118b361ffc17087ef068a110c31a8c390c9e25dc630880906220ec431d87ed014b0294207431184ea0e5c27984e10cd233a46c642cf888626cc31a8c3913ce30f20c0c12b0fd61ffc2518495094e200c40083b5101a0b843f78345074e1fa427b88050b3606044048687176a189457f89fd0ecd06063ff82e10fde128c40184a7092a0ed421788070c6618ec6738c150fd904ae1b1820b0622203417687ff0c6e1fd4401880512ee202414a83e3025613cc27084f71b1a1fa42e4853503020dbc39b87390dfa1bb469487f91afa16042f385eb0e16201a095c80507c61ffc31b897710120a543fa8803136e201c4e9874d03021fa43d68735059e1c3c2c087f914b634c409581c307d51eb61f18bb719321fc419d82b10caa23a23a6c9d307c618dc4bb8809052a0dbc16785810ff2296c1cb81c310e10b3e39c86ed0e6e1bf429985850c6e1d342f3870b0ade19742ed85c9059e1eb21f1c30d06320c6c3f887ed07c61fa24dbc7ff052a15f42f581f90fe20ac432a874d0f2625a464c836f067606043f488e986562dfc1428a2e8e9b228c3a686068feb18dc3ff827b0d1213a43278805071a1614404880703f21fc415886550ce215042ed85c90f5b260c6c6474d8ff216f44b8438d8d2626ea188c20b0ffe0d8c2518495094e200c40087f90e9a0bb4325864d101a0e346d28b510fd21eac4b48bb716f620243f6833106210e3628184870ff61fd43d687f10562195455787e903020c6c4db8807071a19d419487ed13b21ccc6268804816f23a405b4a2f95d636323a6c6370c661fbc3a68806945b0594274868d192a23544af46e58cea175457f416182c213d427186e48f0b0eb42bd8c508e9b0d1424a84a70e991bde66d8800885f1254253880119b61fe21c8c637085d09ae4b78727133e34ec17a867f04d616b40d683910dee1e1250fc30b0652287a512c84b13be21a250fc17912ce2f0c1b748c78b7206fc29f46f58012004c5ca46a98caa13c4575828516fe2b1a1a8ca3b069e06b41a886f50d520bdc05380ea835b06b469d463b8b12231a0afc0bb02bd09ce31d8272810f123c0434a0b83aa36e24fec61d1b8909ce249827293df0d4c58a47c39b7e1f0a3e6c68d0f9904f61a6813c93bf0c645ae42018c760802289c2890a2526be18d8d4482470c9c09146c18d1a1b021f1c33107c50be619582f88257129c0954169955e05a2237c32908dd058e2998162935b12a457d49a580aa27ba372c3270dc9264e32a8d6292e3166462249658b1233f248ac4e51a6510ee29b843a922300dc65a444b8c7a112a078c63301e1240e2748d68840b0ac410248dd8c763602297c6550a5d23661dd88d88dd3173c37444c18982300a202c4051b91231e2998a0a885f18ec4a443f98d761d5c2f585f30c0e182c1fc842e913716f43034891868a0b7c443408d805a023210ec21d0c3521e62ee87af1415168e2eb8d888753168434484ad086e168c61f83d10c3a281c1d440538b26173c34487af0aa2374c2578c03045e10dc02943bd8bd60ef2428c5c917191f5611d87d5101e20bc638828f1a891f5632a83291b121f542e6867509ba2e323fec63705d90abe49f81f91281014e1ec86130c36014c128826f84de0aba3fbc805128224fc17187bd11011f6e2ed873e8f870c2c32a823b0f8516de32886530b6d1f5627685e10cf11f3e2f08b4c845f1a246e985930b9e)) (q (ReplayFast.packedGroup 6 0x39453f82c885a3014c07e8363109a0bb449384a311f225140298637071a253c3bc854305620b443cd83b10a66113c4e9479b8886294c3c684e7177609dc439478d885e0faa168c8f9076a0b444994779852a0d0c18681f906ce252c1fcc7370e721bf4376829285a318dc49384a3071a253c28783f90ef2252c2c2853305a11de614a83630bd63094289873310d60d9c035c06b15f10fe6246894f0b020a5402587e511c6245c19d8349068e02dc4a585eb16522d6c1fc8c190352073468f80df017a11cc369810687f31be437e89750f160fe239ec3450d051c1631b84431a1e26ac6048b4901e612fc2648b3900520e1c0718d508dd718dc2218d0f05620ec401189ab18122d2405484bf0cb22ce401486310a6e0e1a367c2b10c6e161429989d30ada1a6430785f9141a3564365c659130503ae07588ef01d6122c47646938c661614299856d09622f742a8855313860adc34946b391de24a443f8c21126d1a4e2d786310be719646ac45d9876a113c15c82b70711044631980f116821e3432b81108a53128c2218635181231a458842d18ae60b4405b444f888618c432b842f0a3e30c205bc5330b0a18dc05b43eb8886294c4398d6086d70d7c423858111e50d7e2bd857d10710d7631a89aa8223111c0884293852a14cc2c286330096160460c82170386079439e41e989fa30220c7c31b062102260f4846480d713ac3f3829300be0c9c1af835d045a063c044844700d61e5c06a815086a3176430d4033806600b41e34341868e037c5564293806a0a4a188c1790182278c1b442ef933e25bc60e8a3a85c7113c08442df8d662a72149c05f04590a1e14a8af51506260211cc51b184e0f1a116c4eb137a07a62318029019a0e1a0e0c841106206b61a280e51381069e25183108327125431a8c7a809b12542218c0916920f9c25f804c81d7123c2468928811b08540f480de80a70d8c029880b005e0234075894d0f36250c27482e282e7136c6c14139819631aa075c1390386014c4058363005e023425287e301d61e6c27486c501a61e3c0b9884b01de250a0b9c94303960e5c505886881df0e5c2ce829b06d62f9a075c05310160d8c017808d094a244c3f088f70f521e6c68b822d109603bc2a183eb0686221c0d3863b0bba25240c98b8b166a20ac3d587a7050e25a44d1872f0dd60da41a08a3b05ee05cc08d86cf0be603aa0d3c053011a1ea43cd8d17045a212c4058363005e1294274829301de0fac44385430686069c30181390fc2237c4348955039e0a3c3998b3512de1c9c4cf835114760d3c0d640ef80a608b442587a9101602341b1802f094a1e6c27482930a6e345c3018139038615d415b8869051e0bbc16f888712e607945f581c1047217f419189490b1203bc66c432396622942177c053045a0c8c425422d80a6202c0468363005e12943d4879b09d20a4c0d38d1702721f8446f81cb10d217742ba81930a8620ac1a18bb70e661c9c4cf82f505ee0d3c33f85ad045a046c68f870485270f8c362878e835b06b407386ee8273014c4a182ef00a604e44438345101602341b1802f0f3613a425286c51a2e0f8c3c781d30bee253429488690c7617742ba89490326150c5c5882b0f5625a438c872f06d20a4c16045758caa36ca294c05305de1e6c1b1880b005e023427484a50d8a0f8c3c781d30bee253468b8139110e0d14207828f0e6a2cbc38785eb0582252405d8a4d02ca325a177c13906c6014c17742e38a961954294413980a6202c16f8053101602341b1802f0f3613a425286c5109604e40698cf30f1e1ea41cb89570a6e316c505846b0c42189c22288690176325c6da86770aaa0cec349833281a7034c68d41398f3602340298363101600bc3d4813905c614a42ba894c8a5313a425286c507c614a43c745758f361ea409c82e30a86014c405808d06c600bc27484a50d8a0f8c3c785371a2e212c14a81f9176e26544a483910e6a179c101870f0aee0b041da80bb13650b8e029880b011a0d8c01784e9094a1b141f1878f0a6e345c425865505c6152c1da894d052a1b2c4ca894907222f2a294ca2d0d82152c06883330ca2194c21d8ac68273014c405808d06c600bc3cd84e9094a1b143d483e30f1e345c47b884b06760d0c2a1865505c624c41da81391292371c1d6854b129a0a542f585750ef21e043bd842112d21e945588b8502e214a22a5c68d176904e609c820311ba0594235854b17d635621f1c3a107c51ea602989428f37014c4a84693836206cc53182d687d7014c6bd43e381a611aa191c89110150b8e158844319062ce431e812b95660ec2074c02b070d0236492805382560bac046805306c604ac0c0802f07d60b8c074884713a61a2442640e986c600bc0c080e90d2623844a5815389d2054a074c363005e0604191827b0d121c2c4e9890b11ae220c4a383b111e60d1414a8a5107c616043998737125a25bc37e82c70592039c07482650432070c0e588650bba257c3d7883d0aa90c8e4a78363005e060414a83230b320e5c4a588890c66274c2998a5b141a070c3cd84db09ce148c5dd83db0b9616bc00f81df036215ba3cdc363194611ac57c80bb13c62942191c29506c600bc19184eb15f21f9c4a588890c66274c2c28533068a294428f873312de0b1c16481e501b615cc1da844311510c8e1b1802f1296) (ReplayFast.packedGroup 6 0x25b4355801b017a071c2f5838488a71954344823b0946257c3e18dbf13a6114c13dc81b04f62162229c5bd04722e943d9827b83960c4211cc581052a0d9c39b87390dfa1bb460c86070bd62332098c5c90f95027e043808d00a604c42a188f10262027c13d8841107e20cc11c844f90860b464b58b5084731a1c301850f094613a411c86510ca6114c5c6427b84f60b4407b8733133e113c495445388661434547427b8096027c3438603123e128c274892b091a09ec0b881790a5613f434087ab12d22dec4128863172e1f2213dc27b01ed027e098809f01d625042298841108620cc257c4270a062ff2229c92b176e1ccc4cf844f96a224d204fc8450096247c495848d128213a42518689052a027c0b8852b09fa1a043d58969176d1126328890288471adc43f42bd9042204c610882684f713a425186890e661cdc4cf86dd0d02042c27e80bb0a4e29840b288d508660e944af85c50011027e27484a30d120db43998737133e1b74340810b09fa02ec295852714c20fec04f843e819f03040674131923e04c4422868702d2195413d86730cea27b42e28b6b031e106213dc30b06522dac18888248263247c05b80eb11e2250432a8131108a236413d84f70cee16f415e82d1830e24d215ec04b052a0db439b8c11181a24d213dc04b052a23645a7836d12da1cdc36e810b057a0b32098c30b06560b3442240b78caa03f434484a309d208ec4af8c2905a20c2c3108447088a193c05b85d50b8a0ee4617800900261f1205bc5790b4e250447886550faa012c14a83670e6e1ce437e86ed042e07940984087811a014c07e8343068a150c04380b70b3609ec31a83df1872110c0818c61076214cc4368a5907d7266c15c838884f719541da83df05c221d443e848d036e21fc0c3850304f61a1c0b48bb51ae2204c2698d390182145c138877703860dae38c82c084f70ed42cd80750a66296408841b78caa1a24274827b0476257c0d38dbf176a204c2de8883109e22140bc857b0bd60a3c54a8606816f014c04683430a86021c07e8363016e0be417681038886125431a86550562266c29983b10dd613a41f540b780a602341a1854301fa0d8c176833b010e0be432a80fd0c6e0ac40e28409016e164c34389770b9e2ed46df84f309c2116c22885570a9e04ac0db8d5a816f2d3c07582b10c6e0ed419d80b705f6040c47a892f128e20a449c804b0a060eb4060810b19ae1b4a081c2fb169e03ac1a3833b052a0dac21188e7118223b440d831b018226bc4b389eb0206071c39b80df0dba0412211c29501d6012c5cc84230292030433d4423852a2d3c49488cf104624dc18d80c1135e17ac59489eb038e0d02204c689094613a44af864f0bb617242a08bed130630ba17cc363107e019c344823b1b7e207c42e817903a303044ef4087868a021c170888081eb142c430408791e203f40438635068a0cec1b1891f092a0e34343827f01ea0c6c41240f58c6a247c24a836301fa0e34343827f03a203d213fc4431a1e195427b8c3b0656022433b827f167103d61b180fd071a195424a844305a203d416682f8871b195424a844305a218d432782ed056201344cd856707610be6343894081eb195424a844305a218d42368831105e0ac4026832915da266c18183b10ad628f42ac84d9089603d434e8910859b0a5416642d18d1232e2166cb4f06de1cdc41286dd126a03040b341d1892a18d42218d0f0caa090c0e884f7155e0cac044867716721a1c13fcdc10a7a158a11cc8431092128c274895f12a617542e28c88819f2a4c1604087868608e4478891f0caa09fc422892b10c6140c1948087019d09fe49a827f10c5071631b82f9038909fe194868909d2112211cc345110218dc121833b01fa247c0e281d1959221144128289135d0716158865509ee0cac4c98677060203e40cc8c0505ad02360468950835307140d482110af236f46e34109888604240b9812b8cae21ca084c49108862ce4095878c811b014c4a281d1011a166c49e818701fa0d8c084863505c222241a28927092a110c630864f07621a6453e8a13004b00941b4410991f224f4247893305c21cf4444408d83a22514029884d011a04242a1834311f2012c49e848f030e1f9c1b1830d06d229c439980db133e019c34084950886306a084c0fd06c60bb431a8363056204242c28533124e1254221864f0c621a6432b86590dd235e2084c927092a1baa046c05303a224f44a2808d0a8622941a187ab12d20c345dc408d924e24f44998503076a23e4025848f030e02344a586330b0a14cc2b981e5021222241a280e50599042629985850c6624f41b186cf0562042411c8a0d0d961ba211cc39d08a609dc3184109929e02dc19d89a8811b24cc28188f90096123c0c387e511c6245c1d6857f19b6308411c8895129e222421084230852179c2f885f50b2618dc158827f18aa1b4c37c873302ce04246508bb9057a023213fc1870676315c25c84ff0dd21d8430b86b50e0609fc5df41d18fce251402980fd124e128c168859b05c222241a2838d088618d442d8b110a52253c1d8853314b217642a18d7505de1ccc5bc840f14a220b4435827f045a102466c81d10b9631ca1c6c94505a2249c02983b51266069c1c6894a834f166c3198533034e339c5a0856d043612ba1c6c2e111f212344448345075a))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc38f87330f4a103c5c5886116be24da03ac30d125221f403a8187137e18cc0f28ce680eb24a44968bff177100b61da865505c201d43438dd305c62ed40b4830b09a613cc2708b4f01d603d41b4815f0e661cec0168773022226142114111919624a443e892d1abe145c28e89bf0b5607cc596407585c203ac09f81bd0b360ed403a86330a662964589811080eb04fc0758075031e1a0c0728861009a07642ba8271083104fe1da8363125e21f40db885f027e32f43198ce703ca25ca0dbc41b03b215d41ce827109c2357a0c7c40f0e661cec4cf8773031e061c2818a45188223ca0c7cc25126d04fe1b188ed125224bc4968cbd030e109c2bd85eb0d55028600d80b70b360ed404e8087011a014c1b186890946054c27481a710f20b8432783650c4230a44af89b908c6176c2a6813f0a860ccc0a0852b0a6213f421f809b014208940f2813d10ea21f44428785110504fe27484a306ca1a244af85c90b36193c31084631ab226e407e861f14b208ec06b8c8f09fa30a41858879076a069c0a9813f13160d8c497892d197a0c8a09fc2e1036e21d205bc01b0416021c0468053016e063c2a182e10472180c07580f5061a07a40978935030e2ee4399873712de1c9c4cf8db10dba2f1417b813f171e1a0465084bb137e09ac51d81f10ab508e6075820b03f20c340f4812f126a061c5dc833d07e9063e075818f0d0e0b840b481e9910224ac0728683009a208a0c7c0eb05c203d40c7892f037b24e4341888481eb03d443a418f85c224ac49a81870a0631043b5899f0d6e04fa07ac0eb11da1a0c47740b7813a006c043808d00a60b8405b80f50a85062631985910c9d03d627484a311021a2407a8a9d125503d64b7871f0e661e943408a3f01ed02de170868904762204478892b091a03940268824813b006c0468363013a019c61c859b123d027600d8087011a014c1b183b500ce246c344891f0b360f7c43c8a9d10ba25bc399840f1246062435285cf0bee00ac3d7821b00ba339c3b3404d82f203044e2401b810e023402980fd06c6006c31a804d013a20e441f84950886027c4bb88431092061c247842705da040c382854310660ec407b8bfd0b0a14cc39984fd133e11fc33f82d50de50276026801b010e023402980fd06c6027424a8443013e0bb408187050a860ec44e987130c6a25dc687804b016e24e40c3848f061a03dc538873301b603b64cf8a11115102de1fc8bb6813f12543448c3909d22ce41b28c64813b013400d808d00a60d8c17c8543013a216c033409d85f20d8c03383630d121c1c0de8922809b211400d808d00a603f41b1809f013a02dc24a88e505da0ec402640b7813a028e1b18066813b023404f86870036021c02980fd06c6126448f80b70139027e029801b010e023404f8941123e23c424a80a3144602ec33d893481472d3c14a836d0e761dcc051848f050e31041d581e88147208c18d82cc813f006c046805301fa0d8c3448499013e247c04ec44313662fd427489530052118c1f48a8f080610141fd86790282035c0d18333001e327403d809d0481027e34480fd06c60e3448f401b810e0234029809f01ea150c00d8841107e028c6e9830b02a6113a051c01b107e03d442480a30d12128c27489d306ca20cc423895f166a17745e140a3908220e4246884305f6061c319818e80370ed41b1823901d6019c00d8dd306160b8c0518bb901da1ccc5a988ec85c71a1c2c9863311ca2eb452a845b1ab2194c5da40a38b9e1a1c2c986030d6618dc051827b0ce2240c149c45b149109ee34386250ca2194c3b38d5c81db374c18580ed05a2012c2e786870b2609ec399873712ea267c3a48be10cfe24dc2f385e484f72de4187849e81db012c46587d11252061c5dc8a710e661cdc393899f0dba0bdc3408b8f02ce328425d80a701821a8407681e7137d006e0fc801b11da23bc5aa8bb683f324bc49c830d05a1006e1868bb7003607e439987370e72267c37e86ed14420a4c49b423981ea09ec34482e3094613a44e983651852257c18585bd0bba0e140fc823911e50e1634484a309d20d944af85c913a6251c58d874d088a18dc23185470c9d0d9631386510ca60d92171c3b506c6248c4d881bd9ae606f213dc22f02a7128c0a941bd83f2248207ac65501ea20e4420848d107e06f442181870d0620c431b82b1031e1a1c5da897709e6138422888731719063e42088430a0620e41da884905f631042c285330ada063c3b541bd907e1954344823b1852128c274880f13a62ed442388491662287a07ac3b505f2114c07580f511da23bc341850310ea18dc0de88f50d0e374c0b48dbf061609ea0dec187052a26744c088f30e661614299856d031f267c67b40f588a603ac32a804b01ea1a1c6e98bb502d20c2c269815f969e0da439b873b0dba1dcc08580c11042261441140f588a603ac07a892f1272061c281815f0396219c2ba84d318c5057e48787dd11b619540af88670aea0ca40c7879c82bf061c18c89d917fa0c4421481bc81eb114c32a80f502e2061c5a784f706560a142ba8b7f10c235740af8db481eb006c14a8581009603ac32a896d05c60db40e181cb01ca1cdc39c86dd0dfa1bb40858293018201d431b82b101ea17742ba845510e6106203ac07510fd006e14a85810096232c3e88929030e109c1438a850cf6) (q (ReplayFast.packedGroup 6 0x1b044a68001136602ec24884e900e2150c186834308861f8c2078db5051e1ccc4258943166a0bbc1b28087129101c60468063005a006c00088f70fc2237c02980fd06c6195404e893b030e123c05b88691b5a134c4bd841f0b5617340608d890d3623f44a4807102ce1b4c36e899f0ede331a038c01b06c6014c07e808d000200b4031809d016e21a432a8dad12f617346c4869b0c06107c18d823709ee13cc48987e110960a8c12d825f0386075c0388311135e022c1a48347053102de00d805301fa0234000802d00c6027449d81870caa0d8c1218319004a062c270897b083e325c29a80c10ce6289434d8a090b2e070c0ed81d30a9e0c443c7845b08c20d1415f8886813b195422184e9092226cc33b84630052100c5fa8c970a0e04a41e980d6805b014c00d88f70fc2237c0468363061600b42a18343013a24ec0c3848f17721ccc39b8727133e1b7417b82f5171e19fc3408ca10b5a09a428080a7016e21a4585833103560c4441540b7848608ac199812f0d41029e05e80a7020902760168543068600040318443011a014c00d87e301fa13a424889b30052027443483311056035c5bc80a901da1cca04ec01b011a009403184e9000212441b2854b129a26cc05d802d0a860d0c221830b0fc60a3c2078db5166a1ccc425894905de021e1008886805b0234031830b00a6006c00088f70fc61954195882b02f203040438025013a24ec24780b717720c4439b81c30dba041406d802d129a165c2e78a0913fe155c543862d0a6e0e841d88b951356117c654402d803623dc029808d065620ac0bc80c1013a24ec247830b016e2ee439b86dd0216011c39d8773190e1ccc4cf80630fc2237c01684250a0a17ba05bc01b013a24ec012808700a60234195882b018205e419488690caa00040318443061623dc19d8345110e18f41588201133621cc4a483b10a6e02dc4a685970b9e0324079825d0f1d0326158863d05ae1214602839e816f123c63b828f07790276012805300360234195882b02f20ca443486550002018c221830b0fc603f427484911366152c01480d70152253415c88a9051e042427e836f0c7a18e439988871292267c1a2819a810f006c029808d065620ac06081790652289202ec36512bd000600d88f71226237c04680531262009402e8543061a029449d80010d8225340438925013a21a4274882b0bba1b7c48a8b7f17262b1c6ac836500de149420640a586860b42000c01b00ba150c046893111ee244c46f8053000221a4198882b013b03040bc830d0686123418887530e661cdc393899f0dba0bd433f8ca10216041413481ab008e037a000c05d011a0d8c121833309e20002047cd59081a050c2344001804a006c046800100c6021c4a6854b107a1a92043c00100ba150c00d830d068600941da893100a6103c1478b350e66252435b8cf1110d018e00d8924800301742a1801b061a0d0c1da893111ee1f8446f80531096012c5bd8289039636d428987330e6e02f406185e712de1c9c37e81a9153a0bd410c8211000208a431481f680bb009400d88f700a624c4246808d06c6195402e893b030e140c49280630316134c4bd841f0a2e1ddc4b489a100a6061c28185170eee1b9c19d8345110e0ac4573830310d2045c18e80c10269018e00d805d1276014c0c3802511ee24c41da891311be02341858329065621a441583a70182221c5128cf112920324246850300c60eb40608187010e0b040e781c90681018e0c38047051a10a4031817f011e1dc2043c50319ae1c4202ec01b011a1954012805d0d8225344928d1709d215d433b8869192e1114043809d081e20ac3998c751185021e00d808d004a0174360894d124a19542748677192e11142ba88691a2e24c447b891311be014c19d8345110e0ac4354882b1586021c4a4405d803602341858329065620ac02e809d8036014c0608179004a0ed4498808d144a0da418887330386267c35b85f7110e25346788b2b1291017600d8345110e014c046832b105603040bc832910d20c2c32a8025076a24c447b891311be28946788949010e253435285cf0bee1a3450381db12be0172043c0c102f2123414789af06de27ac0e4873b0682011c21580630d7d00b649d83630c06109c34d824917f900964a1801b811a014c07e8087003602740168635092a110c687804d05c231841d889e711ca062401285330c76296405089c9014a061c5dc8733133e096433f868110ea221442785e709fa123c0be8cd91152134c1c480a918f1029631a8cc110fe029443040a190da0faa012c05301fa023400d809d005a013424a82e118c20ec447281890c6a110c04380250a860c3449a8bb900eb1ccc12c8880804b09fc5a78935110200942478712804b110c13f8655004a0c6c18c88291036204403a84d30cd22d0c20c8a810a7216ec58680a10ed500962218024814325bc4cf85e7157e375a03ac4431672243401484030749013624a82e1059d00b604e801b010e023402983b5016e0284075802d0a8601d46e982e305c20c2c02680f511d901366e9830b05a21a1c43f827b01ca2ed402684f7104503d647f88cb0fa224a443e892d030e2ee44df87330e6e07c40f9896f133e098c36e8749147619fc3408ca10be2157459689f1008e0f1a03ac0eb076a07e418682e101ea01d4257887f153a) (ReplayFast.packedGroup 6 0x2d3c4a08347052a24ac24588d3120e209418d80c1135e259c4f581c70e6e1b7406c40a3853a208c4d781c314b624d204dc025000200d40388637013a014c01680fd076e021c04d8845126a2504029829513021ccc4cf8a21165624b204dc05301fa0cec1a185430caa0ac418180f90371021e2538599003d01d63438a5e80e3028c012c035005a0004012806b895a13a461486270ca2194c02cc02908c60e4c6ab4025806a00042568689160e014c07e8765107e248c490811f004a29e448f4035805a000402980fd06c6016424e87e7124e110c176806b102a0c6c5cf8af9006a017c6a482d300ea1e5a035c00100b2021c493836300a603f417680a700d601c44a2406b80020164043892706c6014c07e82ed014e24f40c38443109a127431a802d105a03044ef886b128a1664592839704ea008c34c8ae300d6070c1884087924e014c000805901fa0d8c02d894480eb03341b04071888612746a48d4b164a09d438280230d32138c06683890a6e004c2e18d2880d7000402980fd06760d0c2a182b1098a13ec55e85d10c4a290c18181b90162035a02dc443093a1664592839704ea241417684670a3e148c225801d87b6007406b40598002014c07e836300b6028c02c8944806b017c57380351ace022202cc4a70b320e5c00f83a3076e29e452d8a0d05da1a6430785d30c2216346a3401f872e0f5c1e8809b00b2007c00e8be680b7014c07e836305da249c00084ad06c6016c40a806b173d016e426800100a603f44938765129e0a5431b84ad005a25142cc839714f6016c1db8a5b141a070c03889af06ce20b439a86af153d01c60008a5b072e014c07e833b0686150c158819900c610bc3eb865909ce13ac617406385620664181830101f206cc1278205047d016e1eb83d1013601642918ab8805b000402980fd06c600b402d80630c6a127403885a505c2223c330866b0cda019c4b88c791672110c6308399076624d40c380870a8601d407b40878656035c00782b9015602a4318847f0a7e0fcc2dc850902de0c22038c00100c6016c016836300ce0324000805b00c618d41b1802d093a019c04e808700a60c2c0388543068625045dc8733133e2e2c34084fd12fa0ecc49f407180a6061c0388844810f0004031805b005a021c48e80c981be2c9204ec6871435018e02d802d0616000402980630192028c04e8935125606b4440409d894e169406f809c81930b8403140b7814a150a031c05b0002014c07e8363016e129c064859900c6037e335866d12e1032602d830b00a603ac04381c100a60c2c06f818706160ca419580c9035a213c0e8881281d7000405b84a700b618dc04380ed0c9e1a1c07540ed8002021c02d859f01d721140298187061601c406fc543014a24aa038c329065631c4038886703a220a2064c85f03a22082043c02d1269016e016830b0002014c043893d124e129c1708889068a06b45dc893300b61cca043c087005a0c2c000805301fa0d8c4a28599127a253c49384a7072e032413a844308ce05141768337067220b415885d315c634a452181c3049a189406b831101562802064c001072e129c2cc805301fa24cc05281ad0a86222431b82b114f203241db8533141a2af43748277130503261cb83cd07ae10e4308805914862f9205bc02d0145029e2c78272810f00b400083630c061a644a28599164a021c03384a7013b22641cb864f076e0f5c046c21f1a11021e00089450b3200b41b186030d32014c07e8067094e018e3fe864e805b000402980fd00c61a2401680870b321c2c49184370eca173c10e85f6810f00b400084ad00c61a2458380870b4a30e432783b70c42023427489b9013a05045ed8940813b000402980fd06c6250421b89a5034502362568689160e169461c83b70752248a043c02d0002014c07e8765128100b600084ad00c61a24583805301fa0d8c01685990e1629ec59289210c6e009448d833f05da0d1440f86b710f205e43998cbb06d900b600084ad00c61a24583805301fa247c043804d05c222044958345153a1c7c3d2802c810f000425680630d122c1c029830b010e150c4228603055d021e185832906561f546388071852a26bc4124063800212b41b1892700c625140468071010e253a046c5a5066a0cdc0ec84eb053618ac698407186c600044938063128a1f9c038894b05c222241a2830b00a60234416817916620da2046c3970b4a13ac6078a9f012e34c4066838a80c7014c00080fd0eca253c00089450b32249c1b1884d00c613ac69889710c560a6c0468255066902362758d310c4218bc1cb8a9f01761f9c193886b1b6a0cec0464063852a00041cb830b00a60d8c19c882d00c6259c4d7894b0e72070c2f5857d0dda226c2ab408d872e166425684eb153e34c421780d5027603343158309172a06cc14d4087886e13041e64071872e12b452d8965034e076c0e983390712111c1164063872e296c12a8a0c805b2cac49f40258c6e21ea000c05306c6023400d88df0fc2244c47b802d00c601c42a18343061a000449d8187091e2ee439987350e6e1cec393899f0e1e1b743b982f705ea2e3c33f86811942029c2d682690a022cb428e84d3004a06ac16080bb1b9e250a012c6a10d46135c1f04001811a018c0168001003613a4248808710d200941b28b92810f006c0468063005a))) (q (q (ReplayFast.packedGroup 6 0x2dfc5c9867710a6077c2ed8313063e06cc0da8b191116257440b413f838602ec41a88bd1852009c16087110e3204d409d8b7f172619dc0ef85db0a8a06d44c18b18827713dc230801d102d04d6319863711720ebc43741298c4a19443298d59163213cc2ed83650a9e19e432388bc823f0f9c1f985e2822f195433a4111892a2ce2084c491167103e631084e908c503d624585030a1e11b43bb87610e9e22ac1da820d084e336c62084d3117205ec319881708e2039407f810910de03e417088350b020f24033838f01e904262818777091622ac620817b102e336c45c820d09a6109c28787ab0e9e036c07280ff10de2b3c1708c47106a160403383c9071e11a406a80cd0ef903e666d88b90c66140c3d5862b0c9a15b407bc5e70cf903d63d5876108c611ac315844701aa11c43be80db01ca21bc1018da1188d007645a802f0fe605ec3bb84d3009a22cc31a845708ba134c0978777116a180c07e817b152e22ac00e80f50a3213f423f80a9116e166453c86990cd2290c06b40f591561eac45a851101ea22645c288b881eb180c34c866909e6138458c80f50b3222da07ac8b70a6a28ca00ec63508ae11742698777116a147428b842109fa11fc05488b70b320072076c00110d21a2c42940eb82b60b2206cc32705720582064c4e31a2502de2e58458816307640ba40a79a4a3472052c48f14d5024e0a780930295028e07289c4813b2e9c58d85c51281026e50385db141902361dc80110de9018e21a82a906a1014e3298010806b195c68340318d721542016c65309ba152a012c2c7059207cc0f889f0800300c401280230002014c07e8363006a00b403188690bba345c04d808d09e625ec480853513ca28cc2ca869a8137008c01a8031004a00041cb806310d2345c029836301fa00b449d8331065220ac2a18343014a0c4449881c304ea05d44bd406380460d8c02980fd000200940188035005a24ec0c382430632018c04684e112f6107c64b80c10135018e121802306c6014c07e8001004a00c401a802d1276061c1cb80630926110c13a846712f619bc05d809b99d62892031c0230632014c1b180fd000200940188035005a090c49d8187072e244c3f083bb1262122c28180a50a860cac41580c1144a167404d894d0b9e155c0e189af05820c4414682810e2e0d2435d877300c5026e0608319030e0e5c1478c77135e1cdc39d81c30dba1dcc52d810b0a360edc1ea408d80460d8c02980fd000200940188035005a24ec13a818b1262195405b402d872e13a4250802d12ae111464b8ced05e5018e3ab848b0a06146c1fb8430809b122c4c240358046250a018c023124900b6250862b0a6a05cc4ab402592a2008e000805301fa00942d2802d093a018c22182e1111e00d40268c61076600c413a802309e6138427b866919d630ba018c001005a014c012849d00c600d431a809d0886343c053808d00620c3418d85431282209427b8097011100c62218030811b018c04d803480e3204c3c18088806b000401285a5005a018c44784430c6a12740298363128a0e5c13a8035011a1a64038893c811b0e5c26d84e70a462eec1ed8ceb0b62087c14d407180622b6c5094031868a34845dc84fd0e6600c423f4063804a00b400085a506c6249c61c8066805b000401285a500e218cc0318899011a00b41cb8a5b141a086c334881d088e34c2016c00100c60234016806b00a6029c1a280b11269023601280710002018c44c8053006a023449e8945072e069c52d81db03a6087c1c48261088e148c6984035806a2222038c001004a169401683b700c6129c038806b01460e5c6e98ccd07a201541828cc512e1028e05383450146014c058c9891255029e01a88808147018c038809b800200b4035893480e300d40298071127a2224046c345131224ca038c00100c6129c1db80250b4a25141cb8ccd07a202341cb84a70b4a193c291821f13c234c2031c03500a603f443d891b068a03944938063123a329c16f4063800200942d2802d095a1a24327861d0cea101c33984dd0f96172448f403585c2009602980fd15ee01c40318443000200d403a8635094e00940168053014e02c442188471092061c04d8599164a09d4382802309e61384334865f148603245c6409b8886000402980fd0136028c2a1897f165502c60388063088618d400084a7004a00d402980fd0162166459282750e0a008c27984e109ee19a432f8a43185e032664f88728163014c0128001006a018c03a8071088618d4253802d01fa026c49a80a30a86250414a89810e66267c5c5893e8147110c68782b11336028c27b8d4b083a02242d8805f0bc5028e1588655014614fc0078007037e035c0b280c681470ac41f985b9018e0c1c05582be81370cec1a185430caa0ac44cd88c70601018e02980fd06c60bb40388025006a000431b809b0b1e018c4218841014619541588845072e14cc50689830bb62142051c0530a8620cc052406380e2000404d88990b1e00d4253802d00c6028c1cb8a0d0cd2176c2ee8d3108d6111405d8db50f71028e000803500e218dc04e894100a6028c031829513021ccc4cf8a211255028e012893480c7000404d858f00e200d4016805301fa0cec1a185430caa028c1cb8a5b00c62832051c0530002009403880350c6e027404d80fd06760d0c2a181c50146) (ReplayFast.packedGroup 6 0x179c5e4402d805e00b424a8443003a180c31a886f116e274c29985850e0a01b434c8631193e00a41d086690a9d02660e5821280db22d400e86030c3a00bc03189d314f222e41d888ab19b622cc3828c6080c71a6432f8364803b32dc00e405d81fa00b61058b04803b007441a88bb00c601b445b8593005a121c32288b1143612ac24a88ab0fe622cc1da805c80db22ec45b8593013201b429988b8812711e41da4063803a20d408188bb0f820c2c0ac81a702a62be406c81230c9a01b445c88fd01262c64037806307da060c0a782fd02420e020c1c4ef09ea019a049c7c10cb2049c1f6809309c6137c0334123917600b42c988b681b300741768123005d007645d89dd0b4206ac00e88ab094e22c200ec8bf116e036445989dd0fe622ec2d081ab05c221bc45884a3116a140c07283bb076a121c17188b9075a11d43b086b5134628ec4458655155e00745da40d993ba22ec2d080d9035506060608d00828f037c41a41298b9a0ab2064c57f030501b6016818f005a032403688ab094e019a036c02d117601b40e188b70396214c0cd838f0192174c2438cb7077615fc1d688b10956353c3f9804b078a1d144ba855f0bce185430982a9087901b601680c9005a06040a3802d031e11b43f984b5116e15640a388ab005a01b40c78bcd090e017645f804b196e0174094406d828e00b4036818f9166036624c849500cd01b6016806d0193128c458406d996e056440a81a715f20c2c016810311760604236805f11561fcc25a8c2101b221bc3be806d0192063c27a806302a2053c09081a4828f00b425384ad00cd00b601688be8133070c0e5897910a500b645d8cb7116e274c327861f0ece18740d684c103560bac081817d005a152c5148b09045e2c644ff8437156e0f6452b8251013209ba091c103196e22ec3e0830b02b2205457c81a700be065c091877d00da05440a384ef09be048458c87b7053e171c12f41ad805e06ae65b810311761fcc0d588ab035a22d424788e10c9e22e431086350c6e22cc43780e5075a059c3b086b500ce119445f84f7003b00746808816835b32dc081864f0c4222c44dc88be835732dc08188bb035610dc4588a1b09821d9431083d908ca088c6bb41ab996e040c45d80671436188413684668347026403d84390c31054e65b81591029040e65b88bb116e054c0d189d3020622fa0d1c01908be068c45f415382a6019a0d4c193092a23841d8415382a622da0d3ccb702b22e7a0a9c8bb1162054c45f41a3917622dc51485930aad066e2c98ae2833314dc4bc418f8f822c643db86570b8e097c15483ec83172f5443741878cae17ca0bfcc61116505f634489b909d218845f6864e82f3308448d41738a66296c4ab8a5903a607ea0b3c50308e9057e39789a3058e0bd40f281e082b70c946d34145848a182a0a0c4e11b3904fe3478a1682770d6c0cc41358c4a189c3288bb30412176c23480190aa904a63c0874f117628a42c98be105c622e202ec0fd0416043c455871900ba0b0445d80bb003a31e45da83b50c4a2ecc171876680bb1c0c35a80df0bba22c40948817018229dc45a84e909460172094c4f70f91037e4298ba316c902be344806680d708f4180405b8e8a2bd200ec0c1116213dc40b4019917a22fc06f806b116e007441a805b0616009c05d81c300321fcc08782c111561c4438b8715026a1b6c3588141102e035c53b80ad116a102425184e906c9006606f88b7003a12ac00c80af0a9a152407c864e81bf22dc00e805b004e037c06580d10efa075419c86890031037e03588b7003a20d402d830b0176070c3f982c10e2e1c5436d86b101be22ac0a0881714ee2b1445f40df80b622dc06f88be80d722ec65b88b70b2622fc03581030ca2194c6ac8bac821f129c04383a314f1040e2c9806b0c4a19443298767163102be251850f09d22b1433886510ca6043c5478b18803b00740e988b6803b22fc00e81d9116d007645e80bb00b60c2c0e182c10e32009c3be80cd102e02bc0f183330b36195403588bb003a34c432a80bb00b60c2c0e182c10e2e1dcc36d8719019a205c06587f3015e02a445581290ce22b1407a815b1166040c43741298a9a118c24a84a3116603d445a401d88c213a400e406b8b9e1a1c338846108ba153c30f897680b722dc02d88bb117a374c45f405b827e22ac45b805b0b3222f202dc8b700b606d429b813f115628cc45f81290b92176c0b78b19117a19044c1405b80b6214c45b813f1156009c05d81c30efa02bc0668817063e0b0438c88bd1a6222fc035813a80b704fc45588b7072e180c01381d903aa1df405780cb015a0bcc17684a70b32021c698863714f205141db805b089612fc0af8d290a6a2c64279869882bf177c2e58010828b14cc50686310bbe172c2618010827f22f409f88be8283009c0e180d1019a1fcc3be8b1d03aa2e8a09fc8b7004e02ec0e18167027e0bac17081d903a61fcc43788530efa02a405780cd102e0c7c16087170db61dcc0ad8145116904fe45b8027017620d40948c29116a05bc0af87f3027e050427b813b1126205a0b7c6750ce6101c27085c91631059e2a48649025219ca0b0c6790cea194c61a415f8d1200ba0a2cac50289056e1dd87c102f6123c6808c41116613f424a88a8828b30a4251861d0c9d050e24a83b4806b02ac05680348283)) (q (ReplayFast.packedGroup 6 0xc454410980060d6a07fc00313ad02a618b80fe810307040fd855280ff0c7c4fa407783fa078a01dc32f09ee28545d8867880730cac0d24037894e119a006c0c11865002e62e848080070424001800d001600043be87e305d2000c006800b00ee1f8c01b87310076021c3b14037801a002c00187e300021df401b82e90f2900de006800b000601dc01b87750ebe05646108038806f1f8c01d8037092a0d7203bc077010201fc4ed40398fb200e405441a38ab2068a089c1130151026e04d80a884ff156415e40a1814202a213dcadd015109de34980a884e70b8c0544271889a02a2137c8e1015109b658380a884d718ec054416382c602a2134c4b3015103c607880a8829315640a44263896202a2130ca670151097e6d480a884bb246405442598ab22a2a12acce70151094658980a8849f2bcc054424d968202a2124ca0d0151090663e80a8847f2264054423d975a02a211dcbdd015108e65c180a8845f2d1c054422d91ca02a2115cb3d0151088e58780a883ff07fc054421f94b602a210eca030151086e4e980a883fb07f40544203840602a210bc3b3015108462fc80a8840b14ec05442018ad202a20fdc585015107e631c80a883ef18cc05441f38b1202a20f8c587015107a62bb80a883c715c405441e18ade02a20ebc573015107462b680a8838b15642ff41c18a6602a20dfc559076d06f62ac8600836f15641d841ad8b0602a20d3c58b0151066e2ac85a88313156431f40398fc600ec01c8633183d042600680030016042417387e282fb170c309417180961e820acc00d0006002c08487bb05ba1f8a084c0010ef904164048849125e0dc444240ab8156040a054c0011172066c4a4894b02b202a449b8689100e248416e84e91106065c082889f0212188430e8a05137230a40728a3b01760cb438e88650e1e0b040e581a6821302a449b892109460b9c423880702e223cc02582dd09d21a24327810908da323444180e5032e227c53780bb02fa24fa0b8c0a9126e248416e84e90d12128c327810908da0edc1738087127d042605489371242128c49687b10212110c0d640a9929202a44038001031102a6054815902e2252a0b7c35705620c02054c94b129202a40b7882709ee24820b7c15905ce211c05484d302de251c0bd81b711e606e654b8be3146906de490815905ce03f4087893e83570cb468140a99296252405487b1129206dc40380011172065c16e81ab113d06de287819b005d06ce2548d10835f0cb45c941a5824e34f20b9c325022d02a60548920820b0c2c33a81170cf205cc44f85e106262192054c949034a24b45028495088600a44a5893f1a620d941d8848101521da429b86310566041461e41ad987a0f2c1d841a785ce211a0d2c1591292069444f819b034e201a0d5cbd51105069e5ea8b70834b252c4a48159032f1954192868b0ce905be49f816f000222e44a585cf0d1e065c0ad8827062a227a0b7c16f1241066e1748948832f173c3478cdf065e05cc339418f8886125c232418985d222e20b7c16f104e24fc00088b91296060e27b85cf0d1e0cbc33c416f927e25240b788f3000222e43018cb312420ba4173810e82df000445c816f0306211c173894882df00040b788b88307060c4a4413f865a04fa0c1c0011172164c174880702f6000445c80cf039621944a5832d1611033e247804b019d05fe07289ce82e7194c3288d5482e31a2c4a4416f8d2a25220acc0011171054e5bf83a114ba0022094c0d11675048e0bd80ce824313d41c98ca2822714cc539410d803a22f2082c113021a1202081c4cb12b5029e59180a70ca225ea07fc2f705ea046408d8aa08043140c010872281f30cb44f640d981de16746888a5903a60e2204fc12910a5025e1dc8013001200441c3838b08c501b631386530ca211a440c80090749018e14b8216805b00b403184e90d120d94338816f0bb617242a3866f149e2c62031c02d0b0a166c2cc80d9012d00b600e860300da018c41a809f012e18dc06c8533005a040c1da81c316c1027e03688ab003a018c41a858109d2027c34483651166193c4e9895f0c6e22e42ee886f0bd607bc1d68b5680c701b4455801d05c221bc03188b9020a15ec0be84e9013e1a2417580bb1166193c3f983ad01ca12342398aad01f21d140b8838f1b2a14c2036c06d0c5614d41048d3080db0e5c519829b0b920064104846a80c70b84437801d0c061f0417589d30a661fcc562868900c601b40b986691465025e082801d0c0620d4603802d076901b629986331156123c00e84270c061f0452c812107560ed4221806d0c620284445834d014a1b4c3a280970e3e0b246eb84fd0a2a310426980ff16720e3c1e041218a6618cc6738b41043609c2082c8ab005e22d400e88b90762336c0bf4103915600bc3f9804b116a00742c0863701b214cc01688b3076a03d42b98703164d036645a88ab003a22e41d88cdb0e0a22ca036c6350586143c0178c61076200b441a801d0c0612540c4869913ce1fcc455848f08861f0445688a70ed61ddc4cf80a50e321ad4036888b102e05ec06081051942042c06d804708fe28f4027833b06a60b144f880d905820c2c17f8227035d03660e488b716be214a052c34d05dd025e00e8495088618d43b787a500da205c0bd80c1014901b600e87c109ee022404b8cd91116) (ReplayFast.packedGroup 6 0x176c3318011002600241b284690e6212a406b406f8ca60d2464b834911ee189432886531ab215540e18627083211a405d83650caa07c42ca82c904ea0f3c480840d0a86253441589310bd6337c0378bdf01da1eac189836a86af194c64b43498ca2194c6ac8627083211a4345859910360354066832f0e62365c33c414986a21a2c32a85430ca2194c6ac862500960d241ab84190222052401d832f19b6359433c4357891e012c18a8a3502461b640e181cb0dda155443385bd18a50d4617682d706c90d2632a85430ca2194c6ac86250bba29d42aa841905da070c18a848f0245066e0cd80fd0ca6194432a86250f96225c41f85db124a164c34585991246337c475881f0096326c18a834710ba29d420082f30aaa123c0e18122868f0a2c0e586ff00fd066e09d87ff05d2249209fc1c3039604fc42e413b8ca619446ac83450276164c2cc82e9101205043fc836502221bdc16b413b827600bc40580a70ca2194c6ac8667152104ee40586510ca635641a2819b0c4e04ec254866712ad0d1632986510c4a153c2a985db0bba0d0e0098d5a827719444bd86530ca20d0c2ed85cf0f962bfc1b282e902750d0e33c868b0d1e066c49283650952202a1a0c90109e6249219fc4c712110cf626684cf0c610ce60008852850717b4141860a866f07c40e08a32828f051c19ac2ed0ce902a618b80a8811f13d404741718afe05c201cc3e70071015e254805685930ac41644129832a04a20a3c2b1028d034e25480d286670bb4686402f8d1e00ba194c50f09f50c9e28784b68647143c34d431d8a1e10f218dc50f08810c46287850880a714b4029430f8a56014a186c53100a50c2e283805286131374029430789b6014a0d0c1a100a50c16248805285ff126c02942fd8a42014a17dc43700a50be6219805285e713b402942ef894a014a176c4e900a50bae346805285c71a5c02942df8932014a16bc4a300a506760ce805285ab1a2402942d38d22014a158c4a100a500be346802e84731724519418b8bb608e20a3c6270ca2194c164414383f2085c0eb409f813e244a09ac1d90225027e0a388fb05ba04d447f809f0286125410d8906826b062c3fd813510760ac4473804b10ee23141ee87c7082a104c208848d01ca11d43b0875d0d6a268c364810705960f0405e80c303ce1d041c142b1813e050c11f88fa813f0b4c04f8916851312b4029414385120ac401782b100a61fec20a84170826104416a883b0286239c247857f00960f1c3a2899f0cf9050e15882d500a6244c0a1883b0ff6105420b841305ae122c47f888f05ba1a5443b890f03de0b7a16bc83b0ff6105420b841305ba21dc0f782d711fe223c34a890f05bf19f42be8c4e85af105420980e518da11d216ac2e712250ac615882d392261a5c0a342b19226105c209814705ba21dc1588b1105ce15e441d81ef0aca1dec3d28b9085630b9c3fd88ff01ca1054209883b03de31b423b42899226062e1748147800222b20a1c9130b32241a09ac00105ce22b207ac0b31afd027e345802e80cf08fc0a1864e805f000445f8067005e22dc044c6530ca2356409a402f80a622f401780670112150c04f80f5092a09c207ac7f31166062c13888b3003a1fcc253864b115603d44da870306620b840a3409f803a1fcc40b80c102f609c4253849505a622ac459886f01ea0b8435a8c93106902260178053117a019c3f9809f0c5e0adc158886f0112205c060828905a700742538495116603d435a8d00811313dc557864b0111027e04f8053117a00740338289094e125445588b319b607dc4cd81c1116d0a2645e827100cd027e02988bd005e019c3f98443088a22cc169809f051211441384289851219c204fc48b102e0304281817b16960394437801d013e09c425380f50e320b8403f883485a7019c45e8aaf0513192c138c02d116d057e1a6815e83b70d3413840ff872e12a407f41b3801e001c06b40ef83f2085c61e4057872e015c07781b303a6076c0df82890886032c23342d1872e2f9c4e18468859f0704318405f83ee08144c1805e859b180c0008c8080a7014c49d42c99206016215fc39704790af62e48cea815327dc05440d989520362157c68f15510aa610282a8855b34ec51d81f501ba1bba154c391056618c2151c32d0d1e175c59084490ce50a7e195898c81330a2c04c405380a624720b0c3950df5014e49e8001116a2e84151890300a6218449a82e910060b9c421810f11de058431286531aba35642ed8cdf0a9e208c14f81fa82c3012c0e58a15176a208c49c80c1051616045b4807e80a70cb40b0896314ea19d43cc85e100a50a8e32882a9054619c42e48934855324d42e485351a510a8e4778001116a19440d58861142a208c1748803053e24d42e4821b03f6116c124429f8002030445a82e71086072c03f804b0e2a1ac450c88ae853b009c06b40c785ce000445d405f801e08cc02f80c6827712a40cd409d888607e4318406982760fcc04e894e80071f4c0348002827722ec4a7813b032e253209dc4f309c22ea2001c0030275029600180a481d3000c07440d980060362044c003011101c6001807081df000c077429980061f120c8c00303210a5e0018c0a81c7000c0714295800630b2147c00310ad0a3600183ee8513000c4fc428780060fc2140c0030715069600183e482b3)))) (q (q (q (ReplayFast.packedGroup 6 0x26aa16cc3ad0bd6261a08ec84b00020b6445e4119823a04640a442df99b62502168c13912490b262ce82d0858f111c14042a78caa0ccc33a429b85de0bb436242939a3e04ea073c0e708e101de0e081f314b201dc14642618952255a116c1c10aa1056e0078bb482830c943ff88090d1e056c08b85c50281082601785a280c707ec0e081e0808b011403141bd8b3a0a6a0d3c2ed0ce105e6104828904c105a637c896f1bbd022e0848300804b022c012413f85e619c208dc743146102de08d811d04a5006e00d8bb4807f0b9c41f82dd10f600fc0f782e90ffe05e40d38487016e127448d850301ca1c9205bc1a70c9a05e401f82e7107e1a54475813f0386072c42e891f054e02dc6378ae30ba627cc30a83fb037a01ec18e413f82f200fc16e887b05ce20fc17487ff0d2a05c409f8701069a1b6c44b8a35103e05a449341a782f21a5423e82e905ce00fc16e887b0ffe20fc31a891b0a06039424581ef0e4905e601f82e7107e0b7443d82e90ffe1a540bc81a70746190c31a891b184223ac0d1c2fb07a20f640d18a2682f30a2416f8178834f1a5423e403f8d2a07dc23e82e7007e0b7414482090247098448f40f985be193a01fc927034e1a5401f885d054e03e42eb8b210ca2194c30d83fd0f9500fe116848705ba21ec01f834d05d21ffc34a812311d6088c371412386260b9c41f82e90ffe012c091891e807f225c4938325007d04fe0f78171139a0b1a091c2e7107e0ba43ff813f1ba6048c5be417982f223aa037c29300de249a149c59905ba21ec149888f12350a4e3ff8265891609560c080e51321082614482df0769066e265831082fb1114183895681e3072c14580f082c303041a340f1963a2c5c57a40df842205f205ac00f16fe0a1400840898b9a1f3a011c01d004616f42ed85c90bba2c64458802d0412121c32282d709561254253864d0fe622cc45583b5084e022441a82e110de336c0168495116612ac3f980e5003a121c25388ab076a0b5c2138089106a003c22280f10382095452c898303ca1df405a89ca81132e8c2c080df00961c0437e874b0f16312c30481c10bce0742011c8b1001e00b4325864d0ce20a4c104400f801e006c011808905ce22c2044c01b0046003c41f88b10112066c0fd4089801e022400d8023196222c432886530f96337c40f816111d618942a7840107f60ba457786790ffe326c42e8377068e186c491425d81e632ac05c816b0621058600d80890c4a0582054c0011179027e04f80a884a7027c4b04025813e0092110c09f04c907b604f86bc83d7027c0f541a5813e07b20a4c09f0ea104ee04f86a681af027c4f840af9a7628ec66181e70d99023e1a681ef1601022632986510bb6003c3e5406f8d1602ba00dc00f124900661be8150802b34ec1658af10fe1003e00780150002052445e400f801e0eec00a801b02920222007c0150ca2194c6ac83450032003c03780011155003e32886531ab218942aa8221002a189c2ca859905920694007801309e60d9423484a9079e035c047813a8443194c3288627004e00242798468834b194c3138651059216642ca86251ab2155400a890109e60d941e7840d03be094c09dc67902920c8a00cc6530ca2176c008801300121cc42cc8c96802b005400c859d13a9006600a86510ca63564312854f0aa629642ed85cf0cc60ffc00883650e62129c1ab40158ca2194c6ac861d0c4e18940d2854f0aa629642ed86650b9e198c1ff801108d20e24000825d0032005409d41b3825e035a0d2c6510ca63564313862503e6165c11085550bb6198c0088013001211a400a80010efa04ee06b812f0275005632886531ab2189c1b2846905de125c06580150ee9052609d86510ca635641a2806f029206cc1a4413b8ca2194c6ac8625034a0d140a4834106a20cbc32886531ab2189c20c846901a206941a2806f029204ec05d86550386152433c85431096202c6778a0b01da0c4c1adc28b0dfe0b021a8c6510ca635640d283510689069632886531ab218940d285b70bb6153c1a8c1491055069632886531ab2189409d86030c4e106423481a50a9e154c2ed83ff05ce33ba0d2c6510ca63564313841908d218940a481a50683325c2aa41a583a633ba09dc6510ca63564313841908d2189458d85550a9e009c09d859703a620a45d480cd034904ee328865316363564312854f029204ec07e894d03060d0209dc6510ca635643128b1b0a9e189c20c8469027606b440480d110510d2640586510ca635644bd8a90836704bc07e81b30692212a0d9c6510ca63564313862505da0b4c2348c2f0366176c2aa8679004e0cb40ef43498ca2194c6ac86550c4a05ec1ab855503862e6c06743418ca2194c6ac86270c4a173c2aa834108d22c8401381b303bd052603783bb0ca2194c6ac85930b3607ec1a8813b029221245c68cdb09e60444420406f8caa01bc2c985430b3616640fd88f510722f4c5b6406f8ca2194c6ac862700de25ec234406f8c4a19443298d5900de04bc1a48555004e0d7406b835b01fa074c09d81f111ed0d7605d86510ca60044279836511ee189432886531ab201bc09783490aaa070c32a862703e2165416484930a86253449883150bd62f7c3cf82c086b7189432886531ab201bc09783490aaa009c06b873101fa07c42ce813a869319443298d590c4e) (ReplayFast.packedGroup 6 0x7bc0f28925025204944a641298382364c51982491ab2090410881f9076a078a092c58111ee0cdc090cc9712a1041e491858111d5030e0ea80c8817b160447c4011841e041c0c280c301790026009800900220e2208dc18101821b5207bcb8911f203f407b810f128903de49982e30916039447c80fd0c8219244a28503010e0eac0df847503821d843ad89a30f4a0b2c0f280f703c1040e0ec80c881f70d3417a40f98c6a03e2069c00f04d102d61a68de31bbd025631a8495088635aa049c1f703f6071a048c97512b101f627982ae80e70c840644069865a032201dc8b71282247c4a288250d1e00ea030c5010cf901666c2831c8047074c0de40078046000c0648059117a23dc034880b00c2202c197814709ee01cc4988943001e0e5c10f828516fe001c5638cef088a06d4154888717aa150c093807c80e713dc2498d4b1546110c10e8901055233ba036c48b0e221d640bf406980b222f4197800311ee008c27b8d8f01a204a40ca812101a60b6c0398091029603ec50e4061865e0bec4a685eb11ee051c27b80610a860c4c4a1800f072e0a1413a8007126202ec5ef8bd50f56221c38c89f50239018647b832f09ee195414f8943072e0a1464b8275000e111441b8189067233ba02cc023000613dc00c832f0d16285415986270ca2194c4788039894e0162011c8b100720cbc0114039807222c2001c003124a000c458832f1962008e011891e80731a2c4924023801e0acc142867309ca04c2001c003065e22f400cc023116d001623482f708d5000e1a3810309ee0eec13d806d00062634313800f08d2101400c4003877601b4347868b09ee00140018b7f02a6001c6ac8547007201846c78129076a01cc03d85fd05b625342a1806903ca24c466d81e280d3221c49885030279018627b83bb00da1a2c002800302a634f45bf80071ab2049414c8165007211142a685470cba1a3c193806102a201cc04a809100d201ae31e826680d316f4178822503fa2534213857b0a86221c1a6811a80c30eec1be806c800f13dc0a98b7f14ba11a405a80130501001627b840308162064235812905ed000e1dd806d0d1e047c34584f70192178c002846908d61884221844701260c9c09481950296000c143807300f204b41b9806a800706540a580610b6216bc08f85bd000e000c096808305b60b941038c7103d2253431480c9084e212c145860d0f261c34381824b013207bc51540058b5e16cc1dd806d0cba1a3c34584f7071e10141d28151029e04a4002818d052e0dd41bf816b025a0d6413e816f00d2188c3178c1703ca265c2138487064e12141d581b703fe23641df874f0e060264425406d89ee0acc33c806d142909ee1a3810309ee0eec13d868b056619e450a86510ca60d4400984030baa04441da835705be24aa1abc4f70d16285431386790ca2194c009840308c6175430e86250c9a09321a8c0cd01aa1d8a13dc0cd01aa1e3c1a38103019209ec1cd898d136a150c15b8943192e0dcc575427b81aa034405d84f706260bec4a1880b06a225340078537084e26342de835710960474443834d1312046c49881fd04f50d5e0e5828b170e0b0213dc1f903e609ec0ed85e70f0e18121a8c57907760bec4a1880b129a0acc5bf85810af6212c08e81fd03a6221c1a6898906f624c41128c7304f50d2608e8886868f22dc27b82b3117a192c016410382060d1c1a489b4868f13dc5d9800f068e0d2616a88bc868f19e42ea830105ae22f2081c4f7025e0b4c0ce825f054e189c32886530206004c008809700120b5c3c7410389ee19e454488190816014c066810302990bde221832680d7195c15b806a83370d3417b8b81138d03be22180ef042e066c0fc8acb1545087622180ef02ca066a0a3c2d3028d066e0fc821c809f110c0fc804e82fb0ac40be416b82d6066a1a0c6f102750ce629b82b70c610cd64cb815886030cd433c86270ca2158c23142cf805e006a159c00f0ce90a4e00782ce843b110c249821c84cf0acc6a8425f85a60cd20dec5370379087610b821d02da25f2064c0c910d507362be8482817b02f40f541c78382074412682630b5e08ba0b6c16d062103b60f782ca81c30b74033826281bb07ec12440d78c6a125422182dd1ad5032619c886310d20b9c180834910d203b41a38811068203f4064810f00dd0326417884f01ba0c04060800f01da21a41a0885510b2012c2478a350da61b644b786b10d9203240fb821b0382026c06b88670b02109c53683c907560e3c131855281af003c5da825f08b608f2064c48f009615fc0f78a691432223406482670386071c0e680d7008a333c5cb8ad481bb0c04060834110d221543da85790b3207ec2c9885903de219c025848f146a223436986d901c203744b786b114d2286402280c904ce0a4a1a4c2dd10d10d1e007832f0ce619d42728350868321a41a3886906720b8c1a0821b10c50d064348341068f0b5c42e434190c621ac1a4861d06ae0d4442e817d06820d1c42c435790d621a419c82e3034e21721a4c33910d221ac171864f10c60d2442e43518b921f6a1a4c00f034e0d062ed8340868f21a419c82dd109e0b9c41782e30602308468c885e868b0b5c32743418b92151c39f832389c2293a180c3010fd903b6076886a860321a400082e910a509b6144826c85f700bc05342e1860a)) (q (ReplayFast.packedGroup 6 0x20b203ac2e7007f000440b403b891e1b5c0854031851e0c0a010c0a7002b180c0988015025e0d8c01086030075008616e8015007e060c4448695007e05e40108015030624ca010c695007e05e4173826b021e0ed400a81830b2600c416e80750a0609240fb81c1032608ec0eb81d104c6150c0cc81bb0bce09041a6815f0f561a1200ac03f00620b9c16e869500ea09ac03d810f02f20ed400a87e91026092c410821b04ee04b200ac695007e01ec173826b021e00c416e8075002a1fbc43a80cf0192222200ac695007e01ec0bc82e704d6043c01882dd00ea0054010816511da033c0648248804301ec00a8695007e05e4173826b021e0ed42c9803105ba01d40e0821b0476121c0cc80cf01a5005634a803f02f20b9c135810f076a00c416e80750c060054139880c802b20043fc81ef004200540a0824880f709ac4128805006200fc34a814b047e2dcc13582dd00f601d4495816581ca060438d80ec829700fc13582dd0d2a00c403a814b0fde21d4067888903fe06ac69c414b807e09ac16e869500f600c403a8805125623c4060848b0096033c5728165128901ee52f81a880630b9c16e869500ea09ac3f58831029620e424780f90b2621342e7800f161214bc3388377065e150c30d8615101e0d341fe817b01820c74051807b108227ec0bc8030832709dc10d41798c6a12544dd41658412150a0a5c0f905ce09ac34a8603021e053a07cc2e7108901d6166828100ea167c144828503460e8c327407580ea164c13d82cd04d60b74140814b01f205e203ac91f04f601d411b894480eb180c098827f050209bc0b2859f034606fc03a894482cb09fc47882dd04fe2204143826904de0a0413f8ac902ca0b3413581ef02e21be44b781931266246c00a82ed02e5064e0db82dd04d6064c48f4287850209fc4224269850209fc422826f04fe23c423682dd04d609a2137c60304de053a142c60304de0076000814f003909be16682d704dd0a0630182e7026109fe166826b0c06164c07c8001003a0b74173814b037e068c0bcc27d0b260b343018001003a0b74173814b01f206fc0d1800f1612173c5da817906ee186c17982fd0062187c4dd427d849221320a5c1f7028e052a0d1c2cd04d6068a0b2c26b02ca20320d1c2890345033e0e5817b063e033a13dc603026109ae30182e902610666061819884d324ac3aa880484cf031c42441df8a7a077c2dd425b91561a2c47c425587561d14536424991120924406424b903609fc3f442499266308447c41ab8ca206aa112cbd30a850576112855081930574064424384860c0208fc243023d000e1218002800f090c003424184863322044c0890191067e0cf80c884130824064405f80be032211bc2a3019108d61218342826b04d406441ab835603220ccc199019100d601a80c882ff05fc06440b181620322119c26b019108c623780c8844b1f7c064421788760322107c2950191081e46480c883ff2c8406441e9960603220f2ca750191078e11880c883c308dc06441df846a03220eec5cb0191076611980c883ab0cc406441c7854203220dec24303bd06be2ef80c8834b1784064419584b603220c6c5dd019106260ee80c882130a94064402586760094084418585fe0c3a0bfc53d0dc1031e063894c82bb003c6cd40eb82ba03aa02bc59d00ad03fe31589ad01fd05e62e781a682d3202c16e816882df06bc064416b901605960b2816980021fca0b2c2d5100a059419287f1065a03240b782d702d6202416e82e70fde052c0b487ea82df0b540b7880502cb0acc672816482df0cb406482d505ba0c943f887ef02d6202417387eb02d2086c402416983de15f40b4809882d70bac00087f302d605bc405837902f20c3417c880515fe2ed20bcc2d70ffd05be175816b0dca19e20b5c2ed0ffd059618482f31b1904965c980c881a7206c12a88ec80df1874311861f03ee0274498405d8bd625d44cf867d0afa17ac213842d0a0614140d2402d847a006c68a80d28023004402e8125195e0594008805d06c600b407e812502d6249c01f810700de207c0078cf5000d05ae008891e82cb004409281ef0586082c0a9c14b123d053e01f8922829705e410d401180ba07bc09281f70af200440a3c2e3068900460f7805d024a15e40fb8011092a193c1b18cb7028e04942bc81ef03ee004424a864f0b021c4a008c147024a017401681ef03ee15e40f283b503c6075c2f381c11a9a1a5432784871256234c28180e50cfa26243d583550021051e0f78125047e01740a3821707560b8c345802d11c624cc072848b1312059c1aa876100231ad40084147824a0174345869503de07dc2bc82c30416071c4a2405d80ba00b60f781250af2051c0a5802d03ee0b5c32782d5000222fa016c14b005a04a600088b6805b052c0928147025207bc0fb85790586082c04980671892192c000802c829704940a3812903de0ba440485810ff208fc345880c828f04940a382e90ffd051e00088b08253049430181290263000400e412983de15e4092869505d207dc406803f00ce09cc4024125928604941f98001117a2544094868f003625ec492412983de04940f2894d0b0217ec0948924825b2f542a14129929a160447b8951001e0fcc00088bd02fa11144bd8397035e11a413080c9000e01b605d880b00da01fc41541258af2) (ReplayFast.packedGroup 6 0x176c01c423f873a00e211ec3a1007108e62a78038846f154401c422d8aaa00e2115c5570071089629a80388443165c01c421d8b9e00e210dc395007108461cb80388413167401c41e98b3200e20dcc17b0371079612881db091e012c12a41d992a201a416981d88113222403482ed110e222417181e5114202220ecc2ed03d1045e16982ed022d06ae06681aa834b2b2c0a6c14d08f506660cc81a48063049c01840bd9a760d3c05e411f85ce2132069c711133e271a008c2d30346034c0ec811f054e24045448010828728844e8820c8023102c008408f849e023c59f814283ff0b9c41f4021929a008449241ab81aa1e3a0d2c1850f9506564058a4111ed05ae4a88129802a253a08fc41f0ce9014e17289e8807f06a433a401186660044029803e81f3212c4a6816111ed03860b5880c814f000400c88bc8073251409480390d16250a047c5b10b5e093a01cc03905ce250a01cc94316e6023c42281a51286005407c811f014e20142de80e10072247c0ca81a281c30054422825901c208fc48f4039908a00544a0828b100a2b2448f8195035219d43138651007207fa0cac0151282024c067871511e21ac40d5823e811f250c5b98845034a250c00a89410516029c4028ac9123e0bb40ca8197034622740b088f104da096404741f5844208620d2c0690349059618481a102c906ae0f78098834b03e40d581a51b16228448f41d98666076207cc94301ea247c40289430a5e22740fa86510ce6068c00a8941012a03e4478823f05ba22045e98bd5108a0aec49540f9802a250407c81aa83eb08246c581f5123e13cc33c867100d2189c4a1801501ea00e44a0880511e203e60b080f88413247c102c65319a907fe52088f0832b005417682d70329055e16b81d482330d3408c40df8926087202cc15700b20afc06f41ad840a2b8204dc15700431a3c0104059802a1a3c4a1802d8036003c01685cf035a026c108805883eb068c0cc867883b3068c33c415b8d1e056a068c0d1031d006600c88be83ab0c1c368405587ae0f4402a831a82db1d640728503091611c20a6c16d090104be0978328807f053401f41bb83aa00fa06ac0d5007d06a627b803e834f0cac01f41a3865e00fa066c0cd007d067627a803e833313e401f4127824e00fa08cc3170231064e15a8192832b0acc121403783ee00da02fc2b700bd050600781408117030c0454065863e01920aec0c302b900b600a802c820b031c08240858cb20212084c015021105be00a82fa80cf0e8c03341678a6a08e2086c65102190546007816e80c707dc031410d8b922eaa065c0ff0195041e47b801511e903be06280bf04a501b60da82d100d902f61a081f4814f03d44a140038182000c01f4093818201fa02cc0590c2500460a8803e800f0044003891e8023001c00880bd002a041a008c0bd0022000400388b0802303bc10580a7021a001c07a87ff1236122c00a820b05ba21ec049814b00220eac1658bd702cd043600a82dd045503be2be8001021a02f4003814e817b2494003c579017a03bc003857d128625341cb8a4b12a225ec16741219a7e00fa084c4e1059d001e077800712a101b60da8cef0211001e03680ef017a00042bc8943072e070410f8337001e08e40c68c9712f6001c2228a5d04c218c4084c0ad053901b600080ef017a15e40848943066e01b40be812080db0cdc1cb8391110e01bc310861f12a208e40c68c9712f6001c52e826100d9042630f80ef017a15e42be8943129a28cc2e7895081df02f4105801501ea03bc1d181f7010e0962077c0bd094e00042bc864f196e15e405e84a70c9e03d41dd8001041615f4084814705ba1a2c07780f7101903be07a84a701dd00de1cb80870382087c19b80c3031206bc0ee82c7071200246988037015a130c4c14109894e042205ec0bd01c1064e0798443067a0cfc05c845f089503866a680df802a250a05ec0df0326038405e894e8327082c2bf835f11e9038606f80010af20704070822d0b9206542c0894d196e064a0cac8f704b6064e0fb8067049903860e080df000215e410581930b0223dc455825b01c1064e086894d196e03860fb80e081bf00042bc8603002a04346e189510d1e006c11e85cf005a0e74108805901bd0616272803e8307138c01f4141834e176c2e4814082f30c2c19a84d082cb0c2c0c2415f803625420a5c91b01ca21ea00dc14b05d60c2400a801a82970054054814b0b8a194404a8157802a24920a5c015158e005417582f30037006c4a1411985ea3244114811882830bb4177809682630054133412d8886124c68240eb81d6055c620412584ae2342085c8f919b624ca07ac0f509560ba4085409183de026404886f882170004084c271117d03d600082e911610346068803e81b3003c09240ab863202aa065c39701b2032c2238c1281570c7c003803e80a702ac02940658516072c03240d3833a00fe01f882a812b0b4c0d3408b80e62ef40ec82b7030e022c084819480f70b1c60940759472084a01fc07505d200fa03ac075101e000440b82dd00f6034c12581b7104a204c03a880f002a20a440f82250c6a1254221809512fa26ac0058c3d08ca061c25f80f481a720b403a8001102e1a2c412810f103d01ee03d881e814f0b8c136407b8002205c16e882503ee000440b8075002a07ec04980670d16))) (q (q (ReplayFast.packedGroup 6 0x221c05482d3034200440a0816502e60c3c0ea83b50a8613f405d803b1096034c03f402f806e23dc4a8802d129a109c00b80ab110e237c3f0800f038202a4027824f00da00e4425800703960a2c01789310a060164451860d0bce17a42e080430a860c9433b84d312f608342dd87770eda089c38c870d0e06091c03f8bc102661b1c07740438a060d34661813d02861eac0f384d500b500be00b8951006e00b44a6828b0396001c47b88df0fc2000424b8443005e150c05289ef0df21c24388878717820864032807f1146012402180bf0bd2046412980b7163e1cb426a84bc809f254401b802d129a02a447b8427110e237c3f08017001e12e4270804f1262140c01c884b000e0a2c02c88a30c1a17a42de85c100da19dc1928543198604f43d581e700b71c64077807e80b30a2c0e584890a061e1c3c9879112de1d644cf87030ee6039c07581f5013100e601c80a8809f254427080a9110e005c0008497005e01640c780390a8602ec425834d00fe013c38840378002032c01b40598352034201dc1f300020bbc1f981d5051a01dc0fe81d3024900de00b89510002084425481f1043e062c0b38323046900be00081c1092e07e4221803704b200ea00bc951038206340cf802f072233cc00b826c807b06a40dd80d8805f00f4054402d805e00b201ec1c112a206340cf826b0466003c00080fd00b2054404a806d09a613843f088df110e253442588f712f6001c213805b0a860d344f78143126233e40378497029a027405283ab0e221d1402f81c3046e08b4100838f08c204340ef83c303c61e3c01e81910166045202fc3150b560b0405d80bf018a119c1c783c30092017c3d58b8f179207b405781eb0bce1a7c38e86c3044e043202fc9a30e5e34ec07d81e71615016e4a8815109e613840c68069019207040cf808b0f1e0dcc103403b8002070424b81f90142053201cc2e5000100de222808500720964146402b8382075c13c81d08003029c015800f000207dc0fd81c105ce0b74345864f00ce098c11d81d704b606b2015c00100320b744068001006e00ac00c82e70b7a07ec0fb8147002a07040b5884d03960a2c01d88f9011e03da01dc581148100ae01b800103ee07ec00a81c104d608bc06e802b007606f413181b1036a019c1da80630c96110c04e81870b6a196c2fe84c309921b440418c3708fd00ee1738018806f00040fd81f70032070401d81af03ba0b9c01b805f00b6061c32c80810012098a02fc54300320b9c0fd81f7028e0704444816b11f221341a681e480b7016c17381f703f60704039805f04760e24042800880b708f40c48080807707ec0fb8019028e0704135822f033e04d406e80c304c608fc07482c70756019c1da864b00b602740c38543025200ec444405b815a02cc15c8c1702b2150c25f812f00e205ac01dc8f9109a029402d4017888a0b1c10b8203018605fc0094001802e0e44161895102d20d2400080a90076016447b894d017a000c05581cb06b502f60c6815103b201b426981b880db003c0d481a30ced010615a844300820972023c23d01aa0012020c28d030603340c98004802f237c00b403b842209ac10f824f088a2974036826c802f2544007803b110e1f8400080a91016005c1768277012a097c00888f7049e0c94001804b0a8624c41a680e5091a2a740518a6f0e3a05dc0208729013d005e4a880a900b2202c00088870076003c0e080ab01be23dc001803103e6005c0e1827105821c440b6893100de02740ed82b90a8500c64a6880b001e212c07c800703960a2c20f81a3154e065200bc0010006123c0548059129a109c05587e1001e070410581f302c6044c125838f049e138400b893102da03944c48bd50da6003419d8543034e00c200bc445038207e404e828f0a860d340ed82510e221d141d582c10782005c0e48047017a03ec0cd82290f56268c15640bd8e561ca438f87a3069602f206fc03b0156202c443821104d6087c06f824f038624c452e816d01761c44160427785da09ac0be82b1031605e6124809680971114182817880770634119826b0152202c0ec884b11ee01a40a8804b0042134c0d4817b018200ea110c221018d0066000801884df072c3df40398cb209ba016c02d0071056e0ad80388283050401c4109821200e2035c06b007104360868038806f00dc01c408b811600e2065c0cb007104b609680388313062401c40b1816200e2081c103007109d615e803881ff03fc01c420f841e00e20c6c18d007108ce11980388193032401c4135826a00e20cfc19f007105760ae80388187030c01c40dd81ba00e20a8c1510071036606c803884e70acc01c42719b2200e2137c3390071008e011803884db0a4c01c426b866e00e2134cce50071003e007803882fb05f401c407780ee00e2133c2c90071018e031803882cf059c01c405780ae00e20c5c18b007107ce0f980388227044c01c41c1838200e20f8c1f10071087e10f8038845f08bc01c41fb83f600e20b1c163007102060408038821f043c01c4187830e00e2095c12b0071007e00f8038810f021c01c426187c600e20bac1750071096e4e1803884b3291c01c42579ab200e212ac2750071085e10b8038849f325c01c424d964a00e2125ca59007107760ee80388493172401c41d383a600e2121c595007106be0d780388483) (ReplayFast.packedGroup 6 0x2e002802b124e0004001800505ae0b9c16e802b001a17ac00381b7011209f442686351812110c06b830b09fa002c12b80b50256150a006c009000a000c098800d039600740008003002a20240988007036e0b7408288850c6a0b840b880db0df225bc076400d800a00ac0b54009801a0022009c2e7000500360008003000e041c2f582dd10ea0b9c1af8091107100260038005005623e2002c001000600242f5800d0af6004c00282e702d21fac3f7828b039607bc03a88a2800b004c004800d000a000c027800300760004001800f0d16068c339867504d2101c2de818518a61e4c38182e704de2e32009c00500060064493400d800a001c4754009800a053c001400580060b740008003002a001c0db801300a204142f5801b003e005c18f8cdb084e15ec40088cb091e0304002870f001a0024160401f8002001c0018015036e004c082810b001e068c345803e803700040038003002a06dc00981050216006634580c8802f1fe413288ec802718d42218495034a30f4232400380260b6c0008003000e23dc44380170bd615ec00c809100a6004a00cc02b12a1005e001815f1299004e00388f70006202c009811d12a2006c015802d02c22532009c0011016001c47b8003110e2544007801b05a600e44a683250bd615ec2a1834d124a0bb404a824f009624c41d68a9d17ee157a008c325022d0016000857b0e8e1db43c487a3000217ac030842718a600cc30582830b8216fc1488b2b02922c7c0aa8c408007249400182db0002254400780030586001c40588f70692082c008802102de336c05e893119f203e403581a9000900460d180cf00d100160d580010c7a110c0db8047000a0a6411f80e3008203cc6558017099602e2001c9250002254400182e5000e06dc008860306be17ac47b88871096336c5e98091126233e42a1806902a2125c0d2897b0c46078469681c502190046000895100060b9400387e111be23dc443884b0042068c19280690a86072c1a68ddf0e3a1c8438787290d6201fc50c80c50092027a001c951000e000c40588f7124a212c00880cf00d202f40104011924a001c0d1803d02de00c2001c00112a2001c00187e111be202c47b8925110e123c060817b002217ac66d84270af633e400980ab001a28c430582830b8216fc1488245163e2a64160400d80021e1c3c98975133e1ad42b0867f058a0032009c001000e23dc66d893102a2071c08184d312f62a5c11880b10ed6150c22d80a48023000400388f7091e003c0db80c7003e0884347821d02b60aac084807d064a006430d854308b60c741a68079138a028c18880db1aa500260a28c52800700044a8800f000e0d8c0d1801f11be202c47b8925110e107c2bd8427007a01b402380ab000616f41278a310f0e1e4c4b7899f0e32008c1608543039e0a3c0938012800f000400380110d16032416e8027004a0b9c00485eb000221ec41f857d0121009e000800700220ba4345824d037e01643ff891b09160b740a5887b0a06263c5ea86d30a860034297819704920662004c01d000f001c16d8008800f221c4928001001200441088057095203fc021884b06462534003824f0bd608b4048818901860112004c009124a009600882d3005e003c0be82b105da05e404a401f8136031a004c0091249004e0128302801300040088043002600244a687e11262202c08e85030916007c0bd8027009a146c269805d02a21c440494027800217ac56b401f8002047401e806d051616f44d340098422003c2218255025a18f424984e109e6069400b80090c6205d40138c9e8027000402180130022007c4a685eb1262202c443884b03de15f40488a0f007a1b4c0c0401f8002010c009821100220954096894d0bd6007c2bc897b110e212c0ba8bd30122150c0348035041d007e12a84f309c2124c0b38009003d010e108801104860062009c2110022082413a80190086082c498880b06920994009404384ea0824108825509261384279800900a90066007868f043a01f411c820500310046008895105c60b9c1748042808b04e403d401192a203d44938001002220340bd895102d6238c3f28211094e01641d581bf0746110c088812d05ba0b9c26980bb111221342f581ef039a15f45fc87810efe0d4c1aa89a30e061ab40768137008a040409d8d1f0429016617380868023254407a895100220b8c1738043821e249a008c951002200ee000816b05ba0b9c444884d03de072c145857d0426283c37c401192a2249c0f480150422129c01d80870022015201dc001042207a40df83a3022204b40ce818301aa033400b815d0711008e65680008023040c10481af0021006630f80178c4a18b4112808c8027008c0d581210422099c234844704e1000600b80190002005c01d80f505ce1a2c16e81530192004c09183ab0085004e00b803b0d1603240fb82e705ba004c18f82230002054c07a87ff123620fc43d81cb0235013e0b081fe8087005c00a800111d61ffc49180f1107d00ee00089268073003c33982730612093a01bc4fd191d00be0078241027d00b6169800f0666068c33a402b85a6032200bc0011249004e0c581f1001e068c1348675030a0024009802a8023086c115400b890202cc0054001800203d4008800105b602a2008c00112a200bc17682ef04c200dc016829b002e)) (q (ReplayFast.packedGroup 2 0x38400182dd0002001c0068009001600142f58015005a0584009883e800f000400680090006002c00285eb002a00b40b082e3005e003c00382d705da025400882e70492150c4188097069a055c222804b005221040d9848d006e0b6200ac0010af6000c00a826f0df225d416e800112b2222200ac11f0005) (ReplayFast.packedGroup 0 0xa7000203d40014001800a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h26 h58 h60 h63 h64 h90 h92 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u101 Z1936 101),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z4044 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1184,Z2220,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z555,Z4117,Z555,Z555⟩,Z1495,(R u63 Z2385 63),Z3514⟩,⟨Z774,Z1656,Z2666,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1011 92),Z2011,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z370 71),Z4061,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,Z2260,Z3321⟩,⟨⟨Z628,(R Z4135 u42 42),Z628,Z628⟩,Z1528,Z2472,Z3577⟩,⟨Z803,Z1758,Z2691,Z3881⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R Z1075 u69 69),Z2061,(R u92 Z3085 92)⟩,⟨⟨(R u26 Z452 26),Z4079,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R u26 (R Z1309 u25 25) 26) u28 28),(R u101 Z2307 101),Z3386⟩,⟨⟨Z690,(R Z4154 u50 50),Z690,Z690⟩,Z1556,Z2568,Z3641⟩,⟨Z859,Z1840,Z2769,Z3910⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,Z1127,Z2161,Z3188⟩,⟨⟨Z499,(R Z4098 u60 60),Z499,Z499⟩,(R u92 Z1429 92),Z2361,Z3445⟩,⟨(R u71 Z736 71),(R Z1604 u127 127),(R (R Z2616 u49 49) u59 59),Z3724⟩,⟨(R Z914 u90 90),(R u37 (R Z1888 u5 5) 37),Z2799,(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3956,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,(R u101 Z1940 101),Z2882⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4048 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2228,Z3302⟩,⟨⟨(R Z571 u28 28),(R Z4121 u50 50),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1499,(R Z2432 u127 127),Z3527⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2677,Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z2029,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2264,Z3326⟩,⟨⟨Z644,Z4140,Z644,Z644⟩,Z1535,Z2483,Z3591⟩,⟨(R u1 Z814 1),Z1763,Z2698,Z3885⟩⟩,⟨⟨⟨Z160,Z3995,Z160,Z160⟩,Z1098,(R u121 Z2102 121),(R u92 Z3096 92)⟩,⟨⟨Z467,(R Z4086 u42 42),Z467,Z467⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3397⟩,⟨⟨Z700,(R Z4159 u60 60),Z700,Z700⟩,(R u63 Z1563 63),Z2580,Z3654⟩,⟨(R u26 Z869 26),Z1844,Z2784,Z3918⟩⟩,⟨⟨⟨Z284,(R Z4014 u60 60),Z284,Z284⟩,(R u7 Z1145 7),(R Z2168 u122 122),Z3198⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R u92 Z1439 92),Z2367,Z3469⟩,⟨(R u71 Z745 71),(R (R Z1629 u28 28) u64 64),Z2626,Z3756⟩,⟨Z921,(R u101 Z1892 101),(R u63 Z2808 63),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z991 u28 28),(R u37 (R u7 Z1962 7) 37),Z2899⟩,⟨⟨(R u71 Z361 71),Z4053,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1198,Z2250,Z3306⟩,⟨⟨(R u92 Z586 92),Z4125,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1503,Z2440,Z3563⟩,⟨Z790,(R (R Z1737 u42 42) u50 50),Z2682,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1053,Z2034,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z424 65),(R Z4070 u42 42),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1274 121),Z2269,Z3335⟩,⟨⟨Z653,(R Z4144 u60 60),Z653,Z653⟩,Z1546,Z2487,Z3613⟩,⟨(R u65 Z840 65),Z1791,(R u101 Z2732 101),Z3898⟩⟩,⟨⟨⟨Z184,Z4001,Z184,Z184⟩,Z1113,Z2144,(R u121 Z3136 121)⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u92 Z1372 92),Z2325,Z3428⟩,⟨⟨Z704,(R (R Z4165 u60 60) u62 62),Z704,Z704⟩,(R u63 Z1569 63),(R Z2589 u122 122),Z3663⟩,⟨Z891,Z1865,Z2791,Z3923⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R (R Z2193 u41 41) u59 59),(R Z3205 u122 122)⟩,⟨⟨Z529,(R Z4108 u50 50),Z529,Z529⟩,(R u92 (R Z1444 u90 90) 92),Z2371,Z3501⟩,⟨Z758,(R u92 Z1638 92),Z2643,Z3761⟩,⟨Z932,(R u101 Z1899 101),(R u63 Z2817 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3967,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z996 u28 28),(R u101 (R u71 Z1988 71) 101),Z2910⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2255,(R Z3314 u127 127)⟩,⟨⟨Z602,(R Z4129 u62 62),Z602,Z602⟩,(R u26 Z1511 26),(R Z2459 u64 64),Z3570⟩,⟨Z798,Z1753,Z2687,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3987,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1060,Z2056,(R u121 Z3039 121)⟩,⟨⟨Z436,Z4074,Z436,Z436⟩,(R u121 Z1280 121),Z2276,Z3372⟩,⟨⟨Z683,Z4149,Z683,Z683⟩,(R Z1552 u90 90),(R u121 Z2525 121),Z3617⟩,⟨(R u65 Z849 65),Z1817,(R u101 Z2745 101),Z3905⟩⟩,⟨⟨⟨Z188,Z4005,Z188,Z188⟩,Z1123,Z2152,(R u121 Z3150 121)⟩,⟨⟨(R Z490 u90 90),Z4094,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 Z1425 92),(R (R Z2354 u42 42) u62 62),Z3436⟩,⟨(R u7 Z716 7),Z1581,Z2594,Z3716⟩,⟨Z903,Z1869,Z2795,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4040,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),Z2198,(R Z3210 u122 122)⟩,⟨⟨Z541,(R Z4112 u62 62),Z541,Z541⟩,Z1487,Z2375,Z3508⟩,⟨Z770,(R u92 Z1644 92),Z2647,Z3784⟩,⟨Z944,(R u37 Z1908 37),Z2833,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u101 Z1937 101),Z2859⟩,⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1186,Z2221,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4118,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1496,(R u63 Z2388 63),Z3515⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2674,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1013 92),Z2022,(R u121 Z2938 121)⟩,⟨⟨Z386,(R Z4062 u60 60),Z386,Z386⟩,Z1221,Z2261,Z3322⟩,⟨⟨Z631,(R Z4136 u42 42),Z631,Z631⟩,Z1529,Z2475,Z3578⟩,⟨Z805,Z1760,Z2692,Z3882⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,Z1076,(R u121 Z2093 121),(R u92 Z3087 92)⟩,⟨⟨(R u26 Z454 26),Z4080,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1341,(R u101 Z2310 101),Z3388⟩,⟨⟨Z695,(R (R Z4155 u50 50) u60 60),Z695,Z695⟩,(R u63 Z1557 63),Z2570,Z3651⟩,⟨Z864,Z1841,Z2780,Z3914⟩⟩,⟨⟨⟨Z261,(R Z4011 u50 50),Z261,Z261⟩,Z1128,(R Z2164 u122 122),Z3192⟩,⟨⟨Z500,(R Z4099 u62 62),Z500,Z500⟩,(R u92 Z1430 92),Z2362,Z3446⟩,⟨(R u71 Z739 71),Z1606,(R (R Z2618 u49 49) u59 59),Z3735⟩,⟨(R Z915 u90 90),(R u101 Z1889 101),Z2802,(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3957 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z334,Z4050,Z334,Z334⟩,Z1195,Z2230,Z3303⟩,⟨⟨(R Z572 u28 28),Z4122,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1500,(R Z2433 u127 127),Z3528⟩,⟨Z780,(R u101 (R u65 Z1703 65) 101),Z2678,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3977 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,Z2030,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1226,Z2265,Z3327⟩,⟨⟨(R Z647 u69 69),(R Z4141 u50 50),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1536,Z2484,Z3593⟩,⟨(R u1 Z817 1),Z1765,Z2700,Z3886⟩⟩,⟨⟨⟨Z161,(R Z3996 u60 60),Z161,Z161⟩,Z1102,(R u121 Z2106 121),(R u92 Z3097 92)⟩,⟨⟨Z470,Z4087,Z470,Z470⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3412⟩,⟨⟨Z701,(R Z4160 u62 62),Z701,Z701⟩,Z1565,Z2583,Z3656⟩,⟨(R u26 Z875 26),Z1847,Z2786,Z3920⟩⟩,⟨⟨⟨Z287,(R Z4015 u62 62),Z287,Z287⟩,(R u7 Z1148 7),(R Z2169 u122 122),Z3199⟩,⟨⟨Z515,(R Z4105 u42 42),Z515,Z515⟩,(R u92 Z1440 92),Z2368,Z3479⟩,⟨(R u71 Z746 71),(R Z1630 u64 64),Z2636,Z3758⟩,⟨Z922,(R u101 Z1895 101),(R u63 Z2811 63),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3963,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z992 u28 28),(R u37 (R u7 Z1971 7) 37),Z2906⟩,⟨⟨(R u71 Z362 71),Z4054,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,Z2251,Z3307⟩,⟨⟨(R u92 Z588 92),(R Z4126 u60 60),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u26 Z1505 26),Z2444,Z3564⟩,⟨Z795,Z1749,Z2684,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1054,Z2051,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z427 65),Z4071,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1276 121),Z2270,Z3337⟩,⟨⟨Z657,(R Z4145 u62 62),Z657,Z657⟩,(R Z1547 u90 90),(R u121 Z2516 121),Z3614⟩,⟨(R u65 Z843 65),Z1799,(R u101 Z2736 101),Z3900⟩⟩,⟨⟨⟨Z185,Z4002,Z185,Z185⟩,Z1119,Z2145,(R u121 Z3137 121)⟩,⟨⟨Z481,(R Z4091 u50 50),Z481,Z481⟩,(R u92 Z1373 92),Z2329,Z3432⟩,⟨(R u7 Z707 7),(R u63 Z1571 63),(R Z2591 u122 122),Z3665⟩,⟨Z894,Z1866,Z2792,Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),(R (R Z2194 u41 41) u59 59),(R Z3206 u122 122)⟩,⟨⟨Z535,Z4109,Z535,Z535⟩,(R u92 (R Z1446 u90 90) 92),Z2372,Z3503⟩,⟨Z761,(R u92 Z1639 92),Z2644,Z3762⟩,⟨Z935,(R u101 Z1901 101),(R u63 Z2821 63),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3968,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z998 92),(R u101 (R u71 Z1997 71) 101),Z2911⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2256,(R Z3315 u127 127)⟩,⟨⟨Z605,(R Z4132 u42 42),Z605,Z605⟩,(R u26 Z1512 26),(R Z2460 u64 64),Z3572⟩,⟨Z799,Z1754,Z2688,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1064,Z2058,(R u121 Z3040 121)⟩,⟨⟨Z440,Z4075,Z440,Z440⟩,(R Z1282 u90 90),(R u37 Z2291 37),Z3382⟩,⟨⟨Z684,(R Z4150 u60 60),Z684,Z684⟩,Z1553,(R u121 Z2529 121),Z3618⟩,⟨(R u65 Z851 65),Z1818,Z2748,Z3906⟩⟩,⟨⟨⟨Z189,Z4007,Z189,Z189⟩,Z1124,Z2154,(R Z3155 u127 127)⟩,⟨⟨Z493,Z4095,Z493,Z493⟩,(R u92 Z1426 92),Z2356,Z3437⟩,⟨(R u7 Z723 7),Z1582,Z2601,Z3719⟩,⟨Z906,Z1870,Z2796,Z3930⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4041 u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2217,(R u63 Z3231 63)⟩,⟨⟨Z545,(R Z4114 u42 42),Z545,Z545⟩,Z1489,Z2379,Z3509⟩,⟨Z771,(R u92 Z1650 92),Z2653,Z3787⟩,⟨Z945,(R u101 Z1932 101),Z2845,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3954 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z331 71),Z4046,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1187,Z2222,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R Z569 u28 28),Z4119,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1497,(R u63 Z2392 63),Z3521⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),Z2675,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3974 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,Z2025,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),(R Z4063 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2262,Z3324⟩,⟨⟨Z632,(R (R Z4137 u42 42) u60 60),Z632,Z632⟩,Z1530,Z2478,Z3579⟩,⟨Z809,Z1761,Z2693,Z3883⟩⟩,⟨⟨⟨Z158,(R Z3993 u50 50),Z158,Z158⟩,Z1089,(R u121 Z2096 121),(R u92 Z3088 92)⟩,⟨⟨(R u26 Z457 26),Z4081,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1358,(R u101 Z2311 101),Z3390⟩,⟨⟨Z697,(R (R Z4156 u50 50) u62 62),Z697,Z697⟩,(R u63 Z1560 63),Z2574,Z3652⟩,⟨Z865,Z1842,Z2781,Z3916⟩⟩,⟨⟨⟨Z267,Z4012,Z267,Z267⟩,(R u7 Z1135 7),(R Z2166 u122 122),Z3193⟩,⟨⟨Z503,(R Z4100 u62 62),Z503,Z503⟩,(R u92 Z1437 92),Z2365,Z3452⟩,⟨(R u71 Z740 71),(R Z1627 u28 28),(R Z2619 u59 59),Z3739⟩,⟨Z917,(R u101 Z1890 101),Z2803,(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,Z1957,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z339 7),Z4051,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,Z2232,Z3304⟩,⟨⟨(R u92 Z575 92),Z4123,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u26 Z1501 26),(R Z2434 u127 127),Z3534⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),Z2679,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3978 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),Z2031,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z421 65),Z4068,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1227,Z2266,Z3328⟩,⟨⟨(R Z651 u69 69),Z4142,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1541,Z2485,Z3595⟩,⟨(R u1 Z823 1),Z1773,(R u37 Z2716 37),Z3895⟩⟩,⟨⟨⟨Z181,(R Z3997 u62 62),Z181,Z181⟩,Z1107,(R u121 Z2109 121),(R u92 Z3098 92)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2320 101),Z3424⟩,⟨⟨Z702,(R Z4162 u60 60),Z702,Z702⟩,(R u63 Z1566 63),Z2586,Z3658⟩,⟨(R u26 Z878 26),Z1848,Z2788,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z290,Z4034,Z290,Z290⟩,(R u71 Z1163 71),Z2170,Z3200⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R u92 (R Z1441 u90 90) 92),Z2369,Z3486⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),Z2641,Z3759⟩,⟨Z924,(R u101 Z1896 101),Z2813,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z994 u28 28),(R u37 (R u7 Z1973 7) 37),Z2907⟩,⟨⟨(R u71 Z363 71),Z4055,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1200,Z2252,Z3308⟩,⟨⟨Z594,(R Z4127 u60 60),Z594,Z594⟩,(R u26 Z1506 26),(R Z2456 u64 64),Z3568⟩,⟨Z796,Z1750,Z2685,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1056,Z2053,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z430 65),Z4072,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1277 121),Z2271,Z3339⟩,⟨⟨Z675,(R Z4147 u50 50),Z675,Z675⟩,(R Z1548 u90 90),(R u121 Z2519 121),Z3615⟩,⟨(R u65 Z845 65),Z1813,(R u101 Z2740 101),Z3901⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,Z1120,Z2148,(R u121 Z3138 121)⟩,⟨⟨Z484,(R Z4092 u50 50),Z484,Z484⟩,(R u92 Z1375 92),Z2333,Z3433⟩,⟨(R u7 Z713 7),(R u63 Z1572 63),(R Z2592 u122 122),Z3666⟩,⟨Z897,Z1867,Z2793,Z3925⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4038,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R Z2195 u59 59),(R Z3207 u122 122)⟩,⟨⟨Z538,Z4110,Z538,Z538⟩,(R (R Z1469 u25 25) u61 61),Z2373,Z3505⟩,⟨Z768,Z1642,Z2645,Z3763⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),(R u63 Z2824 63),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1007 92),(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z368 71),(R Z4059 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2257,Z3317⟩,⟨⟨Z609,(R Z4133 u42 42),Z609,Z609⟩,Z1514,(R Z2461 u64 64),Z3574⟩,⟨Z800,Z1755,Z2689,Z3875⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1067,Z2059,(R u121 Z3041 121)⟩,⟨⟨(R u26 Z443 26),(R Z4076 u60 60),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u26 Z1305 26),(R (R Z2299 u41 41) u61 61),Z3384⟩,⟨⟨Z685,(R Z4151 u62 62),Z685,Z685⟩,Z1554,(R u121 Z2532 121),Z3619⟩,⟨(R u65 Z853 65),Z1825,Z2753,Z3907⟩⟩,⟨⟨⟨Z190,(R Z4008 u42 42),Z190,Z190⟩,Z1125,Z2156,Z3186⟩,⟨⟨Z496,Z4096,Z496,Z496⟩,(R u92 Z1427 92),Z2358,Z3439⟩,⟨(R u7 Z725 7),Z1590,Z2613,Z3721⟩,⟨Z909,(R u37 Z1873 37),Z2797,Z3931⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1177,Z2218,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z546,(R Z4115 u42 42),Z546,Z546⟩,Z1493,Z2382,Z3510⟩,⟨Z772,(R u92 Z1651 92),Z2654,Z3789⟩,⟨Z947,(R u101 Z1933 101),(R Z2856 u127 127),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4047 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1191,Z2223,Z3301⟩,⟨⟨(R Z570 u28 28),(R Z4120 u50 50),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1498,Z2409,Z3524⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2676,Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2028,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),Z4065,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,Z2263,Z3325⟩,⟨⟨Z635,(R (R Z4138 u42 42) u62 62),Z635,Z635⟩,Z1534,Z2482,Z3589⟩,⟨Z811,Z1762,Z2696,Z3884⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,Z1097,(R u121 Z2100 121),Z3095⟩,⟨⟨(R Z462 u42 42),(R Z4085 u42 42),(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2313 101),Z3395⟩,⟨⟨Z699,Z4158,Z699,Z699⟩,(R u63 Z1562 63),Z2579,Z3653⟩,⟨(R u26 Z866 26),Z1843,Z2783,Z3917⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4013,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),(R Z2167 u122 122),Z3194⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R u92 Z1438 92),Z2366,Z3458⟩,⟨(R u71 Z742 71),(R (R Z1628 u28 28) u64 64),Z2623,Z3746⟩,⟨Z919,(R u101 Z1891 101),Z2806,(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,Z1958,Z2887⟩,⟨⟨Z360,Z4052,Z360,Z360⟩,Z1197,Z2241,Z3305⟩,⟨⟨(R u92 Z584 92),Z4124,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1502,Z2435,Z3545⟩,⟨Z788,Z1712,Z2681,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3980,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,Z2033,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z422 65),Z4069,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1229,Z2268,Z3331⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,Z1542,Z2486,Z3596⟩,⟨(R (R Z833 u25 25) u49 49),Z1787,(R u101 Z2729 101),Z3896⟩⟩,⟨⟨⟨Z182,Z4000,Z182,Z182⟩,Z1109,Z2112,(R Z3099 u122 122)⟩,⟨⟨Z477,Z4089,Z477,Z477⟩,(R u92 Z1369 92),(R u101 Z2322 101),Z3425⟩,⟨⟨Z703,(R Z4163 u62 62),Z703,Z703⟩,(R u63 Z1568 63),(R Z2588 u122 122),Z3660⟩,⟨(R u26 Z881 26),Z1861,Z2790,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,(R u71 Z1165 71),(R (R Z2191 u41 41) u59 59),Z3204⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R u92 (R Z1442 u90 90) 92),Z2370,Z3500⟩,⟨(R u71 Z751 71),(R (R Z1632 u28 28) u64 64),Z2642,Z3760⟩,⟨Z926,(R u101 Z1898 101),(R u63 Z2815 63),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z995 u28 28),(R u37 (R u7 Z1974 7) 37),Z2908⟩,⟨⟨(R u71 Z365 71),(R Z4056 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,Z2253,Z3309⟩,⟨⟨Z599,(R Z4128 u62 62),Z599,Z599⟩,Z1508,(R Z2458 u64 64),Z3569⟩,⟨Z797,Z1752,Z2686,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1058,Z2054,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z431 65),(R Z4073 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1279 121),Z2274,Z3341⟩,⟨⟨Z679,Z4148,Z679,Z679⟩,(R Z1549 u90 90),(R u121 Z2523 121),Z3616⟩,⟨(R u65 Z847 65),Z1814,(R u101 Z2742 101),Z3902⟩⟩,⟨⟨⟨Z187,Z4004,Z187,Z187⟩,Z1121,Z2150,(R u121 Z3149 121)⟩,⟨⟨(R Z487 u90 90),Z4093,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1393,Z2344,Z3434⟩,⟨(R u7 Z714 7),Z1580,(R Z2593 u122 122),Z3689⟩,⟨Z902,Z1868,Z2794,Z3926⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4039,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R (R Z2196 u41 41) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z540,(R Z4111 u60 60),Z540,Z540⟩,(R (R Z1470 u25 25) u61 61),Z2374,Z3506⟩,⟨Z769,(R u92 Z1643 92),Z2646,Z3764⟩,⟨Z943,(R u37 Z1907 37),Z2829,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z3971 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1010 92),(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2259,Z3319⟩,⟨⟨(R Z621 u5 5),(R (R Z4134 u42 42) u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u26 Z1517 26),Z2464,Z3575⟩,⟨Z801,Z1756,Z2690,Z3880⟩⟩,⟨⟨⟨Z155,(R Z3990 u42 42),Z155,Z155⟩,(R Z1072 u69 69),Z2060,(R Z3050 u127 127)⟩,⟨⟨(R u26 Z446 26),(R Z4077 u62 62),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u58 (R u26 Z1307 26) 58),(R u101 Z2304 101),Z3385⟩,⟨⟨Z687,(R Z4153 u50 50),Z687,Z687⟩,Z1555,Z2537,Z3620⟩,⟨(R u65 Z856 65),Z1839,Z2757,Z3908⟩⟩,⟨⟨⟨Z191,Z4009,Z191,Z191⟩,Z1126,Z2158,Z3187⟩,⟨⟨Z497,(R Z4097 u60 60),Z497,Z497⟩,(R u92 Z1428 92),Z2359,Z3443⟩,⟨(R u71 Z733 71),Z1591,(R (R Z2615 u49 49) u59 59),Z3722⟩,⟨(R Z911 u90 90),(R u37 Z1885 37),Z2798,Z3932⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4043,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,Z2219,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1494,Z2383,Z3512⟩,⟨Z773,Z1652,Z2657,Z3791⟩,⟨Z950,(R u101 Z1934 101),(R Z2857 u127 127),(R Z3951 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
