import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2271734 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 35736342732817) (lf 4501284810151336230938) (lf 53332690034719)) (node (node (lf 112711552868493) (lf 3342667) (lf 112711552868493) (lf 112711552868493)) (lf 56628540203047) (lf 140200551833759) (lf 4353927054535982596166)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 1417261) (lf 128107668906183) (lf 132507057873069)) (node (lf 837756402579759250) (lf 62125695639569) (lf 5839151123) (lf 1007699))) (node (node (node (lf 2483200005) (lf 3293455) (lf 2483200005) (lf 2483200005)) (lf 88521223381137) (lf 1423172670715281436) (lf 140202699612375)) (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 26940786663461) (lf 106115691421881) (lf 7047274569)) (node (lf 118209782161559) (lf 103915460059301) (lf 15705260236) (lf 13503521126143666995246)) (node (lf 3394471143134332141588) (lf 132503030833297) (lf 531472590289027094) (lf 8523833451))) (node (node (node (lf 22541666164741) (lf 3326245) (lf 22541666164741) (lf 22541666164741)) (lf 2886000675) (lf 35738356244527) (lf 53332622835744)) (node (node (lf 11879456905) (lf 117658213859356) (lf 11879456905) (lf 11879456905)) (lf 128105521160359) (lf 9445602263833815416992) (lf 62129453998121)) (node (lf 17593863946248) (lf 4228243499) (lf 13758931085) (lf 1974385)) (node (lf 8117414155484147122316) (lf 34638307680279) (lf 123159866687640) (lf 69827243663423))) (node (node (node (lf 110511187435657) (lf 3277117) (lf 110511187435657) (lf 110511187435657)) (lf 10773096719422698307588) (lf 96114251522628260181950494) (lf 811043)) (node (node (lf 84672462880915) (lf 1490998) (lf 84672462880915) (lf 84672462880915)) (lf 10994520702001000833058) (lf 127008023060679) (lf 7181459499)) (node (lf 1269787) (lf 8781505959783715651750) (lf 132505178579145) (lf 132507191877809)) (node (lf 10671579287) (lf 855785096552431766) (lf 6510321741) (lf 140203706269886)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 105015911211163) (lf 69825364451415)) (node (node (lf 112711552966797) (lf 3342673) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707747) (lf 9371806279240076607646) (lf 131407277777095)) (node (node (lf 47830836387863) (lf 117661166649416) (lf 47830836387863) (lf 47830836387863)) (lf 59926672416805) (lf 8560262142083443769540) (lf 132507057627309)) (node (lf 1286173) (lf 91882494649641645491191824) (lf 5570600981) (lf 679987))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (lf 123705863938193) (lf 106115557187741) (lf 1008928926708973726)) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (lf 468400752277372964) (lf 106115691389105) (lf 62129454243881)) (node (lf 819742003801809042) (lf 130303739076749) (lf 7315529805) (lf 140203907735787)) (node (lf 88521223397525) (lf 132504104607889) (lf 122609976533143) (lf 8255135803))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 40133852274697) (lf 40133852274697)) (lf 11208532131) (lf 35738356211743) (lf 123710025179345)) (node (node (lf 14027202705) (lf 100066832859176) (lf 14027202705) (lf 14027202705)) (lf 6789194545579406164104) (lf 4899512325) (lf 128108608430249)) (node (lf 119307280507029) (lf 7449600047) (lf 8707854109071898083468) (lf 62129856716849)) (node (lf 4228128799) (lf 531458844581576726) (lf 6376104027) (lf 572024230805094462))) (node (node (node (lf 900803498022609028) (lf 3326271) (lf 900803498022609028) (lf 900803498022609028)) (lf 92370051022980) (lf 140200686117051) (lf 7315677221)) (node (node (lf 15944596496389) (lf 1753174) (lf 15944596496389) (lf 15944596496389)) (lf 102816082665643) (lf 1646665) (lf 16040943787)) (node (lf 10404224882845128286226) (lf 62125695688749) (lf 132506252353737) (lf 132506789224625)) (node (lf 14966579351) (lf 101717107875993) (lf 12839366271999406604316) (lf 141304358904033)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (lf 87046200935750735069642768) (lf 855787295844155546) (lf 12913288357932669026334)) (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (lf 127005875314855) (lf 35738356162593) (lf 130857454854310)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 59927477723149) (lf 8560262142083443769480) (lf 62129856929895)) (node (lf 51131384569883) (lf 106114751783081) (lf 5503483924) (lf 974935))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (lf 123708011454617) (lf 12685107357) (lf 53332690051153)) (node (node (lf 5436088337) (lf 109961363914776) (lf 5436088337) (lf 5436088337)) (lf 97318121824421) (lf 106115557171361) (lf 925801)) (node (lf 1253401) (lf 8707709974640019669132) (lf 7315628109) (lf 140203907735727)) (node (lf 121506572230797) (lf 8855301943827363070096) (lf 118761685827734) (lf 17248919773))) (node (node (node (lf 9740205143287027277828) (lf 3178801) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1351717) (lf 34638576148527) (lf 9445746397716005191888)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123400) (lf 112713432342661) (lf 128108541313192)) (node (lf 119309428072601) (lf 12819243183) (lf 53331750395921) (lf 4169459615997977296944)) (node (lf 4228112407) (lf 105015777091751) (lf 14967087323) (lf 4686022498755334094910))) (node (node (node (lf 24740957921293) (lf 3260743) (lf 24740957921293) (lf 24740957921293)) (lf 25841275035683) (lf 140200686117039) (lf 59380608024644)) (node (node (lf 10182728842672787832836) (lf 2080894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 129205167038635) (lf 44535120453641) (lf 62129722712109)) (node (lf 102815008792731) (lf 35737416605737) (lf 1080987069898653896) (lf 9445818464107209818288)) (node (lf 35736342749213) (lf 101717040758936) (lf 15101305037) (lf 17248821441)))) (node (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (lf 123705863954589) (lf 35738222026781) (lf 123710025195679)) (node (node (lf 385055) (lf 3178861) (lf 385055) (lf 385055)) (lf 819750800968704162) (lf 35738289143840) (lf 130857387475110)) (node (node (lf 100615582834835) (lf 139653010145376) (lf 100615582834835) (lf 100615582834835)) (lf 3984766962290204688396) (lf 181426532859980) (lf 62129856897071)) (node (lf 51131384602653) (lf 97318390276241) (lf 47834326425623) (lf 8523800631))) (node (node (node (lf 13221666949) (lf 3178785) (lf 13221666949) (lf 13221666949)) (lf 2617548835) (lf 12684992669) (lf 53332622934096)) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (lf 101716705222823) (lf 9445602264933595545776) (lf 860201)) (node (lf 18143619751945) (lf 3288719399) (lf 15906513101) (lf 1144046262788374758)) (node (lf 6936696433977169445004) (lf 3959840803) (lf 123709622509721) (lf 15906611389))) (node (node (node (lf 92919001325701) (lf 3309875) (lf 92919001325701) (lf 92919001325701)) (lf 24741763391493) (lf 69823216705567) (lf 9445746397715736690848)) (node (node (lf 3025491222364862709779) (lf 105564659515436) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 32438613270563) (lf 56630687899719) (lf 8255283307)) (node (lf 7969822190145161576596) (lf 16040452267) (lf 62128917192721) (lf 132507192107217)) (node (lf 10805829787) (lf 855785096552431766) (lf 1810525) (lf 140754603065566))) (node (node (node (lf 86321394720901) (lf 3195211) (lf 86321394720901) (lf 86321394720901)) (lf 56628003282983) (lf 140200551866551) (lf 59380607778852)) (node (node (lf 83572884127876) (lf 105565599039546) (lf 83572884127876) (lf 83572884127876)) (lf 837765199746654370) (lf 468414498119122952) (lf 62129722466349)) (node (lf 120409073885339) (lf 62126769446957) (lf 712787) (lf 974947)) (node (lf 53330676293663) (lf 67624193466427) (lf 1008927827197264028) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (lf 53328528777233) (lf 4501275802401721630746) (lf 69825498701911)) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (lf 10846928735012546469922) (lf 7084410014100092207262) (lf 4353927054535982596134)) (node (node (lf 30238247673875) (lf 131953878499386) (lf 30238247673875) (lf 30238247673875)) (lf 59926403964965) (lf 128106595147913) (lf 15906726061)) (node (lf 981871590655615122) (lf 62126769446929) (lf 6107586579) (lf 1007667))) (node (node (node (lf 4630683653) (lf 3326223) (lf 4630683653) (lf 4630683653)) (lf 106113677893785) (lf 1423171021246398492) (lf 122610245099679)) (node (node (lf 11678236816) (lf 3342703) (lf 11678236816) (lf 11678236816)) (lf 22542605918217) (lf 106115691421873) (lf 7047274537)) (node (lf 100615985488019) (lf 130303739125925) (lf 1679437) (lf 13503584177088541573166)) (node (lf 3394471143134332141580) (lf 106114751733905) (lf 531476438915268630) (lf 8523833435))) (node (node (node (lf 40133852209157) (lf 3211559) (lf 40133852209157) (lf 40133852209157)) (lf 6644097059) (lf 35738356244511) (lf 53332488618016)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 101716168319113) (lf 1613893) (lf 7047028777)) (node (lf 17593863929864) (lf 7449468971) (lf 15906611405) (lf 62129856946257)) (node (lf 8117414157133615890572) (lf 34638307581975) (lf 119311374549144) (lf 69827243532351))) (node (node (node (lf 110512261177481) (lf 3309885) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552483) (lf 106115691405495) (lf 7181492323)) (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 10994736874783114616866) (lf 14362935495) (lf 4501501009324950700074)) (node (lf 32437673631771) (lf 1450033) (lf 114912724066449) (lf 132507057856721)) (node (lf 12819095707) (lf 104465886920854) (lf 6510321693) (lf 17249067249)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (lf 53330676293657) (lf 855787295844155546) (lf 69825364451359)) (node (node (lf 774704907479523460) (lf 3178845) (lf 774704907479523460) (lf 774704907479523460)) (lf 127004935774371) (lf 1581121) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 59927477755949) (lf 7969930299079227113608) (lf 15906480301)) (node (lf 18143888236565) (lf 97318524526761) (lf 6241689621) (lf 549504032302579762))) (node (node (node (lf 10000343173) (lf 3162391) (lf 10000343173) (lf 10000343173)) (lf 123708011454621) (lf 12953559227) (lf 1144037465621479582)) (node (node (lf 3288473609) (lf 85772107743256) (lf 3288473609) (lf 3288473609)) (lf 468396903785332744) (lf 106115691389089) (lf 7047274569)) (node (lf 963857191877664914) (lf 6936768500368374268044) (lf 6241755205) (lf 132507192090799)) (node (lf 121506840682651) (lf 8855301943827497320616) (lf 122060287959238) (lf 2105581))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 40134926016521) (lf 40134926016521)) (lf 11476967587) (lf 69823350956087) (lf 123709890961617)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034123428) (lf 4899512325) (lf 132506789159081)) (node (lf 88520954929289) (lf 4058562945784431853606) (lf 1712209) (lf 62129722499121)) (node (lf 6375612447) (lf 531454995955236886) (lf 8255168603) (lf 572024230804963390))) (node (node (node (lf 900812294115631236) (lf 3350935) (lf 900812294115631236) (lf 900812294115631236)) (lf 94569074278532) (lf 106115691372719) (lf 6644342821)) (node (node (lf 1946361877) (lf 1835104) (lf 1946361877) (lf 1946361877)) (lf 129204361732267) (lf 44535120453701) (lf 130857723322538)) (node (lf 10404368998033204142098) (lf 35737416622121) (lf 123709085524113) (lf 9445818464107210014928)) (node (lf 14966841503) (lf 106115288604825) (lf 15101305051) (lf 141304358904001)))) (node (node (node (node (lf 872488965) (lf 3195149) (lf 872488965) (lf 872488965)) (lf 87046201075363972919820304) (lf 103366643761306) (lf 12913288357382577635358)) (node (node (lf 918828892453707908) (lf 3277151) (lf 918828892453707908) (lf 918828892453707908)) (lf 100617059360931) (lf 35738221944865) (lf 1071984270166769830)) (node (node (lf 10256632915856673923090) (lf 131955757547606) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 2213825486369090469900) (lf 8560262142083443753096) (lf 69826572574827)) (node (lf 18143888187405) (lf 132503030849705) (lf 50583038361620) (lf 974903))) (node (node (node (lf 11074117765) (lf 3326231) (lf 11074117765) (lf 11074117765)) (lf 123708011454609) (lf 106115557073053) (lf 53332690051105)) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (lf 101716168335525) (lf 106115557105825) (lf 7584161865)) (node (lf 18143619768341) (lf 8707709976289488437388) (lf 6241755149) (lf 140203773485287)) (node (lf 121506840682637) (lf 3959873587) (lf 999917878962077846) (lf 17248919741))) (node (node (node (lf 9740205152083120300036) (lf 3260721) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 24741763391523) (lf 34638576148511) (lf 8302034753247350751392)) (node (node (lf 3422724115) (lf 126455112319016) (lf 3422724115) (lf 3422724115)) (lf 8560118009301034107016) (lf 13691846853) (lf 131957033337000)) (node (lf 119309428007049) (lf 16040468655) (lf 62128917192777) (lf 508967238012370992)) (node (lf 6375596055) (lf 105015777091735) (lf 14832853147) (lf 141304358887615))) (node (node (node (lf 24740957888517) (lf 3293511) (lf 24740957888517) (lf 24740957888517)) (lf 30239321546787) (lf 140200686117023) (lf 59380608024612)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 102816082649251) (lf 44535120437257) (lf 7315742765)) (node (lf 120407194837147) (lf 26941055115281) (lf 1008921229187940496) (lf 9445818464106941382832)) (node (lf 53328528793629) (lf 105565532782744) (lf 123709890863261) (lf 141303419248833)))) (node (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (lf 106113677910169) (lf 33539064438813) (lf 140202833862871)) (node (node (lf 148437157003280) (lf 3211631) (lf 148437157003280) (lf 148437157003280)) (lf 1035923583082487970) (lf 292768064666468384) (lf 1908841)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 3984766960640735870988) (lf 1794253) (lf 69826572574767)) (node (lf 51131384569877) (lf 132503030833321) (lf 52232641372183) (lf 7986798679))) (node (node (node (lf 13221798021) (lf 3277089) (lf 13221798021) (lf 13221798021)) (lf 2885984291) (lf 864795044787617948) (lf 436900847076114464)) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (lf 97318121824393) (lf 9445602264933595545760) (lf 7047028777)) (node (lf 144128933447761928) (lf 4228259887) (lf 14027432077) (lf 1080995317913796782)) (node (lf 8117288054694580748428) (lf 3959840787) (lf 119311441666201) (lf 140753327849660))) (node (node (node (lf 110511187370117) (lf 3178813) (lf 110511187370117) (lf 110511187370117)) (lf 3020234789) (lf 69823216672815) (lf 9445746396616225063072)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (lf 58827831877675) (lf 179226167279687) (lf 7449960547)) (node (lf 7969822186296669536392) (lf 12819226791) (lf 12396644407632368042000) (lf 132507192107185)) (node (lf 10805829783) (lf 104465954168998) (lf 6510321755) (lf 140754603065534))) (node (node (node (lf 95117487743109) (lf 3244363) (lf 95117487743109) (lf 95117487743109)) (lf 56628540153895) (lf 140200551866543) (lf 1892455)) (node (node (lf 85771907383428) (lf 109963645616186) (lf 85771907383428) (lf 85771907383428)) (lf 1053937981860438178) (lf 468418346611163144) (lf 7315497005)) (node (lf 102815008776339) (lf 62125695672337) (lf 745555) (lf 974931)) (node (lf 18143888220177) (lf 34638576115755) (lf 1826911) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (lf 53330676293661) (lf 4501284809600976371738) (lf 53332690001951)) (node (node (lf 112710479093893) (lf 3211601) (lf 112710479093893) (lf 112710479093893)) (lf 10847144907794660253730) (lf 9371810785588751483038) (lf 4353900032388126785574)) (node (node (lf 47830433718291) (lf 139650460008506) (lf 47830433718291) (lf 47830433718291)) (lf 33538393350181) (lf 119310502109321) (lf 16175177933)) (node (lf 981886983952629915) (lf 91880723694654925561987088) (lf 6241804357) (lf 811091))) (node (node (node (lf 4630814725) (lf 3195157) (lf 4630814725) (lf 4630814725)) (lf 123705863938201) (lf 1423172670715166748) (lf 140202699612319)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 26940786663433) (lf 106115691421857) (lf 7584161895)) (node (lf 118209782145171) (lf 130303739125901) (lf 5436448837) (lf 13503584176538450182190)) (node (lf 3394471141484863324172) (lf 132504104607913) (lf 122610110881991) (lf 8523833403))) (node (node (node (lf 40134925950981) (lf 3227943) (lf 40134925950981) (lf 40134925950981)) (lf 6644129827) (lf 69823350956091) (lf 123710025212121)) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (lf 128105521160357) (lf 5167980613) (lf 132506789404873)) (node (lf 84122774184073) (lf 4228243495) (lf 14832738445) (lf 62129856946225)) (node (lf 1302559) (lf 279253416822489110) (lf 123159866572952) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3326269) (lf 110512261243017) (lf 110512261243017)) (lf 95119098552453) (lf 106115691405487) (lf 6913024035)) (node (node (lf 1677893651) (lf 1572928) (lf 1677893651) (lf 1677893651)) (lf 10994736881380318609451) (lf 15436677319) (lf 16040960235)) (node (lf 32437539397651) (lf 26941189365801) (lf 132506252353741) (lf 132507057660081)) (node (lf 14966579355) (lf 106115288719529) (lf 53332555702301) (lf 17249067233)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 104466222637226) (lf 69825364418591)) (node (node (lf 918820095555379332) (lf 3277149) (lf 918820095555379332) (lf 918820095555379332)) (lf 100617059377319) (lf 35738356260913) (lf 131407143297191)) (node (node (lf 30238650327059) (lf 131954818023496) (lf 30238650327059) (lf 30238650327059)) (lf 59926672416781) (lf 8560226109437932765320) (lf 1080994218401956012)) (node (lf 51129505521691) (lf 106114751783085) (lf 6174687300) (lf 1040503))) (node (node (node (lf 11074084997) (lf 3211543) (lf 11074084997) (lf 11074084997)) (lf 106113677861009) (lf 103916399599773) (lf 1144036915530088606)) (node (node (lf 5435957257) (lf 1245208) (lf 5435957257) (lf 5435957257)) (lf 468400752277372936) (lf 141300197744817) (lf 7047274537)) (node (lf 963870386419859607) (lf 8707709976289488486564) (lf 7315497029) (lf 140203907735783)) (node (lf 86322065875085) (lf 8855234388183685070992) (lf 999917878962077846) (lf 2105565))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 40134926082057) (lf 40134926082057)) (lf 11476983971) (lf 69823350956079) (lf 123709890896033)) (node (node (lf 1204243) (lf 105564391079976) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 630853) (lf 131957033582792)) (node (lf 119307817394327) (lf 11879702699) (lf 53331750395977) (lf 508967238281003088)) (node (lf 2080595991) (lf 531458844581478422) (lf 6376087579) (lf 572024230268092478))) (node (node (node (lf 900812294652559497) (lf 3211591) (lf 900812294652559497) (lf 900812294652559497)) (lf 94569275629700) (lf 106115691372703) (lf 7046996005)) (node (node (lf 1677893637) (lf 1884262) (lf 1677893637) (lf 1677893637)) (lf 102815948431523) (lf 40136939708425) (lf 1941613)) (node (lf 10404369013426501148690) (lf 62125695688745) (lf 132505178546321) (lf 9445818464107210014896)) (node (lf 1318945) (lf 105565532897448) (lf 123709890977949) (lf 17248952545)))) (node (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (lf 88521357631641) (lf 1548349) (lf 123710025195735)) (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 292768064666468384) (lf 127558852591782)) (node (node (lf 10256777031044749778962) (lf 139652339056726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3984766962290204688420) (lf 745549) (lf 62129856929839)) (node (lf 33537319477269) (lf 132504104607919) (lf 6174572564) (lf 8523800679))) (node (node (node (lf 13221601413) (lf 3195163) (lf 13221601413) (lf 13221601413)) (lf 8265006124671624741008) (lf 12953559213) (lf 53332689952801)) (node (node (lf 2951695242168969035784) (lf 94568469331996) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 92919941079177) (lf 141300197728433) (lf 7584161833)) (node (lf 13745439023113) (lf 1433647) (lf 7315496973) (lf 140203773485231)) (node (lf 121506572181645) (lf 3691405347) (lf 122060220711062) (lf 1941725))) (node (node (node (lf 84122371432581) (lf 3309873) (lf 84122371432581) (lf 84122371432581)) (lf 2751766563) (lf 69823216705591) (lf 9445746397716005191840)) (node (node (lf 1812127763) (lf 1409068) (lf 1812127763) (lf 1812127763)) (lf 1400875) (lf 13691822212) (lf 1925227)) (node (lf 6789122479188201341064) (lf 11745452199) (lf 53331750363153) (lf 508966138500743216)) (node (lf 6375858207) (lf 101717107859607) (lf 14967070875) (lf 141304358756543))) (node (node (node (lf 9887797112474236461060) (lf 3342663) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56627600613411) (lf 105015911309487) (lf 57181181870116)) (node (node (lf 86321931657349) (lf 109963377180726) (lf 86321931657349) (lf 86321931657349)) (lf 129205167055019) (lf 57729796874249) (lf 7584194637)) (node (lf 102814874558611) (lf 62125695672361) (lf 1080978823225868432) (lf 9445818463007429755056)) (node (lf 35736342749209) (lf 1531963) (lf 15101304989) (lf 1157564758318907584)))) (node (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (lf 123705863954585) (lf 35738221912093) (lf 123710025162911)) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (lf 1035927981531652258) (lf 35738289045536) (lf 7584161895)) (node (node (lf 100615985504407) (lf 139654083887216) (lf 100615985504407) (lf 100615985504407)) (lf 3984766962290204639244) (lf 1925325) (lf 69826438324327)) (node (lf 2213753419977885646860) (lf 106114751766673) (lf 531476438915366982) (lf 7986798647))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3422855203) (lf 1564735) (lf 53332622934048)) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (lf 128104984289447) (lf 9445602264933595480224) (lf 7584161865)) (node (lf 17593863946260) (lf 7449485359) (lf 14832738501) (lf 1144046262788374702)) (node (lf 8117414157133615939732) (lf 11289668611578869858322) (lf 123709622395033) (lf 2089087))) (node (node (node (lf 110512261111941) (lf 3195197) (lf 110512261111941) (lf 110512261111941)) (lf 2751766533) (lf 69823216672799) (lf 843875)) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (lf 32438747488291) (lf 179227241021511) (lf 8255299691)) (node (lf 7969822190145161576584) (lf 16040452263) (lf 12396716465226405969936) (lf 141303419363561)) (node (lf 12819112095) (lf 104465954168982) (lf 53332555816989) (lf 140754602934462))) (node (node (node (lf 95118293082253) (lf 3260747) (lf 95118293082253) (lf 95118293082253)) (lf 30239724199971) (lf 140200551866527) (lf 61029808365639)) (node (node (lf 85772108734596) (lf 117660227125306) (lf 85772108734596) (lf 85772108734596)) (lf 1053944578930204834) (lf 468418346611146760) (lf 13429734148749316948012)) (node (lf 120409073901723) (lf 35737416572945) (lf 679955) (lf 974899)) (node (lf 35736342732825) (lf 2287666513556575436826) (lf 53332690034775) (lf 3252619))))) (node (node (node (node (node (lf 141839281831940) (lf 3350935) (lf 141839281831940) (lf 141839281831940)) (lf 35736342700049) (lf 105016045559979) (lf 69825498701855)) (node (node (lf 112711552835717) (lf 3244369) (lf 112711552835717) (lf 112711552835717)) (lf 10847144912193109418018) (lf 9371810785588483047582) (lf 4353927054535982366758)) (node (node (lf 30238650343447) (lf 131954281152576) (lf 30238650343447) (lf 30238650343447)) (lf 26941055082509) (lf 128107668971721) (lf 16175177901)) (node (lf 981886983952621714) (lf 91882494582086001678942224) (lf 6241804309) (lf 811059))) (node (node (node (lf 2508919334607006007301) (lf 3227925) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106113677893777) (lf 106115557187757) (lf 140202699579551)) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (lf 26940786647049) (lf 141300197744829) (lf 62129454243913)) (node (lf 118209782210711) (lf 130304007577741) (lf 6241787981) (lf 132507192090855)) (node (lf 3394471143134332092428) (lf 132503030800529) (lf 122610110881943) (lf 8255266875))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 22541666230281) (lf 22541666230281)) (lf 3615787041520735256611) (lf 35738356211759) (lf 123710025212065)) (node (node (lf 14027071633) (lf 1376296) (lf 14027071633) (lf 14027071633)) (lf 128105521160329) (lf 598085) (lf 132506789404841)) (node (lf 101715094462613) (lf 7449468967) (lf 15906480269) (lf 62129856913457)) (node (lf 2214846487) (lf 531458844581576742) (lf 1794139) (lf 572024230805094494))) (node (node (node (lf 756688309946753156) (lf 3277119) (lf 756688309946753156) (lf 756688309946753156)) (lf 94569275629730) (lf 106115691405471) (lf 7315677253)) (node (node (lf 1946329107) (lf 1638472) (lf 1946329107) (lf 1946329107)) (lf 10994736881380318601250) (lf 15436792007) (lf 15906726059)) (node (lf 50031738724379) (lf 35737416622125) (lf 132505178579089) (lf 141303419314385)) (node (lf 12819095703) (lf 106115288719513) (lf 6241755165) (lf 17249067201)))) (node (node (node (node (lf 10872832132) (lf 3326217) (lf 10872832132) (lf 10872832132)) (lf 87045020344130017658339344) (lf 104466222637210) (lf 12913153249393756520478)) (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338443943) (lf 35738356260897) (lf 130857454854342)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 59927477723173) (lf 8560262138234951729288) (lf 1957999)) (node (lf 51129237069845) (lf 132503030849709) (lf 6174687252) (lf 974951))) (node (node (node (lf 13221568645) (lf 3227927) (lf 13221568645) (lf 13221568645)) (lf 123705863905425) (lf 12685107373) (lf 1843297)) (node (node (lf 3288604689) (lf 102264782405656) (lf 3288604689) (lf 3288604689)) (lf 468400752277356552) (lf 106115557171377) (lf 57731273269289)) (node (lf 963870386419851410) (lf 8707709976289488486540) (lf 5167947789) (lf 132507192058031)) (node (lf 121506572230805) (lf 8855301943827497287824) (lf 122060287959190) (lf 2105533))) (node (node (node (lf 9740061028098951421956) (lf 3309867) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 93469629776035) (lf 69823350956063) (lf 123709622460577)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 8560118005452542083208) (lf 565253) (lf 131957033582760)) (node (lf 119309428007061) (lf 11879702695) (lf 62128917192781) (lf 508967238281003056)) (node (lf 6375596059) (lf 4353710854812276670486) (lf 4501428942933745877018) (lf 572022031244836926))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (lf 1368103) (lf 140200686117047) (lf 7315431461)) (node (node (lf 1946329093) (lf 1966192) (lf 1946329093) (lf 1946329093)) (lf 129204227498147) (lf 57729796874311) (lf 7584194667)) (node (lf 87421711769747) (lf 62126769446959) (lf 132506252353681) (lf 8892402629997261095088)) (node (lf 18144022470681) (lf 105565532897432) (lf 14832853149) (lf 17248952513)))) (node (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (lf 106113677910173) (lf 35738222026797) (lf 140202833862875)) (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 35738289143856) (lf 1071984270166769830)) (node (node (lf 10256777044239291965458) (lf 131956428636256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3984712917445207425036) (lf 876635) (lf 69826572574823)) (node (lf 51129505521685) (lf 106114751766697) (lf 1761367) (lf 8523800663))) (node (node (node (lf 11074183301) (lf 3277083) (lf 11074183301) (lf 11074183301)) (lf 1335331) (lf 12953559197) (lf 53332555735073)) (node (node (lf 9731940489) (lf 1277980) (lf 9731940489) (lf 9731940489)) (lf 128104447402149) (lf 7121298999747529801888) (lf 860233)) (node (lf 18143619768329) (lf 3288719403) (lf 14832771277) (lf 140203773452463)) (node (lf 121508719730837) (lf 3691405331) (lf 123709622509769) (lf 1941693))) (node (node (node (lf 92918464454789) (lf 3326257) (lf 92918464454789) (lf 92918464454789)) (lf 3020202019) (lf 69823216705583) (lf 9445746397716005126304)) (node (node (lf 3422740499) (lf 102266124582956) (lf 3422740499) (lf 3422740499)) (lf 32438747504683) (lf 1630279) (lf 7449976939)) (node (lf 7969714099905612644488) (lf 12819226795) (lf 62127843385361) (lf 132507192107241)) (node (lf 3468267126628559306774) (lf 105015642742935) (lf 122060556427418) (lf 140203773386943))) (node (node (node (lf 9887797121270329483268) (lf 3162443) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239724216359) (lf 105015911309471) (lf 59380205125668)) (node (node (lf 85772108734610) (lf 117659958689846) (lf 85772108734610) (lf 85772108734610)) (lf 129205167022243) (lf 468418346611163204) (lf 7584194605)) (node (lf 120407060603027) (lf 35737416605713) (lf 1080987069898653840) (lf 1007735)) (node (lf 53328528793625) (lf 34638710399027) (lf 14832738461) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 3260687) (lf 4630618117) (lf 4630618117)) (lf 123708011454623) (lf 1423172670715281452) (lf 140202833862815)) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (lf 1384489) (lf 35738154827808) (lf 860263)) (node (lf 118208171548823) (lf 97318390292645) (lf 1925339) (lf 69826438291503)) (node (lf 3394345040695296950284) (lf 132504104607917) (lf 531476438915366934) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (lf 6644080675) (lf 35738356244535) (lf 436900847076114464)) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (lf 101716168335497) (lf 9445602264933327044768) (lf 7584161833)) (node (lf 13745371906056) (lf 3154468903) (lf 15906480325) (lf 1144045712696983726)) (node (lf 8117414157133615939724) (lf 1499191) (lf 123159866687688) (lf 69827243663455))) (node (node (node (lf 92919001391241) (lf 3244349) (lf 92919001391241) (lf 92919001391241)) (lf 3020201989) (lf 96111964126363120197550110) (lf 876643)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (lf 58827831861283) (lf 179227241136199) (lf 7449960491)) (node (lf 7969822190145161560200) (lf 16040583343) (lf 12396716473473078755344) (lf 141303419363505)) (node (lf 14966595743) (lf 101167352037526) (lf 6241869853) (lf 1153061708313116862))) (node (node (node (lf 112710479126669) (lf 3293515) (lf 112710479126669) (lf 112710479126669)) (lf 56628540137507) (lf 140200551833775) (lf 61029808136231)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 1053944579064422562) (lf 114912455614601) (lf 16175177963)) (node (lf 120409073868947) (lf 62126769446953) (lf 6107619411) (lf 1007715)) (node (lf 53328528777241) (lf 4501284810151336230954) (lf 69825498701915) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2271734 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c16177824e960715ac32948798a321c8443c88a91135214e429889f10752c0602f8aab02be1514018809295ff17ec2d54afd824e0f722a1c5430a8a0cba57dc5b90b5d2be607d815495ef1cc43b84af5824216b2579c42d15e30bc42064aef8e521f6a576c5370a861dc2575c183081d2ba603e893a95cf16242c64ae58bf618e2571c70f0e9920e641c809a89d718e4275859c95c31c3c34c420f8136083c41cc819114e20e256fc70f0ed92b7604f809d09110b1e163850a8b6713842d9486790ce026a40fc89f103d2b6e2cd868495b309441664ad789ae143256ac5d3081d24163c8879311ed23fe47f89050c0623f249fc56d127d2b4e03e81b895a310f425e4acf8d8a1cb43b94acd83da12f2565c3eb09812b2601f8510958f15e42c64ac583ce03822c4c7850b1219d2561c11b0b5d2b061ee83db023a265a55fc28d07b52af63b987750a861b942904abb806e03ea55cc43d0e1e1f2255bc5d10b552ad629e85370a11252e387894a92eb12ec26081e712e92ace236846b0145234e55986c30d56234a559c8cf0d5a242a558c3a312e92abe23f848101452ab6090815c9557017c0654aa98f021632553c77b0b1d2a962bc85a09547154c3aa4aa18bf616ba54fc6e905f52a7613182ed06552a6e131828b15330bb41274a97851e1cbc3484a95874e2a4e03182d0952315fc2fe859c951b01f45464a8f9396273c546c22103852a2e19c83c695130a44543c06505a12a16081813e901b22944064a838e5a1a3a4bcc3e512f12a061cb84b89103220428c44fb8aaa13ea4bdc3df07ba0d6c4bd4a7f8dd21dba53ec43d07c529ee263859094f301942874a778cc619944994a758f02163a539c10702061ff2524c4c7149129c62a984fc94df17ec2da4a6d82161e7c1e4440b82e2102a535c4d90d0929a61ce838d0145299e1c289319262026a532c1ff0c85206e40d809a94c719743404a6186e2127a52fc1e5030d2976044833094b7026c44188a7103128863858a2094b30a441ed4a57840a127a52ac7850ce5294e2bc858e946303ac5184a518aa6190a527c26f09ae1a52526c12507bd292e20c8a4a90f721ec28c4a4b83fa1262524c65d0ce1291e09085b0948b131c3598678948709bc1544a41841604f250ec1c101be287251fc5e3146d28f633a8a3b8f0a164251cc4c712c528de2638594946b04841ee4a33887a0f6a518c1ff145f01340a14a2d824228ae1f483dc94530e943ba414b82960b22513c6cb0ee9289614483da94470964157487d882e125a400c519100221f2510c0890665114613b8451078d287e1aa824d05fd28760f081869437013409f4a19885e0bc41984947843a251a50bc12107bd28563ce827b078d284e351827b0551284613d86af055521de2a785590a3201d443b88a7102109b6231840e84cf099c005826c941f0374506c5d30305282e11683a307d612fa504c09b08c2219e40f889f10cd281e0ef8a05818a028a501c11f0b5d280639489ff8dfe1daa4fec7270d1d27ee08e80a293f307b424c49f78726028a4fac4e10d1d27ce00680fa93e300c401a81570b52142a4f7c3a9072a028a4f6c0c506a6028a3fbc7f710ee14624f5c121131527a638b86030f99279e32e867293cb0f241e3810f050209fc3fe49e391521fe24f0c38313bf15643aa49dd89ce1b2427149db815602a424e49d98dae1b6c33849d783ca175431549d58af2167a3e7c4f9015a13da3e6c7cf0eee1f324e9c7a507fd27463be87830f95273e03e89ca939b1e6422a83c8939726ec4e4c0a3138f05c423b840e93770ba44dd49c58e2e1d324e1c4e10b692706383832c937f21e428c49bd876610fc20049bb88ea10324dcc47b08fa028a4dbc7e5136b186c3ee49b384c6093a4d8c3dd11c126be176841292ff11944bf49ad85d2119420649ab8c061f2a4d4c40f082626460ee8990934f0e2c05149a5887a0f724d1c7310fb5268623d840c933f17d4112899d8ad216f432d499b88e211cc051499985a209241694997851a028a4cac431081d264e23c83dc93230d5c051496f873625ba4c7c291059d263639687da90e3227c438498b89c216c24c4c46f07b9261e26081dd0971261614483de930711bc3ed49818cba1a7c33a497f88ce028a4bcc28d12f125f61a8897b83ba028a4bcc46b07b125de2f181a692eb0e4405149738dee1d524b8c2d305a20924135496f8e0e1dd24b6c4e10d2925ae4168835915220d2483c96b072e0e6c483496b91b20e9446e49698bc616524b3c3eb11c925962b4851092c715e42c8482b914e20aa4b0c1e50305257e22a87ca92bb1c64388895b8136146440d8959915221e24abc67f055125562f18953840a18f24a8c1e101be04a24a7c6030c7925360fe849e929717ec3e3494984f61a0a4a3c22f014525161d2821b097d250e04d80531032229c404494180fa0cca411c875100f026c4038822927f01f4065493d8986164249dc333065e092c17f48998ade195a37ec8990df924e632e893784b619ca3fec00701361fe4454881a8ff7001c3fe87fa926b027404f84829267001c28c87fb114a21ea498c819114e214210cc2290432028a497c6c705220b42496c8fb098e1632495c2810e321a0a494c1110c0a1124493c59f0f120f22492c54f0bca190a491c5dd0bfa18f2490c6b10d3e246a48fc379092d) (q (ReplayFast.packedGroup 6 0xfcc47588ef04160dfc24f8415082e070c0de88d5093a01bc041843d087e110422180b511c2206c3fc8237001e037c1ee4bf79686122c1f988f10fca1f8c47588ef04160dfc09e80ff093a10f421f89b097e307d45f7c44309312d1e1b58441092d2d0e47887e711c92a9e5a38aa701c603ac07688e1116e11544e68b4317ee04cc47287f10fde10dc47588ef038601bc05a4aa7954e011c5ad8143040e23945afc7f111d52a9e3c68bdb0f4a2a9c2228a4b17e221f43e587c90766273450a83c717e6040c13b827316be206c389883502d62d2a5edc7a517c22eb409e4aa78f1a1e943de88e111ca0ecc22a89cd16861fc43f787cb0f920f1c081800311d623bc5f9871304ee2a9c35f8b5f17b6206a5a3c78d0f4a0efc5f7848b088a292c1f9887d0f961f2438788b711aa10e45fb8bf101c6039407681c3037a01f40448083168e1fe45fc81f50c0e1274475837f0fda23ba5fcc81b066a028c0f181e107b92d1e0b082370772003c202817705aa2d1c2904bf18f1a11145fb87a50f962fd45f84bf786fa081c24e4bf583ea074c09e4bf18f1a1e9422287cb17e61f245f888eb0fda23bc5eb87131036207c42c88930c1e294c295896297e715ec2e4858e97e3111424587a50f7a18bc1058b9714821fd424e874106d6207c4188117077615f406a878b0cba2d2a5f7c3bf0f1a1e9447287f10fde1ae447588ef17be2f5c5f5882d1036011c104855916b6050432080e517db180c08b4beb97962fa607280ed17ba1fe25e5cbb517952f9e10480b497cb15ec2ed85ff0b9d2f8e2bc857d13c7278c08b4bad8f4a074c5d64be18392072c3e542139072084a05ac0470702156405a4bdd87722f725efc7a50c0e2eb25eec2550cc216243c54bdb86ea2de45ecc6f10df221625bcc7550e9e153c5bc4bd78f4a115c5eac71b0f912f2e5e5878907720eec5e9c59117a3133c3fc4bcb979e2edc5e58a3c979f095412e87f90afa1e2c3358590979b2edc33c8bcb899a21625e4c6f510f52f1e22287ca95c71bb45714bc5886a2e8a5e1c2a10ce92f064228286977f11bc25e875b0fb52ef638b87950f8d2eee06e80f8977319043a487cc976f1bbc32f8672976b15ec2ed858e97671d4c31a87cc97631c4c5d7c6ef0e9d2eb622c87ca9757130c2a44ba9807e050a5d3c44514952e9618e831500ea0b6c3fb88109747130425d846d14d12e862ef858e973f09bc07f83e2973b135c387868e973711342278802973315743fb8882972f1e9422289aa972b1b9439d4b93893e125c105843d088a2e4647589b511e1230e10581fd11852e3e07585e30b1d2e361ad829a97171e944d54b898f4a2dda551c3750dee2a8a5c3c4c70ce92e164028b838bb617844404b818e1e1d3a5bfc5fb16fb152c32b4b7b8aaa15345ae4b798e2621624d5c79713552dde3ca87170f912dd6401885d09b92dce3ce8b7184f62dbe3518b6d8cba1a125b5c6bb16d3131c51e4b6787e212ea5b2c1e303d6175a5b1c43516c31c1c3dd4b5f8136207c427883705c605ac2024b5d8bfe181c4ad4b5b808e08240a14b598c6a1d525abc04d0d820aba5aac143027a011c5394b5385b2199412340d98afa040c06c407186e601c418e48dd91ba2d463828520954f18bc0ff8aa6969f15f42c74b4d8dee29125a5c7a50f9210141a186df1693026c4508720968f1c0c3754b458a9e256a4b5c0d502d625ac08a487d86e221f25a1c4550f320ecc4e68b41078d2a9e0758143027a01040238b430bc62d0455383c69687246459a8b4184ee09cc5394b3f84b6284a59ec27304a60aaa59dc82309bd2ce61bc8754966f096c1574b358f320f1a599c56f0fd2196a598c56f0fd21dd24a0c42d12812cbe4038896965b1ccc37547d58cb61f5432949a78732269a595c2ed04c60a241274b2988c6109c1f384b714d204741ee4b21872e0fac25b49f195e214824e5c0610ada032a4dfc895081d22a623c840c914f015c065440b884e0e341ce840a914b197c3c5489f8cc21e2a205c97f0816028a44ac17f001d223e19787010a4121fe2dd89f090e710b44e5486b8f3e2c82402c86b100921a6435886890cb21ac432485790d6215a424c86b109121064358840906721ac419481790d6205a407c86b101d146644a85188137225404d4007912a001a437c89510e51ffe44f87fe908b2294422482f914a20ba413c8a5104d2176452886e90b322a44df47f991521fe2425c8a910b920964548824902722a44094819914e2062410c8a710952076453888e8a3321fc28c43bd90b20ef204dc8210135206640c809a9007207404d40079006001a3ffc7ff000d2016402800693cb1e6c4f24a8f885a2a3a560c3e9158127c601489f092531e7c49449cf885a273a49cc6a3127124ae3ce892a928b0fac4a24a958d962a5250cc703143128063f18a00964f1a7c4f349cd8766273254bc6c7152d2a7e23c87e0941f0d6454f41af835e283a592c717164719743414b218af2042c2cf4a7989c229e258fc831103f207c04d49e3800e278c4164b1d8ea6219e38787e088bf219c22f49598a3225644484b1b915200943fcc7f9000d2c6602b82c8962f09ec1554b1585de0cb2589c70f0d052c462fd87e0961f131c27b497d818a25f2586c7870ce52c2e09283dc9613185c3ee438f87420e3c0514b0785da103249fc061127d) (ReplayFast.packedGroup 6 0xdcc1574071902e10545ab88b7174e239421a807111a9205e3dd86ed11de1c1c46a8817083601c63c681fb0f4a2fec5ed825b147a295426684cf1036300403841fb808e07ec0a14a558f4a115c1b287c9068e0aa2038c25b0f1a1e94593867300e21e1c3c2865f10b2227c40d816508ae2d2a40bc78d17b61e9412d8a3d164e19cc26684cf0f0a198432f858f102e30843e387cb08aa115c390889d11462114403828706e60aa240bc5db16b62164440881b102e0d9416b8075062d04de10981370d7203b407280eb01c623c445b8a55082a10dc21c88e511aa2d1c43e83710886304252ac8ef0f7606f437686ff0e0a1c1c29088d50baa096c3ec8b2705bb1cb447641378d72084c16e841511e223bc09b88e5086a10dc46a88b704b62dac51e88e7099a133c52a88eb0ad2195c2fd8c390c3611bc4c188e90e1e1cb43c88a5313aa041447685df01fe29dc1f1826f0d05295646a825b147a133c26688b70bc607fc5ad8bb5171e29540d381a10c7a15f4379830d039e2164605881a826f10542458c27168e0fcc5bf88b70872235412d837110fa2e4c157849f088623a409b820b11162e063c889d496ff07f4525813d087a10fc5b3c0ff136123662b4865685bb1ae43dd88f105ba23944778bbf07e22d9c26086e188e627ba16ec6ed184e23bc37f87050e0e148446a85c7082e0dc412d849f055e0c7451e81fd008214bc5d242138d7e0b743c6821301c603ac37088b711d623645abc43708722394553cc1911a923663dd81c3037a1bb446c88e5154e0d8c1ba84bd098223541f8807d15652a9e3de87410eaa1d3c2a5870f0e2e196c32b88ed0baa079431685b70b4a1b4c34748d98f4a0dfc222875516fe1f2a370c0eb01c61e3435f87a517ae2f7c45b86e1038601bc5f38beb1035084e3c686bf0f4a2f5c5e78bdb1036201c44b8aa711b210f4222821311ca10d421b88d5116e0dd45ab42138f761bb4472821306c612f2553c78d17b62f5c5e78aa696af2fec5ec821291b31f2c3e48bf30c1e1c4c2bc8c068427201c444881b0f4a1d543a78c0f0ab61c4c517885917f6084a16ec6bf05ba038c0758b8111e222dc5ab8415086e10e447288d911aa127c12d8c1696af23ac3dd81c30dda30dc2a388e516ae1c3c372874d0a42152c30b86569823127c103813910360abc12987f897031afc3a088f1116e1b843dd81c30dda151c5c088e516ae1c3c372874f0e1a0d8c03e899b09792d5e3ed898313360fc405d84c08dc3105421b8c3b11c90b7635f82dd082a30f460888e5086a10dc46a88b70dee0dd412d8755055e2d5c15483150ce601c460780410ab609043c387790efe221437087f89823122c608837f184e2e4c5a3849f092e0fcc47481fd087a10fc2bc8791111623842cf80ff07b930f635f84151876239421a843711aa1bdc52ac8d5116e096c52a8b8e98770dfc5e5c20b093d0b7635f87bb0dda23c416e8c3711ca30ec3878bcb0e9d30ee3ec8983187317ec47588e10c3621ac4744c378dda0dfc3aa874f11d6152c38786570fb6185c21e887d186b2354618c70b0e06148216ec8f11702239416e8bcb86c6130425e846f07e10b7635f8b8111ca2ed447887550e9e153c387898317961c5442c809911c21e4c16e4b818d7e0dfc5c08c3097972f2c0fb813d020e23825e5cb5b179630ce3c988e09863082c4788c0d087a1f6a46cc37506fe236205ac0b511c530be22e845b103530b612a8672985707dc614c1d10279309e0238207028502d605a88ac984b080c3214b798eaa2de42ac881a98471064102849898432fcc2c78c1f911a17a260ec2a9002e0ab260dc7f90ff6206c38a887a9833111443e4c1782720aba60ac33d0f91304e2ed863c9233199434247f18fce1fc448c49178fca1f8c48b4c11888607d46064c0f8a4e14942ca4c0d86fe1272604c36d068a0d24154866f0e9d300e0038862913f220440283fd8772227a16ec6bf181e0db45da886d18121e0c3bf87810b222234606888118060ff43a788050cde0b741388246981f0db40268553055a0d1c3a943fd976a223444088650d7e0db42c88b8f0b1e300c3a9874f0c6e19bc37b813d0552109406a833f068a0ff2601cbb5111a164435f836d110221945c7858f06921c641a18347078e1374154866f04b61d5421286310c6e0ff42ce8c0302793026448882d06da1afc5da8c090af215f43098c0f180a0104605cbb518162202607c13f055a09dc08b4c0b900a09c412a82a898130db45da8591111a302c6068c090f160ee43fd887b0e2a2eba606c041004a0aba605c3bb0f1630261b68c090cce1d3a604c36d068e19ac1544bcb976a206c5e587810f4e301e44688589797206c35f8bca980b153c2f08638911b163c29585908bd3200444685e891172fcc40c881f1116224c307857912c6163c29585e8979f1e340238143016202bc5ad809717b61afc1568753055e1c5c11c8bcf0f120ecc1dd8591050e00945fcc7f910852f3e11c87a5179e210c4488bf9050d300e5da80d5022e20b441a885902d617844b485250c853006379885897ff28545a54bfd8332163a5fdc57b02ce177c5f985ce8dc315f40b2858f0f16100c2ef85e70dc221625fcc7a508aa29b43e58bf797e6183a553c81b0d7e1e943c68bca816b2a9c5fb80e301d6039407688f1168622dc3f387e50fc6))) (q (q (ReplayFast.packedGroup 6 0x2e1e2e8862c937f19743508b868b4f1ea43c5432385e2104a190c10b19490c7e3a58d5a835710e438187ba805b01ec004803b005a0c8418f8323081e032c2a481ab03050bee2d485a70a1505fe0bf800d0012147c4df82fb082532ee65d85a09b4f0e8c6ae4da588c60f6a58cc265163114062da85010b5d368e148896d8d9225b2648c6030bfe32426d0c2910d921a421b4c6f706d21d3a6cfc0891275367637b8d949b372acc57e80a29b330a3423a83da9b2f10dc2fb87ba9b2b10d446a4d938dee35aa540c435150136460758a3e9b1f04942da45558aaa08343214d8d8aaa1902535c6a10cba29aa262c4c5099624ca6c5c60313561e042ce4d8987be079c1ed4d8783d616d26c2c0ff1549360e23c87da8e231c446c0c2db0dc535d628e8d749aff0a3423f83da9afb0e6402b8d7b84ca0b4a62dcc5b0b4135e62b6850c9aaf037c6ab494b89c227d44a585aa9aef1e54226871f0f9135d628f85f89ae714fc26a42fb86ae0bea6b8c463097135be23889a29adb1e64617881b0c0e1f2a6b5c65d0d3a19ca6b4c7490d052c963ca8b249ac32acc6b080a29acf1b9439f43cf876611541e74d658cba358e34e86829ac3048c1ee4d5f80ca0b4a6aec06305a5356e5a287490dc5356640f883712b605ac3d384009aaf07840954d558d22140434c4d538e4e1a626a8c29507bd353e035815c80570564015815c805f00bc26a4269801200341344d4d8a3e1ba420980df0305352e1bf84969a931e3422587ca9a8f076450246978d92138434b4d4586ae0d6c1274d438836100258ac7011629341668283ca9a83164469fc7850ce117762ee85ff0c7934f608c83de9a77154c31c4c538cbe314a69cc3eb07460e4455980a307c304741f04d378fce1f7269ac5dd0bfe18e2699c6f711ad263e1f4898e9a630fa408e815c9a5f057c0ed815a9a5b21144014d2b867a0ce43414d2985220fa41ed4d27852234961f48a16931b1f8c4c6496f8fda25ba691c72d1a29346e1138d1a9a431c9c4fa4d1f8e4e1a4268ec4d71991346e10b80a29a3302ac05687549a2f088c5654ceb88de12ec25c8ceb13d9345630d87e90fb1344e39687d903d61f6a688c0ad01521902687c1730bad343650a827b0f0e1a0a685c1ed097d342644886109a0f09dc13987fc9a0b0a8c09f4d0398fa206a680c7890b4133fe3ce810b19fb13645524cfb827e33e607280ed0ff133de072813e99eb31f41e54cf3892e127c6518447041a256a678c37d041a127a677c6050bfa256a676c0ff07bd33ae0ed83dc99d318243cb87170f8d339e226844f12b5339635487190ea5338e38d871312b53386132808306660cac37382fe99bf033c0894cdd8d3a1e5438b8a62964b1a745924cdb852a0f8a66cc5530c81335e29e84d499ab18d43a94cd396ee1dfc3404cd18e922d143d087c8999f12743e689ab03f2083438d87130f46256c5bc8b450a6218e2666c819102201d2665c15f01b604ba65fc7a1197d33262bc859c998f27441e34cc5889a0dbc24e4bc98dde2f2206bc0d70225330e38b8b7719831f343d08b5c997f1e8c4ad4c938cea00fc6494cbd9096108a65dc7850d0132e63d187c6968b15645a24cb7821629b43c4859e996b135c2d14cb38f121dec5a04cb18aa61b043a94caf8dee1d3a656c6030c7132ae105849c81fb1e0463c40f781ee002407e4ca987461302653c92b14e532960ff813c994711240fc8498994305740ad822101f5327e1ad835d0fb5327643684da993715842a44c9786aa325a64cc175081d325e12682fa93ef0e9c4fb4c9581d607f409e4c938986142a648c4db191f217443d48238d061a0413c882309b5323613c895a991715a42894c89808203a40a14c878f061f22642c3e715660f6c1ee829713f531b63798c6c99070bdc1274c81821204143fe4c7f84b60dd45094c7d876a0edc3fc4c7b8e6a1f6a63cc7970c061f1a5cec7970b3a2e743e34ae98e522ba263bc6710f0a1632517c0eb03fa28ba63ac6db0f1525763aa874f0ab2153c4ae4c738766115450a4c71811e070a637c0e312c531b632f893698d71cac3b84c69838e074c31e4c67877631962be878a98c70d1c19e82a898c30cf443c4c5f8cbe19c2228c3b308a131761d981071749316e3c2868498b31ca43ec4c57855209bc1ed4c5581da1fea629c87b0cc21fea628c4d70b69305e30d8c1697ab21646178bd512b5313e1b5844d092d31363628c4b852a1a42624c4cf04ba28f2623c3b3188131161d98a14988711543e44c4188aa101261fc207093d30f60fb8107028130ee2fd86e90fc130e638987c8986f07440e68404985b220c2ad4c278cc230b249ec0e31279308603888c6982f16dc32a4c118e221a02511c0411445302e129827305512d061e38b410791301e1d983c89803081c4014bbf977e05025f5c4db0d092f9e020825d055d2f6e3c087a70f5222344404bd9855e08e41564bcf868e0ab25e6c28705592efe5cf82ac974b114c1e44b93976e2f3437a885896ff0a1c1544b5781ca040409e4b4b8686101252ac6f50dde19bc44088050afa03942c842138e9e1d541a38a5b0ab504de2fd87ca816b082c24c4071915a02d44718213026e1ae43c6807101d629545ab88b694ab03b407287a50f761bb447786ff0e0a1c1c29088d50b8e096c33c85890ce6133432f889e902f) (ReplayFast.packedGroup 6 0x6e42fb87b50f5a02744eb81e309a615cc2da83e3007a1a34345826f04a21dac6f182a89d6b16fc0908eab1d6a35460a780f301ea35440074eb582423b0c19482671d693b0e0908df502aa272402a80b703723ace0ba800e9beb37d400789c900f23acc0e1825104ce17642f785f70f6a148438082f115e2396419786eb087a0d8c387840b15ce243220bc8e3082e235274dc6b911ce238c26387a5088a2f7c3e58497093202bc31a8e9a9d8317dc75fc08503852b9e2638ae7146d1326264858c9d7b07e431e4e15890a02740f18e149d77234470588b29d7305347544eb781e603d40074eb5852a093c66d8c8308123ab2759c2211d65272675789c89d67015403c8eb1838600f42fb84d29d5f0a5c23a83e29d5b37740de4eab82a23aa6110897a9d4f049407089d71b1d3a960928e4101c12bfe57f88f09d47282c7384ea182ea038274fc4f90f9e013a313c6270fb93a762fb807f03853a6e59d84f69d33176431e4e978bee148274ac22102ad3a4e1f4829107b13a462b68ace9a730a4469c46278c4e028a747c3a90ee93a361488d3905a13a2e31087e09d1308b410d80a29d0f10f424c4e8582b2057c08f805f01453a0e223836f092d3a0611080a29cff0bc45964e7d823e120a73dc9f7125d39e61f483de927f0e84110893e9cef1dac73ac0c90ed939ce14a86949ce32abc5604e6f89ca291a736c061014539ae02c802b02b625f401b82c89cd31f943ec4e678d3227743484e658d8e1cb43494e638d8e20aa616c6bd185939861cc870b1281260e3f389829cbf028c72ec1711329396e3a586709cb31ac435b890c9caf11e41f14e55837a07040ed80b90469394e2ae86389ca30dfc24f4e4f8e0a15843b54a838d8a2a0a726caaf0fba1f6c3138ceb8e62028a4c1cceb1305392e41681169c9307440a04e4784de10f41ec4e4586f22f2a415c72d0d21204603b811710562042721c1eb03ce16ba2e9c1b90386174c0c34e4193ae16ba71fc4d10a1138f61e884bc9c771ad43394e39817e019a71bc0390a1538d63fa87ba9c6718f429386409c630de420b8e2c9c5f00644a14e2d887e125a715c4c30a1930fe1c18c3e9c530e0c24e4e278e261b8a712c20d0706127a612c5591849388e40288749c43088c5904e1f8856103a70ec3e507b520fe003883f04c1386e26c859c9c3313343384e1790662e0a70ac1b9005201aa709c3e7044612da708cd2d050d383e67c888a97fb06545fe4e0d87660f1a705c60312a9382633082469c0f093414c4e0583da3082701c6f51101380607f85a29bff33e440d4dfd8bea37ee21887ba9bf310fc6114df78b1619d26fac17519320f4c0704df3841a201a6f8c27b0789371e1328dc6966b0ecc59a4def898e19e26f6c0ff078937ae06783ca9bd321641b383771035379e1db8103079537762fb8ddb8bde14826eac74f063e1d326a2cd891b32028a616c5530e991df635c88c6879b07b424e43c5879a1df41e24bb3852a336c0a383da95ff1e5c4744a9d8f0e1de41e349af99ba2ef426b8afe8fab17ec3e6440b97661272194c3291a8a23ba194c40b05da10b420689b9014a0ca423e8a9d115237544d7830107ea30c4198832f04a20d8c4be80c9118e239461986b1055210f424b849d0312108c470885f10c209dc6ed881f115a072c0e381f9170223ac47485f50b721f52205c42d135e0bb4194840b1bcd2f065e08b9a881723c4216840b087a2c1a205cdeb0d7e0d8c6f4825108160abc154849d092e276c616871b0e2e0bb4216830107ea08dc0c4840d0826078c6ee83bf050e32f44214c2d976e1e343a78bd50f922ecc37a877f0f4619d426387f7185937ae6f48263118d37a621689af05da0ca461883308817239421689af05da0ca42058de798620cba194c42d06522c1a54ec9a715393796197832b0dda09443394de391de37861bf88c69a8b0bb4216840d0826078c19489af111f0e3c447432985da26bc216808900fa14844bf89b90826078c43984871a8a0d7c19486ea911f0cbc384888e9bbf23bc5bb88ec9bbb0d4420584869bb72f9c15482af04e6011c3fd83b7168113ee02584fa9bb306f40e080b9011d2cd622a8b34935f10b40bc89ae9baf03b46244b4f81ca2d3a6eac469081921de43b83169ba732443404dd18e521dc26e7c6b71b9b131c6a04dcb82f206fa6e4c6ff0f75371e04183329b8b1f2c1a487c69b87082402381409b83026c4504dbf88ca0bd420646e189821b8425d42c5858a1db26dec179081d36ee37f85209b73207c41881169b6f01446dac80f10e936ce1f383dc907320e41084db1887a1f726d7c9d114292a661318a98966f1aec59b4dad885a103a652c41303d632926d5cc9f07c51c0617887010e4e1baa667c1790bad2f56358875287631e645ea40d981ca03621d5c3ab013e0ec2604c603199d2a8e35a8c088d831b045514d8b8f2e362a493c79f124d32de3cf8cb69a1b1e746864bfb8f522fea65dc79b197533860058ce099d31e8c6744071853e01c24f5c5bb13d533961b68ce496a70ee45a940d9876e036258cc399163129263508a48879f1e641e74d6f8fd635ba5f2c7a317c9237661888dc9a431b146904b638fde2d8a645c5bd191530462bd857d100a30426d4c24d0535304643a888109b630426adc6a906fe0aa2681c0470082340a652c357090d)) (q (ReplayFast.packedGroup 6 0x1dba53ec7170d021a1c3bf826f14fa2dda06bc0d711e13a0613189a70591391e3bf8b769b33106445b4d7980b223041c58265051a0b2206bc0d711d5339e24c8497015e0d9c41c421586b6085206bc0d711c929be2ce87810f0a1f2c72386849183016407a835b02aa085610a80a286b7017c11081548227085474040d7822629bc1ad8119023a035c2dd80ff15a605344604ad39d9e2442460c8c10c0623a2460c3e91182028c5c08d99178e23f2460c0a5170223044898717177a30143e687a10f46339a460c0650d9627dc4e5899905a600cc007435b94de044c06b85bb09ce01941f483dd07be10f4144835b15a623a447686031d7205540718955118211dc05189e912c6231426186cb1af13ae630181ed1dc618f2569ceb915a529be06b811307d229bc07185bf02420f7421e84e511ce29ec753c7811d7535de3e48d770e3a2d726c3c77f0f7e1a0a537c11307d216fc09083df0512035c2728ea71b0e003c02c815503da29bc771c5e3116d29be537863c9b0f16fc09083e91b0e03cc76dc0f507be0a240074d878b7e13946c3490192022f1e3d28bc69b0f04841f483dd07be3ae41ad815500be361c0514ed189b23b125c6c3df171a0f72761c40d07b636a61aa8da89d7729bc3e54eb5892e12641be88389d5734441574e17997e1e2a089c11311c933b610a81b8822723ac4788113024203fc76788e88227044c4754c31989e3ad2547c0a9107123fe21e88db8862320c7684113822623c21e8cee11da1044e1e881131d76044c1e880d702621d7e3af88e91dba3b144768603170210bc1df840b087a2c1c768440b8af2180c4f489ab0f9a1e843d1871f151e102a3afc8d5116e10741b88a568817127471985d306d6136443c411387a2102c08988cb172e2342089c5bf09d2035c1df813119da236c21c8ec3087a111422788ff11fa2e0424285d91d560f8c1ee814f0226070c54681bd052609241268089014605cc61885210f761d7c19641138bb204c40a78151038606f40418089001e03340bb852102261b5470b4ec391d2180c5cb89ab0f9a24043c087a10f461c5c38f8b810ba62a3e0fc820d151d33b660c88e288170f442df84e901ae0efc098840b190610f460488c6990710c47704c0991d226ac30185790f421e8c3e68b8113ae174c0fc820d151e1c7c4764a8f997e207c446883119bd102e4638431138e0f442df84e901ae102c4ab829b1cda0f6421e8a8e95a73adc0aa4a8f91d23adc30189ab02aa1e843d181ed13ae174a4abc47507b20d5420645d3893a38cc320837d1731102e06b843107a216fc0a781510ba63b4421e840b0c061f3438789570812273c0dc49578862104c0bc895693af0dfc35f8c0892af30c43758e97151d24b60ba8ad30145102e48886ad12223b0c1bf87170815174e06b843107a23b4421e88ed11aa23a43be83710c06362c12d89570f991216227860314a62e0431e8cdf041a20bc5cd43d187a2035c2dd84e507be0f741ad843d0536121476e88c719da10bc4eb448587a20f7c06b83dd06b636a42dd84e50ba6361c24245d38b761394218892c87a3231c06b85bb09ca174c1e88edd13ae105421788b7040a2a9e53088d493af3b8421e8ced05da24b676d841287a3174c0a8814f01ae16ec27283d118962a9c2da85fb13ae06f475685d90f6a0bbc375870f0f9a1f1c222878112591d7e3fa875f0dd50f46272832908623b841e885b504ce275c6418eac9dc30f8c126840c8ba7035c2dd84e50ba616d445b85fb12a93b7645b8edd1dbf11144714edd9846238a76dc9d70b6933b66768ed991aa3b5e20e88b68ba7053c06b85bb09ca3a9c0a885d30862271c2da89d70c563b562f781bc8ba705440a78c4b0ba62a9c041800e8ba73b4c2e983e301420a6a769c5d303c606e2768c3e3081a0d5414d4ecf8c062e02676c49709320dc410288b494670a44519878119da167a766c0ff1701035e06b88ea95330fa4148841d083223544718a991d8f0f7c6a281191a4f2c6400740d781ae23c469388e907d20a447634ecb87d20a446c489f71d931ac44774ec78c0633b45c04a33852228cc4d54d8d8406363206bc8e501ae23aa75ac86f093e12641be8b9a90df07c410088028d1721bc42340d78cf60efc098868b09d216ec47888c711d2180c2bc8ec517021374436887510ba20cc06b86db03f2083475a8c4f16e91b6e31e8e330bb6216206bc7a118f226ac36d844f01ae1e2a762c60319913b0e489893f10e5323e30189ab1b162b1c31c87a10f4613742928c8e9d6b15e40fc848f19be26ac5da888d1d371e8443d48c191822e5c45d468b8d16231c70ac8b71aa3239c361820511e2178c2aa863d0c0e2f3c2f18a3f15ce039c07782550ff52f3e4018b9b06d612722a6c6030aaa18e431e854d092607e424789ab1b161f3465f84f1179d236e46d8b9711ad1a2e3458c4b887210c44788aa7918e2a9c471468b91e216fc0908d511d6a16fc0908eab0cf638543458cdb087a239c471877d0f4a131c3e587c90bf617fc38789d90b6a312c26b86d309ee1d0474d4e1587be0f740aa82971c291a2e75a85bf02423aac33d81530d163a9c07084d702c22f9447388e30efa1e9422284c70f961f2427b89d90aa63a6e2a6863518c21272345c00f0b2e19ec34588c7189e3a6a345c8c7082e1ae404181c30ba6) (ReplayFast.packedGroup 6 0x27261e283c904de1e0c57087c88ebb33b42cb844b02621ae44e488e70d72112c2cb8a330eb932865938ee5130123de07988f68ba71f2c3e687810f421e8c38f87170ba607e4650418f831e1632468c8d111d536be1be82010939362e1b8841d092d234647288d1118d34360fc8df291a323446864aa995521f22686cced089604c468685970b7e13a46464d0d91d216ec70a4ced81ae2382468c8d111d52ece4c08bb291a3231c47280d711a2314622588e091ef046c75048d191ca234447b85bb14dd312e71184dc94df13a433d8b6f11d11f5638787d491ef1ae406b88d111c216fc098867b0312312c473875d91ee336c46a85d90bc2176c628826f04ee1d7434886950e1e135c53787cc8ebb19ec36987410e0e1eec3ae869909ae29bc6a487cd0f4221e2628c3c7078a274407f85fb18a229ba243c1dd090d336e2638ae7146e163412a825d0afa234e3ff882901e1234606b813111a613a42dd8c8d11a132861068807197e2e0c31c8c8f8a4a1632646c40b16dd2346468891091a7035c09885bf0b2e238446989c9939223b2526c55518d2206c4018a4d105e000408a4c71899a2b1c637c5310cf130260bc8ed497df02c441c4adb84f61ab46d78df1153a2b6a4e0c44b04f628546d78df11a1a0ed41db81d30e3e0454416883113821fe23d9c0af0f6523de263825b0d8231b457386750bc2176c3bf8a9d11ee1f225decb7b09ed2ece263867915ce19d429885db0efe197c3308a9d10f61f241a3884505092e5e1e383c9021e341a5c6c70f04de1a4a5b7cec5135613743d087a3191e21b42f088589693020c7584ad39a921f343d08b4894fb133c33a4a6f898e13dc27c86350c6212741538ae6949b1fe463e857d0792033c2c74a478c0e17fc263867515ce1dfc32f85e10c661f2442c849d18c60df440d49d793ae1e0c3d087a30bc21f341e388f784ee21e247ac78b0f821a0a205c6031356362c4e88781142a102c2cf48d1826223d42dd88f711a228ce356844b139123d647a88cf0896234c4e4c27b142a37c468683b713a21c7c3038115105a20c463e89c1903e0df460e49018af6184a47fc6ef1689035e06b88f091f7209441646c383f22fba0adc6830efe2ef206bc8eb01ae23920a3c6ab09b223fa06bc15b01ae051c36188e90c06051c1f48a328d870a441f48121149a3a4c4c28e6b001d056e0a383e901ae056c3618121148e0f7c26b826f1391056e0a380d7138223a430183e902b601947668ea902b9056e5cb860307d223ec480890b15a610c426380ff138e31bc0ad48fb87d21a7c5c088ff01fe13641ee88fb08ee11d421880a31182056c02f80f3194127061f48a7d01e627023afc6cb0ebd272677188ec93830fa40908edb14f9255e3bf867291ff380453747b1885e23523afc56d0a21051e0a388ea8a9b0b54127450383a2167a0a3c14711c9121668882ac828f140c24281470a9a1b0e474860312aa22da2a6c0f501e623b447486031d8a135c0078bb3052a10f434c870f0f99140e0908485028e035c2818edd01ea03cc00788ed19b610f447187a511fd140e09080d70f62048424280e3028e035c07a80f3001e320c21e88ed13d6239c4e08a7a890b231c2428957090a048406b88e30f4a111447f4485890a035c70588e90242140a242c8b70ebe180c0a380d7077e04c421888ed16de275446a80ff06e22724110854d02ae125c05b81c30bb212122a6c22102ae018405b88e703861b0c2ec854c96df051c476860301ae3b3421889c702b60ca421888730442055c0308df48ebf22dc06b875f11d12db60b88cec8ebf10c44e381210ebe3abc051822102ae02dc72081b8828f23ac0a388e489ff1064471429386e2235a0a3c293028e13fc4abc8e9172e238a27fc0d7024216c426b812107be231c1378b6e8527035c33d8147052613fc1df813111d2231c30189d51d8a255407f840b116e10f407a80f31906003a149c1210b622e341ef83dd09ca0034005829308ee028c7368ca082b7056c0ac8957017e028a53ec12102b6056405f897a91b7107453047b3816619023afce6f0f66236a0a3c8e514fa051c06b875f11c61e942228b970f962a84474475f918e29f40a380d702622db43af88b70a0623a25b6c14701c619ec06b83bf026203d4079800f065223541b88c8316da10f44748ed118112db63568bb5190610f42d8849d09ae07e410688ff0efe1e043d08685111a323253ec4ff11c927063c088ff95421f2a3d9c47708ea028c7368e9489ff13fc30185790f6603fc2cf47b389fe04c43d9875f8c06165c33d89550ebe22ca3d9c4ff172e180c5c08ec50cf60efc09888c711c623fc20544ff91d2035c09084ff0f6322dc281caa112a913fe06b8121118e1ab427f8a4709ae3aec28144ff81ae19ec7378121118e1ab475285b109ae29f44778eb909fe088405189c10a070f8c1378b6c89ff055c03085031cda13fc02d800f05260f8c1a8835f0ee61dbc38287b10f661c1c6384eb981ae048446386ad0b62135c53e88ef0cf639bc1288eb902ae07b460984d7118e1ab432e86810e3a3b9a75cc03f0a0639b427f82ab055e09bc1b1837107c623541af8eb8938307b421e897d06ae11d424c84151382105a773c25104ce260459383011dcb133437ec7f70df9304e2ff8c129dc7197434f86849d7707ac2d74eb98e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x23841378dec936323ac06b84c70d6e19d451e86610cbe03b40728b84805b374c475820b052e22dc2e9802c91bb10f422589b08ba710545308c0a852f082c07585e3145e07ec7058955027a2d3c56988e7179e23a42fd80ff10ba20bc4e184db022e2dc4476402d80020a7c1f98dd311d6082c3be802d0bc2174c606829711dd174e2f0820b182610f4225844f089a238455083dd19e203fc4ad8a410cbe37da14bccab148e174c1b5837d11ce2dbc47688e90d8a27d43878cc10f9100b66eb820b18260a7c5a78ad30c86035c473802d1bc623bc1578cc50ab2315a016c20b0c7a180c47486430a9622dc14f8741106e10f4225844511c2238c57e8aa11d860f6c206840f19322984690824d052e05e446a800f0146148446e802d198d20de3a0820b0c7a180c321854b15a6304c24c8cab09920d8c1b8836b179e235440f881b105e1c1c41b886102d6108c3d287c90e1e1dbc5f4811707662ffa5f4c69b17d229026e9c0011159372e2fb8d778e0a1eea523c4c7148e19d43bf87ca8ba71efc2e94d5b900e2d744448e529a930d1434144f38b2a190c0a180ad181e13cc2ae805319e7203c4444ced8fee202260dc54f1835334e6888140998f21cc1d08940808301040a14ca38af615f40b54ca18e060bc41964c6f8bde372a62bc80718ae2de45d88e0298af1acc35a8942926324c41c34bed899a16525dcc5e10a9e190a5d9ccc5093a37d43038bb896f72b4c5f1858e8dc732fc4ad8ce30cbe1b8a5a4c05117b1215642a87c8963f2d244d587c9022e0cf458f4b498bc21e8465f8b83067a20cc5f687cc96731e8c2ff87ca955314ac6374aa1887a123462b4a63994637a46794001800223c2510c27b1ab5275e4eb8aa48097012c68349d790da1372494c71719a5000600088ea8bbb19743c5440b981214821c5c6b30dee154c59c40018002239210ac1790bde175a0a8c69f14c5035e35b8ae6800333b4225815108160a7c06b8131125223a410a83010716178c45b8001076a0edc1d989d111c618cc24384990022300c211400191d2112c1e383c901fe17745c188331082275c08a8d51000a000406782610b22131c4738a210bf61efc5d94a218bb61f341a38a2093af176c04c8607144117763d08aa11a910e2e180844b053e2b4c1c58783076e27443e48b490bfe081442a438b8896132456983c7071608142ee849d1552190a494c44b0c0624a466342158896235453e840b0262275c5bd85e119420f1c1e48215019e15f40868591098635dc47686c914f135de32e82811c2d085607f859711aa262c476827f042a133c12f89809943112c3c189d11aee17ec5d9c75d11d92dee2cb844b11aa29f456d813115a60e2c1db8b4887170f1c1c583c896931e241da858f0b1a133c4694ad38c0e3af242ac49d0c860cf442a4aa986722152494c44b0c06390455489291d8a1f3410684d9068e376c5694a218f9a2e0c51088571a1a1c5c24e87b3070d28862f087cd170621e46868dd28993083424e80b30c8505464728ced1cde33b42258a210602102c14f8151116e08142f18955093a304c650864282a316ec473859719da112c510840b053e035c0988439098e2ecc12884c911c6121c02c80f5169205340a844c98d6e131c22587a5166a2f7c6a487c904720d1c4ec84c916f62e0c27e89db100d121e1948487001d28866768a211cdf16fc27488e91553112c3018b6f1d8a1f344e8867f078d288667685bb13af102c2cb844b053e04c44eb88d511ce131c5d9825704be08542be80cf0b21275e098844b078a0f243c187c9068e274430385ff076a1e1c46a88e713ae1adc26484c70ce227642f0830f061233ca4ebc8e70d6e275a1c5c38b0b1e1e046a887c910620d1c40f438b819e04544168831104a207c078834700462aa20a8c26500b2020c01e81511691085640287ff0ff220c408a8099012a31a46b687a1170505460a8821509a60e2c5104c09886230225d9c6b717652b6e102841d0931102e20588ea9383112c3568adb138139ae3018d3a99a3103466884129c83180c2258d490f061e043d087a3078e24a42ce87cd0c820d1c33f8551968a1c8443c88a30aa2201a711c2a113ad385629486fc82b71c5c0ad4e018d662c3a6facce3197e1f226f9c7cd0f961e8c6714ddb8f9a1f2c38d8c05197d374e5dc849c9aa315e42be811499b710e45b04cd183c6060a2d6c11f0b59302e21c88d497a31ad412d86f718162f4433c4487886203cc0ba8c9908260bc41748487037206f40448dda91a31bfc46e440b88162392464c27b1645102e06b840b040a2344464844b0bc6127424c89550bba190c20e8ca18c0e2154646c339067a28ce64383c690ab02cc04d8cd110aa0e1a468c8d1081633b4098844b12aa17ec30188e9146623b43ae8d508817102c45b47bf8cba1a7c2ff8981098e13343df87c916ee35dc38e8ca114fb08341bb849c8f7f1e843df8dd2949b097453e49d78f061e1c1da83b7161a1f2433a86d7098927261568911983a01423aec4e10b6603fc4e444c98aaa293440d83c918fa1e24264440b918e33b4225875d0262244435c88e711d2336c30189ab0816275a537c347078d2446225813109d229bc6468a3312211d764638ced08961d7420a843915c3125c1b888d48ebb33b42cb844b11a204c4519875d11da13844e480ff1315) (ReplayFast.packedGroup 6 0x251c3b78de901de039c0cd8d5c8edf103c0b088c70d7e18bc47485b902420f4433d8aeb007e055c0718cf284a72114417880d118e1afc000862f093e07b412988d5085e1dbc6e98de98af2294c44685df1bb72ec44ad476f881e058446386bf0c5e23a42dc812107a219ec575803f02ae038c0d24253905e203435f82530ede374e07780e7032e357666f87fb158e2a945ec84ed00a11dbe2bc8a53111a177c671895b0de21d3a129c6bf11d204841f1826f0552307412987fb01ce15f43b781a49a7f049c0514cf3903e224c6578bf70f8e33cc67185e7181e067c29a8754834b207c4498caf17ee1f1c6798ce30bce06942ca4cf38af633a62ef85ce999b0e0c581c201093d283603283e9085e26ec20789470f7e34c406e8183014628342ea8b02834b14bc0d24caf8f0232ba62bc7cb17ea315a663c57b0c1d330663e83c89977323c000862f03fa03ac64a8cc50216041c40f889317ee1f2c6f985e714e932be4468cbe8b371f3449487830f460f242cd860e99572fd45f9895a991f081c71445f3915a22dc46a82251b7a2cac5798eb70be5320e3d087a316dd315e3e487cb0e36222a5b7c78116dd072e38b86830f9a1d4c13c81cb17dd307e18782ae95431afc1bf849d040e07d40fe8497000218bc37187c90f961c6c4458aa1002a095467c46e3983e1bd437b86e2983f1dfc49b87550ce2149437145f393b617cc2904c158bda333a359c4c70d66350433880e501da314a527c57902160f1452785a0980319c462f8661153a2ffe42c8be990860a1200ac1f5002929162638a4509fa19c46a0804317c71984072883e979f17d47024bcd80a233cc2ad4bb38be21c2c3dd4b7b8bea10e43dd4b1f8bd61482576c1f518012bae5ec8bcc94ff090414249db8652070c0de80831d6501ce3b987750dfe1cfa013c07304be010c013416f8d9627dc4d8828d0595048e091816f01c126c636589f71aba028a4cbc7a50af21f243e5818f0e26182426684cf113e0eec0b28400831f19c46a087870f0a063c20049779a7e164a4b2c4e70aa90b3e36580650b7a0b3c169834f13ee251c08f815c91bb017c0af485586f232ba41bc09704211efe2de894702b2057c08e8e6c8edf06342c746a78dda2c9a336c5e7099a16322c3c41d04020ddc24d45558d9625921dec5b915e90e4e2bc8e1a852f136438b86a719d21d4c3a786810a52155c331895a828f051c35584d90f8a32ea11ecc970a3e2baa05ac25b1b2500b6052881e800300044754015840e206a000c7bd0916000401688ad04160a5c05a8445002a238c20a842f0862127c46a88b7060e03ac4bb40b58416126405a87bf01d603940768855107e17842c3823d047e1b8c3c540158f7a122c14b88c7000222b4105802d04a210f4222844b089a113c47188e1081e10340b08837116e271c2e988d5002a04f40a1803f002e095c5f18a7b0b22239c4a1866d0cde02944f080a311de0e4c1aa86cb059900563de848b005a094414b88c7087a1114471844b11c20004456840f02c220dc45b85d311aa082c60980e501da00542f0858704ae314c3fd8007077a3a6c3c5401581da039412888c7087a1114471844b11c2174c46a840f02f2103410587bd002a23bc3b788e70aaa2e6c12b87fa8ba7103c57885d2906f082c07585e3033e25a400f8b7a8ba705e44398e610a410a5e24587bd000222b4105802d04a20a7c14b8041116e174c46e849d016a29fc1b18de3054e0df446a88e10e0e050c0a0833301ca01f441b8873163e2f7c47148dd8f7a122c00088ad04160a5c14f83f3008200b4222844d089e2bb446e80e501fe370c0a08b9b10360a9c3fd884b093e094c21147bf841612643df80b5841602d4182849c90ab21544d886428f7f082c609849d0286276c5d985e30bc21b8c4cb87cb0c0e1efa5d9ca7510a92dee105801509e52bb61058041089e1134225844514822d6c0a1881b054e212c24f825b04aa108c2f18b7a805b1ef4245802c95a713442a44a7f86fa0dac53f404181da0102092c1250b5d21563e585ff15a621522a1c5430a8a2bb45c2c35912752dc63c0859096df307c53a4aa1855e318c09c888a8fab050c3ea859494ff2d0453f87831ad929fe63e8b40948f004c6664a2f883a127a4d8c781191e1b8a432c58b099e250c0a147bf8dc6305449846e38f4a1e843d186bb8846219444041a78d762b9a016c02d1ba623ac10586e3082a126424f844511c610c421788b711aa03ac2f18969034e0de400f84f28dc723ac6e9820b182600b43df88ef198a2ee44cb843d088a113c471840d05aa00542ec8e350dda1ac44f086e2802b113c225820b198a18f43218b4f14a2180c2ac8b9b105e045c0a0813d002a250a4cbc49d07062eca3dfc8eb1ba600b410587410f7e22dc07585e312d2050c3eac01909e51efe4758dd3005a231c10580011362239c36587bf087a112c222844f089a23844718c99081a26540bc876f0faa23a42e08d570c063b14641864109ae003c2a5805d0a211f564e388e7118e368c47689810b16133c09e814301fe250c1f180a5132d1dbe4e389f70d9618f432186030a9623a43ea85211b461c143b783590e7d1f5637f8a7e8f7f231c47386cb0e8223ac24e87bf11da2dbc4748a2f0faa27d23dfc49918262c9c3df830b0c821f3436b8e14945f13846d186951386)) (q (ReplayFast.packedGroup 6 0x1e346f48cf2834b113c21e814703fa3314075849f07060de440d87b11026103c0b083af034905b62ef816c932f051c0fe8997181a231a4cbc14701d607f4098848b087a112c1f98b6702791efe430881f0b361efc08381d692ef051c3c68c8f000218bc6418c5692db04f409f8d411b9a081c717495981d604240e58a528b67042c5368487078a0ed463e871b17d10696227878d028e03ac0fe8cc5000218bc1c1848d0349121e3cc8c8714d906462db84e4831f01341df8bbf15d6211457641478f1a1d040a3818f00022564456819111c61e9459a89cd0f961f246ef826f01fe17ec3878afb1ccd06462d988c6831f1ac43a08147000218bc0c8895912ee25b400081910f7a063c45682250916121a4b6c379093a1bdc4b6871b0e9d25de0c888b692db071c5f787548b670644000862f0e82051c1bf896d12b21afc3b7849d038e2fbc5478755055e2f6447183b30f4a273433485b30f1620b46a8496d86fe06440c780010c5e1d040a387bd0916256435f876f092e12740f681c712da22b4243c8b711aa17d424380f50f29071e0e38be10f060f224b6cbef151e307c3aa4959831e23823b7c71b04ee28ca2cdc1cf039a27441e441cb8bbe179c6fa41918b36063c3a08147115a064424e82010edd064620e836f06fe072c358819101ce03bc47087bf13a21f2c3e683c70efe1d143398873847220fa3dfc1d30f7e0f2437a84cd0f0e19c20c8c37f0d62072c249836f12b2179c0c888e1118e1efc4e887cd03ae0f1c38787170e8a044413788ed1b9a21cc474495986fe1ac41b785f311c21efc53a87ca925323b4439c69711cd1efe30581d307920f143c183b50f922ddc3898bfe8edf166c000862f0e82051c24e8195033207c43588a530f7e1c6c3b747bf94a617cc4038df3112e2fda3b7c7cd0f921d3c3a987a10f4614a44ac860e8be7133437a89768b37063c3a08147092e12640f888ad03970dbc1c1800111c21ac40e587cb0f9a37cc3bf87451c31072e317859b03961e8c3a487c8839717ec3178807112e072c476859b0c1223a459d85b909963804473459b900e225c6fa860f0bce133456341cb8e2e166c5bb418f831e22b40e58741028e238c3d283e90e821f246ef870f0522285c733449181c6302223ac431085e22d20c7c0010e82051c456818f03960fa42f9847708ea12441bc849d0146017c3b7869b0d4a23b41488ecb05a11dbe45681cb0002063c2f9847708ea028c052849107d218bc3b788ed05220f7c07f812111d22e0430687bf10a91dbe38b8854892323543d888b7065221cc2fa8eb71519072e3a081471bc2127446386bf0e8200040c7849111c61e946f083bf0c5e051c0e58bd717c22fbc5478755055e2f6457588430b6709743348c670ff112463a086b109210ef647488ed11ce04842d9418f915a24a43a083bd09fe051c24b83630ede1d0427f88e30f4a1f246ef8745052225b4263818e92db239c4cb896d11d124a63a083bd09fe051c494475d8af21d72595c37517a1009e074802695131adc6f747118de21c42351c79d0d4529ae3648a6a8ef714dc29c87ba8ebb1dec60845d38f3e2e5a265c7990eb9009e2658026887310e42e94a478ef63a9a4edc3e51d191e5621689da82b71e540ad492d814e291a464c42d12591c463d387108eef1ddc6c346a38d46232253cc7971d8929ae2dd8a788dc31fac3704a43886231ba506c42f19410e4e3cd83928ebf018c3af49478f3629aa371c3551c0d12461de8147000222b424889288397391c0e54491882a124446a88b70bea08941948eb713b5124631788c706f212741bc86e310aa2f8438d84909253378424b47bf8e3620e21dec6b107791dbe1f4869b12422a2472c43bd828e0004456876f128e107454c88ed0e2e24a43e487cd09ae1e042fd83bd11d218345fe849d198a0e0c3df4947828e22b43b78001092e12641bc838306de07c43dfc3e9053e1ec446a8819103626ec404894701c603bc07387bf0ff2013c4738661098e19c43a584fc928f2cac1f4894705223b1a4a3ccaf1bbd164e3c285928edf00043b78de3118e12746d78199032a07c452988e90b7204842d785fb0f9637cc3bf86f51c311dbe6f18496828f112c4708edf0ede051c21e85f3800222b41f48a59116e23b421887170d4a21542f9476f888a238c0a380010d621dbc21e8415081a22b445b88c70bea08946de8c99138e251c05280a305e60bd475b800f1d7e14824a3c48d089e113422584451736207c4228861084602d437b8c2704b62dfa3b7c147089e1134000862f1bc6231c24f86bf092322dc41c8bef014a1d5443986f711a9051e225814711c10a5e35f82ac84a705842074147888a094c4718189089e113421e8001115a0fa45168a5911d223b40a3838304020a5c24f88e7083a16f450688d4828f1a94227844d000218bc3b7848d0922051a3b7c81911061c5c14b874f0ea614a42ad4147889e113440d8813173620bc21e844b0002127c1bc88d5085e26ec2078161075e038c66f87bf028e239a1d7c57912c622340ce801f00ed094e22288e3087a122c45688c71bc61afc12980a50402236c24f88d5082a2bc44dd8b07081e0ebc051811d02f605f400785210e16021c199825114860f8a129c43d115a231c35f844f089a112c0008b9b101a20bc4228253082a123c20e88d51376) (ReplayFast.packedGroup 6 0x1c8465e889a85471e343e585fb0e1e2bb4317810d115a238416781470546149c47742a38f1a1ae423b82cf06d612440a384c7054627641e6436b84ee11441b58c63078e30742118255076e300a1e6c721113a226c451885d1096137c21187cf139a2eb440342cf8d721e3412d8371055212741578277038e2a3a086caed115a1e3435c862f1b5e2384248810d0f921f343c1877f0f460f241e38a4d03a609dc40f88930ba6183a086c2cf0f1a1ae46d781470f061dfc3d083c9078e293413b82730e42228c4508807021a001a167c70f0f1a0f346c581470c5e1f2c2fd82cf0a4e13e426545278fda239c2de85690cb219440f685eb093a0d8c42944cb923625dc48985bd099513e63c686b90f9636bc0a385790c1a2ff424e836b0136206c45087210cbe293463e878a859f1ae46d78147189e12640f8881f0136206c44988a10e42145c32f860f149a0b3a151c78d0d72131c3e489d90f96124427c8ac718e214c4293867109fa0a8c54e44f9828e1824306880118c221e441d8837093912463c689c088ef1e346278499038e3ad21e6c78d0d7236bc0a384c7032a0dac1e687830efe2f0c1e343cd8f1a1ae43e487cb13b21c84451880703a6182c1e48e2307890b3e63e85d2833322b40d28aed15f61fb43178199059e231c45b82250bea1efc66d88e711aa1adc26383cd082a105c3dd8dc90dda1c1429084911a810f361f4878d092e12646738387038a2f8447687a5052239ec1e688e2859f066446383e908ee239c2de85690d960194167896f0f8a322c424803b04d511de46387ed098e06541b18477093213fc20e8a990e8a235447685f10bd626fc522852088ef131c46383e90f1a051c31781ed040207c43a388e906fa16e4090893102b20cf40718b710f910df60f88201098e1adc1c3836710de2cec40684f71d3e157c0778c0e83331fb435c8199116e17d43df8cdb11ce2354263825b183219e447186ed1bf9066614f87ed028e06246c588d50e0e0664468841509fe2ecc3dd837d08ee17ac1c7852105e228341348cd08333362c46a87070fda18bc3c688e7098e06540cc88ed09f2105427f8bb30f761c0458f44f986d6131c6d786b9028e126461881f110ba1d1c26f84f709f2157c153852915111d1e2638a39032e2b1a0ccc29f0cf61b443a34195892e12740ca81990b2923462b485bd0fda125c24c836303da267432c85eb0bf61f34387885391a21dc23a3c3630cba1ae452489bf0dda0a84589876c870f292418489be84230e1c4298210834b112c470844511c62bb421e88ad028e1d1c0d28b608f7f1fb44cf41a589d210f40a388ef0f7e231c3be837d083a06921bec7ed16050696618880d06fa069412d8371099e01441574747828e10f4576874716c323bc45b87ed0bea10c46fe8dbd121737245a84747828e10f45768747082a107420688ef11aa0bc43f68bb3163e1d123a3caed15f61fb43c6843d1216239c2638747118e0694581c8d50f621d145d98af1163d1d1e21e83e9145a296447488ed0cba1d1a0d2c37d186220340d2474591aa1ec45b041a58896096c1b881a50cea0aa4330874495f7051c4774aed8f1a0002485c69f0d721adc4858d29119d2a861e383c9050209fc5394a8d82c20682522c251141928ce3018cb6932f1e940b1860713a2350a4c7c6e7082525de0a3890c92db16d44b2c9510bad157e40c88830abd256608589588e131c243ba49599a0229b2243c10b090e2e341e248db8d9625ba424c6cb13ee26623e2c21d1a610df61be8b028aab00ec00742cf8b7a01942aa83e9131e0b3c27347bf8b7a0fa40328a2d14b225923a3c4d907261f143404745889a2f0234bc70716f5012e022804a8b671c146dd43cd80be3512054c0a9055d0696356865d149a096c1b888db137e0abc1008050831f21244514147834a063c0a388e30f4a1e34000862f17ae1f2c6478ba712ee0f340fa8015100e33e444b83fd0af2331a1e6c741028e04c40c781a50f1a00044718ba7116e17d41e6829f12ee03b43d287c90e1e2ddc476849d06f21d143a48747148a239c6d088e10b662cd4474826f0d2d0f366f183cd1841069676f818f828e0fd40d2878d0002063c4bb8c8f01c6039407688b7086217d44ac829f12da1ac446a8795043207b419a89bb093223843df842292db323c1bc86f7093a07d435888550e36200c3fd82570cc219ca4acc78d028e063c55088c683970a441f1418f889610f40d288b711c210c464c818f0396235419484398872099400741cb831e0a7c0d288b7086210f422588e10d62103c226844f028e04c41bc86f710aa1d54387871711da0a441f180ff1aae25b434b88e7169a155c12b8dfe831f1e3400081a5116e17d4218843d08962384358840f081a32644e3844d028e04c43a0848b07e6378c46383db04de36a41aa824d055a2c9410c80a3001e0f740c7803f00f2355c47381c30b6e13842b58e36834b051c0fe80eb132e0a7c3c68cc5028604f40d28c8f093a32ec35881cb17ea1f2c3e687810f421e8c3a2888d0b221fdc00c88091b9a014a0e5c95903962d3c6dc43af839a03546dc41a5889e10f40a381fd01d61e340a1803f198a000431789970262062407b81a5082a123420e840d081e1ac446a82e905e20bb40b083af014a012405188e702f605f4007852104ca1344043803c875f))) (q (q (ReplayFast.packedGroup 6 0x1e9c331878b07f60c7a265c8e1087a122c3ee85fb17020a4c32080ff09ae152c1ee83e307e60b0415f82910a2223b416cc39311cd0b3e1c38791033a23842bc843d091604c43f28b090fba1f6c2fd81cb116e167c07f82cf11de0a8c39485210e0a0f741f183f305820ae459842cf8f2215e4075850303fa30fc149894d0676050c4b184ed003239444a141cb8fca1f742fd848b03960fcc76683dc839717d43f287db0e1e1f742fd82d911de1ac45c082cf01fe027c42a81cb11aa06ac39d42d98bea1f943ed8b090e520b64290419d870e042c21e8b810bf61f7464a87e3033a23ba248c7e50fba11462fd886a880733bc36d419d8f2230fc18385790002111c085886b1036201c44b840304162ee45208e51028233bc076819d12861b6436e8c2c8807042c3c885791116184407685cb03390ebe37483590e75091640d8807111633e444b83b90c221ea42e6878b048a100a1c3c8e900020ebc21f8443088210f44db88eb04160e1c7288e25100e1ac444b84510bb62e0c3098cd90dde219462f445194a218f45a786131b7211445da4387887a26dc475820b087e2384221844111de1f8c4c68e4d0fba1f6c47680a50bf6188439488070a422224291849f12aa190431e88b70aba176466d838711a911de2bd858e88a305040768942889f1ad4226c25b0551102e50f83e2875f0ebc21e800111d2238c4db88eb04163944463840b11c238947228bcb0f62235419d8b071412074464a88b7193210e2205c43d11d226dc475820b075e238c72888c70002111c224849f06c60de41c187b111aa2c1c17080eb116e3264007808304ca371c50c870b0a420856310821485c3026c427881f1126200c4068143176a0f3430982e119b2000c02943cd903e224c5da81430c26190466c8943003216443c08785063d0ebe21e83cd08160ebc47741a18bc606821d7c8e911c610f41d780eb116e1f8c2188dbd089a1f6a1d7c001077e23ac3f1820b1c9a029424f833b075d102e47788e3087a23a420580eb116e1f8c21887dd0fb61884226c729088b372c290440b887a0f3447188e1087a102c47588c70fc6082c3ee849f0bf60dc474c874488171124223829f11d6102c217c5e117d9102e1058001093e050c5da80ab103e20644ad89311126220c37986130c82157427a8dcc879b1f944da88e8875f0c34504436b8ace0e84384431983960fcc4c9430d839230a2183c1d103aa2e020ceccf918fa06743c542d98aca1fa43ed87310fba187c4da82a3043201fc59982010b850b3e3ee85fb0c3e2e0405180ff1b550a8e3f487dd0fb6187c675420193ee0802149c7911991090e2ea8960803b0c6418a801d00e908463748c96833b1de412183ca831b1e5446a40d598a619d2000c18d0f1a0004317814701aa067447184450f4a2fc424b84990f920694057833d052605b46ff419d81aa0a8a0b6c3b905b2274a06ac18d0f1a00041e680d502da125c24c80af03da07d457d88d506ce1fb431788b7052617d42188dfd01c63724382840a82db03543c68001028e0b3a06ac3f504220a7c0c681fd01d632541b58499093e050c07f843d0896113c22680ab18a2072c0ce80d510360ebc41a816d14a50676075819d061a0c1c59388ec879b084414f878d0002051c18081a506d706340a381fd01d6126424f8143089e1134055893085271e34641888b0f9508460c6878d0002051c108829306020694151cba711c50a4e0988293054622cc46585f5088a27e461042a38546111460c8499179e22d2151c8bb11ae17d47028a60852707f45d3849f0526232a108c8c704220634570878d0002051c15182cf887a2d82151c211118e07f40c68aa684231e34000814706020694217818d0f1a00040fe80eb093210f457d87ed0e0e1eec2ec8a8d081d06662fa81988403018c0654195868e00520c6c4150f1a00040a3818d083a03ac27f88ef11aa1fb43838745176617642f5852114ea0bc42068ab90dd506363c68001028e06540c641998fda336a0cac4150f1a0004317814711de22dc3f685f51bfa37243828b610a4210f40bc8ccf082617ec1ab87cb0432320c0718eac831b105c18081a4826f06340c5858e821b06640a38aed0f7a04dc0868195034b23bc3f688b70d2e23520cac41509160c0447787ed116e105c2fa8dfd1b921c145b0852102f23294667410d826e0a8c0d28199021a2bb431781950f1a051c24b8499015e08440e38783151620e20cac13705460694576862f0f1a12640e38ce6826f06940cc810d028e2bb409b8415083a13fc47787ed118e23543a28bb30bb217ac290819511ce15a446d41958d6e131c0ca83630b1a16545228588826f0a8c0d28199021a051c1008afb034a066408688ad15da18bc09b836b11ce1b2c167437d91da138447442cf8ad21fb416741378fda18bc1b588cf0b7a15a409b869b059f125c24c836303da26742f58abc826f1e3424b84990b0e0d9c0f681f10cb20b3c09b436b828e131c0ca84990e8e0df2108c0af0f922f8419e821084031e3424b8499040207c46468930859f1dfc65f84cd0df619c2151c19911c104363c68aed0c5e1ae408688e108ee0b3c15187c90f9a1e0c3bf87a30f4a0f241e38a4d04e6108c0e9885f10b61fec40e810f0c1d0a8e3c68aed028e043431788e1059e124423b82a30f061e843d283c704ee) (ReplayFast.packedGroup 6 0x162c06a421998d236e2021cbb90f260ecc1e3833918ba026c4238803103629b45da83cd12b60b7c36f885d0f260f2408183c714da33e43fd82850286010c352801909b628ec34041a98eaa1e4c6e78d41181e06a20e5c6171829064630d81908353084c267855b078e31f4442404191c20104659858e8213070405c81bc80af0ca464c840d1b7a103c00782e905e214840b8808301460e646e385390a7e229c0d4805704ca00f200ac00111e2157447585cb0742184408488ef0a4e07f445b81ed003e352c4638131002a23b43f282911cce072c2fa87d7155e195c32a856b0b850056308810907421e442ae8579003e0004098869f0cba005407588ef116e30fc0e58527092e11e40fa81331a56238c1228b80802b18443c883a10d3e19742bc87e5002904262ae88eb0c221e441d085cb02621fa408488ed0e5a1f643ed85fb08fe0c6407588b7054617d410c8b330b86347454143198fd21cb43ec85fb0f22332451c84d71506239a084c7e90e8218443c885790742172c00f800102621a7c32e860b08fe11e41e880eb01da238c45b82a30bea086405283190bf6275409981091a561252084c65d0d3e1e442bc81091902201c40d83fd11461e9c3d488590e461334341823913010f461d086110f221fa42bc869f0cba0056305847911c61e4434f865d0aba15e400f8a4b0a4e125c2468d2b07fa319c1e880148c23172c47443a18b9623a447083a103fa149a248c8e90af2241400f848b02620fbc470810b09221844476872d1cd217ec2cf4611821629b41e28df119fe0ecc13788c711ce238c54a89b88c1b0ecc536460b8fba1f6c2fd870f0b3e2e7c34145cb803e172c47786b10932125c0f681fd04160de445b88eb0bea302c30d87e50cae39a43dd854b15c5174e05189b91345172e2e5855d11d5172e30d87e91a4634543ee81910e62079c07f80a3192a22dc10c85f51131161e28989dd0a15157e2b68a2685472abc1514191832216d2280c5b50a021392021c793008506460c885ae8087010c0a1455d8416149a246c7a70f522dba0eec9b70c3612340ee8e6906be120a246c9b70c36305c49a8e690cae1d642464527803e12621a5c2d7069513e6310896c89eb17d430b8b091cd211fc387821916fa1d42246c5390ae910e63cf895888170774241440394ee1a0c36f824687f3018c28640438092010c55043f784aa1fe21f9c47907b50f4667c8bd28743042c00f8b8114da0f1424c8497076a0ce40fa82070416383c00a431991b2170c32a43078e521482160c03f1c55007e00f800111e10ace3f18cda8423042c09e419d87ba0f8c16083f2814f22a44c983f31cae0a344e38dbd014e08443f087db0fca18a2053c40d05e2103c0b883191326395c1e8873b05660ae405187db0f56250200fc19d014e22dc20e88d501d63664471801f0af2165c20a843d091604c4206840f05e20ba46ab8c95171e294c08588eb0bb223843f2874506321cec3ed40a7803e15e40ce848f091a10f43c88307074223ac20188e307f20fdc220878b0cba197c476898d11de2ee4358840b0ab2029a201c43d033a10541d0801f0b2e122c098840d081e32646de8d5702e218a420188e10632395c7708a9f07a210e41084403887a067420a83a11b7a007c2cb840f02e218a420688eb060e123c246844710d617f426587e111de1c3c358875311fe1d3a1d0c01f087a04c40e5849111c108d607585e314a5029e201881a805b1564321401f887a23a44db88eb033a123c20a802d046a366445b88e3083a03ac2f1840f02c20c7c4778c95061a050c0cf8969169e2ee400f80a710210c7e20687e30e8a2b542654235805a238421e819d082a23a44db88eb091e1234245831f07ea0fe42208443082e0e8447786b11772102c2ac82350b8e3a2c4ad870f175d102e3a98641059f1c3c588423591d62ee41fa813110360b3c20580e319f2031429086d50e062cb44ad88ed0af61e3c1fe40c58bee1c2c04481c3065e07040ec80c50469102e40d8bb512b62e4c36a82510a421c2c52e42cf90360b3c20580e308c21b543748b110db511862908a1f011228741f1440b827a2ed44ad80ff0daa102a1d0c7e31c9a1c1c1d087db013e2ba218fc43d033a1054246848f000223a44db88eb005a23844718dbd193210340c484cb059e23bc3588bb908c20c7c0ea8b57185618f4076858b0bb6314c33886f70dde1aea230c43d06920da43a9874f11aa152c2a986ed160e2bcc4e788e7001e2b4c290431f891e2824230855913c221a432186ef17050b3e2ec85f70c7a30ec290402d887a067400088e9136e23ac2478447089200b445b80eb0bc60b3a016c43d033a105421f88e3081e058420682d50892111c47489b711d6123c24681891b7a05c406c84cb11de1ac418f88d508460ba4430802d01450c7e00086f710aa2784387881b100e1f8459588970bf60c7c31e86db0b162762265c7e30fba1f6c2fd86e90c7a14842ec8d76863f2ee40a18bb5063e24b44ad80170de20c5a1c3c54b0ea90c7e0a18bb51286184c66c42cf82862ed44aa86430c2602b4597419d800204c41c385970af206743c882cf11d617041058307093e0cec26587e311de30fc5dc8a0910361ac418f85fd19de1e9c32f83fd0dde2e4c62f8c6716350c7e19d83070f2215e4149863d0c82336436d85db16ea)) (q (ReplayFast.packedGroup 6 0x2482273c67b09cd1c8e33d873e8d9f19ec36746cd8cf61b32272c67b09c91c2649788ec8e0312f425d839707e114ee29d857481570aa405582aa8dbb013458b468b89ba1a2c14246db8412334a012cb27004a19c236cc10703ee04f235dc00102191ace06e83188d2f0fac215830b09760e8c4bf418f831e1c92344c4c3158d1a1e1af873e8a830194090854112f23a22313c46f1a6d184621a8b2913763a22305c62f1ae9174e231840c8b9715641c087548b8b154c69a8e6b0c0617943208d8d03e6338c0958752829b3a240a689788abb01941f582d287a3178c1e8454d99c604ac3a745418b762ab229fc4c109760e744bf435988c60d62297c97f1cbd149e1d4897e89f30fac18544f59336189a265c4371a2d12562b6809f0d961dcc6b3855e89231fac751448d8852118c709447f8a1a054c284446186ea288a227c45b0edd108e3d2895e880b041c0f7813c87df338c1b443d183e618f21e6c5e314c90e8626084bb08da2ac21ccc4c30cf10dae22c899686b30f9451243438af62e82082c59f0b3a041462543218d8a1c9c3b6431f8f4a0b6c71343198baa297a01ac0350a82135208dc11b0b610c2e26084b9045a25fa183c02b1a9d07461e583c703a20452163c2c70a110c163c888e88493099c1248e6685c31bec18e852f0cf10b7e38c82790d0d0a8e1c082ac84871e94621423b8fb608a61ab86ea843326e42e987dd03ca103a105c0dd081d081e1c0836d12b507f62b6877283eb180c2d141dd87660f1c1ff826f0a99072e1028a2e83570f6c54a8aae835303ac19041a5880e0d5c17c419d88ae0ffc1a187c8833315e45c0859d021e312a0cac59f0b3a04445ba414186ea113a095c7c70f9a0cec65f410185123a0206fc25b1199031621f8c44814f076c09540578f22136435586848087072472440419b821c8a00fc4d709f100561488e648003000447880150082007c27f88b6803f010400a8043003e082c4758493082e10543f285f51766029c0d587bb0dda1ac427a8520803f010400a84170086105400f848b0262037c60688c700ae238c35888eb093a323c1b7810101c605046ee80c48283238c00a86b111d6040407680e5003e12741b783631772323c60688c7082e0efc20a81310daa1c0c6e38195028206642ed8a510c7a18044a1419991d61fdc4998809046e014c00784e919b217142fd8cef024a23a20cacbb9032a176c31e8cef043106565dc8c5312b631a40e9858b1cb61902062c8eb06c62ee409880c50a36171c0ce81990dda1acc0ca41999b8e0694146847f033239546ab81771d16003c1ac89b2834b24ec03e80a2833b189468740c5833a148423f84610189040600f849d06de2ee46478c0d176a069465586ef0d6604020d2cbb50c8233643a58100833b14843858d9e83330a3423f83e2832b2ee418086ed0e0614842e3810101ca03b462986710ce6162c41f863d0c860ee411d8749032a31a40e78141080a014c3d38cec832b37543d3895a820304f40a18d410032014c4a1880b101e04043fc8b9317b60ee411d8c3680af30344638417082a1f942fa8bb30356148430b8b09093a175c23f848106c605dc0518ce100fa08a407c8ed28087010400a84150916010c1058195033223aa021c041002a06240008415003e122c06f8c0d093a323c1b781950332067447088eb00861e4c1d98c5d07920f1c076881b14e608e402b419d803e12741b78c8f002a105c18082a311e506663f285f503ba1eea0cac01f0323238c099c8e10c1a23a206fc0150082029c20b88ef0fc60c2a053c417060206240d240578d622e4c2c487a907f9010600a8415008211e402b80a7118604cc76c40a780ae082c0208479002a1054245813101be1d0405389b711d5037e00a80570416072a02bc041002a105423c83f5091604c402b8ed901be23bc099801f181a005476b8001116e23ac07585e3093a323c529813d06de31a417041338fca2ecc58489f081bf26ec23c840f0fc61f742ea81e50486028c4f880df033a0daa02bc04108f2005420a801f026630340c88057118d064600f813311aa0de424e40a788f2103c6ab80a68267005420a804108f236f4454841511de132c0e54041826601040fe88b6808304cc1fa8015003e3b5c0c88041093a066407588e1032a23aa0ccc01f093a0dbc64780151dae0a8c45c4041832200540998ed91dae105400f88ef0fc61c1c3dd85d9116e03ac475831f1372029402087d48323122c09883ef0266007c0cc8c0d093a0d8c45b80eb192a050c47088c701fe042c01f88e90c36064473485b50d1a1a241684199802a10540998ed90fca2ecc76b88ef09221d1468a85eb060d06561c1836f003e3034000813d020e042c17041338332082c47580150332082c3f28dfd0dda072c00a84930416081c0fa801f11c21e4c358874f035203b409983c5198206520e5c8ef05be23aa0ccc01f093a0664647837906de2354470818907ea005420a82a30fca17d45d981ab03961482151c793003e0054475842310be218440f810716ae0f241518a40833323bc18287e303320c2e66d85d90bee17bc47585210c7a17ec62c4305803e1274470830511aa0dc44634305802a23bc00f849d0f262354182830b164e2a2447688e70d8e293c1be8a8285bf1f8c20a85f51bfa072c48542a3876a3152122c5e10bb6) (ReplayFast.packedGroup 6 0x2bee52a875518361d3a574c79315c61ad41518dd706da0a9c5db8ae915f62ed421786d9040d2bee09a8139048a0f2c1e2863d03aa340a571c6b50546375c61e8ae3055a09541b68aed94e633ec40d42a3808e0a8a574c57d01ca22345da86d912b52b8e61e82af05560db41c0827314e633dc68349d98ad208942de865a8f9f0194487474395662afc6cd464f8fe6193a1c9cab1074605c44b7404189b219742638393154a251c3408a490f9e13dc0e9834713b21d0c0204ae1887e1262567c6fb0de62b3a56ac6b7098e19c46e6867918be1e14330802101ce163440285df0bce2202569c58d0b2a15ec2be80ef0b122b3e12b8932957b19c407780e718a5048e08c80f306b6048c0514ab981e6003a556c6ab09b21a02553c97f08192a865cc8642953f087c30e865895370e9c24a4a9984b60dc45094a9786a231ea54acc93055d1b7605286dc8a6f195429b865892a717ec4a9861a951f2acc11983a082cf05940b38932944f138c347439b8736289a546c333065a02e44c84a8b970a0cba543c4e1156d2a0e2db8650871f0e3c3b84a77843e08cc0514a6b885637242fc8dbf0a5d29962b786588c9f15bc32789588bdb08ac2f68656938f1b2c4e34a5f8c361f72166c063059904260bc810893d702744f5479d8fe608cc10f879c94bb0bbc381832c94b310f422a88e107ce0f6a527c5650cb528465af8a10929b08cc55947978f2e25324e7c56b0a15151e2bc89ce82ff06b4018854701f205fc4c785209497087c0514a458ad608cc32c4a418ade266a51dc655018e1942517c61b18b128462f887ba938f15a43ba496d8c361f623cec0a313de1cbc3b944038b7a08c432d4005800a100a0ccc79f03311b763ce8aa0832b1e7c0ca419d8f4a06720e3c1c9038d1abe35786dc889f1e64227459b8f32166a0a5c3eb02951c261f587088f2f0f9c4b641f1883207c216fc6a905bd07d63cb81f48403027410048eb8d96284246ec3eb11b91a1e2dd89c684871e6412144238f32108a2a0c3e70a810e861f283a08c5f1fac34345bf8c5e16fa2e0c62f0b8117e631785f88feb18bc3fa45738c5e15ca2bbc62f0aed15c631785708c5718bc31546298c5e18a232cc65911d5194e32988ea8caf195c47546558caa23aa328c65111d5196e32d88ea845f08bc4754233846623aa10ec21d11d5087e10f88ea8c2b185447545ed8bda23aa2f5c5eb11d508c611888ea8b7316e447545b78b6e23aa2dec5bd11d5192632488ea8c9b1934475464b8c9623aa327c64f11d515be2b788ea8ad715ac47545698ad223aa323c64711d5187630e88ea8c3f187c47546198c3223aa30bc61711d5186e30d88ea8acb159447545f18be223aa3f4c7e911d5089611288ea8beb17d447546458c8a23aa3f9c7f311d51fb63f688ea8fcb1f94475422b845623aa4ffc72713fd288e1bf8bd489f310ac3f783a509f1287e2708694943b0a4450b4a11874a27c2459c703116528260bc8dac92bf2604276ca1109da2dca0a5ce89051a052c4bc470992be1c2244cc55f0d4e226227acd6f09e926a61d983c707fe09bc16a8360821304244d481bc940b1b2c6af48db8516236a46ec22d11b927f636284e290c31b24430423d847a174a44bc6c900ca220a00ac3e9002a225c03284e291870a441f28a951566230a4fcc2f5014527d66b780a293e30fac54349eb823a0c1a4eec25b169925b64b689db843627ba4e7c49d17fa125a4e3c4e10235270e20c8e2c93830b743ec49b786f2126a4dac36f088e12721a6c3e5069926ce39386ea93471b1c3f783a50dfe1c9c3b6499f80be05724cece8902b9265e59a89cd050a040c5fc49178e82245c4c641f1888607c424c498d85ba1b1c4bb498b8d3625de3ed87d90eda39dc0f589b906a22abc24141e78252079c0ed84bc92df25fc207434d8856118c206826d074235c41a68d4692db253425c846b1d11258621584f892bf230c02f8ab292b32acc25f449188de12424a6c3e7129712ec26083a9156501d602880751026202a4a0c3eb095a0f845584931896e103c0b88ab0925f0fa4461492d82162732490c2cb051e028a1a7c4bb069e076c50242ed801a0bb41948cd092370d3c14c491984b62a22485c4db123123fe3038be10c7923ce1ba874e87f31b2c2b683f891db17ec3e846878e6211c43ef467b8cf61a1a24ac67b09290ebe33d83ae86430c844764249849223b246dce6311d920ae41588ec91b319ec5ca45018cf6140200ac01511d923464fe88ec890f121c47640738cf601ca461ca5911d922e669c88ec916739fc47648999d2223b244bce7b11d9222e73988ec911329ac476488393b623b243cce6711d921be6d188ec90d3270c4764865953623b2430c94b11d9217e4f588ec90a7355447648499aa623b241dc9f511d920de69088ec903b347c4764811931a23b23eacd1311d91f165ce88ec8f7f32144764795989a23b23bccb2d11d91dbe54b88ec8e932b3c476473f931623b2147c28f11d91a3634688ec85170a2c4764295852a23b2270c4e111d91cbe39788ec8e6f1cdc47647338e6623b2393c72711d90a4614888ec8d8f1b1c47646c98d9223b2368c67b0da11b1636288ec853719ec14d473b8cf61cea14ec67b05391a6634c88ec8d271a4c47646918d2223b234ac69511d91a3e34788ec8e7319ec39c472d8cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac007452f87d226243e7815c8a57092421684b5051a3a2413783e90a5e03fc295452f89b21aac3c78c5a89e314bc29884f089d700e4275453181fe3b3c5af452f885a12d41468e8907d214aa278c4f1085a12d414684ef1d120a24137824907d214bc0ae8d310232048455880a309ce2424007855d0ebe00e434d84eb8a1613ac2b5452f87d2019402f8743121113c621684b5051a3a241f484f10a5712b40ae44f1849213a421684b5051a13bc744828907d2046408e81451562028c00782d30062229c3b386cc89df3a241f488dd13f6056225ac3e912820b24256c05f15662b02216c42d16bd112e4898915171223f2216c4ad0fde0924225842d029a0fa425b8ab300be1b34169444b87d2112c1d28a048897112c256c3a3095a2b02225c54100ca10b4124814d09160fa425b855d059211bc34d826f096a112c5a144b592262c9448a442d84920fa425a84a7146a10b403285bd0aba2814164869b04de13ae2458b43090b112c59289128897180c0ad88ee885b0fa42538a350b7e2d7a1efc5d10c510f0658485bd0d9909261f48291117209241e082c8849309241e0c05f0f7d0926441869b04a20a441f4892f142e10f423783df04c609243878ae9112e0f0457f842d08771f244ab87a51a650f7e14883e9142e24bc23783df023210f43df822d11061a6c12888b90e122ba444b800f00660994453854b08421c3c477874d15fe10b437b87c90f4a235a216c90f169a237a210c29110f10f0645c870907810f0e1f482c90296017c4ac43c187820a445748903078624bc21e846f123a1e943e4870f10f10f0e1488d2487830fa43c787910522285c489421d845e0874051439388f236f2153c5b914be1f6451d82a70ca90e46180843a871315ac051437794761954156c7d90fba0a9e55789b906be102a142c22f0ad6196212cc56b0cb508fe1bb8367100504ae21680f3193226e423d847d04422322087c28b143d026e32b86550ad2170a025c51b0aca195c0f5862c808b1604087859e80370e447444003808a231c001844b11ca000c21e84550aa2006c3c9809b115a116c4718603009602c42bc858d09d60652025c4f90856012c2f188c481d306f401881be81371e4c074801b0aa2000c22d845d08aa112c21e86030b2e1ef43a0809b014a2c0c05885590bb21d4c32087550e1e07b410186ed047e096409588af115610ac206852f06aa21e212cc045118d08fe47c87f51bf622f2095c3eb025610ac25b8b2107261bdc45a412b917610dc7108d3281d3011400d855100061154225843d0d3603a4128812b119622bc47c823f0d62240a11fc3eb0fde0e944a28a0b124104ae001844b00360114358809481d3006c2a8800308b6117422586030f2603a463c877f0f021e8c3d0859d025602c435b84dd10da216429585310ced04ae5ba8cbf09de04aa074c6030aa21a6c3c980030f820f0438780e90796180c34d8cc90b321f12058c0b10c7903f604a88e2808b1ae402240e984de0f0c65a8692808b1e4c00d85510006116c22e844b0c060114074809b8c06026c5ba8195152203f43898ce3168a04ae71986390bca083a04dc6030b8a083c66c4045808a180c3c9801b0aa2000c04d80e9850a121204dc6030782116c22e844b185e206442880e90af2167c2ce810f0786026c60e82ad0ff213c411f86390c821e2c10785e5197d03a622e845b103221444048c2f0896180c5ba819503ea16041e189c901370a9c1c48259167a1fe2022c7930c06000c1e0801b0aa2116c22e844b01d230bc21083cb05560aa4087804516ea3322022c6030136228402287f9025616743c0878518f2091c36f87208257180c2cc84f10c7219041078d350bca32fc42c8c75025510860018603050b0f0c5c040e98c062c0c755401b8aa2000c22d845d08aa112c301879302160f042cf85a30db60f2c3c085810afe135c6178b751032026c1378c7910962144450870f0d261a6c142804d1a0e286c58880e90042006c3908421055e1b7c36b831b07110a16301810b0f26168c26b800307820f2c13785510b3e1e0463c870f0d261a6c22d845d0db6026c4508847185e212c5ba857f0f0a1154225828514fe08e433e8e6b0b8a338c298853316f2108418d8a668cfb1a6c39086d70ce50f063c483c10b3d15462bc80030c061e4c5c08a7907820f0c2a8869f11e9012e1f5804a8aa31dfc33e8c78812b22b446388e509f223ba025c2231261000e51986030f26249c4d587cd13a2044408787810f461e8438783c70b3a09bc1a384d70cfe1a4c2a8869b0c72025440c809b032a32fc40488470a5613f4025804f00060a1204ac6030f2626ac3d187cd0f42249c08889d1078e0d1c3c0859d0cfe1544137870f09ae1a4c34d80951a22131c27e40b1816218e204ac0950c0626ac3e68b030f021e8c3d0859d0aa2137431c886d10ba216444e85310eaa1c82588c5531a76338c29584fc890b180c581848496131fcc11884be9607180c3d94a8f87ca2d7c1d08a8f043e2ac425c4afb87ca0e9457d87f309712bee3f98a8e95d30f941488da48ea31c943a8490b8216041c4018a7310ba242a571c0bd016e14322c9cc7d19820f1c08182730ff10f1607784cf0b262932151c4cd126504d635a87931bae2ba415482551bce1fec57182a310062bec2bd8bb50bb604d42c68aa30789) (q (ReplayFast.packedGroup 6 0x16f42b5858684b315ac15b424984a20e620d5c88d17e621646844057823a04641f4805f049100ee02b811907d204c4086825900760f5c0d582fd1a4d00ee12c813100ae048c08688f10f2203fc08c83e9144a003c01d88ef0d6227542fd87e10e1e215446a8b1904de3594148403b84b2027c0988057024604344788791023a165c1f4801509ce1a7c02088e707f200ec4d841ab91aa23c402b81230f22047407f859707d210f423c8417057623bc0d5801511ce1a8402042fd84b2017c098805702460434478879101fe04741f48a2502020fcc21e88d5082e0aec47781ab11b633f447342bb8f221ac437b8379136e2d644ea425980ae047405183e9026204346bf88f080af015c515424b9ce20ac202bc0571cf20a2414681230b2e0fa412588b702263adc0ac815500ca16fa125c18904b1015e73c82910cba0fa473c828905622abc12585e3040a0a4413781230af22abc02f879b0b2e139c21e805711ce126c2c686430986152c1fc850d11de1a6c6b4425987d204c46cc825911c5048e1f488e906c216ec09184e514390ac635d88f082470ac4474812307ba22da158c8e902420fa44c2800f11d204841e082bb07d20bf446082b1040a22da17ec8e907d20a3450b42b1857623a415882fc87bb0f042f182bb11d21aec09085b512a623c21b0c2fd06c223a40f682bb05630ac4743436185fa23a409083e902ba019402f8a17051a0a441b080a287830bf4474812107d216e450b828d05220d6c4bd80a309d60d860f584e515e90d6e02f822f02b90bf651688e885630ac415dc14511c90ac61f48121130a0ac41fa8d99082e048c6bc800e8563238c1f48121026209664c9810d11e1092e45b8eb706b5092658c8101001d048e1f48a17051a048a0a6c65b0bea2c020a5c0591af5051625683e90562285c0a2814b05760464125814d006e003a0a6c14b029a0aec07f82b10492051412882fd11d6124412c42fd829623741f4815f044613bc0a282bb0232092c2aa814d0492139c15883e115620b44366850b0aee146c28e800f0306099417e87e707b90bf6235873906c20bf4215896e849705340a5824909ce0ac41f483e115620b440a2800b04960f04365842d09de23742358d7f06c21ce428e84d50aee142a216c2b107d20f8455882d107821b2c0a28263029a052c15d811901fe1a6c124825115762894246843d08de23c421d8ecf12250f0615883e907c22ac4168814504921b34248814d02960aec07f825104b323a44df8ecf121d05360a582b107d20f8455882d1049208c40a686cd09220f0c58487f3036f18b42e88ab30ade196a0a6c3e9028a052c118815f0576046455d8b5f07d208c40af842d07422acc0db825882970ac41f4814d1a7a052a0a6c14d05620fa41f08ab105a20514124800b04c6112c47584910b7e0f0432787f315662aac29884cb0125112e15883e907c22ac416882490d9a16f4512843d08de118c22588f1171627a448142b78ade1b320a5c00f056209243c7814504a20fa401b826511d2052c46a80ff023a33f455888e705a21b2c6c988ee85630adc1eb83e9028a0ac41468e89096e1ebc25f42b7851a3a246d982b70742118c237843d049223c447187a516ee13c215bcdb3094e0fa41468e89178a052c0a283e9006e0ac415b897089e31fbc47744b596be12fa1f0c46d07c110ee3c7871708750aee1f482ba892b18b432943dd88de0fa43ee84bf0c5208c21e1c23116121fcc5328ab2857725e44ce414b87d225e47448154828b12541f483c304de09243c784b5028a052c2a08a35121a10f4352852a829712d4124878f092a0f7427883e9078609bc48986a50295051625a82490f1e12541ee83e909e20f0c13786ab028a244c0a5c9a50a55051612484b5092a052c27883e905760554071815d078609bc0a283a10b7228d421e843709d21394355878f0a5614bc46244b5896a23c224ac4b511e20fa4124814502960e8427882bb02ba05541d28a05097e139421e80e30a6612542df84370a5e22fa299c3e9096a05140a583a107860a2427882bb02ba05541d284bf156616e43278eb7155600c42a8449589ca038c24a85be8a5f178c523858e892b291c53d43dd8a5e0fa40a584f1092a13ac1ee853312191546298843501250f761ee814b07d20f0c27882bb02aa0a2414688c1157114ce1e1826f128e09221eec2bb07d205140a583a1096a13c40aa815d092a0f742518ab30b2e193c5558031178a024c298c545009514be1f4814b09e2125427582bb028a0e8412483dd09460b4c3a086cc8a571c5c5bb877f0d050aee1e1814b028a0fa402f82bb12b113ae03285bd02b91256124814502960e8425a83e909d614ac24a84bf074a23ba24ac43d1566118c2518495123a2e2c481452b8b2e13c40a583e90a562acc02f85bf02b914ae51584f187860a340a284f0878705140a583a107d20f0c55884a307c113c608e83d71416028a275c4b5028a092427883c304de13aa278c14502960e841d184a3158113ae35288f10c06056a0a5c01b029510b61f4842d097d12d60a28e7108de282a216cd311561051621684b5051a3a2427584f1028a1f9c48a44eb87d204844cf8742828b13c429581450fce243a0a2c42d096a0a342778e8909e214ac297814507d2047455882d30d36028c08c8249051209bc502859709ce) (ReplayFast.packedGroup 6 0x7a1fcc78f09ca16d407f85e48403111416f88e680c722dc34f865d11d2139c03188e500020b7c24088ad11ce11e44dc81130ada23843518201118d018e47484e70f1e266c11383a90c4e23842168aad118e239c1fc80630ada00d4065448191c615e445b878f087a000415382df115a239c3418535038a120447083b305021e2c1e4846d0f4e1ea42ec85e10566256c53e88d48a6b122c471843d0146120c49f801511aa21f446344458fc6122c62c87d90e62111400088ad0b7616bc0908e7c82a31e3c0a844458fc610c410a84448a0715a43504309887a1f8c1028adb1846190c46a88e30a961c1c23c839b0db50b7e15387e305be23a4281830911aa1d1466d88e3116e308c2f189531b61140e3c782a7098e13a427287e3000222b42ec858d0af60c2452485030a6a254c3108e97116d14d63c487dd0b6a10f407f812107922382281c7410daa316470a8ae485bf1e3c3de8040854f1e3c3de8001115a0a9c2ec85eb0be216cc29084c911d2139c2bc858d09860b7c39487e30b4615a4285877100c22a5c051821d0d990a9e22687ed0d3e1e3c3de848b000222b4281856911ce0104474861b054d140e00088ad0fda11343c787bd0a06087439887ed0fb21f6c30b897d0b661dc2226c7ed091627043ea82dd0c36185c2d985511316231c080826f193e028c2b78771071e0d8c22688d48a071a7c47886570cb6186c2d188e905bf010447341d7802a23820adc6a90e2e154c2ac854f0b02075c0ad87cd0f8e09e43bf87810f4232fc34088590a0632720ebc6a90e2e154c2ac854f0c06181c411866316ba324416f41c78c0e1174634859b038e075a21ac10b19f2275a1cfc39f086a1c1c54684b8862b15a42014313821604fa03ac7f30f3a1dd432b861913dd004e1898315002614d403a471193320a72384c5f10a411b6e47086a3118d1b3630f86588d57198c38845038c0a140a2d1c5bd0b451a962b487e90ca11a8610e86588d2f1adc47346938e061bac1ab82f109051a465048af30a4119f65298ac7004603c233bc3b308aa274a332cdc50162206a329c11713c620c4332827510e22faa317cbc511a917f63cc845d185e341c67a45e5887a11a41e483b311c5171670688e28b4700044564427873e2352183c42711a9086e04e821b03d20c1a2ceceb703710d461a887da890b109c4d643f3816237146ad4359941e0be41aa8690869b197426384cd0eb9092e42e8bc8847b0f944c188f081730d343f783e508c60f6c137898315d21cb454780b9090a23c205cc3e508c609b41ed828d069a0fcc1ac8d9b15fa0e8c58584b7030608f405c889504ca092a2c1c6f30df62162184c4c7061116062ff8cb8861f07e4106881a8613197435b86750ce2097c12b8309061e1bcc37d85810b3a21643fc85830b3f176c2c6459d841a07e43c7881b0b26125a2ccc58d0afa15ec4994593869235222c3c3450505160635b865d0cea19c41878309093d15fe37d86f30d6e131c569455d8faa0b743b689ef12ed15463ea82dd0d8e2634558876c82cf106c3d28d4302da059a2a0c57b0bbe1632299ce750ae5015e14a879500ad14c61bd89de8a5f24e44634201840200d41fc40b38e2e136c43a885d0a5e27143a780b30a9e201c22e8cc28a5f1bc437c8c91197221ea295c37512e50fce1f283f308c624c20eec45503b913c65da893289df17f40cc401b80361a5a147c28f13e1041e0fb845d020d02ae0ff8c890d721e4c13d86a316e6379c26d886d0b261fe463e834904aa0f2c055890a871329dc32a865b0c3e0e22265c741120e1b2c3b644c98fd228ba25ac6a512b9111e2238a6e895b07e4224849c894f15e435889e10f2613342678195136a111c1b7874f0eaa0d1c31a83c7076a06620caccef0329126e4958281088e2a72248cc69091b11241e4402d841a00b214bc911052d041e083859b0c0e075a203c7290dd6101c3ed446d800213246348803104e20bc6a8858d0b1e008c06780f088972d7c3dd443b876e37aa1e0c74f07821d32216c7930d5a2522210c3b718c900ee2bc85bd013e018401d893d02bd0fd638788ed0cad0d3e1a784b887e7174c68d83551b49048e14886c902450fa63f989c687bb1b4c51343c18166299a1ccc7eb0c5e29dc32b436184de2c8c148410f8d92043a1adc5ff0f46304c6e280b111fe083a17ec2a10e9d0b3e2a98cb1059e18e215dc20514a10ade2bc826b8c061f12039c7ef00e507863f981e084b32acc2538a9a84971eac19941e1814e292c25f40a7846612d2034c3e507b212fc053823303b60024006826b059205bc034414d83c2175a0a4c6190cad048e1f2846d15662ac454941198c2e17ac32b410190560b74362805789c61a6201dc0a31cda08bc4e7815d09ae3612018c1d901c100561f4803b0496005402b803106b5015e1258015007608bc02f81230af20fa42de88e7006205540718a7a8063017c1f4809d0202269c117811900ae003c1488d7d00f6096406540158076092c117805f013a0aec098810d11e2048c2bc859707d20adc477801513ee15bc273879b019600d41fc88e709b20534018815501fe1682018c12307d205240188947130a003c1378d3c829b08bc0a642b791aa048c2cb803b04960adc35886f70b2e19c442a865d0e1e108215dc131021a23c401d87e4856f017c26184c711ce))) (q (q (ReplayFast.packedGroup 6 0x1c2211dc0df0ade266c3f6823a834b037c3f681a50ade266c11dc7dd0c3e27d20d2c1a501be03e43f6822f14ee046438481bb8732196c30d85c2834b15a43f680df045e29dc08c829f034a06ec32287bb085630820ddc0df01f21c241cc41a58fda037c2b4822f034a06ea117c39515ed06ee0518a770d99069606f87ed0ad203e404f82330712046438440df8fda037c0d281bb0be21594527822f043a0402117c73106a21dc20ddc0f90a42037c3f681ba834b069438286ed01be08bc52488e6845f03e41c285208377185c2f58376834b1c1407c87ed1382185c29040df81f2069430b8b5101be0406456800111c9037e0d287ed0c92187c30d81bb122e157408082dd0d3609bc3b8838f06c608bc46680df055108be22681bb834a186c47481a50b7a17ec16c41a581f21fb40d285650ade192c3ee87d90e62028c0f185d70a41069647281a50fda03e400088ad045e0a9c32b41a58fda03e415382ad0cad03e63f687290fb21bfc39486eb0c3e1fb439486ff04761dc44fb8a97071e132407c81010dc60a546c182f881f303e42fa88b70c8a17643f687290dfe08ec3b8861f152e028c0608a0713ee27bc500838f0992139c368850b1106335c00582f91b060fb40af88ad0c4e22aa07cc7ed0e521bfc11d87710c3e2a5c05180bb140e27dc4f7838f140213246e486eb0fb6101c0d2848307220034005805706321b440dd89d901f108ee30f86ff0fda15bc11d80a291571fb44b688e88c1f1e64470418b904e09940c5416b8766183c448883510b205ac36f8c408aff15fc56a4225844a22da452c0a512fd22861cb8d950981227632d8b870cb110ce21988b6913334644a1413f928604fa44bc2091a32050a19ec5eb067920ce19488b68fd31acc32b46fd845622da0c7c6f704b605046318c6d184e063c143467591e2108c471462f87d6231a2c0c75f097913be36581fc857320cc15c87e8821f043c343800e88d71bec499444989de24ca1dcc7a711490a8e3bf87a9054619d2152c44912b500ee01d80a2800b197452683fd17ba309c1dc827504aa15ec51e852d16a6001437e415b87ce36543178e8908d60e3425c40438d3e1e3c38b8b2502b6160413c8bd5138a0e0415286ef0dea330c021895a911f0d7c10e471187662d020e7c65b0cae18542e141a3839e068a293c4e50edd1236327877487870444246430b8e22149c185421b846227bc3b4821b0cb106de11889eb13de2c240db83c28e2312ec4ed830a85a31c44168488d8ff607dc40142ef85de1baa441c03919ad21e61d98c69174921c62be80e70b1d219631b875490af00b45db89b519dd0d36267834c848b2edc33c8a3d0cea1bd412286610b31214626780ed14790cae19588d4873f0e7c46a46938d262352348c69111a90d6644788d48297052c46a430186020d62034c30100d1150e2a188d4871f0e3c46a412b825623521cdc39b11a9212e54588d49067297446a482b91662352176c2ed11a9209e4d388d4902f2e8c46a417f860205fa3fac86511a9184630888d48e031c0446a453f8a7e2352242c48511a9069618081a48fe70c046ec47e9960a2352159c2b311a90c8e19188d48fab371c46a47cf941a235220bc301082d0ca619488d48f9b379446a47c5960e23521d5c30107551ebe58a88d48f372a0446a4767964223523afca6911a91d765b188d48e8b2ca446a47398602283a390caf111a91c3650c88d48e1726ec46a407d80fa235203dc07b11a90bae17588d4864b0c9446a4327864e23521c6c38d11a9024e180809285e30bc446a42ef85de2352381c70311a91c1e180870c8107020c46a4397872e2352048c3010121022e180808a811f0c0404743ad86020eb217cc30105f11b8649d88d486630cc446a432f865e2352044c08911a9021e04388d48103020446a46db8e162352133c30104cd0cb619688d486670ccc46a46a98e0e2352132c26511a9098e13188d4873b0e7446a4433886623522c9c58f0f0a24da084c5ef02110d9602388168697318c1b282790b260d2a352c0e515091a862ba86588d0310f436e897e8cc716e432a463f86be1cea313c0eb14a50cae2198e2085d30ba446a401b803625820c5c32b11a902be2ac8753015e18fa0b4c57b0bfe1e8c3c687c70e362f9447f8665176a167c058863d100620d4011818b01a21fec1fe81688bcb1c5c351459b8f4230e2062c27b166a0ecc50a859b087a0314351870f16861f6a2cdc27b166a23c229ac57b1aa220cc44044f582ba036c0af43858bd6185c352420f841e2ee2059c65d0e2e1e6466e892b0b02136c059887510ba215c5e4874d0e9e15641c2424b8496137a240c6b7098e2b4c2bf8c5e817310ac05c42cd8d96226412882cc888b02d43928854885b2acc25c43f987661e2a19ec6150ca90c262b585c2824b185409285d70caa087c0c042df8ad21b143ce425984b2048a153c5eb0e11080623683c880c71d5419e874c803f1f6438789c10fba1a7c00f806311ca0b7c47382a70bc60c22031c9c10fba189c03188e711c21a7c3c787bd00820fe447440638fba11a4471862711c20ecc4cd83a9138219743c7843d0fb21c3c21688c70d9622641e3825104de0b3200fc9c10d3e19743ec87310e1e1f7445b80630402239427a82270752189c21b86e111c20fe421688c712ce157c0a885b30f6a) (ReplayFast.packedGroup 6 0x282039c56900d6009c2f586c500e901a604d81210ad2025401387ed0bd601ac3ae80df074a1b2c57d88c304b201cc1468068824315a401387ed0bd60254456808f116e03ac47488e1021604f40f684510cad026e3768095004e1fb42f5806b0eba04a4090809a8253037c4788095115a009c2f5806b0eba1bb4274808f116e1e342fd877d01d6350447488c70a5e133c2bc8105984e0412090c52f05bd023e06f88f10f1a025401387ed0bd601ac3ae851b086e08ac3dd86ed024215a432d86570b6e17ec30c85d513de023c0de81bf097a00d40bf8add15f604a426b8ae30a5e1b12094ccc911d104863f680270bd601ac21b822b02921eec04a875d0a36037c0e7856f0eca023c25e85d502f205cc0bb8ab30136122409483f10a4e16d204ac0270fda17ac035875d04620c5409085b909c6025421b87bb02921bb41f5814f037a17542f687630eb21a3c49c8a49119d025604a88b6829301ac01385eb0fda1eec26089ef0eca052204ac0270fda17ac03580df024216e457f831502621d7424585c711e21d0447380e9085602543dd825b0dda2a22090c7ed004e17ac035831504621d742e3851b01be23c419e865b0caa2bfc2b786190baa27bc04788b7024212f44bf80e882431fb401385eb00d61d741188315067a195428d865b0ade175404788b701be2bfc2e388f1085603a647188e911ce1e942bc84c70b2203bc07383fd100a19b456a86f31101023e21b81bf01d2023a08cc5b51b1e049c0c04027804e01aa050c69f13ce1bcc0dd80a0814f097c567406b81be23c402bc6bb11c9012e10e85b91d09009e025877d004d012e02589a316a2012c4d183a5004e1a6c3f687750aca1482025c69f004f012c37f822f116e06bc20a842b1b2a015c456806b0fda059c1d280df11e21e3447188e701d61e9451b80270bb2179c08c83e5147223a43a1856f0466029c3b88657087a1c3c476406b81be23c4456806b035e3654215878d045e22dc36a8741118e238c3d281bb04b6028632e893910a20014633846a8127096c4df406b835e365411788b71346024c46388e701d6096c5b54057809606bc215841501be23c43c686ff00d626cc4d1872700ae15bc05085b90f7e1b8c40e876906a2028c1ab88e111c629643d289a88143015c2b7809309c6268c3df839080af268c0d78d950fda1bfc04982670e4e26cc215841501be23c44ff8771095e0e5410d82f90b72015c470878d11c61e940ee40938fda0692035c231009608bc0d78d950856105437f851d01be23c43f6806b0b7202842b48a9f0cb227bc3b8872b0146272c43f80928143139405088e10262122c47381c50e8203f44df8a49060619da050c3e70242046c0ac802b01f501ae02582290476037c478878d11d2239c26c8d8500961bfc3f6822f045205141f3823b01be06dc118806b13de1b44246406b87ce0514050809d07c20a6c006800b00d62be211dc3e7028a08c411787ed01be15a42de889d014204741f08159005627cc14d42298262238406f88f1035e10ac114878d09161d0407e88e90f4a0ecc2bc85dc845323840e2cc7311c506be11788b70fda1bfc06f87bb0bb208ec18c81c5052a12f411482d906ee22b43cb8385035e12240f5850309c60e441c488e087231bfc4d986e310910e2635186d115bd0e1632585bd0ee21dd4368872686ef189c47442d9838a1fb437f87bb052a130425e843d0476176411788b701be23c416c88ad07e22acc1e9856f0ee21dd438787270a0217ec3c680eb14ea1f4216cc6ff0fda1eec14a84bd045208bc06f82d8838b0c6437f87ed0f76176411788b70daa0d8c4f78427038a22b43cb88e104b60ddc2dc835086ef0aa4137827b109227f440e43518c3a280a0e2c9ef038a109c1b180eb1bae096c2c981fb0552165423b88710a5a256c1388932863308ec46342d98f2e16e40d78e43091106be14a84bd12fe119c2b787710eea1c9c3748d4d0da2104c03081af02ad08ee1d287ed0dfe1eec11d88ad02ce176411788b7055b03ac2ca84c711cd08a63958228852b29dc3268c6a847708c4565422f8fda17d421b8dc883c31334267889e834b15a436289fe82cf0e944e340f98cbe1bcc339404b81be23c43f6878d0b6603e40b381a50e121eec2158437095e12c429088b711c6148c2b2804b04b61e9432b8771115a17ec38787d106ca31b422b845912b606ee0758bfa834b1c243ae416781f216cc3f685210a4617c42b28a111b2e10ac45b804b01be23c445687ed085610543ae878d11c61e940b3843d094612941fa877082cf037c478825b0fda059c08c83db04de0aa41b1877106ba07820b3cbe719120d8c685404b8fda17c43ae85650a46037c4788231062a293c32b85b90c5a012c0f48db311d2238c47388e11232131c2bc83b308aa1bcc2c880ef02cd03e62d980df11e21fb429085230be215945088d970eba105421588b711c6231c1d289c70eea1dc447386c70cf61c8c1ae80f9115a009c70e811991c211541d9867705b6059a07cc62f1611037e07c80df0c2e16ca06fc11901be1fb41cc8a410fb904663da80f98476037c0d2823101f21fb408c87090fda037c11781a507320c5430f89ef01461dc43ba82dd0fae282c36841a581be1fb40d2823b045e29dc14a83990376187c4f783e9118d0a5611d87ed01be08bc53b811901f2)) (q (ReplayFast.packedGroup 6 0x10f423c849d11c20d8c6f1807910561fd404286db0f6a14842eb8409112a01ec0c54085807a22dc2f189550bf6000408688f10f62007c47782bb11ce01543ec80790d921fd4456806f013a39b410289250d62190c2a587bb00fe003c66b86870a1a23a43468ad910ad01fe03d8265066501e646c873b0c161eea00fc7e3003d01be3d88001021a23c403787e3043101be3d88001021a23c44dc87c500aa028c01e88b70bc60814321854b12aa17ec47782bb11ce103420787dd05e205ec0be800f0a42021c36d84d10f5a152202ac7b100020434022c17f11e100f601e8001115a10c408688f100de011423d805480df0ca4095800e808b000408688f100f211e44708c33087a22b4037809d008a044c521803d086201fc26a8521016e042437f8085013d0426000810d11e21bac3bc870f0e521cb442a88ee816f102417b859c813f1b54022803d0862122c37686ff131e1b9c477817506f20e2c358849d001e239c3aa8637046e152c2a780cb07560634128825f049e1664137828b057a19ac56b868480ff027400088ad0226122c2fb8e9d01c63adc5da807f0dda1c1429c8dcf11de239c1bc86b1093a39b425688550eaa18dc065895d0e1e294c1d5837d05161a6203cc001115a0434478806f013a01140898a43007a10c42068c99001e0ca417b8ddd0a42070c071807f0e0a01e4042c8ef1cda0e2c473407f8002043447887bb0fc623bc37b838b0d62239c6a08563175501e603c8431000222b40898045081a00f408688f11932003c17b8ddd0386038c5da8a430a420ca4037848b0dda1c146b9853911de032c1bc838b0756239c00a88e1111212b425a4079886200044568113008a103401e810d11e2326400782f71bba070c0718a430a4201bc04e862911d228e44b188e70986158c2a487ab0fb901be05189b91cb9011601e800100de011404e8171132a04344dc88f080df0004218809f021a23c44dc8055881a3264179800e808b028c05e80bb00fe01f400088ad0862043447880450a4208546de810902f20e4c474843d01c63adc20988e114a628e412688e700aa23bc1bc86f70d62219424e40558fc61d241668a99118d0116000810d11e200f4051807f09aa02f405b80bb00fa22b4089806f086201e44778055115210342098c3311c210f40ba81ad001e08dc0224055800222b417b8eb700a901e628f87e30b663742022c6d5000222b41bc86f707161ac424e874f0eaa239c38786370c6a1bac03c88e9158e011426784a70ff2126c18740798b76055c3d582fb0fb1015628f8001021a23c401e8431031222b416a86e905ee003c06688f702ea18a447487f30fb215e42ec87e30b1e16340d288ef004620a41bc86f70ffe095c18b403d800222b421880f5021200f404280790a42043447889b9132a10340b889f8807b0ac400088ad01ea10c40a48109001601540e18221022626e4206873905ea1f6c29087e311de0e2c35888e700b6134401e825104ce2edc00a818d11c1015621881490016015445487390f5a360a02ac4310292002c02a840d0e721eb43ed405591c230cc6ee85d9000222b407a843116da05240848011031210f44dc8055035e00f42618595158e16343c4857d09220f2407888fb022906be00088ad00aa238436a800b001209442aa8267031a035c47788e70fc616cc4fb855e831b0de437b8b4d0d621d544f3867911ce152c25386c906fa14320a4c431000222b407a810901062db408688f102fe044c0c68ec11bba1a4438182f110561c3423c814906b2094447088c7144223ba0d2c8ad116e033447b867d11d1007624f81f919e22d1c187895b10260b6c00e4181804e23ba0bfc2e9134105de0e6896a82d31494294867882cf152c564414f8c3623c20a4c8270fa904a626b868e824b02944bf832b116e178c61241218bb605a2074c7e50929037e299876a81431d643ab847e812b1034198832d017626e2048c1c3116d023e3798d8080e715b47474061813a15ac030851102ba13d4270812e80db2384001837c80d717bc45b40698c2a198a013c095115a009c3f685eb00d6023c45b80eb00d201b42e184e3012201cc215897f0f761bb420785d50ca21d8c3ac868f0d3e01d2048c069012a01b42e1806b01be1fb404e856f04662272039c06d01be23c403480270bd601ac04788b70f1a1d742e380e880db01a404a80270bd618542eb80730a9601b44a885b509ae0482036c08f004e146c2f5806b0eba01cc2b780910c2a175c03484d3012a03dc050842b02fa174c05c80a305e6099c036803d11290286039806b01421d9437680270bd602544568069011e22dc3f681250c9e0f943be809a82331df408c40a180d2025404780270c2a17ac2eb87ed00d61eec21580a109ae01cc2a581218d2e046658788e6814316d408c895080e7009c2f586150bae01a404a806b0fda073c10f8a77046627bc09080a10dda1eec039876f09621d0c4a88500814302840348095011e22dc04d88ac8243028403587ed00d2009c2f58095039e087c4f788ad011e22dc3ba86ed013502863f68069004e17ac04a81cf00d61a6c34f879c813703ac03acdcd11cd01ce3ba87710da21cba034c0270bd61fb42b480690c2a2a0a034c0270fda17ac03580df11e20254456808f116e1e343ae874100d2059c3dd842b00e6231c471825b0f4a) (ReplayFast.packedGroup 6 0x18aa10ac7bd0e7908363ec88f0840b1f7447842018fb623c20fcc7df11e1077630f88f083b71ccc47841d38c4a23c20e7c73511e1073623d88f0839711f447841c788e623c20e2c47111e1070e31088f0836f1cdc47841af88d223c20d2c46f11e1063639888f082ff1ca4478417d85ba23c20bdc7d711e1052623c88f0828f1fac478412b8fce23c201dc21d007504a647f8664824f1e7c21a41158f32071a089ca6b004d009632e802481d303a432d410d8a3a150a084c263057103c635f88f281a31e3c6b1408f8f4e023a05bc6bd14e102c63cf83c2813f1fbc1cf409d8d6a14aa04ac57b0b3d00c60ed8030810f1bc418f4085874e13ba040c5bd050901fe183853e80f70f9c1f0406f8dfe26ca01ec33f14fd00b605e853a8047105460587b1116e333433688e3076610fc1dc849912b604dc3d48ce8803f185c478401d824e18742d740138fca23c2008c01111c6007400985fb004623bc00f82b080470004456801511c210fc61983b3078e0f246fc86b100460ce44da844719a9008e0e9800108da176c2f08633093a0e0c40f895b106235441dc4013802600444718001115a007400a88e11bf210fc61983b3078e0f2414f8675005a23bc60286b100460dbc3d9846d0bb601bc03d81f9007a197c4ad407b800222b400a88e1087e30cc1d98df907920dbc23685db0f66301414f864119b21d2c4738c010986161444483b9032a23a2037c5db0f660dbc602843f07660f1c32e827f007a19043a58d6b0ce20094130858b0b0a21045ed878a807b124c0fc8d5912b61e9c633402d9bf222dc21f86a905661f8c2a885d9050211b2011c001115a0054470843f093a30cc1d983c91bf2301435880231a1a020423640238d620004456801511c210fc24e808718660ecc1e383c9088e09f43a9874f0c6e1bbc29a858f0b1a008c06786670cde0a8c3c5401d80260044471807b003a01bc478803d11de378c016406f8f1a2f1a016c8c7083200b431e848f0c72154c0588c050d7200040428c270e9e01bc38c8715068e01fc14b887b012a202a037c6390aa602c431e808700020c3c40c8825101201bc14b84b508da38443c98c06810b18e42a980b10c7a301404380010dde0214187895b012b209403740858d7202145e4880d00fe09e414b40858af61ea45da806f0b1a173c01188290cde03443ff8271055101fe47386b9115a217440684dd052e0a4c13b88e910be2382016c741010e231c35c80010bb600b4606820d010218dc4078d0d0ea61d546728c63068e1c3c337829709d213dc3698128805b110421f848f0c8233642ac8b4510321bbc4048c27096a384414b401d918e1ae4009801111c600042fd801d0c6618c408688f1007a23bc6f18c0d0ea610f4433401d918e1ae400888e3002600740168de2803b0044471807b0832231c009801d11de00b601e82b0803b021c0008147005a01fc21e8c0d0c6a1d4c3aa86d7003a021440f880712b6224c41488a30f522ed404a8725004603c4333878f18cd021636b8c63010a224c3378095958e24042c64085900215ec337858c803b00b40a3801d0a5a2244449858d106a207c3c4878119462d2a03fc14711e200b4043808500fe207c449801c810f07e4221849c810b17ec2208085181901fe0a388f1005a0004456880310ba01fc61988e1076610fc100407f8bf61f84167870f11ce1d3c3778cef11d2136c2dd8151077901ee46380130022238c00082b10d8633c45a3880700f600f44778de31ca21afc6a58e2d14ae10f4040807f0bf6021631a8b1c810318dc5c187530dae1d5203fc6bf1032202440f8829059e0a5c037895b0dde309c25a8e1080df15ec3d48bb50b1a173c01180d101e100f63f1806f007a1f742fd8955116e17dc159406f8d521f8c21e8c23116e0acc00f85d900dd01ee678801111c61b0c5a3881f11260ac435d80130a46178400e88ef0fc61aa401e801f00df17ec3eb81eb0c72152c1c7403d8fc61f7457785fb0a4225542e882b3116d00762f0851506fe1afc602854f0c261d542968ac6802700444718001115a105c35d80131c620de44708015118e1afc00e86f90a9e1d5200ec6c31c4a0de424b8441100e228c35f801d0a2e111200ec379092e11040e58e250d86256c378801c8027004447184170d860ac400088ad11de004c2ed85e1007a083403780151866238471683b3087e298c11f83c9077220bc6a8406f918e1df45a38c6d12b5004e20b88e30d860004456803d040a08340378015118e1df41b8825b10fa2d1c5738c6d055e0b8421e895b002620442bd87a907f61e3c2ee406f9866238471683b3087e0d9c100403d800222b45708a6111c200544634011800200f445b89550bf60434478801103960de400f88ee80ab1ac41e28d07052d004601e88b70bc6122c4aa85fb0002043447887b1003e23bc15d88e7040a2494358806f013a190c2a58871115a01543d687ab002201ec21e84790fa6127434983631bc61d2c03f85210bae102444a8263012901fe040854904920cca03dc7b1003e1f14207840d0fc2003c44a82f1075e1a1c29088e901021a242a440118d6202740528009002201e44638de3181a10f420787e103061c3c2e3874f0dde2f24499880d169101e604e882700fd015601e88b712aa17ec000810d11e21ec400f806f013a015410287dd0fb2)))) (q (q (q (ReplayFast.packedGroup 6 0x16c04f86c50fde019c039c9ef0f6e1db2033c0bf00e602fc5b28029013e1b14347805b013e1384013822100da36cc0334029817e027c01387270e5e00a42b685610146022c27085210d1a2d9403983e300d9022e05f80290e5e027c2b680a30ac21c9c02d842b004e14845b280730142077c311808a814302fc397809f005215b405185610e4e14840398b6500b610ac01385b50bae0764045c06d118636cc610407383d20532014c05b0f6e00a2033c8ad01d6178c52988e880531cbc05f805b0856027c36280270fde01cc3ba8295014612bc2598029014200bc61087bf0b7601b2014c7ef013e1b1402d8d95044202fc03982950eea12cc257872f014610ac01380a1027600a40458c9b00ce14442dd8c2080cf1414033811b023e03ec0ac402989a21524014850c827701b43df8d611116170471f800e8143138434680a0817f027c05f80270d8a016c11084e102a616ec09d88ac82a72adc55a81888277009c02d809f017e13842ec82210d8a07fc07589690c86130c2a58ba90a1902fe474802700b6027c36287ef0f7201cc2ec8221017e1efc456811383fe253a02dc09f00b6138426b802714f223a205fc06d004d02866c4806d91d2000c470405b80b6146c04f87ef0d8a1a54347870f0e5e02fc089813b07d61b8c14c800b09aa02840398aa702a61d840364153805e054c286413b813e1b14347872f02263a2405f870f0fde0c2c1544113817e027c362868f0e5e1a5402d87ef02760e9408982bf056a261c4d84113804e027c36287ef00b6146c34781130eb200bc2e08695017e04ec1d2860f0e5e1c3c2e384e90e8214346b980350012079c2da85fb0c46028c05280cb03da1f1c3208e330f422e62089c09f0d8a1a5402d868f017e04ec3f78027052e1eec14a85d90a96044c321413b8e5e146c3f786c5004e0a641f8800d0016135409d80730f76019c2e8850f0a1a17043b081e710d104ee3ad8759098238e428640bf813e1b14347872f0d2a016c28d87ef004e1e5c456813b0f761d6c3ac802f0b82059c12685b503be028c05f82270a1a03ac2618968849b38f44a5416787ae0f541a7402f8a1200bc288413b8fde1e5c456809f0d8a1a3c397805b004e176403587b50ba207fc039813b0b820a8c0b38642827734fc434411383fe22b2036c13b097212f474483f080b7027c36287ef049a016c004806d11a214842b087051c9e01cc3dd82950e5e14f428680670f2e0a6434a406d849a027c36287ef00da1a3472785210dfe01bc039832102260c04213406d813e1b1440e85210fde027c2b086c50e0a1eec29e8073051a13840368026849b027c3f786c5004e0ac4270824d103a14842b08705051a01cc3dd853d00d90936362824d0d1a01bc72785208563027c362868f013e1b14445800b0fde1c3c393872f0a42158438280730f760a5429e8ab50d2a14341268067154e3a240a982a9897604ee21e813b0f4a238a09dc60f0f91016e04f86c5001e016c154881d0a42027c2b086c50fde1c1403984d1051a009c34a806d80da027c3f786c5004e1e5c55988ad07c617040ff80eb01fe144c01f813a85531b143f782a90ada158429087270dfe01bc089876d06aa0be421342a98d8a009c3f789ff0a421c1426882950eea1dac48d868d0f2e1704284405b813e1fbc3628027106e138429085610e0a0a34268850d007e016c151c8ad01d607fc0a14269874a09f204fc09f004e239c3f78269147e0a5c3768dce813f0a8c47382690d2e009c2e387ef013e0a5c37688c7098e1b1c33c8c5f0ce200843bf8785056e16342f08b8318a621ec40780e510ba137c74f409f804e1fbc24585e301d6231c45683a501ae15fc4b382511b2a027c26042a391ce09a401386b90552178c15180ef01d6039c013878d0fde131c06b8ac70b1a096c12a87890f02365447f88ad100a1fe43cb8875105a238426f8d5109f617f41e442a98fde01ac14b875d0dda096c6f742a3947e009a14bc221052d0a6e1458ae6852f01ac3dd426d82f209b213ec3eb04461302134c27d11cd061e0dc833304d2061a13ec7ef004e09f437f851d0e4e0a2c4d180d704a2231c12d875d1b2a109c19981890ee201f42b942958d8e28a2146c22104361eea145c5d90bc60a1611087ba84fb009c29088e70b66148c13e8d950442178c240427d8a461fbc3dd85d90a8a086c06b848104a2109c19941fd8d8a07f213bc07d037d084e12d86b90f1a0d946eb86f7169a0dd40a0809d12ae309c0b4855b0426221c5f08b570ff509c63c68bdf0d721bdc1ba8bd702422de20f1c5fb01fe21a20c1c2f10a3e0c8c20681e30305099e38785fb041908662d881e90431098e0ba832284b3076c1068699029e138a127c5fb040902260448332849315e45ba85a0847f083431f8204847703d4079800e846f06341004189831217e207dc18901f502360c4808c8117062404541838312060a0c2c189030903de0c480f6837306e445b41bf837e22da0e0c1c1116d06f60de88b6845f302c45b422b8bea22da10bc217116d01f603e88b6836706cc45b41b5836a22da041c083116d03d607a88b6844f089c45b4223844622da114c429116d088621b88b681e703cc45b4089811222da10dc5f7116d05e60bc88b6835b06b445b41b1836222da0b9c173116d05c60b888b682eb05d445b42198f7a) (ReplayFast.packedGroup 6 0x6bc0734105830231fc31741018002009c3f884a1095212ac02c81af087a238c07380810da6238408285b900da040432c80bd0f6a16ac42584e50d1a0962082c20d0e1e03a62718c3307660f1c13788c70d461a52073c43d0bf6053c0bd88e111c60ecc61988e9078e332413784d7118e285434c40b18d6202c44774045872e0112063c07d04ee1acc04840c3897612e410f89ec807b0ffc20082d7007a058c696404d8d72096c1ba86f708c2013471d8785020902c634d869f018502362db8a4480df04746d940458dfa10cc25e403b83b6080201ac56b0805005602c80c680270f9c126400191ca00040098027115a23bc00a8035029e16e41028101087a08ac20e891e806b00ec00a88e5000222b40eb802711de1ac41bc86f7000222b400987550a9600d42de88e9008a0894115865a808b1ac442a870f06f202342a34035804e23bc00988e911ce1ac442a870f06f21bdc3aa87930002131c03785570ce21e1c10080b1088e10f441c849c8047131c2bc8a390a8219b455e40158076239400088ad002a00ec4728001115a008c00985b9029e01b4102835f043a19642a5870f0b2e009c47786b10e9a1bb401a80810146046c26b815106f900d600985b9029e01b4102835f043a196408085f10bd62b0c01380e70aea1ec41768079001d008e470890502e6239400088ad004e23bc474806f11ce16f42bc866d0026008c04080351d06333402287b111c60ecc21f81f1077212644ad81370f5226f2022c03500260834102843d06be125c10e83630caa17c415387b50dd200ca01ac013082a13fc02281ca8047239401d802711de000445688e900de239c2bc866d0bf607741498b81104e135c0888035066a008c02284ff11c633341d9843f07722dd44f2895b01de0d0a01ac0650b7a0874051856b139e00d4555406f80de03a20b9c027002608bc11587bb0e061b6c290801f0bae05e40b9820d040a08fc0db8482829301942de8ccb09d503a67418ccd0af219b42638ad50e8e150437782a509310106358804081cf009c009814f0b72040403682050be20d7c20589350d4100ee46388e5000200ec456406f898e28e40cd8ac68077004c472803b029e16e40c0806d040a0d7c10e82608077239400080e90d72039c47480270302378c2a38097087a00ec10082050e1e17ec00f8a230e9e0a4c2a586ed09ae052472881ed0b7a009c32d82a700de1b3c0ed4149882a13fc0a487090f7500ee0138de311d20c141f688e11386238c3d88205008a077401d40e791d206042bc88e7098e29ec563819b032e394204bc6f704b61ae45448939055e31b433c8c270032025c5c987f90bbe039c23b40979016226c0288097015a1d420e5c1cb04090406009814f00da1954447820481d303a408041058f221ae4593810483d71ae438781b70e9e1e3c1508d6481d3231c01382b7002608ac12d86b9044a23bc37b88e510aa1c3c0368201041a02740f5801f0a962a2407485a311cd0ade463802711ca1ae411288ef06fe004c115822f0f761bb438186db0a42007c1c3865684c3053c32c806d0a961c3c5114021898e1adc6e786790ce2317c01086610fee20f413041cb8396028a0e6c1cd046d0ad60d283e5157e29da061c7f1018505260a48720824710f45c48122806f01f4113821b011200dc048420f891610f455980a5041e37d2159c6e51075022636d8088856305e413b81bf12fe0c9420842a9835e05e4207418b80160bfc0c542a3835e0802034c5eb046201a214cc1d30baa1d7c13b81b580b212f20d8c4270f5e0cb419982eb036606d40d8807d0106028c25e8ac5001d0a161158284852b007c03341e9902e25340f4417d8e1e1a8c0be417192de05c4051428f8f26042c1e540c382fa1dcc2b780c2849b205c10b82270ebe10b20fec227014507a625c84bb071a29da0f3c233195107661d1805882cf11d40b8840e811b10f41004033865e0cb4019808c82b323fc1f9415786d61ab43c7834b1ab60dcc10182af015a190a0a9c56d0ee105360d28200827706940bf8200825f07fc31e40c380b2030a08fc6f71b9d046e2dc81dd0b5904660ee8ab081eb10f412740f389b60542026c04d166d037e1d48147097d031e0618201097e06dc1d640c382fa051c10040a1834a1fc425f409f810603d4048408b810217ec5c04073851e3a22037cab5005d01b60a7820c80b3071c0e280a28013002402c82c9006e057c0aa85b9025d019e0d28204801b1fbc014817d0402071c4f781c5014607f40d281af087a083400681c309c61a641378c330b8a2382015c8e71232231a006c7ef005205f410081c713de0714051802b0a42009c01487ef02fa08040e3820d0c5206944f781c5014600ac00681fd13461bfc6e4839101be1dc40c485a50b521a6c06180c709820fc40ab80e301ea03cc00782ef11ce231c263825b147900363f7802902fa08040e389ef038a028c0d280670d8e003401581fd0a421bfc1c8877109ae152c08c402b8e0a159c3b8400d80ce1b1c01487ef02fa080425284a10442071c4f781c5014607f410685fb034a10f40e184e30056003414c86988057009c09785bf11d2238465b88ad02b200ac07d406780521fbc0be8201038e01ca014c7ef013e1b1402d842b1b2a00a4727806700da1b143ca8521060201ba036c0270a4220dc03640678052)) (q (ReplayFast.packedGroup 6 0x23203bc69f0cba088445688c7047a238404288ef0dee35ac298802504ae292403b4085874a023c056808511c5023e09583a50dda0a2c05e8b4f0d96239c4df84c7012a029a042c12b04420e9434f823d11c2197459386711492095c12f84c3099a239c36580bd0b66171c0478201010a0162047c65d0e1e1d640a8808f09ae24cc286803f0d4902f6095828d052e1db40bf8520815b051c0d78229039a12f410281df03f9028e09581c5046d01be03780a30126239a051c01100de000404d808b11cd026e04b88c680df026c0568011014602f403788ee817b004447788e1017705f412d812b164e1bb410080b1838e01644f781528147026c463406f828e01bc0c6814c80df0f9c0d28e8901be01bc05140ad8dee14ba050c12b044212ea04dc011028a000404d88ef11c2025c095801b11c60ecc3c7869d0dee19742f18b2704ae097c63b86ab069a21c426685a71265026e008806507d605141d281470d9628141688251031a1a9c3b6409784460fac09582210976076413e408b8bc615fa020c0e30bc60104339808b1246314a046c80b1122014c30980ad0c75022e0f682030326055418e831b01fe0cdc124406d94e601b203cc94315d901de4958ca700db015467c880b1036014c61e40558db204fa028c22f10660134131800e809b020c132870c8097070c4344021898e025463b85e10041012635884c70aa6025405b84f70092137c59d885d1792018a020cc690c0a275201ac4cd18ed00ae2a98cd904ce1d32011c6b904b603ac51e84cd0bc628c40ff81fb176a03e4550401191ca0044000400784aa001c3fc87fb10c6202c011866f012a2f22011c8150bc61ae461283c510e21e4c56a8c77099a01dc011880306da0152011c5e303e621e41e8841f0345007e3c984cd0af211240ca83b504e62a8c1e340158d72178c1e28871048a13345db81a7184a2c9c61380070ff224cc423880b00a20abc155836d050e341c30083d0801705e40e04009814639b4065400180021fc400f801500560884004800b03da0ad42528b9101d6238410888e88017000400f80150046002c00440238fe2019c08c80a080171fc4005802711de00ac6ca86f7085608843f8843d00b206440a78ad5011a239a004c001002a22b400f87f104620024005c079097d0026000801f002a22b41188145005608843f881c7038a128c0118069029e16e4561804b00da14dc07d85210016002414e81da804700043f8801f002a009c764802b038e22b40a2822111de08c4450814911d21bdc01188e680571fc40f380590135005601380010fe200ac6ca80971722005403385fb006a01344564035803e0054000823101421fc403381dd029a0d4c05180c1004e0a5404b802b1b2a231c4778041006a27744734041972223a401388ef060a17c4322852102ba00ec07f80410116239a040c1b70401005600a80010056009c3f8809717223654127804c802b00043f8801f012e22b411884bf06c600ac1108d950102238400a8b3f118d025e000802b0856238c6ca8027087a069402c80a51d9230cc04b88c711c223bc2308710812f231c1108d95004e23bc1ba80968057007c000802b01371fc40618200805700043f881af00b208cc00f84c1019202ec015839d11c6069421e80271d920204099814f0cb216dc04d86f711dd02060138001073a0d8c463809711dd00ae11580910fd206fa00fc0010fe2007c2508b91085600ac11088e307d622b41f280eb032230cc47088e90766114c085857917020ee40d5407981ce2ac200fc0010fe2007c5c8802b07d622b41f288e111d2093c435401f800200ac3f8801f07d622b41f28027087a06bc25580790f7606440a7806d0cae1b9408840798002016405284a9035e10f401587f107d622b41f2802711de176411585eb0be2238c075813300da02c461988e10a421b540ed81bb18ba17cc32e892b12b5007e000802b07d622b401387f11b2a007c0a78b91035e071c02c81c5095601e43dd8a3b0cae1bb438185b7017a39640c5809b04ee2eec04840798fe2007c5c88059038e06bc21e8d9507d60f9411585eb0be2238c07b81850f6a01e461988e107660f2407f80e10a41007e3f88d9507d60f94040870114ee031c3dd86db0e06081400f8520818f1fc46ca810103f2073c15340818fe236541f583e5035e071c02c84ab025a031c07b80e901020fac3f88d95035e016425580c701ee0f940e3812d0bd60614153870300f203860708109001d03a602c81c7035e1fc46ca801f02f606140748c350f7503a66ca87b501c201e415382ef001d031e11580c7010328ec18486568057009c00087f1005606941f38067172222b42fd8081009b231c477804d11d1020600087f1034a053414a80671b2a03a40808a770f76073c36d8520805700043f88081172200ac1f841018fe2077432385808057020400087f1040a238400080810fe20804015822103ba009c764823101d2041401d81b7054e028c01a88e911ce06046ce8022805700040408027046203a43f884bd06a60eb4082803b054e00d43dd86ed005503a600087f11b2a12f43af80e783ba0812040c3f100021fc4255810101ce020403485b900da14dc470810503b61482040c8e1000201643f880e70102138c01386d3020206bc21e81050d1e1c3c07488e282231dec38340e78002) (ReplayFast.packedGroup 6 0x231c12d827b16e6284c4c0895f0556136c1b980191b6d009e00081310d762394477800d0d3e1e3400a829f01fa1e9420d8455076619dc0ce8b350846090c59c840102da1b7c137867f02ca23ac47384c51779005647780010f1a1aec47280270fde003432e869f003e0054463825b18da24dc52689bf0dda0a2c01588ad169e0d9401a88ff02b2356c301871f104500d63d18b99126618e413a8776805723943f78027001a1a7c32e80010f1a24dc376828b04b626fc098800906b623842c18003193a2dca00ac0010d76239447787ef044209a44568027001a1a7c00f801104a2095c12f802b11ce005447083a107ca085c0b7402b84be095c2638a490dda1bcc1458598803f178437d8034802b00043c688ef004e005428b87a30bfe176c0ac40158002009c001878d0d762394006865d002a10843fc893310da1c740794015844200343c187a10f4a24cc47180d90d02094a008c3a50002003434f80270fde2c9c4df80f90dda1bec473828b0d961dd43b6854b0e1e18e464881508013088c1f382210fde252a003cb5b085e2ed44ad8a731a0a2eda000c009000e0004008812b0bc6007c00085e3002a1ae40088871078a00ac00688ad11c223bc07581fb080a341c09a402b8096238200ac001002204ac2f18015003f22b403385fb025d005600085e30022005445680eb03fe189c6c8812f027a23a40f188e6802b30cc2f1812b0cba1a7c43888ad11c203ac0ff8627028636445c7840512d22ed400c8789011a01043fc820104fe2c4a003c02b00223654095800909160004098815b00a21ae447085e3078a21c4025800d11de001c00688ef0bc6309443886b9078a04c40d38bb7002a0914473801f0dda199c474837d0f7616ec2d58a870bf6062431c877b0e962a52025c0110256012a028c0110056231c1f5812b11421e6c1168058808310f436e8058802710cc009403b88660e5c13e4009805600440958041053e0024028806307e20694033803b010201cc095843300d60152039cc35051a1482031c12b086601dc1ce80850ebd014600480410cba1ae414f8011025600ac00088ad1bae0144025874111c20534033870f0bf6034413c827500c60a2c37688d903d62c9a031cb4f015e223431e4051825610cc47786a9084e0a3414b807707e204ec29040098082018c0398011025600ac11186b9053e0024035821b0a421c0c01d81db00a20bbc11d40098022088c095802b08661eec04786ed0db61c0c071852100ea0a6410682050bae1c3c0db81c7035a1d343af854b0011023e09584330f76024403e8327036901ce0088063001a23ba031c011025600ac0ad804100962382028c02b002210cc0d781c700b21d7c03e81868097004435180c50e1e0a8c4714041802200ac00080630082003476488c7086608f4470812b086608f4619804b043601ac00688ef115a1484028803b03b6238c21e81c7041a0ecc62e860d078e0f7c037c04904de24a2025c8e1025610cc3dd86ed0e061b6c456852100420aa447388e3009623a430680f510d501060008063002200ac4638433047a2384219823d00821d0434f812b072e01dc03785d90f6a01cc2fd86390c7a152c0f6870100b201f406582c3066501ce32e812b0866083410283af00b201f43e6406f82561a7c219823d0cba01043a087bb0dda1b6c3818a490ce208fc26185fb00de21ac29081c311d101be219839700ee148445882990386089c27385c10aee0b1a020c397025610cc47786a90eba028c05680410dc201f40d980590e0101062198397008201da031c09b0021015614c81d303f9012e0e18965009501060d8817f058900f603286c900e6057a015c05500de0044000802b0d72096c00688ef0dee178c00a80eb0b2500ae463805500de0044000812b001a23bc76486f7007a22b40ff802b11ce1b240ff85e301d60f3411a8c770286152c1be82c0807b003447786f70256231c31781450036238461988e30766106c29880410aa600ac3a6806303e61c3c4038201114610f439283c70f4e00f2020c12b0036238c0a28c3311c2003447786f711ce019420d83b30bc621c463b84c3099e133444488e90af2294c1dc804104ae112202ac06f0022000400688ef1d92015436088e704b61bdc078809d0a6205046368e3b0e1e063c631854f04de1e1434c819506f901560958221001a23bc37b88c7012e08f445688e11866015412b825f011e131c015811f027202da047c6f70a62231c47386c900da018c1b4854f0e1e0d1c38a883b1bce112447440558dee14c45868a890cf219cc428866100aa0da41a3834915390156539807900aa0f240e4858b03aa18f2039cd2f156201ca042c059042e028203bc4b90982089c02c406f8f1e1a7c037865d002200040958077053e096c45680b511de14bc4c086ed0df61bcc04281ff1912023c470814d0e1e1a0c13a80938bc603ac43884f0811f096c27680bb11cd0216095828d052e14840bf8201012602c447340778022231c095878f0d3e01dc0d283e5029a1c3c1b083da80ef0004037801100ee22b40ff812b11c20214376808f11c606bc2158e1f0f76058407585d9033e0c440d0408f8f1e31740ff85e31b2206a407589690376050c267858301190216000801100de01dc47088ad03fe2c9c12b825f01d6178c6c881a910e22ed40a184050ff2))) (q (q (ReplayFast.packedGroup 6 0x9e00886fd002a0a7c00683f1004e2d7c03f4027802a0044011c22b00e1005601a8181118e00440068433151e004437e800d0076004400688ad002a007611580198dfa10cc22582b11869005600086b100221e3400688e30f4a2f5c5af8285008a1bb421e8b770b361f2c00c8c77099a133c47087a5166a265c12080148033004400685c90bd213345548d410ce203b45f14015884600542e68c46802b1e344968c5d139a108c121810302d500460c08011115a000400c86b901d600542ca84c7099a11dc53a8b4f14a6375c01a800d11ce23a46ca8b5f0b6e008c47081e9003a26bc3af873f01fe0f4c566813c804700040fd86b90f1a00c420283b10dde309a00ac1810bb2008c27485e70bbe004445680eb0002006435c81fb1bae00d400a8c270056338c3a6874f0ab60db452d40198302006400888ad01d6000453a802714a61e3446388e90b6e26bc43040198302009c00888ad006a00346ca80350032238454788c680331ac40758001006a176422586ed1a82133c5af84e900221aec00683bf080a00b401e8701087a00bc00c86c9118d00f60f68a7702860cd444c402f81d600042f385df006a1e3421e859b10b222445fb84231be622944714027804e004415688ac804f1764011c181002222b4075803511ce373c00ac6ed1b3a112a008c0270d7200d4000878d001a00f41e28b5f0302056c47085e5089e00fc47380110af219b44388023109a00bc3308255076a09cc5db8247002a0b92017c0010bca1ae43c6802f0061008e2bc80010f1a21743fd84dd0cc20ed41398023199100465af800d02b623846ca800111d201a43438011186a238c50881830a4100fe35c83c500021e342638ad510e2150437a80d504aa00c201ec0270d72000401a8231001a17646ca8b5f0302056c3dd88e10dda30d42f28ad5184e01a447388e90b7a195401985fb0331009e01a80010d76003411888c712ce009a01dc3eb004d00ce0778c488063000449987f90b362ec41c08c2e805f18240cc402d801a000432e871712560f02015c0eb0f1a07bc1868b570b3624ca014c6b900021c5c59382fd1649009e5af88a0803f2adc10c85aa8037000435d88c711de0034483801f00362394012c4c70d6e00346ca86a90eba1fbc14d85d904a2165445680eb00d606c4039401b801a006a00fc00d120e23bc00d88e500021e340068d950d521d743f780290bb2197434f88ad11ce132c1cd870f0a9605443418cad0c86136c0f6820903ee21741d088030502238200dc96711ca3654354875d0fde13e4086803b0f36228411689910065006621c84d7090d0036006801900362774463401b80021aec00c88e500362d7c274800d00021d04764878d0dee131c63b85d91a822b5433880e304421bf43bf8091037a00b432b85fb03ca1f2c5588ad08037003400087411d92154c37b874d0e2602742988def0242007c2638dcf04ae097c43d893309fa2034072804e803300f400d800d06ea096c00087411d921bdc109809d055e19e40b480188037231c00086bb11ca239c01e800d0e823b243c686f7003623841f280b9028a2a3c47188ad044203ac01f812317f63504266887b10ba2114012886f052213744748d8507b1009600680010dee2c9c5c48b2504ae161a00dc8c700021aec47288e7007a00343a08ec90f1a1bdc00d88ad004a1b24015825704be009c474810b024e2a9418984dd1a3236d40294027801a00043a08ec90dee16dc270801111c610ac41d80270e1e28443a6854b005d00ae012800d0002231c47387411d921e3437b8957161a19cc330802b11d229b4147810b08b61a2c552402b8b6e2182012c00d00021d04764878d0dee1c5c32e8b27004a24ac3a7874d0ce2095c1bd85250ab6329c03c888508ba330200dc3bf118e23945af88e7000218bc03285bd0462006c0ae88e301fe115401586c90072018447489750af2105401840199a3200645e6403d807a00341ba825b00021d0476486f70242007c1388c2718da19e428c80f10a620274267884f0e36338c5ae82e707a221da01ec8e7007a00d400680010e823b243c686f7118e238405c814511c622b43d28bdf17ae14c440188450082095c12f8283164a21bc5ba88e9190207d2020c001001a1d0476486f7164e19cc364886f0f0a09ac474403f801a000432f8086807b239c00080350d760004001800d0e823b2437b801f0a62231c47480b3024200fc12b825f007222b408383ef00d900e64b388890b76043c01c803c807f003437b87411d9200040908531003e255c5db8b93076202646b6403580ae0002015c00108aa00aa018c799079e19dc0b685a105ae1a2a015c00d17120002013c83b0566287c1ae8214800f001c0fb8b5480471e2c3e183c6802b1e941fc40118846078c4e6400d830223bc00a8027115a003447080110046231a008c1ff0116000435d88e507ca0e943f788e700561b2c12882d30596369c0b7803f00ba0a245598143001e12fc0718030801b009c45680010d762394477800d002a000c00888c704b61abc055401180021aec47288ef053e004400a8027115a097c0ff85e301d613ca015c0010d760044472402780021aec47288ef001a1a7c32e87ef002a009c47081450f2e231c215825b127231b447186fb0116178c0ab40278262000435d88e511de003434f8003004e) (ReplayFast.packedGroup 5 0x48400e8d950046178c43881ff01d608d40978021027a181c725402391c6118c38587211c3e059c3e2826d02e205d43af800f006e148200ec0010f1a00443588017008604846eb8bd717be00740118b930042095452a857d01ca0eec2e583b9085e256a011c8431036011c1c08aea803b00043c680110d622f7c09080171bae2cd44e68103003900560ba896f00fa0052003c0010f1a004435880171bae23840908107089e04d4139801d01ca0edc003401d84e6004468387fb1792172a00bc8ad00021aec4728017003a05144634017915a000435d88e5003a005c006861111c600043c680110d622f7c5eb80330bc630944388121103600861fb8b92803b22b400086bb11ca0074000801111c2000c01380110002005c2f1812110e200342a98a3f0042035c077865d0e2e21cc068401d802200043c686b1002e178c0908033184a21c447080030052045422787fc802f000435d88e5115a00043c68011001a005c1f382230e8a238c5ef8bd70866048410784b7073a1d7c03d826f164a1efa00bc0010d76239400e8001002223843c680170f4a2f5c5ef8243084611545bb87130bfe22b400080110006009c5a2802180221ac400684c70042092c27b4017915a003400e88c7072e088c471822f0ece25fc02f807d0196152c000878d00221ac421e859b024a2384011842f176a21644058027098e13f451e8017009d009e000801100061ac435d80b3118e23a401c88e680470074111800100222384001800d045e1d040718023004e06f410d806b0a42098c471402782ea238a011c62f044600341178011118e238c47483970ece008c232897f01060994453814b1d0a02242838570803b238400e801100021e345eb87a50d76003400183b3166a090c2118455139a09cc38985ff02ee311c20082e3084a208442d401d80021aec47280010f1a0044358800d115a0074624842f176a009c4708003006200a6358802904aa2e4c416402984e60ed40e84027844608bc066857d0b1e176404f88e3004720cc007401d915a007447080010f1a0044358844f04aa097409088d301a6033c21d83c9054211745d88b4516f22f5433487c10841007647082230d621624071800d045e00742c685d9012201f400988e2803b000400886b1089e04845db84cd0b16220408a8807168a081c054864280332edc2c481e10489005611381b8802710cc2428170802300d40c08011002a003400c801d00021d0400886fd001a10cc14f8b5f0456112c00986ed005223844718c35166a108c121806904de17ec387865510a60f7200cc011001a009c011843308c61c8415380188047005400886fd0045)) (q (ReplayFast.packedGroup 4 0xd1419d834117621d3c049866f1c11003e000878d00221ac4006800b001e2f7c3d28121077e005c009842f0032001c2ac8209112e190409e8bc90cd2180c4178014800f00043c680110d622f7c5eb8121000e1aec0068a671bb50066000878d00221ac42178bdf17ae1e94090800b077e005c5db8b93147a256c5a2882d0412225c320813d0cce180c00acc67022d004e00388c700021e34008800d0016003c5ef87a5002e03b40728013107e08e41fe8b250af20124474886f11cd004e00b80e501da00043d280110d6204843c68018801f10cc011400b80021aec472801700021e34008800b0bc607fc0758c2514ea249447f88e1002200043c686b10242338c3e480070d7600341d8845b14ce2ec2005c00b00021e340088bdf000e005c47088c70006090c59a88e90e1e1c5c037400b801a3654003801700021e3400886b10d76238446388e30006041c47488330016038c217801304a209945b4800f0166239c06e80db041625bc434843d014a17ec6f9401380021e3400886b1001a001c463800b01c610bc1cb80171b2a048404487cf00261484376806b02f2175c44b85fb0a99002e1cb8d95002a020c132804d01121484035800a802b20cc00a800e80273654199807d0025001e00086bb11ca001c1df800100221ac400b8dd7001a) (ReplayFast.packedGroup 3 0x86bb11ca00043c68011000e006c35c800d00060efc00285e310e200cc4778d9500b61fbc3cb88ad004a07fc07581130c7a04f43038652800b00342198003077e00043c68011000e006c35c80090262375c477802300b61d7401287a517be197400285d918ce20143fc812910ea180c4f184db1b861a1413c881a8013002c00488ac8017001c4774003801a001c47784270002004400d829f0eba02fc35487ef11c21a8c5b980030e1e135c47487710eda007c28386d0800f000435d88e500160efc00b80010f1a004435886bb0242003c2f181ff01d62e3c4b48c2514ea24943c484cf11fe001c67187c908be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271734 : (runProg 6 (evenMask 217) (s2271734,get4 s2271734 0) p2271734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h44 h64 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u60 := (R (R (R Z4031 u26 26) u90 90) u124 124)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2271734 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,Z772,(R Z1470 u157 157),Z2386⟩,⟨⟨Z289,Z3670,Z289,Z289⟩,Z935,Z1598,(R Z2615 u179 179)⟩,⟨⟨Z494,Z4060,Z494,Z494⟩,Z1076,Z1852,Z2783⟩,⟨(R Z646 u69 69),Z1201,(R u57 Z2080 57),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R u1 Z43 1),(R u1 Z43 1)⟩,Z795,(R (R Z1523 u26 26) u62 62),Z2420⟩,⟨⟨(R u71 Z330 71),Z3824,(R u71 Z330 71),(R u71 Z330 71)⟩,Z971,Z1633,(R u50 Z2650 50)⟩,⟨Z529,Z1107,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2829 u39 39)⟩,⟨(R Z675 u142 142),Z1224,(R (R Z2194 u44 44) u171 171),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z155,Z3496,Z155,Z155⟩,(R u1 Z823 1),Z1555,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z366 71),Z3972,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1005,Z1658,Z2666⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u7 Z1143 7),(R u101 Z1938 101),Z2859⟩,⟨Z703,Z1353,(R (R Z2272 u106 106) u124 124),Z3226⟩⟩,⟨⟨⟨Z185,Z3602,Z185,Z185⟩,(R Z885 u26 26),Z1579,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4017 u26 26) u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1044 u5 5),Z1799,(R u37 Z2719 37)⟩,⟨Z599,Z1177,Z2049,Z2895⟩,⟨(R u71 Z742 71),(R Z1392 u123 123),(R u42 Z2340 42),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,Z776,Z1487,Z2394⟩,⟨⟨Z293,Z3696,Z293,Z293⟩,Z945,Z1605,Z2626⟩,⟨⟨Z500,Z4106,Z500,Z500⟩,Z1089,Z1865,Z2795⟩,⟨Z652,Z1206,(R u42 Z2126 42),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,Z799,Z1529,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z992 u28 28) u148 148),Z1637,Z2654⟩,⟨(R Z540 u67 67),Z1121,(R u37 Z1908 37),Z2834⟩,⟨Z679,Z1228,Z2214,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z159,Z3506,Z159,Z159⟩,(R u65 Z840 65),Z1559,Z2466⟩,⟨⟨(R u71 Z370 71),Z3982,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1017,(R u42 Z1727 42),Z2683⟩,⟨Z576,(R u7 Z1149 7),Z1957,Z2869⟩,⟨(R u7 Z713 7),(R (R Z1364 u28 28) u155 155),(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3612,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z914 u90 90) u114 114),Z1583,(R u50 Z2548 50)⟩,⟨⟨Z451,(R (R Z4026 u26 26) u90 90),Z451,Z451⟩,Z1051,Z1818,(R u101 Z2742 101)⟩,⟨(R Z620 u5 5),Z1186,Z2054,Z2904⟩,⟨(R u71 Z749 71),Z1428,(R Z2353 u62 62),Z3298⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,Z780,(R Z1497 u125 125),(R Z2406 u39 39)⟩,⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,Z952,Z1614,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1096,Z1869,Z2807⟩,⟨Z662,Z1213,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,Z803,(R u126 Z1536 126),Z2437⟩,⟨⟨(R u7 Z343 7),Z3948,(R u7 Z343 7),(R u7 Z343 7)⟩,Z997,Z1644,(R u60 (R u50 Z2658 50) 60)⟩,⟨Z546,Z1127,(R u37 Z1913 37),Z2841⟩,⟨Z687,Z1234,(R (R Z2220 u105 105) u123 123),(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3545,(R Z163 u3 3),(R Z163 u3 3)⟩,Z864,Z1564,Z2482⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1021,Z1751,(R (R Z2697 u114 114) u124 124)⟩,⟨Z591,(R u71 Z1163 71),Z2026,(R Z2882 u184 184)⟩,⟨(R u7 Z722 7),Z1372,(R u101 Z2304 101),(R Z3237 u191 191)⟩⟩,⟨⟨⟨Z261,Z3647,Z261,Z261⟩,Z918,Z1588,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R Z461 u26 26),(R (R Z4033 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1058,Z1825,Z2757⟩,⟨Z628,Z1193,(R Z2058 u103 103),Z2909⟩,⟨Z761,(R (R Z1444 u90 90) u124 124),(R u126 Z2369 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,Z788,Z1503,Z2412⟩,⟨⟨(R u7 Z314 7),Z3810,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z964 u67 67),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R Z1100 u150 150),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2813⟩,⟨Z668,Z1220,Z2185,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z814 1),(R u126 Z1546 126),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z362 71),Z3963,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1001,Z1654,(R u60 (R u50 Z2662 50) 60)⟩,⟨Z557,(R u7 Z1135 7),(R u101 Z1934 101),(R Z2853 u103 103)⟩,⟨Z699,(R u57 Z1253 57),Z2256,(R u126 Z3204 126)⟩⟩,⟨⟨⟨Z181,Z3560,Z181,Z181⟩,Z876,Z1569,Z2486⟩,⟨⟨(R Z410 u137 137),Z4002,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1028,Z1773,(R u37 Z2708 37)⟩,⟨Z595,(R u71 Z1171 71),Z2031,Z2888⟩,⟨(R u71 Z733 71),(R Z1388 u89 89),Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z284,Z3663,Z284,Z284⟩,Z924,Z1592,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4050,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1070 u69 69),(R (R Z1842 u44 44) u164 164),Z2769⟩,⟨Z635,Z1197,(R u57 (R u42 Z2067 42) 57),(R u57 Z2920 57)⟩,⟨Z768,Z1451,(R Z2377 u106 106),Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,Z773,(R Z1472 u157 157),Z2388⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,(R Z938 u3 3),Z1600,(R Z2616 u179 179)⟩,⟨⟨Z496,Z4061,Z496,Z496⟩,Z1083,Z1854,(R u126 Z2788 126)⟩,⟨(R Z647 u69 69),Z1202,(R u57 Z2083 57),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,(R u1 Z44 1),(R u1 Z44 1)⟩,Z796,(R (R Z1525 u26 26) u62 62),Z2421⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3825,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z973,Z1634,(R u50 Z2651 50)⟩,⟨Z531,Z1109,Z1905,(R Z2830 u39 39)⟩,⟨(R Z676 u142 142),Z1225,(R (R Z2195 u44 44) u171 171),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z156,Z3500,Z156,Z156⟩,(R u1 Z827 1),Z1556,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1010,Z1712,(R u60 Z2667 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u7 Z1145 7),(R u101 Z1939 101),Z2862⟩,⟨Z704,Z1358,(R (R Z2273 u106 106) u124 124),Z3227⟩⟩,⟨⟨⟨Z186,Z3603,Z186,Z186⟩,Z891,Z1580,(R u57 Z2499 57)⟩,⟨⟨Z440,(R (R Z4018 u26 26) u90 90),Z440,Z440⟩,(R Z1046 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2722 u181 181)⟩,⟨Z602,Z1182,Z2050,Z2897⟩,⟨(R u71 Z745 71),(R (R Z1393 u89 89) u123 123),(R u42 Z2342 42),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,Z777,(R Z1494 u89 89),Z2398⟩,⟨⟨(R Z294 u69 69),Z3742,(R Z294 u69 69),(R Z294 u69 69)⟩,Z947,Z1606,Z2630⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1091,Z1866,(R u126 Z2799 126)⟩,⟨Z653,Z1209,(R u42 Z2135 42),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3422,(R u65 Z63 65),(R u65 Z63 65)⟩,Z800,(R u126 Z1530 126),(R Z2432 u103 103)⟩,⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z994 u28 28) u148 148),Z1638,(R u60 Z2655 60)⟩,⟨(R Z541 u67 67),Z1123,(R u37 Z1910 37),Z2836⟩,⟨Z682,Z1230,(R (R Z2217 u105 105) u123 123),(R u126 (R u122 Z3195 122) 126)⟩⟩,⟨⟨⟨Z160,Z3517,Z160,Z160⟩,(R u65 Z843 65),Z1560,Z2472⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,Z1018,(R u50 Z1728 50),Z2692⟩,⟨Z577,(R Z1151 u151 151),Z2011,Z2875⟩,⟨(R u7 Z714 7),(R (R Z1365 u28 28) u155 155),(R u37 Z2290 37),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3613,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z915 u90 90) u114 114),Z1584,(R u50 Z2551 50)⟩,⟨⟨(R u42 Z453 42),(R (R Z4027 u26 26) u90 90),(R u42 Z453 42),(R u42 Z453 42)⟩,Z1053,Z1819,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z621 u5 5),Z1187,Z2055,Z2906⟩,⟨(R u71 Z751 71),Z1437,(R u126 Z2358 126),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3373,(R u1 Z36 1),(R u1 Z36 1)⟩,Z782,(R (R Z1498 u89 89) u125 125),(R Z2408 u39 39)⟩,⟨⟨(R Z298 u69 69),Z3754,(R Z298 u69 69),(R Z298 u69 69)⟩,Z954,Z1620,(R Z2643 u113 113)⟩,⟨⟨(R Z514 u3 3),Z4143,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1097 u150 150),Z1870,Z2808⟩,⟨Z663,Z1215,(R (R (R u42 Z2142 42) u58 58) u170 170),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,Z1540,Z2439⟩,⟨⟨(R u7 Z344 7),Z3960,(R u7 Z344 7),(R u7 Z344 7)⟩,Z998,Z1646,(R u50 Z2659 50)⟩,⟨Z547,Z1128,(R u37 Z1914 37),Z2843⟩,⟨Z693,(R u57 Z1248 57),(R Z2221 u123 123),(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3548,(R Z164 u3 3),(R Z164 u3 3)⟩,Z865,Z1565,Z2483⟩,⟨⟨(R u1 Z395 1),Z3994,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1022,(R (R (R Z1759 u97 97) u106 106) u114 114),(R (R Z2699 u114 114) u124 124)⟩,⟨Z592,(R u71 Z1165 71),Z2028,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z723 7),Z1373,(R u101 Z2311 101),Z3246⟩⟩,⟨⟨⟨Z264,Z3649,Z264,Z264⟩,Z919,Z1589,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z467,Z4034,Z467,Z467⟩,Z1060,Z1831,(R u50 Z2760 50)⟩,⟨Z629,Z1194,(R Z2059 u103 103),Z2910⟩,⟨Z762,(R (R Z1446 u90 90) u124 124),Z2370,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,Z790,Z1508,Z2414⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3820,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z966 u67 67),(R (R Z1630 u64 64) u160 160),Z2647⟩,⟨⟨Z523,Z4158,Z523,Z523⟩,(R Z1101 u150 150),(R u101 Z1891 101),Z2815⟩,⟨Z671,Z1221,Z2188,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z817 1),(R Z1547 u90 90),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u71 Z363 71),Z3964,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1002,Z1655,(R u50 Z2663 50)⟩,⟨(R (R Z567 u28 28) u140 140),(R u7 Z1137 7),(R u101 Z1935 101),(R Z2855 u103 103)⟩,⟨Z700,(R u57 Z1254 57),Z2258,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨Z182,Z3598,Z182,Z182⟩,(R u50 Z877 50),Z1571,Z2487⟩,⟨⟨(R u65 Z415 65),Z4009,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1032,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2712 37)⟩,⟨Z596,(R u71 Z1172 71),(R Z2033 u39 39),Z2889⟩,⟨(R u71 Z736 71),(R (R Z1389 u89 89) u123 123),(R u42 Z2330 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z285,Z3665,Z285,Z285⟩,Z926,Z1594,Z2594⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4053,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1072 u69 69),(R (R Z1843 u44 44) u164 164),(R u50 Z2772 50)⟩,⟨Z637,Z1198,(R u57 (R u42 Z2070 42) 57),(R u57 Z2921 57)⟩,⟨Z769,Z1458,Z2382,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,Z774,(R Z1473 u157 157),Z2389⟩,⟨⟨Z291,Z3690,Z291,Z291⟩,(R Z940 u3 3),Z1603,(R Z2618 u179 179)⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,Z1087,Z1859,(R u126 Z2793 126)⟩,⟨(R Z649 u69 69),Z1203,(R u42 Z2122 42),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R u1 Z45 1),(R u1 Z45 1)⟩,Z797,(R (R Z1526 u26 26) u62 62),Z2424⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,Z976,Z1635,(R u60 Z2652 60)⟩,⟨Z535,Z1112,(R u37 Z1906 37),(R Z2832 u39 39)⟩,⟨(R Z677 u142 142),Z1226,Z2201,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z157,Z3501,Z157,Z157⟩,(R u1 Z830 1),Z1557,Z2462⟩,⟨⟨(R u71 Z368 71),Z3976,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1011,(R u50 Z1724 50),Z2679⟩,⟨Z574,(R u7 Z1146 7),(R u101 Z1940 101),Z2863⟩,⟨Z705,(R (R Z1362 u28 28) u155 155),(R (R Z2275 u106 106) u124 124),Z3231⟩⟩,⟨⟨⟨Z187,Z3604,Z187,Z187⟩,Z902,Z1581,(R u57 Z2503 57)⟩,⟨⟨(R u42 Z444 42),(R (R Z4019 u26 26) u90 90),(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1047 u5 5),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨Z605,Z1183,Z2051,Z2901⟩,⟨(R u71 Z746 71),Z1425,Z2344,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,Z778,(R (R Z1495 u89 89) u125 125),Z2401⟩,⟨⟨(R Z295 u69 69),Z3746,(R Z295 u69 69),(R Z295 u69 69)⟩,Z948,Z1608,Z2639⟩,⟨⟨Z505,Z4110,Z505,Z505⟩,Z1092,Z1867,(R Z2802 u114 114)⟩,⟨Z656,Z1210,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3424,(R u65 Z64 65),(R u65 Z64 65)⟩,Z801,Z1534,(R Z2434 u103 103)⟩,⟨⟨(R u7 Z341 7),(R (R Z3942 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z995 u28 28) u148 148),Z1641,(R u60 Z2656 60)⟩,⟨(R Z544 u67 67),Z1124,(R u37 Z1911 37),Z2837⟩,⟨Z683,Z1231,(R Z2218 u105 105),(R u126 (R u122 Z3196 122) 126)⟩⟩,⟨⟨⟨Z161,Z3521,Z161,Z161⟩,(R u65 Z849 65),Z1562,Z2476⟩,⟨⟨Z387,Z3984,Z387,Z387⟩,Z1019,(R u50 (R u42 Z1729 42) 50),(R (R Z2694 u114 114) u124 124)⟩,⟨Z579,(R u71 Z1158 71),Z2022,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z716 7),(R (R Z1366 u28 28) u155 155),(R u37 Z2291 37),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3644,(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R Z916 u90 90) u114 114),Z1585,(R u50 Z2557 50)⟩,⟨⟨(R u42 Z455 42),(R (R Z4029 u26 26) u90 90),(R u42 Z455 42),(R u42 Z455 42)⟩,Z1054,Z1822,Z2753⟩,⟨(R Z625 u5 5),Z1189,Z2056,Z2907⟩,⟨Z758,(R (R Z1442 u90 90) u124 124),Z2359,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,Z785,Z1500,Z2409⟩,⟨⟨(R u7 Z304 7),Z3756,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,(R (R Z1627 u28 28) u160 160),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z515 u3 3),Z4146,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1098 u150 150),(R u37 Z1875 37),Z2810⟩,⟨Z664,Z1217,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3443,(R u65 Z68 65),(R u65 Z68 65)⟩,Z809,(R u126 Z1541 126),Z2444⟩,⟨⟨(R Z360 u136 136),Z3961,(R Z360 u136 136),(R Z360 u136 136)⟩,Z999,Z1647,(R u50 Z2660 50)⟩,⟨Z548,Z1129,(R u37 Z1915 37),Z2847⟩,⟨Z696,(R u57 Z1250 57),(R (R Z2222 u105 105) u123 123),(R u126 (R u122 Z3201 122) 126)⟩⟩,⟨⟨⟨Z178,Z3550,Z178,Z178⟩,(R u50 Z868 50),Z1566,Z2484⟩,⟨⟨(R u1 Z398 1),(R (R Z3999 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1023,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2700⟩,⟨Z593,(R u71 Z1167 71),Z2029,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z725 7),Z1375,(R u101 Z2317 101),Z3247⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3651,(R Z269 u5 5),(R Z269 u5 5)⟩,Z921,Z1590,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,Z1064,Z1837,(R u50 Z2765 50)⟩,⟨Z631,Z1195,(R Z2060 u103 103),Z2911⟩,⟨Z764,Z1447,(R u126 Z2371 126),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,Z791,Z1514,Z2415⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z969 u67 67),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2648 50)⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,(R Z1102 u150 150),(R u101 Z1892 101),Z2817⟩,⟨(R Z673 u142 142),Z1222,(R (R Z2191 u44 44) u171 171),(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z87,Z3488,Z87,Z87⟩,(R u1 Z819 1),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z364 71),Z3965,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1003,Z1656,(R u60 Z2664 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u7 Z1139 7),(R u101 Z1936 101),(R Z2856 u103 103)⟩,⟨Z701,(R Z1256 u26 26),Z2267,Z3211⟩⟩,⟨⟨⟨Z183,Z3599,Z183,Z183⟩,(R u50 Z880 50),Z1572,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u65 Z418 65),Z4013,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1034,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2714 37)⟩,⟨Z597,(R u71 Z1174 71),(R Z2034 u39 39),Z2890⟩,⟨(R u71 Z739 71),(R (R Z1390 u89 89) u123 123),Z2333,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z287,Z3666,Z287,Z287⟩,Z928,Z1595,Z2606⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4057,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R Z1074 u69 69),(R (R Z1844 u44 44) u164 164),(R Z2777 u62 62)⟩,⟨Z641,Z1199,(R u57 (R u42 Z2074 42) 57),(R u57 Z2922 57)⟩,⟨Z770,(R Z1468 u157 157),Z2383,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3328,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z775,Z1475,Z2392⟩,⟨⟨Z292,Z3691,Z292,Z292⟩,(R Z943 u3 3),Z1604,(R Z2619 u179 179)⟩,⟨⟨Z499,Z4075,Z499,Z499⟩,Z1088,Z1861,(R u126 Z2794 126)⟩,⟨(R Z651 u69 69),Z1205,(R u42 Z2124 42),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3415,(R Z61 u130 130),(R Z61 u130 130)⟩,Z798,Z1528,Z2427⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,Z982,Z1636,Z2653⟩,⟨Z538,Z1118,(R u37 Z1907 37),Z2833⟩,⟨(R Z678 u142 142),Z1227,Z2203,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z158,Z3505,Z158,Z158⟩,(R Z833 u145 145),Z1558,Z2465⟩,⟨⟨(R u71 Z369 71),(R (R Z3981 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1016,(R u50 (R u42 Z1726 42) 50),Z2680⟩,⟨Z575,(R u7 Z1148 7),(R u101 Z1941 101),Z2866⟩,⟨(R u7 Z710 7),(R (R Z1363 u28 28) u155 155),Z2276,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3610,(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R Z912 u90 90) u114 114),Z1582,(R u50 Z2547 50)⟩,⟨⟨(R u42 Z447 42),(R (R Z4022 u26 26) u90 90),(R u42 Z447 42),(R u42 Z447 42)⟩,(R Z1049 u5 5),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨Z609,Z1184,Z2053,Z2902⟩,⟨(R u71 Z748 71),Z1426,(R u42 Z2347 42),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3359,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z779,(R (R Z1496 u89 89) u125 125),(R Z2404 u39 39)⟩,⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,Z950,Z1609,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z509,Z4113,Z509,Z509⟩,Z1094,Z1868,Z2806⟩,⟨Z659,Z1212,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3425,(R u65 Z65 65),(R u65 Z65 65)⟩,Z802,(R u126 Z1535 126),Z2435⟩,⟨⟨(R u7 Z342 7),Z3944,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z996 u28 28) u148 148),Z1643,Z2657⟩,⟨(R Z545 u67 67),Z1126,(R u37 Z1912 37),Z2839⟩,⟨Z685,Z1233,(R (R Z2219 u105 105) u123 123),(R u126 (R u122 Z3197 122) 126)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3524,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z859 u89 89) u113 113),Z1563,Z2479⟩,⟨⟨(R u1 Z389 1),Z3987,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1020,(R u50 (R u42 Z1732 42) 50),(R (R Z2695 u114 114) u124 124)⟩,⟨Z588,(R u71 Z1161 71),Z2025,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z720 7),(R Z1367 u155 155),(R Z2299 u173 173),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,Z917,Z1586,(R u50 Z2560 50)⟩,⟨⟨(R u42 Z458 42),(R (R Z4030 u26 26) u90 90),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1056,Z1824,(R u50 Z2754 50)⟩,⟨Z626,Z1191,Z2057,Z2908⟩,⟨Z759,(R (R Z1443 u90 90) u124 124),(R u126 Z2365 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,Z787,Z1502,Z2411⟩,⟨⟨(R u7 Z305 7),Z3757,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2645 u123 123)⟩,⟨⟨(R Z519 u3 3),Z4149,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1099 u150 150),(R u37 Z1885 37),Z2811⟩,⟨Z665,Z1219,Z2170,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,(R u65 Z69 65),(R u65 Z69 65)⟩,Z811,(R u126 Z1542 126),Z2450⟩,⟨⟨(R u71 Z361 71),(R (R Z3962 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1000,Z1653,(R u60 (R u50 Z2661 50) 60)⟩,⟨Z551,(R u7 Z1132 7),(R u101 Z1933 101),Z2850⟩,⟨Z697,(R u57 Z1251 57),Z2254,(R u126 (R u122 Z3202 122) 126)⟩⟩,⟨⟨⟨Z179,Z3551,Z179,Z179⟩,(R u50 Z871 50),Z1568,Z2485⟩,⟨⟨(R u1 Z401 1),Z4001,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1025,Z1765,(R u37 Z2703 37)⟩,⟨Z594,(R u71 Z1169 71),Z2030,Z2886⟩,⟨(R Z728 u143 143),Z1384,(R (R Z2325 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3661,(R Z270 u5 5),(R Z270 u5 5)⟩,Z922,Z1591,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4042,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1067,(R (R Z1839 u44 44) u164 164),(R u50 Z2766 50)⟩,⟨Z632,Z1196,(R Z2061 u103 103),(R u57 Z2919 57)⟩,⟨Z765,Z1448,(R u126 Z2375 126),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3386,(R u1 Z42 1),(R u1 Z42 1)⟩,Z794,(R (R Z1522 u26 26) u62 62),Z2418⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,Z970,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 (R u50 Z2649 50) 60)⟩,⟨Z526,Z1103,(R u101 Z1901 101),Z2824⟩,⟨(R Z674 u142 142),Z1223,(R (R Z2193 u44 44) u171 171),(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,(R u1 Z821 1),Z1554,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z365 71),Z3968,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1004,Z1657,(R u60 Z2665 60)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u7 Z1141 7),(R u101 Z1937 101),(R Z2858 u103 103)⟩,⟨Z702,Z1341,(R (R Z2270 u106 106) u124 124),Z3225⟩⟩,⟨⟨⟨Z184,Z3601,Z184,Z184⟩,(R u50 Z883 50),Z1574,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u65 Z424 65),Z4016,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1041,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨Z598,(R u71 Z1175 71),(R Z2035 u39 39),Z2894⟩,⟨(R u71 Z740 71),(R (R Z1391 u89 89) u123 123),(R u42 Z2336 42),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z288,Z3668,Z288,Z288⟩,Z932,Z1597,Z2613⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,(R Z1075 u69 69),Z1851,(R u126 Z2781 126)⟩,⟨Z644,Z1200,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨Z771,(R Z1469 u157 157),Z2385,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271734 ok2271734)
